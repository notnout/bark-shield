//! Executable Rust <-> Lean 4 Differential Refinement Test Suite (`19,500` cases).
//!
//! Spawns a single persistent native Lean 4 `refinement_oracle` child process (built from
//! `lean/RefinementOracle.lean`, evaluating the formally proved functions in
//! `ArkPrivacyLean.RustRefinement`) and cross-checks ALL 16 command families bit-for-bit
//! against `ark_shield_core::verified_core` (`ark-shield-verified-core`, pure `#![no_std]`)
//! plus `ark_shield_core::wallet_policy::adaptive_wakeup_bucket`.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::Instant;

use ark_shield_core::secp_group::tagged_hash;
use ark_shield_core::verified_core::connector_gate::{ConnectorForfeitGateCore, GateOutcomeCore};
use ark_shield_core::verified_core::koala_gadgets::{
    koala_51bit_limb_check, merkle_cond_swap_fp, KOALA_P, LIMB_HI_BASE, LIMB_LO_BASE,
};
use ark_shield_core::verified_core::quarantine::{
    adaptive_wakeup_bits, adaptive_wakeup_bucket_u64, check_fresh_change_key,
    check_ln_spend_allowed, count_mod500_complement_pairs, mpp_guard_record,
    plan_arbitrary_blinded_send, plan_canonical_denoms, plan_pr1_stock_refresh_outputs,
    ArbitrarySendPolicyCore, SpendPolicyCore, TaintCore, CANONICAL_DENOMS_SAT, P2TR_DUST_SAT,
    VALUE_BOUND,
};
use ark_shield_core::verified_core::wal::{NonceWalCore, ShrincsWalCore};
use ark_shield_core::verified_core::wire_framing::{
    check_bshw_header, check_bspq_header, checked_vec_len, MAX_WIRE_VEC_LEN,
};
use ark_shield_core::wallet_policy::{adaptive_wakeup_bucket, wakeup_prefix_12bit};

/// Deterministic SplitMix64 PRNG (zero external dependencies, reproducible across platforms).
struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn range_u64(&mut self, lo: u64, hi_inclusive: u64) -> u64 {
        if lo >= hi_inclusive {
            return lo;
        }
        let span = hi_inclusive - lo;
        if span == u64::MAX {
            self.next_u64()
        } else {
            lo + (self.next_u64() % (span + 1))
        }
    }

    fn range_usize(&mut self, lo: usize, hi_inclusive: usize) -> usize {
        self.range_u64(lo as u64, hi_inclusive as u64) as usize
    }

    fn next_u8(&mut self) -> u8 {
        (self.next_u64() & 0xFF) as u8
    }

    fn next_u16(&mut self) -> u16 {
        (self.next_u64() & 0xFFFF) as u16
    }

    fn next_u32(&mut self) -> u32 {
        (self.next_u64() & 0xFFFF_FFFF) as u32
    }

    fn shuffle_u64(&mut self, slice: &mut [u64]) {
        let len = slice.len();
        if len <= 1 {
            return;
        }
        let mut i = len - 1;
        while i > 0 {
            let j = self.range_usize(0, i);
            slice.swap(i, j);
            i -= 1;
        }
    }
}

/// Persistent bidirectional pipe wrapper around the compiled Lean 4 `refinement_oracle` binary.
struct LeanOracle {
    child: Child,
    stdin: Option<BufWriter<ChildStdin>>,
    stdout: BufReader<ChildStdout>,
    line_buf: String,
    family_queries: usize,
    total_queries: usize,
}

impl LeanOracle {
    fn spawn() -> Self {
        let oracle_path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin/refinement_oracle");
        assert!(
            oracle_path.is_file(),
            "Lean refinement_oracle binary not found at {}; build it in lean/ first",
            oracle_path.display()
        );

        let mut child = Command::new(&oracle_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| {
                panic!(
                    "failed to spawn Lean refinement_oracle at {}: {e}",
                    oracle_path.display()
                )
            });

        let stdin = child
            .stdin
            .take()
            .expect("refinement_oracle stdin pipe must be open");
        let stdout = child
            .stdout
            .take()
            .expect("refinement_oracle stdout pipe must be open");

        Self {
            child,
            stdin: Some(BufWriter::new(stdin)),
            stdout: BufReader::new(stdout),
            line_buf: String::with_capacity(256),
            family_queries: 0,
            total_queries: 0,
        }
    }

    fn reset_family(&mut self) {
        self.family_queries = 0;
    }

    fn family_count(&self) -> usize {
        self.family_queries
    }

    fn query(&mut self, cmd: &str) -> &str {
        let writer = self
            .stdin
            .as_mut()
            .expect("refinement_oracle stdin already closed");
        writer
            .write_all(cmd.as_bytes())
            .expect("failed writing command to refinement_oracle");
        writer
            .write_all(b"\n")
            .expect("failed writing newline to refinement_oracle");
        writer
            .flush()
            .expect("failed flushing refinement_oracle stdin");

        self.line_buf.clear();
        let n = self
            .stdout
            .read_line(&mut self.line_buf)
            .expect("failed reading response line from refinement_oracle");
        assert!(
            n > 0,
            "refinement_oracle terminated unexpectedly (EOF) on command: {cmd}"
        );
        self.total_queries += 1;
        self.line_buf.trim_end_matches(['\r', '\n'])
    }

    fn assert_eq_cmd(&mut self, family: &str, cmd: &str, rust_expected: &str) {
        let case_idx = self.family_queries;
        let lean_actual = self.query(cmd);
        assert_eq!(
            lean_actual, rust_expected,
            "[{family} case #{case_idx}] Rust vs Lean oracle mismatch!\n  cmd:  {cmd}\n  Rust: {rust_expected}\n  Lean: {lean_actual}"
        );
        self.family_queries += 1;
    }

    fn close(mut self) {
        if let Some(mut writer) = self.stdin.take() {
            let _ = writer.flush();
        }
        let status = self
            .child
            .wait()
            .expect("failed waiting for refinement_oracle exit");
        assert!(
            status.success(),
            "refinement_oracle exited with non-zero status: {status}"
        );
    }
}

fn join_u64_csv(vals: &[u64]) -> String {
    let mut out = String::with_capacity(vals.len() * 8);
    for (idx, v) in vals.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let _ = write!(&mut out, "{v}");
    }
    out
}

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

// =============================================================================
// 1. DENOM (2,000 cases)
// =============================================================================
fn run_denom_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 2_000;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, amount: u64, max_outputs: usize| {
        let (outs, residual) = plan_canonical_denoms(amount, max_outputs);

        // Extra verified-core algebraic invariants
        assert!(outs.len() <= max_outputs);
        for &d in &outs {
            assert!(CANONICAL_DENOMS_SAT.contains(&d));
        }
        let sum: u128 = outs.iter().map(|&d| d as u128).sum();
        assert_eq!(sum + residual as u128, amount as u128);
        if outs.len() < max_outputs {
            assert!(residual < 500);
        }

        let rust_resp = if outs.is_empty() {
            format!("OK {residual}")
        } else {
            format!("OK {residual} {}", join_u64_csv(&outs))
        };
        let cmd = format!("DENOM {amount} {max_outputs}");
        oracle.assert_eq_cmd("DENOM", &cmd, &rust_resp);
    };

    let boundary_amounts: [u64; 19] = [
        0,
        1,
        329,
        330,
        499,
        500,
        999,
        1_000,
        137_450,
        12_345_678,
        49_999_999,
        50_000_000,
        50_000_001,
        2_100_000_000_000_000,
        VALUE_BOUND - 1,
        VALUE_BOUND,
        u64::MAX - 500,
        u64::MAX - 499,
        u64::MAX,
    ];

    for &amt in &boundary_amounts {
        for max_out in 0..=16 {
            check_one(oracle, amt, max_out);
        }
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let max_out = rng.range_usize(0, 16);
        let amt = match idx % 5 {
            0 => rng.range_u64(0, 2_500),
            1 => rng.range_u64(0, 500_000),
            2 => rng.range_u64(0, 150_000_000),
            3 => rng.range_u64(0, VALUE_BOUND),
            _ => rng.next_u64(),
        };
        check_one(oracle, amt, max_out);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 2. WAKEUP (1,500 cases)
// =============================================================================
fn run_wakeup_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_500;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, pref: u16, users: u64| {
        let (bits, bucket) = adaptive_wakeup_bucket_u64(pref, users);
        assert_eq!(bits, adaptive_wakeup_bits(users));
        assert!(bucket < (1u16 << bits));
        let rust_resp = format!("OK {bits} {bucket}");
        let cmd = format!("WAKEUP {pref} {users}");
        oracle.assert_eq_cmd("WAKEUP", &cmd, &rust_resp);
    };

    let boundary_users: [u64; 10] = [
        0,
        1,
        500,
        1_000,
        1_001,
        4_000,
        4_001,
        16_000,
        16_001,
        u64::MAX,
    ];
    let boundary_prefs: [u16; 10] = [
        0x0000, 0x0001, 0x000F, 0x003F, 0x00FF, 0x0FFF, 0x8000, 0xABCD, 0xFFFE, 0xFFFF,
    ];

    for &u in &boundary_users {
        for &p in &boundary_prefs {
            check_one(oracle, p, u);
        }
    }

    // 500 cross-checks linking `wallet_policy::adaptive_wakeup_bucket` -> `verified_core` -> Lean oracle
    for i in 0..500usize {
        let id_len = match i % 5 {
            0 => 0,
            1 => 1,
            2 => 32,
            3 => 33,
            _ => rng.range_usize(1, 64),
        };
        let mut id = vec![0u8; id_len];
        for b in &mut id {
            *b = rng.next_u8();
        }
        let users_u64 = if i < 100 {
            boundary_users[i % boundary_users.len()]
        } else {
            match i % 4 {
                0 => rng.range_u64(0, 1_000),
                1 => rng.range_u64(1_001, 4_000),
                2 => rng.range_u64(4_001, 16_000),
                _ => rng.range_u64(16_001, 10_000_000),
            }
        };

        let h = tagged_hash("BarkShield/WakeupBucket/v1", &[&id]);
        let raw16 = u16::from_be_bytes([h[0], h[1]]);
        let vc = adaptive_wakeup_bucket_u64(raw16, users_u64);

        if let Ok(users_usize) = usize::try_from(users_u64) {
            let wp = adaptive_wakeup_bucket(&id, users_usize);
            assert_eq!(
                wp, vc,
                "wallet_policy::adaptive_wakeup_bucket diverged from verified_core"
            );
            if users_u64 > 16_000 {
                assert_eq!(wp.1, wakeup_prefix_12bit(&id));
            }
        }

        check_one(oracle, raw16, users_u64);
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let pref = rng.next_u16();
        let users = match idx % 5 {
            0 => rng.range_u64(0, 1_000),
            1 => rng.range_u64(1_001, 4_000),
            2 => rng.range_u64(4_001, 16_000),
            3 => rng.range_u64(16_001, 1_000_000),
            _ => rng.next_u64(),
        };
        check_one(oracle, pref, users);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 3. LN_SPEND (1,000 cases)
// =============================================================================
fn run_ln_spend_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_000;
    oracle.reset_family();

    let policies: [(u8, SpendPolicyCore); 3] = [
        (0, SpendPolicyCore::StrictSingleClean),
        (1, SpendPolicyCore::AllowMultiClean),
        (2, SpendPolicyCore::ExplicitUrgentOverride),
    ];
    let all_taints: [TaintCore; 3] = [
        TaintCore::PreMix,
        TaintCore::Clean,
        TaintCore::Quarantined,
    ];

    let check_one = |oracle: &mut LeanOracle, pol_code: u8, pol: SpendPolicyCore, taints: &[TaintCore]| {
        let allowed = check_ln_spend_allowed(taints, pol);
        let rust_resp = format!("OK {}", if allowed { 1 } else { 0 });
        let cmd = if taints.is_empty() {
            format!("LN_SPEND {pol_code}")
        } else {
            let mut csv = String::with_capacity(taints.len() * 2);
            for (idx, t) in taints.iter().enumerate() {
                if idx > 0 {
                    csv.push(',');
                }
                let code = *t as u8;
                let _ = write!(&mut csv, "{code}");
            }
            format!("LN_SPEND {pol_code} {csv}")
        };
        oracle.assert_eq_cmd("LN_SPEND", &cmd, &rust_resp);
    };

    // Exhaustive lengths 0..=3 across all 3 policies: (1 + 3 + 9 + 27) * 3 = 120 cases
    for &(pol_code, pol) in &policies {
        check_one(oracle, pol_code, pol, &[]);
        for &a in &all_taints {
            check_one(oracle, pol_code, pol, &[a]);
            for &b in &all_taints {
                check_one(oracle, pol_code, pol, &[a, b]);
                for &c in &all_taints {
                    check_one(oracle, pol_code, pol, &[a, b, c]);
                }
            }
        }
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let (pol_code, pol) = policies[rng.range_usize(0, 2)];
        let len = rng.range_usize(0, 14);
        let mut taints = Vec::with_capacity(len);
        match idx % 4 {
            0 => {
                // All Clean
                for _ in 0..len {
                    taints.push(TaintCore::Clean);
                }
            }
            1 => {
                // Mostly Clean with one tainted input injected
                for _ in 0..len {
                    taints.push(TaintCore::Clean);
                }
                if len > 0 {
                    let pos = rng.range_usize(0, len - 1);
                    taints[pos] = if (rng.next_u64() & 1) == 0 {
                        TaintCore::PreMix
                    } else {
                        TaintCore::Quarantined
                    };
                }
            }
            2 => {
                // Pure PreMix / Quarantined mix
                for _ in 0..len {
                    taints.push(if (rng.next_u64() & 1) == 0 {
                        TaintCore::PreMix
                    } else {
                        TaintCore::Quarantined
                    });
                }
            }
            _ => {
                // Uniformly random
                for _ in 0..len {
                    taints.push(all_taints[rng.range_usize(0, 2)]);
                }
            }
        }
        check_one(oracle, pol_code, pol, &taints);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 4. CHANGE_KEY (1,000 cases)
// =============================================================================
fn run_change_key_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_000;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, htlc_key: u64, change_keys: &[u64]| {
        let ok = check_fresh_change_key(htlc_key, change_keys);
        let rust_resp = format!("OK {}", if ok { 1 } else { 0 });
        let cmd = if change_keys.is_empty() {
            format!("CHANGE_KEY {htlc_key}")
        } else {
            format!("CHANGE_KEY {htlc_key} {}", join_u64_csv(change_keys))
        };
        oracle.assert_eq_cmd("CHANGE_KEY", &cmd, &rust_resp);
    };

    // Boundary cases
    let fixed_cases: Vec<(u64, Vec<u64>)> = vec![
        (0, vec![]),
        (1, vec![]),
        (u64::MAX, vec![]),
        (0, vec![0]),
        (0, vec![1]),
        (u64::MAX, vec![u64::MAX]),
        (u64::MAX, vec![0, u64::MAX - 1]),
        (10, vec![1, 2, 3, 4]),
        (10, vec![10, 2, 3, 4]),
        (10, vec![1, 2, 10, 4]),
        (10, vec![1, 2, 3, 10]),
        (10, vec![1, 1, 2, 3]),
        (10, vec![1, 2, 3, 1]),
        (10, vec![1, 2, 3, 3]),
        (0, vec![u64::MAX, u64::MAX]),
        (42, vec![7, 7]),
    ];
    for (htlc, keys) in fixed_cases {
        check_one(oracle, htlc, &keys);
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let htlc_key = if (idx % 7) == 0 {
            rng.range_u64(0, 16)
        } else {
            rng.next_u64()
        };
        let len = rng.range_usize(0, 12);
        let mut keys = Vec::with_capacity(len);
        match idx % 4 {
            0 => {
                // Guaranteed distinct and != htlc_key
                let mut seen = HashSet::with_capacity(len + 1);
                seen.insert(htlc_key);
                while keys.len() < len {
                    let k = rng.next_u64();
                    if seen.insert(k) {
                        keys.push(k);
                    }
                }
            }
            1 => {
                // Distinct except one forced collision with htlc_key
                let mut seen = HashSet::with_capacity(len + 1);
                seen.insert(htlc_key);
                while keys.len() < len {
                    let k = rng.next_u64();
                    if seen.insert(k) {
                        keys.push(k);
                    }
                }
                if len > 0 {
                    let pos = rng.range_usize(0, len - 1);
                    keys[pos] = htlc_key;
                }
            }
            2 => {
                // Forced duplicate change key (without necessarily hitting htlc_key)
                let mut seen = HashSet::with_capacity(len + 1);
                seen.insert(htlc_key);
                while keys.len() < len {
                    let k = rng.next_u64();
                    if seen.insert(k) {
                        keys.push(k);
                    }
                }
                if len >= 2 {
                    let a = rng.range_usize(0, len - 1);
                    let mut b = rng.range_usize(0, len - 2);
                    if b >= a {
                        b += 1;
                    }
                    keys[b] = keys[a];
                }
            }
            _ => {
                // Organic small-domain random draws
                for _ in 0..len {
                    keys.push(rng.range_u64(0, 12));
                }
            }
        }
        check_one(oracle, htlc_key, &keys);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 5. MPP_TRACE (1,000 multi-step stateful traces)
// =============================================================================
fn run_mpp_trace_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_000;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, ops: &[(u64, u64)]| {
        let mut used = Vec::new();
        let mut results = Vec::with_capacity(ops.len());
        for &(gw, ph) in ops {
            let ok = mpp_guard_record(&mut used, gw, ph);
            results.push(if ok { "1" } else { "0" });
        }
        let rust_resp = if results.is_empty() {
            "OK".to_string()
        } else {
            format!("OK {}", results.join(","))
        };
        let cmd = if ops.is_empty() {
            "MPP_TRACE".to_string()
        } else {
            let mut s = String::from("MPP_TRACE ");
            for (idx, &(gw, ph)) in ops.iter().enumerate() {
                if idx > 0 {
                    s.push(',');
                }
                let _ = write!(&mut s, "{gw}:{ph}");
            }
            s
        };
        oracle.assert_eq_cmd("MPP_TRACE", &cmd, &rust_resp);
    };

    // Boundary traces
    let fixed_traces: Vec<Vec<(u64, u64)>> = vec![
        vec![],
        vec![(0, 0)],
        vec![(0, 0), (0, 0)],
        vec![(u64::MAX, u64::MAX), (u64::MAX, u64::MAX)],
        vec![(1, 100), (1, 200), (2, 100), (1, 100), (2, 100), (2, 200)],
        vec![(7, 9), (7, 9), (7, 9), (8, 9), (8, 9)],
    ];
    for trace in fixed_traces {
        check_one(oracle, &trace);
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let steps = rng.range_usize(1, 22);
        let gw_pool = [
            0u64,
            1,
            rng.next_u64(),
            u64::MAX,
        ];
        let ph_pool = [
            0u64,
            0xDEAD_BEEF,
            rng.next_u64(),
            rng.next_u64(),
            u64::MAX,
        ];
        let mut ops = Vec::with_capacity(steps);
        for _ in 0..steps {
            let gw = if (idx % 3) == 0 {
                rng.range_u64(1, 4)
            } else {
                gw_pool[rng.range_usize(0, gw_pool.len() - 1)]
            };
            let ph = if (idx % 3) == 0 {
                rng.range_u64(1, 5)
            } else {
                ph_pool[rng.range_usize(0, ph_pool.len() - 1)]
            };
            ops.push((gw, ph));
        }
        check_one(oracle, &ops);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 6. NONCE_TRACE (1,500 multi-step crash-reload traces)
// =============================================================================
#[derive(Clone, Copy)]
enum NonceOp {
    Alloc,
    Consume(u64, u64),
    Crash,
}

fn run_nonce_trace_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_500;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, ops: &[NonceOp]| {
        let mut wal = NonceWalCore::new();
        let mut results = Vec::with_capacity(ops.len());
        let mut op_tokens = Vec::with_capacity(ops.len());

        for &op in ops {
            match op {
                NonceOp::Alloc => {
                    op_tokens.push("A".to_string());
                    match wal.alloc() {
                        Ok(id) => results.push(format!("A:{id}")),
                        Err(_) => results.push("ERR".to_string()),
                    }
                }
                NonceOp::Consume(id, msg) => {
                    op_tokens.push(format!("C:{id}:{msg}"));
                    match wal.fsync_and_consume(id, msg) {
                        Ok(()) => results.push("OK".to_string()),
                        Err(_) => results.push("ERR".to_string()),
                    }
                }
                NonceOp::Crash => {
                    op_tokens.push("X".to_string());
                    wal.crash_reload();
                    results.push(format!("X:{}", wal.wal_next_id));
                }
            }
        }

        // Assert zero duplicate spent IDs and strict monotonicity invariants on Rust WAL
        let case_idx = oracle.family_count();
        let mut spent_ids = HashSet::with_capacity(wal.wal_spent.len());
        for &(id, _) in &wal.wal_spent {
            assert!(
                spent_ids.insert(id),
                "CRITICAL: duplicate spent nonce ID {id} in NONCE_TRACE #{case_idx}!"
            );
            assert!(id < wal.wal_next_id);
        }
        for &pid in &wal.ram_pending {
            assert!(pid < wal.wal_next_id);
            assert!(!spent_ids.contains(&pid));
        }

        let rust_resp = if results.is_empty() {
            "OK".to_string()
        } else {
            format!("OK {}", results.join(";"))
        };
        let cmd = if op_tokens.is_empty() {
            "NONCE_TRACE".to_string()
        } else {
            format!("NONCE_TRACE {}", op_tokens.join(","))
        };
        oracle.assert_eq_cmd("NONCE_TRACE", &cmd, &rust_resp);
    };

    // Boundary traces
    let fixed_traces: Vec<Vec<NonceOp>> = vec![
        vec![],
        vec![NonceOp::Crash],
        vec![NonceOp::Consume(0, 1), NonceOp::Consume(u64::MAX, 2)],
        vec![
            NonceOp::Alloc,
            NonceOp::Consume(0, 11),
            NonceOp::Consume(0, 22),
        ],
        vec![
            NonceOp::Alloc,
            NonceOp::Alloc,
            NonceOp::Crash,
            NonceOp::Consume(0, 100),
            NonceOp::Consume(1, 200),
            NonceOp::Alloc,
            NonceOp::Consume(2, 300),
            NonceOp::Consume(2, 301),
        ],
        vec![
            NonceOp::Alloc,
            NonceOp::Alloc,
            NonceOp::Consume(1, 77),
            NonceOp::Crash,
            NonceOp::Crash,
            NonceOp::Consume(0, 88),
            NonceOp::Consume(1, 99),
            NonceOp::Alloc,
            NonceOp::Consume(2, 55),
        ],
    ];
    for trace in fixed_traces {
        check_one(oracle, &trace);
    }

    while oracle.family_count() < TARGET {
        let steps = rng.range_usize(1, 28);
        let mut ops = Vec::with_capacity(steps);
        // Track shadow IDs to generate rich targeted valid/replay/dropped/unallocated consumes
        let mut shadow_next: u64 = 0;
        let mut shadow_pending: Vec<u64> = Vec::new();
        let mut shadow_spent: Vec<u64> = Vec::new();
        let mut shadow_dropped: Vec<u64> = Vec::new();

        for _ in 0..steps {
            let roll = rng.range_u64(0, 99);
            if roll < 32 {
                ops.push(NonceOp::Alloc);
                shadow_pending.push(shadow_next);
                shadow_next = shadow_next.saturating_add(1);
            } else if roll < 47 {
                ops.push(NonceOp::Crash);
                shadow_dropped.extend(shadow_pending.drain(..));
            } else {
                // Consume: choose among valid pending, already-spent, post-crash dropped, or unallocated
                let msg = rng.next_u64();
                let target_id = match rng.range_u64(0, 9) {
                    0..=4 if !shadow_pending.is_empty() => {
                        let idx = rng.range_usize(0, shadow_pending.len() - 1);
                        let id = shadow_pending.remove(idx);
                        shadow_spent.push(id);
                        id
                    }
                    5..=6 if !shadow_spent.is_empty() => {
                        let idx = rng.range_usize(0, shadow_spent.len() - 1);
                        shadow_spent[idx]
                    }
                    7..=8 if !shadow_dropped.is_empty() => {
                        let idx = rng.range_usize(0, shadow_dropped.len() - 1);
                        shadow_dropped[idx]
                    }
                    _ => match rng.range_u64(0, 3) {
                        0 => shadow_next,
                        1 => shadow_next.saturating_add(1),
                        2 => u64::MAX,
                        _ => rng.range_u64(0, shadow_next.saturating_add(5)),
                    },
                };
                ops.push(NonceOp::Consume(target_id, msg));
            }
        }
        check_one(oracle, &ops);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 7. SHRINCS_TRACE (1,500 multi-step crash-reload traces)
// =============================================================================
#[derive(Clone, Copy)]
enum ShrincsOp {
    Stateful(u64),
    OnetimeFors(u64),
    Crash,
}

fn run_shrincs_trace_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_500;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, max_leaves: u64, ops: &[ShrincsOp]| {
        let mut wal = ShrincsWalCore::new(max_leaves);
        let mut results = Vec::with_capacity(ops.len());
        let mut op_tokens = Vec::with_capacity(ops.len());

        for &op in ops {
            match op {
                ShrincsOp::Stateful(msg) => {
                    op_tokens.push(format!("S:{msg}"));
                    match wal.sign_stateful(msg) {
                        Ok(leaf) => results.push(format!("L:{leaf}")),
                        Err(_) => results.push("ERR".to_string()),
                    }
                }
                ShrincsOp::OnetimeFors(msg) => {
                    op_tokens.push(format!("F:{msg}"));
                    match wal.sign_onetime_fors(msg) {
                        Ok(()) => results.push("OK".to_string()),
                        Err(_) => results.push("ERR".to_string()),
                    }
                }
                ShrincsOp::Crash => {
                    op_tokens.push("X".to_string());
                    wal.crash_reload();
                    let fbit = if wal.fors_spent { 1 } else { 0 };
                    results.push(format!("X:{}:{fbit}", wal.wal_next_leaf));
                }
            }
        }

        // Verify SHRINCS safety invariants on Rust WAL
        let mut seen_leaves = HashSet::with_capacity(wal.stateful_sigs.len());
        for &(leaf, _) in &wal.stateful_sigs {
            assert!(leaf < wal.max_leaves);
            assert!(
                seen_leaves.insert(leaf),
                "CRITICAL: duplicate SHRINCS stateful leaf {leaf}!"
            );
        }
        assert!(wal.stateless_sigs.len() <= 1);
        if wal.fors_spent {
            assert_eq!(wal.stateless_sigs.len(), 1);
        } else {
            assert!(wal.stateless_sigs.is_empty());
        }

        let rust_resp = if results.is_empty() {
            "OK".to_string()
        } else {
            format!("OK {}", results.join(";"))
        };
        let cmd = if op_tokens.is_empty() {
            format!("SHRINCS_TRACE {max_leaves}")
        } else {
            format!("SHRINCS_TRACE {max_leaves} {}", op_tokens.join(","))
        };
        oracle.assert_eq_cmd("SHRINCS_TRACE", &cmd, &rust_resp);
    };

    // Explicit boundary traces across max_leaves = 0, 1, 2, 4, 16, 256, u64::MAX
    let boundary_capacities: [u64; 7] = [0, 1, 2, 4, 16, 256, u64::MAX];
    for &cap in &boundary_capacities {
        // Empty trace
        check_one(oracle, cap, &[]);
        // Repeated FORS attempts across crashes
        check_one(
            oracle,
            cap,
            &[
                ShrincsOp::Crash,
                ShrincsOp::OnetimeFors(0xAA),
                ShrincsOp::OnetimeFors(0xBB),
                ShrincsOp::Crash,
                ShrincsOp::OnetimeFors(0xCC),
                ShrincsOp::Stateful(1),
                ShrincsOp::Crash,
                ShrincsOp::Stateful(2),
            ],
        );
    }

    // Full 256-leaf exhaustion traces (including crashes and repeated FORS)
    for round in 0..4u64 {
        let mut ops = Vec::with_capacity(270);
        for i in 0..260u64 {
            ops.push(ShrincsOp::Stateful(round.wrapping_mul(1000) + i));
            if i == 0 || i == 127 || i == 255 {
                ops.push(ShrincsOp::Crash);
            }
            if i == 100 || i == 255 || i == 259 {
                ops.push(ShrincsOp::OnetimeFors(0xF000 + i));
            }
        }
        check_one(oracle, 256, &ops);
    }

    // Randomized interleavings
    let pool_caps: [u64; 8] = [0, 1, 2, 4, 16, 256, 3, u64::MAX];
    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let cap = pool_caps[rng.range_usize(0, pool_caps.len() - 1)];
        let steps = if cap == 256 && (idx % 40) == 0 {
            // Periodic deep exhaustion runs for cap = 256
            rng.range_usize(258, 272)
        } else {
            rng.range_usize(1, 26)
        };
        let mut ops = Vec::with_capacity(steps);
        for _ in 0..steps {
            let roll = rng.range_u64(0, 99);
            if roll < 58 {
                ops.push(ShrincsOp::Stateful(rng.next_u64()));
            } else if roll < 78 {
                ops.push(ShrincsOp::OnetimeFors(rng.next_u64()));
            } else {
                ops.push(ShrincsOp::Crash);
            }
        }
        check_one(oracle, cap, &ops);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 8. GATE_TRACE (1,500 cases)
// =============================================================================
fn run_gate_trace_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_500;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, inputs: &[u64], forfeits: &[u64]| {
        let rust_resp = match ConnectorForfeitGateCore::new(inputs.to_vec()) {
            Err(_) => "OK NEW_ERR".to_string(),
            Ok(mut gate) => {
                let mut sub_res = Vec::with_capacity(forfeits.len());
                for &fid in forfeits {
                    match gate.submit_forfeit(fid) {
                        Ok(()) => sub_res.push("1"),
                        Err(_) => sub_res.push("0"),
                    }
                }
                let sub_csv = sub_res.join(",");
                match gate.evaluate_pre_broadcast() {
                    GateOutcomeCore::BroadcastAuthorized => {
                        for &reg in &gate.registered_inputs {
                            assert!(gate.forfeited_inputs.contains(&reg));
                        }
                        format!("OK SUB:{sub_csv}|AUTH")
                    }
                    GateOutcomeCore::PreBroadcastBlameAbort(culprits) => {
                        assert!(!culprits.is_empty());
                        for &c in &culprits {
                            assert!(gate.registered_inputs.contains(&c));
                            assert!(!gate.forfeited_inputs.contains(&c));
                        }
                        format!("OK SUB:{sub_csv}|BLAME:{}", join_u64_csv(&culprits))
                    }
                }
            }
        };

        let cmd = format!(
            "GATE_TRACE {}|{}",
            join_u64_csv(inputs),
            join_u64_csv(forfeits)
        );
        oracle.assert_eq_cmd("GATE_TRACE", &cmd, &rust_resp);
    };

    // Boundary cases
    let fixed_cases: Vec<(Vec<u64>, Vec<u64>)> = vec![
        (vec![], vec![]),
        (vec![], vec![1, 2]),
        (vec![5, 5], vec![5]),
        (vec![1, 2, 3, 2], vec![1, 2, 3]),
        (vec![0, u64::MAX, 0], vec![0, u64::MAX]),
        (vec![42], vec![]),
        (vec![42], vec![99]),
        (vec![42], vec![42]),
        (vec![42], vec![99, 42, 42, 0]),
        (vec![10, 20, 30], vec![30, 10, 20]),
        (vec![10, 20, 30], vec![20]),
        (vec![0, 1, u64::MAX], vec![u64::MAX, 0, 999, 0, 1]),
    ];
    for (inputs, forfeits) in fixed_cases {
        check_one(oracle, &inputs, &forfeits);
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        match idx % 5 {
            0 => {
                // Empty or duplicate registered inputs -> NEW_ERR
                let n = rng.range_usize(0, 8);
                let mut inputs = Vec::with_capacity(n);
                for _ in 0..n {
                    inputs.push(rng.range_u64(0, 20));
                }
                if n >= 2 {
                    let a = rng.range_usize(0, n - 1);
                    let mut b = rng.range_usize(0, n - 2);
                    if b >= a {
                        b += 1;
                    }
                    inputs[b] = inputs[a];
                } else {
                    inputs.clear();
                }
                let f_len = rng.range_usize(0, 6);
                let mut forfeits = Vec::with_capacity(f_len);
                for _ in 0..f_len {
                    forfeits.push(rng.range_u64(0, 25));
                }
                check_one(oracle, &inputs, &forfeits);
            }
            1 => {
                // 100% forfeits (shuffled + duplicate/unknown noise) -> AUTH
                let n = rng.range_usize(1, 10);
                let mut inputs = Vec::with_capacity(n);
                let mut seen = HashSet::with_capacity(n);
                while inputs.len() < n {
                    let id = if (idx % 10) == 1 {
                        rng.next_u64()
                    } else {
                        rng.range_u64(0, 10_000)
                    };
                    if seen.insert(id) {
                        inputs.push(id);
                    }
                }
                let mut forfeits = inputs.clone();
                // Sprinkle duplicate & unknown IDs
                let noise = rng.range_usize(0, 6);
                for _ in 0..noise {
                    if (rng.next_u64() & 1) == 0 {
                        forfeits.push(inputs[rng.range_usize(0, n - 1)]);
                    } else {
                        let unk = rng.next_u64();
                        forfeits.push(unk);
                    }
                }
                rng.shuffle_u64(&mut forfeits);
                check_one(oracle, &inputs, &forfeits);
            }
            2 | 3 => {
                // Partial forfeits (subset + duplicate/unknown noise) -> BLAME:<exact culprits>
                let n = rng.range_usize(1, 10);
                let mut inputs = Vec::with_capacity(n);
                let mut seen = HashSet::with_capacity(n);
                while inputs.len() < n {
                    let id = rng.range_u64(0, 50_000);
                    if seen.insert(id) {
                        inputs.push(id);
                    }
                }
                let present = rng.range_usize(0, n - 1); // strictly < n -> guaranteed culprit(s)
                let mut subset = inputs.clone();
                rng.shuffle_u64(&mut subset);
                subset.truncate(present);
                let extra = rng.range_usize(0, 5);
                for _ in 0..extra {
                    if !subset.is_empty() && (rng.next_u64() & 1) == 0 {
                        let dup = subset[rng.range_usize(0, subset.len() - 1)];
                        subset.push(dup);
                    } else {
                        // Unknown ID
                        let mut unk = rng.range_u64(50_001, 100_000);
                        while seen.contains(&unk) {
                            unk = unk.wrapping_add(1);
                        }
                        subset.push(unk);
                    }
                }
                rng.shuffle_u64(&mut subset);
                check_one(oracle, &inputs, &subset);
            }
            _ => {
                // Zero forfeits or purely unknown forfeits
                let n = rng.range_usize(1, 8);
                let mut inputs = Vec::with_capacity(n);
                let mut seen = HashSet::with_capacity(n);
                while inputs.len() < n {
                    let id = rng.range_u64(0, 500);
                    if seen.insert(id) {
                        inputs.push(id);
                    }
                }
                let f_len = rng.range_usize(0, 5);
                let mut forfeits = Vec::with_capacity(f_len);
                for _ in 0..f_len {
                    forfeits.push(rng.range_u64(501, 1_000));
                }
                check_one(oracle, &inputs, &forfeits);
            }
        }
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 9. KOALA_LIMB (1,500 cases)
// =============================================================================
fn split_val_51(v: u64) -> (u64, u64) {
    (v % LIMB_LO_BASE, v / LIMB_LO_BASE)
}

fn run_koala_limb_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_500;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle,
                         in_lo: &[u64],
                         in_hi: &[u64],
                         out_lo: &[u64],
                         out_hi: &[u64],
                         carry: u64| {
        let ok = koala_51bit_limb_check(in_lo, in_hi, out_lo, out_hi, carry);
        let rust_resp = format!("OK {}", if ok { 1 } else { 0 });
        let cmd = format!(
            "KOALA_LIMB {}|{}|{}|{}|{}",
            join_u64_csv(in_lo),
            join_u64_csv(in_hi),
            join_u64_csv(out_lo),
            join_u64_csv(out_hi),
            carry
        );
        oracle.assert_eq_cmd("KOALA_LIMB", &cmd, &rust_resp);
    };

    // 1. Empty lists with all carries 0..=17
    for c in 0u64..=17 {
        check_one(oracle, &[], &[], &[], &[], c);
    }

    // 2. Explicit valid positive carry (9..=15) & borrow (1..=7) & zero-carry (8) & carry=0 edge
    // Positive carry k = carry - 8 in 1..=7: sum_in_lo = k * 2^27, sum_out_lo = 0, sum_in_hi = 0, sum_out_hi = k
    for k in 1u64..=7 {
        // Build k * 2^27 from (k + 1) limbs each < 2^27:
        // k limbs of (2^27 - 1) and 1 limb of k -> sum = k * 2^27!
        let mut in_lo = Vec::with_capacity((k as usize) + 1);
        for _ in 0..k {
            in_lo.push(LIMB_LO_BASE - 1);
        }
        in_lo.push(k);
        let in_hi = vec![0u64; in_lo.len()];
        let out_lo = vec![0u64];
        let out_hi = vec![k];
        let carry = 8 + k; // 9..=15
        assert!(koala_51bit_limb_check(&in_lo, &in_hi, &out_lo, &out_hi, carry));
        check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
        // Wrong carry (+/- 1) must fail
        check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry - 1);
        check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry + 1);
    }

    // Borrow b = 8 - carry in 1..=7 (carry in 1..=7): sum_out_lo = b * 2^27, sum_in_lo = 0, sum_in_hi = b, sum_out_hi = 0
    for b in 1u64..=7 {
        let mut out_lo = Vec::with_capacity((b as usize) + 1);
        for _ in 0..b {
            out_lo.push(LIMB_LO_BASE - 1);
        }
        out_lo.push(b);
        let out_hi = vec![0u64; out_lo.len()];
        let in_lo = vec![0u64];
        let in_hi = vec![b];
        let carry = 8 - b; // 1..=7
        assert!(koala_51bit_limb_check(&in_lo, &in_hi, &out_lo, &out_hi, carry));
        check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
        // Wrong carry (+/- 1) must fail
        check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry - 1);
        check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry + 1);
    }

    // carry = 0 boundary (maximum borrow -8 cannot balance with <=8 valid limbs since max sum_out_lo = 8*2^27 - 8)
    check_one(
        oracle,
        &[0],
        &[8],
        &[LIMB_LO_BASE - 1; 8],
        &[0; 8],
        0,
    );

    // 3. Explicit 8-input max-limb regression test proving (24-bit lo, 27-bit hi) NEVER overflows
    //    KOALA_P even when ALL 8 inputs AND ALL 8 outputs are at max 51-bit limbs!
    let max_lo8 = [LIMB_LO_BASE - 1; 8];
    let max_hi8 = [LIMB_HI_BASE - 1; 8];
    let zeros8 = [0u64; 8];
    let lhs_lo_max = 8 * (LIMB_LO_BASE - 1) + 8 * LIMB_LO_BASE;
    let lhs_hi_max = 8 * (LIMB_HI_BASE - 1) + 8;
    assert!(lhs_lo_max < KOALA_P);
    assert!(lhs_hi_max < KOALA_P);
    assert!(koala_51bit_limb_check(
        &max_lo8, &max_hi8, &max_lo8, &max_hi8, 8
    ));
    check_one(oracle, &max_lo8, &max_hi8, &max_lo8, &max_hi8, 8);
    // Max-carry (carry = 15) and zero-carry (carry = 0) with 8 max low limbs also stay strictly < KOALA_P!
    assert!(koala_51bit_limb_check(
        &max_lo8,
        &zeros8,
        &[LIMB_LO_BASE - 8],
        &[7],
        15
    ));
    check_one(oracle, &max_lo8, &zeros8, &[LIMB_LO_BASE - 8], &[7], 15);
    assert!(koala_51bit_limb_check(
        &[LIMB_LO_BASE - 8],
        &[7],
        &max_lo8,
        &zeros8,
        1
    ));
    check_one(oracle, &[LIMB_LO_BASE - 8], &[7], &max_lo8, &zeros8, 1);

    // 4. Exact boundary checks for 24-bit lo (`< 2^24`) and 27-bit hi (`< 2^27`) limbs
    //    (old 27-bit lo values like `117_440_519` are now strictly out-of-range for lo -> rejected!)
    assert!(!koala_51bit_limb_check(
        &[LIMB_LO_BASE],
        &[0],
        &[LIMB_LO_BASE],
        &[0],
        8
    ));
    check_one(oracle, &[LIMB_LO_BASE], &[0], &[LIMB_LO_BASE], &[0], 8);
    assert!(!koala_51bit_limb_check(
        &[0],
        &[LIMB_HI_BASE],
        &[0],
        &[LIMB_HI_BASE],
        8
    ));
    check_one(oracle, &[0], &[LIMB_HI_BASE], &[0], &[LIMB_HI_BASE], 8);
    // Carry = 15 with 8 max outputs (rhs_lo = 23*2^24 - 8 < KOALA_P) but mismatched sum -> rejected!
    assert!(!koala_51bit_limb_check(
        &max_lo8, &zeros8, &max_lo8, &zeros8, 15
    ));
    check_one(oracle, &max_lo8, &zeros8, &max_lo8, &zeros8, 15);
    // Unbalanced max_lo8 with carry = 0 -> rejected!
    assert!(!koala_51bit_limb_check(
        &max_lo8,
        &[8, 0, 0, 0, 0, 0, 0, 0],
        &[0],
        &[0],
        0
    ));
    check_one(
        oracle,
        &max_lo8,
        &[8, 0, 0, 0, 0, 0, 0, 0],
        &[0],
        &[0],
        0,
    );

    // 5. Mismatched lengths, >8 lengths, out-of-range lo/hi/carry
    check_one(oracle, &[1, 2], &[0], &[3], &[0], 8);
    check_one(oracle, &[1], &[0, 0], &[1], &[0], 8);
    check_one(oracle, &[1], &[0], &[1, 0], &[0], 8);
    check_one(oracle, &[1], &[0], &[1], &[0, 0], 8);
    check_one(oracle, &[1; 9], &[0; 9], &[9], &[0], 8);
    check_one(oracle, &[9], &[0], &[1; 9], &[0; 9], 8);
    check_one(oracle, &[0; 9], &[0; 9], &[0; 9], &[0; 9], 8);
    check_one(oracle, &[LIMB_LO_BASE], &[0], &[0], &[1], 9);
    check_one(oracle, &[0], &[1], &[LIMB_LO_BASE], &[0], 7);
    check_one(oracle, &[u64::MAX], &[0], &[u64::MAX], &[0], 8);
    check_one(oracle, &[0], &[LIMB_HI_BASE], &[0], &[LIMB_HI_BASE], 8);
    check_one(oracle, &[0], &[u64::MAX], &[0], &[u64::MAX], 8);
    check_one(oracle, &[100], &[200], &[100], &[200], 16);
    check_one(oracle, &[100], &[200], &[100], &[200], u64::MAX);

    // 6. Randomized 51-bit value splits + adversarial mutations up to 1,500 cases
    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        match idx % 6 {
            0 | 1 | 2 => {
                // Balanced random 51-bit value splits (valid unless sum_lo hits KOALA_P overflow, both checked!)
                let n_in = rng.range_usize(1, 8);
                let n_out = rng.range_usize(1, 8);
                let mut in_vals = Vec::with_capacity(n_in);
                let mut total: u128 = 0;
                for _ in 0..n_in {
                    let v = match rng.range_u64(0, 3) {
                        0 => rng.range_u64(0, LIMB_LO_BASE - 1),
                        1 => {
                            // High-lo bias to exercise positive carries and borrows
                            let lo = rng.range_u64(LIMB_LO_BASE - 10_000, LIMB_LO_BASE - 1);
                            let hi = rng.range_u64(0, 1024);
                            hi * LIMB_LO_BASE + lo
                        }
                        2 => rng.range_u64(0, 10_000_000_000),
                        _ => rng.range_u64(0, VALUE_BOUND - 1),
                    };
                    in_vals.push(v);
                    total += v as u128;
                }

                // Partition `total` into `n_out` values each < VALUE_BOUND
                let max_cap = (n_out as u128) * ((VALUE_BOUND - 1) as u128);
                if total > max_cap {
                    // Scale down total cleanly by clamping inputs so a valid split exists
                    in_vals.truncate(n_out);
                    total = in_vals.iter().map(|&x| x as u128).sum();
                }

                let mut out_vals = Vec::with_capacity(n_out);
                let mut rem = total;
                for i in 0..n_out {
                    let slots_left = (n_out - 1 - i) as u128;
                    let max_rest = slots_left * ((VALUE_BOUND - 1) as u128);
                    let min_here = rem.saturating_sub(max_rest);
                    let max_here = rem.min((VALUE_BOUND - 1) as u128);
                    let v = if i + 1 == n_out {
                        rem as u64
                    } else {
                        rng.range_u64(min_here as u64, max_here as u64)
                    };
                    out_vals.push(v);
                    rem -= v as u128;
                }

                let mut in_lo = Vec::with_capacity(in_vals.len());
                let mut in_hi = Vec::with_capacity(in_vals.len());
                for &v in &in_vals {
                    let (lo, hi) = split_val_51(v);
                    in_lo.push(lo);
                    in_hi.push(hi);
                }
                let mut out_lo = Vec::with_capacity(out_vals.len());
                let mut out_hi = Vec::with_capacity(out_vals.len());
                for &v in &out_vals {
                    let (lo, hi) = split_val_51(v);
                    out_lo.push(lo);
                    out_hi.push(hi);
                }

                let sum_in_lo: i128 = in_lo.iter().map(|&x| x as i128).sum();
                let sum_out_lo: i128 = out_lo.iter().map(|&x| x as i128).sum();
                let carry_num = sum_in_lo + 8 * (LIMB_LO_BASE as i128) - sum_out_lo;
                assert_eq!(carry_num % (LIMB_LO_BASE as i128), 0);
                let carry_i = carry_num / (LIMB_LO_BASE as i128);
                let carry = if (0..=15).contains(&carry_i) {
                    carry_i as u64
                } else {
                    8
                };

                // Half the time on bucket 2, perturb one limb or carry by 1 to test near-miss rejection
                if (idx % 6) == 2 {
                    match rng.range_u64(0, 3) {
                        0 => {
                            let idx = rng.range_usize(0, out_lo.len() - 1);
                            out_lo[idx] = (out_lo[idx] + 1) % LIMB_LO_BASE;
                            check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
                        }
                        1 => {
                            let idx = rng.range_usize(0, out_hi.len() - 1);
                            out_hi[idx] = (out_hi[idx] + 1) % LIMB_HI_BASE;
                            check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
                        }
                        2 => {
                            let bad_carry = (carry + 1) % 16;
                            check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, bad_carry);
                        }
                        _ => {
                            check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
                        }
                    }
                } else {
                    check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
                }
            }
            3 => {
                // Out-of-range lo/hi/carry fuzz
                let n_in = rng.range_usize(1, 8);
                let n_out = rng.range_usize(1, 8);
                let mut in_lo: Vec<u64> = (0..n_in)
                    .map(|_| rng.range_u64(0, LIMB_LO_BASE - 1))
                    .collect();
                let mut in_hi: Vec<u64> = (0..n_in)
                    .map(|_| rng.range_u64(0, LIMB_HI_BASE - 1))
                    .collect();
                let mut out_lo: Vec<u64> = (0..n_out)
                    .map(|_| rng.range_u64(0, LIMB_LO_BASE - 1))
                    .collect();
                let mut out_hi: Vec<u64> = (0..n_out)
                    .map(|_| rng.range_u64(0, LIMB_HI_BASE - 1))
                    .collect();
                let mut carry = rng.range_u64(0, 15);
                match rng.range_u64(0, 4) {
                    0 => in_lo[0] = LIMB_LO_BASE + rng.range_u64(0, 1000),
                    1 => out_lo[0] = LIMB_LO_BASE + rng.range_u64(0, 1000),
                    2 => in_hi[0] = LIMB_HI_BASE + rng.range_u64(0, 1000),
                    3 => out_hi[0] = LIMB_HI_BASE + rng.range_u64(0, 1000),
                    _ => carry = rng.range_u64(16, 100),
                }
                check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
            }
            4 => {
                // Mismatched or >8 length fuzz
                let n_in_lo = rng.range_usize(0, 10);
                let n_in_hi = rng.range_usize(0, 10);
                let n_out_lo = rng.range_usize(0, 10);
                let n_out_hi = rng.range_usize(0, 10);
                let in_lo: Vec<u64> = (0..n_in_lo).map(|_| rng.range_u64(0, 1000)).collect();
                let in_hi: Vec<u64> = (0..n_in_hi).map(|_| rng.range_u64(0, 100)).collect();
                let out_lo: Vec<u64> = (0..n_out_lo).map(|_| rng.range_u64(0, 1000)).collect();
                let out_hi: Vec<u64> = (0..n_out_hi).map(|_| rng.range_u64(0, 100)).collect();
                let carry = rng.range_u64(0, 18);
                check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
            }
            _ => {
                // High-limb stress with 8 near-max 24-bit lo and 27-bit hi limbs (never overflows KOALA_P!)
                let in_lo: Vec<u64> = (0..8)
                    .map(|_| rng.range_u64(LIMB_LO_BASE - 1_000_000, LIMB_LO_BASE - 1))
                    .collect();
                let in_hi: Vec<u64> = (0..8)
                    .map(|_| rng.range_u64(LIMB_HI_BASE - 1_000_000, LIMB_HI_BASE - 1))
                    .collect();
                let out_lo: Vec<u64> = (0..8)
                    .map(|_| rng.range_u64(LIMB_LO_BASE - 1_000_000, LIMB_LO_BASE - 1))
                    .collect();
                let out_hi: Vec<u64> = (0..8)
                    .map(|_| rng.range_u64(LIMB_HI_BASE - 1_000_000, LIMB_HI_BASE - 1))
                    .collect();
                let carry = rng.range_u64(0, 15);
                check_one(oracle, &in_lo, &in_hi, &out_lo, &out_hi, carry);
            }
        }
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 10. MERKLE_SWAP (1,000 cases)
// =============================================================================
fn run_merkle_swap_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_000;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, cur: u64, sib: u64, is_right: u64| {
        let rust_resp = match merkle_cond_swap_fp(cur, sib, is_right) {
            Ok((l, r)) => {
                if is_right == 0 {
                    assert_eq!((l, r), (cur, sib));
                } else {
                    assert_eq!((l, r), (sib, cur));
                }
                format!("OK {l} {r}")
            }
            Err(_) => "ERR".to_string(),
        };
        let cmd = format!("MERKLE_SWAP {cur} {sib} {is_right}");
        oracle.assert_eq_cmd("MERKLE_SWAP", &cmd, &rust_resp);
    };

    // Full Cartesian boundary matrix: 7 * 7 * 4 = 196 cases
    let vals: [u64; 7] = [0, 1, 255, 256, KOALA_P - 1, KOALA_P, u64::MAX];
    let dirs: [u64; 4] = [0, 1, 2, u64::MAX];
    for &cur in &vals {
        for &sib in &vals {
            for &dir in &dirs {
                check_one(oracle, cur, sib, dir);
            }
        }
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let (cur, sib, dir) = match idx % 5 {
            0 => (
                rng.range_u64(0, 255),
                rng.range_u64(0, 255),
                rng.range_u64(0, 1),
            ),
            1 | 2 => (
                rng.range_u64(0, KOALA_P - 1),
                rng.range_u64(0, KOALA_P - 1),
                rng.range_u64(0, 1),
            ),
            3 => (
                rng.range_u64(0, KOALA_P - 1),
                rng.range_u64(0, KOALA_P - 1),
                rng.range_u64(2, u64::MAX),
            ),
            _ => (
                rng.range_u64(KOALA_P - 4, KOALA_P + 16),
                rng.range_u64(KOALA_P - 4, KOALA_P + 16),
                rng.range_u64(0, 3),
            ),
        };
        check_one(oracle, cur, sib, dir);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 11. BSHW (1,000 cases)
// =============================================================================
fn run_bshw_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_000;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, bytes: &[u8]| {
        let rust_resp = match check_bshw_header(bytes) {
            Ok(off) => {
                assert_eq!(off, 5);
                format!("OK {off}")
            }
            Err(_) => "ERR".to_string(),
        };
        let cmd = if bytes.is_empty() {
            "BSHW".to_string()
        } else {
            format!("BSHW {}", encode_hex(bytes))
        };
        oracle.assert_eq_cmd("BSHW", &cmd, &rust_resp);
    };

    // Truncated 0..=4 bytes
    let valid_hdr = *b"BSHW\x01";
    for len in 0..=4 {
        check_one(oracle, &valid_hdr[..len]);
    }
    // Valid exact 5B + bodies
    for body_len in [0usize, 1, 2, 7, 16, 64, 128] {
        let mut buf = valid_hdr.to_vec();
        for i in 0..body_len {
            buf.push((i & 0xFF) as u8);
        }
        check_one(oracle, &buf);
    }
    // Single-byte corruptions across magic & version
    for pos in 0..5 {
        for bad in [0x00u8, 0x02, 0x20, 0x62, 0xFF] {
            let mut buf = valid_hdr.to_vec();
            buf[pos] = bad;
            buf.push(0xAA);
            check_one(oracle, &buf);
        }
    }
    // Wrong magic families
    check_one(oracle, b"BSPQ\x01\x01\x04\xAA");
    check_one(oracle, b"bshw\x01\x00");

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let mut buf = Vec::new();
        match idx % 4 {
            0 => {
                // Valid BSHW\x01 + random body
                buf.extend_from_slice(&valid_hdr);
                let body_len = rng.range_usize(0, 48);
                for _ in 0..body_len {
                    buf.push(rng.next_u8());
                }
            }
            1 => {
                // Bad version or bad magic byte
                buf.extend_from_slice(&valid_hdr);
                let body_len = rng.range_usize(0, 24);
                for _ in 0..body_len {
                    buf.push(rng.next_u8());
                }
                let pos = rng.range_usize(0, 4);
                let delta = rng.range_u64(1, 255) as u8;
                buf[pos] = buf[pos].wrapping_add(delta);
            }
            2 => {
                // Random truncated 0..=4 bytes
                let len = rng.range_usize(0, 4);
                for _ in 0..len {
                    buf.push(rng.next_u8());
                }
            }
            _ => {
                // Pure random byte slices
                let len = rng.range_usize(0, 48);
                for _ in 0..len {
                    buf.push(rng.next_u8());
                }
            }
        }
        check_one(oracle, &buf);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 12. BSPQ (1,000 cases)
// =============================================================================
fn run_bspq_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_000;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, bytes: &[u8]| {
        let rust_resp = match check_bspq_header(bytes) {
            Ok((prof, depth)) => {
                assert!((1..=3).contains(&prof));
                assert!((1..=16).contains(&depth));
                assert!(bytes.len() >= 8);
                format!("OK {prof} {depth}")
            }
            Err(_) => "ERR".to_string(),
        };
        let cmd = if bytes.is_empty() {
            "BSPQ".to_string()
        } else {
            format!("BSPQ {}", encode_hex(bytes))
        };
        oracle.assert_eq_cmd("BSPQ", &cmd, &rust_resp);
    };

    // All 3 * 16 = 48 valid (profile, depth) pairs with 1-byte body AND 7-byte truncation (MUST reject!)
    for prof in 1u8..=3 {
        for depth in 1u8..=16 {
            let trunc7 = [b'B', b'S', b'P', b'Q', 1, prof, depth];
            assert!(check_bspq_header(&trunc7).is_err());
            check_one(oracle, &trunc7);

            let valid8 = [b'B', b'S', b'P', b'Q', 1, prof, depth, 0xAA];
            assert_eq!(check_bspq_header(&valid8), Ok((prof, depth)));
            check_one(oracle, &valid8);
        }
    }

    // Truncations 0..=6 bytes
    let sample_valid = [b'B', b'S', b'P', b'Q', 1, 2, 8, 0x55];
    for len in 0..=6 {
        check_one(oracle, &sample_valid[..len]);
    }

    // Invalid profiles {0, 4, 5, 128, 255} x depths {1, 8, 16}
    for prof in [0u8, 4, 5, 128, 255] {
        for depth in [1u8, 8, 16] {
            check_one(oracle, &[b'B', b'S', b'P', b'Q', 1, prof, depth, 0x01]);
        }
    }

    // Valid profiles {1, 2, 3} x invalid depths {0, 17, 18, 128, 255}
    for prof in 1u8..=3 {
        for depth in [0u8, 17, 18, 128, 255] {
            check_one(oracle, &[b'B', b'S', b'P', b'Q', 1, prof, depth, 0x01]);
        }
    }

    // Bad magic and bad versions
    for pos in 0..5 {
        for bad in [0x00u8, 0x02, 0x57, 0xFF] {
            let mut buf = sample_valid;
            buf[pos] = bad;
            check_one(oracle, &buf);
        }
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let mut buf = Vec::new();
        match idx % 5 {
            0 | 1 => {
                // Valid BSPQ\x01 + valid profile/depth + random body (1..=48B)
                let prof = rng.range_u64(1, 3) as u8;
                let depth = rng.range_u64(1, 16) as u8;
                buf.extend_from_slice(&[b'B', b'S', b'P', b'Q', 1, prof, depth]);
                let body_len = rng.range_usize(1, 48);
                for _ in 0..body_len {
                    buf.push(rng.next_u8());
                }
            }
            2 => {
                // 7-byte truncation or shorter (0..=7 bytes) with BSPQ prefix
                let prof = rng.range_u64(0, 5) as u8;
                let depth = rng.range_u64(0, 20) as u8;
                let full7 = [b'B', b'S', b'P', b'Q', 1, prof, depth];
                let len = if (rng.next_u64() & 1) == 0 {
                    7
                } else {
                    rng.range_usize(0, 7)
                };
                buf.extend_from_slice(&full7[..len]);
            }
            3 => {
                // Valid length >= 8 with mutated magic/version/profile/depth
                let prof = rng.range_u64(0, 6) as u8;
                let depth = rng.range_u64(0, 22) as u8;
                buf.extend_from_slice(&[b'B', b'S', b'P', b'Q', 1, prof, depth]);
                let body_len = rng.range_usize(1, 24);
                for _ in 0..body_len {
                    buf.push(rng.next_u8());
                }
                if (rng.next_u64() & 1) == 0 {
                    let pos = rng.range_usize(0, 6);
                    buf[pos] = rng.next_u8();
                }
            }
            _ => {
                // Pure random bytes
                let len = rng.range_usize(0, 48);
                for _ in 0..len {
                    buf.push(rng.next_u8());
                }
            }
        }
        check_one(oracle, &buf);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 13. VEC_LEN (1,000 cases)
// =============================================================================
fn run_vec_len_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_000;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, cnt: u32, elem_min: u64, remaining: u64| {
        let rust_resp = match checked_vec_len(cnt, elem_min, remaining) {
            Ok(n) => {
                assert_eq!(n, cnt as usize);
                assert!(cnt <= MAX_WIRE_VEC_LEN);
                assert!(elem_min > 0);
                let needed = (cnt as u64)
                    .checked_mul(elem_min)
                    .expect("accepted checked_vec_len must never overflow");
                assert!(needed <= remaining);
                format!("OK {n}")
            }
            Err(_) => "ERR".to_string(),
        };
        let cmd = format!("VEC_LEN {cnt} {elem_min} {remaining}");
        oracle.assert_eq_cmd("VEC_LEN", &cmd, &rust_resp);
    };

    let boundary_counts: [u32; 7] = [0, 1, 2, 4_095, 4_096, 4_097, u32::MAX];
    let boundary_elems: [u64; 8] = [
        0,
        1,
        32,
        u64::MAX / 4_096,
        (u64::MAX / 4_096) + 1,
        u64::MAX / 2,
        (u64::MAX / 2) + 1,
        u64::MAX,
    ];

    for &cnt in &boundary_counts {
        for &elem_min in &boundary_elems {
            match (cnt as u64).checked_mul(elem_min) {
                Some(needed) => {
                    let mut rems = Vec::with_capacity(5);
                    rems.push(0);
                    if needed > 0 {
                        rems.push(needed - 1);
                    }
                    rems.push(needed);
                    if needed < u64::MAX {
                        rems.push(needed + 1);
                    }
                    rems.push(u64::MAX);
                    rems.sort_unstable();
                    rems.dedup();
                    for rem in rems {
                        check_one(oracle, cnt, elem_min, rem);
                    }
                }
                None => {
                    // Overflow boundary: even remaining = u64::MAX MUST reject!
                    for rem in [0u64, 1, u64::MAX - 1, u64::MAX] {
                        check_one(oracle, cnt, elem_min, rem);
                    }
                }
            }
        }
    }

    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let (cnt, elem_min, rem) = match idx % 5 {
            0 => {
                // Valid count & elem_min probed right at needed - 1 / needed / needed + 1
                let c = rng.range_u64(0, MAX_WIRE_VEC_LEN as u64) as u32;
                let e = rng.range_u64(1, 1024);
                let needed = (c as u64) * e;
                let r = match rng.range_u64(0, 2) {
                    0 => needed.saturating_sub(1),
                    1 => needed,
                    _ => needed.saturating_add(1),
                };
                (c, e, r)
            }
            1 => {
                // Count over MAX_WIRE_VEC_LEN
                let c = rng.range_u64((MAX_WIRE_VEC_LEN as u64) + 1, u32::MAX as u64) as u32;
                let e = rng.range_u64(1, 64);
                let r = u64::MAX;
                (c, e, r)
            }
            2 => {
                // Multiplication overflow zone for count in 2..=4096
                let c = rng.range_u64(2, MAX_WIRE_VEC_LEN as u64) as u32;
                let threshold = u64::MAX / (c as u64);
                let e = if (rng.next_u64() & 1) == 0 {
                    threshold // exact non-overflow boundary
                } else {
                    threshold.saturating_add(1) // exact overflow boundary
                };
                let r = u64::MAX;
                (c, e, r)
            }
            3 => {
                // elem_min == 0 boundary
                let c = rng.range_u64(0, MAX_WIRE_VEC_LEN as u64) as u32;
                (c, 0, rng.next_u64())
            }
            _ => (rng.next_u32(), rng.next_u64(), rng.next_u64()),
        };
        check_one(oracle, cnt, elem_min, rem);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

// =============================================================================
// 14. PR1_REFRESH (1,000 cases)
// =============================================================================
fn run_pr1_refresh_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    const TARGET: usize = 1_000;
    oracle.reset_family();

    let check_one = |oracle: &mut LeanOracle, amount: u64, max_outputs: usize| {
        let (clean, quar) = plan_pr1_stock_refresh_outputs(amount, max_outputs);

        // Verified-core algebraic invariants
        for &d in &clean {
            assert!(CANONICAL_DENOMS_SAT.contains(&d));
        }
        let clean_sum: u128 = clean.iter().map(|&d| d as u128).sum();
        assert_eq!(clean_sum + quar.unwrap_or(0) as u128, amount as u128);
        if amount == 0 {
            assert!(clean.is_empty() && quar.is_none());
        } else if max_outputs == 0 {
            assert!(clean.is_empty() && quar == Some(amount));
        } else {
            assert!(clean.len() + usize::from(quar.is_some()) <= max_outputs);
        }
        if amount >= P2TR_DUST_SAT {
            if let Some(q) = quar {
                assert!(q >= P2TR_DUST_SAT);
            }
        }

        let clean_csv = join_u64_csv(&clean);
        let rust_resp = match quar {
            Some(q) => format!("OK {clean_csv}|{q}"),
            None => format!("OK {clean_csv}|NONE"),
        };
        let cmd = format!("PR1_REFRESH {amount} {max_outputs}");
        oracle.assert_eq_cmd("PR1_REFRESH", &cmd, &rust_resp);
    };

    // 1. Explicit boundary amounts across max_outputs in 0..=8 (28 * 9 = 252 cases)
    let boundary_amounts: [u64; 28] = [
        0,
        1,
        2,
        165,
        328,
        329,
        330,
        331,
        499,
        500,
        501,
        700,
        829,
        830,
        999,
        1_000,
        1_200,
        137_450,
        150_200,
        1_000_200,
        300_000_000,
        500_000_200,
        500_000_000 * 4 + 200,
        3_000_000_000,
        VALUE_BOUND - 1,
        VALUE_BOUND,
        u64::MAX - 1,
        u64::MAX,
    ];
    for &amt in &boundary_amounts {
        for max_out in 0usize..=8 {
            check_one(oracle, amt, max_out);
        }
    }

    // 2. Greedy-cliff `D + offset` sweep across all 19 canonical denominations (19 * 5 * 4 = 380 cases)
    for &d in &CANONICAL_DENOMS_SAT {
        for offset in [0u64, 1, 200, 329, 330] {
            let amt = d.saturating_add(offset);
            for max_out in [1usize, 2, 4, 8] {
                check_one(oracle, amt, max_out);
            }
        }
    }

    // 3. Deterministic fuzz up to 1,000 cases covering all sub-dust, small, cliff, multi-denom, and huge zones
    while oracle.family_count() < TARGET {
        let idx = oracle.family_count();
        let max_out = rng.range_usize(0, 8);
        let amt = match idx % 6 {
            0 => rng.range_u64(1, 329),
            1 => rng.range_u64(330, 999),
            2 => {
                let d = CANONICAL_DENOMS_SAT[rng.range_usize(0, CANONICAL_DENOMS_SAT.len() - 1)];
                d.saturating_add(rng.range_u64(1, 329))
            }
            3 => {
                let n_terms = rng.range_usize(1, 5);
                let mut sum = 0u64;
                for _ in 0..n_terms {
                    let d = CANONICAL_DENOMS_SAT[rng.range_usize(0, CANONICAL_DENOMS_SAT.len() - 1)];
                    sum = sum.saturating_add(d);
                }
                sum.saturating_add(rng.range_u64(0, 999))
            }
            4 => rng.range_u64(0, VALUE_BOUND),
            _ => rng.next_u64(),
        };
        check_one(oracle, amt, max_out);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

fn run_arb_send_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    oracle.reset_family();
    const TARGET: usize = 1_000;

    let fmt_list = |xs: &[u64]| -> String {
        xs.iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(",")
    };
    let fmt_opt = |o: Option<u64>| -> String {
        match o {
            Some(q) => q.to_string(),
            None => "NONE".to_string(),
        }
    };

    let check_one = |oracle: &mut LeanOracle,
                     total_in: u64,
                     amt: u64,
                     max_out: usize,
                     pol: ArbitrarySendPolicyCore| {
        let pol_u8 = pol as u8;
        let expected = match plan_arbitrary_blinded_send(total_in, amt, max_out, pol) {
            None => "OK NONE".to_string(),
            Some(p) => format!(
                "OK {}|{}|{}|{}|{}",
                fmt_list(&p.recip_clean),
                fmt_opt(p.recip_quarantined),
                fmt_list(&p.change_clean),
                fmt_opt(p.change_quarantined),
                p.phase2_unredeemed_burn_sat
            ),
        };
        let cmd = format!("ARB_SEND {total_in} {amt} {max_out} {pol_u8}");
        oracle.assert_eq_cmd("ARB_SEND", &cmd, &expected);
    };

    let edge_cases = [
        (10_000, 6_123, 16),
        (10_000, 9_800, 16),
        (10_500, 9_800, 16),
        (10_000, 6_000, 16),
        (1_000, 400, 16),
        (10_000, 329, 16),
        (10_100, 6_123, 16),
        (5_000, 6_123, 16),
        (10_000, 6_123, 0),
        (500, 500, 1),
        (2_000, 330, 4),
        (1_000_000, 999_670, 4),
        (1_000_000, 999_671, 4),
        (1_000_000, 6_123, 4),
        (1_000_000, 10_000, 2),
        (1_000_000, 6_123, 8),
        (1_000_000, 6_123, 9),
        (u64::MAX - (u64::MAX % 500), 6_123, 16),
    ];
    for (tin, amt, mo) in edge_cases {
        for pol in [
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
            ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
        ] {
            check_one(oracle, tin, amt, mo, pol);
        }
    }

    while oracle.family_count() < TARGET {
        let pol = if (rng.next_u64() & 1) == 0 {
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange
        } else {
            ArbitrarySendPolicyCore::Phase2UnredeemedBurn
        };
        let max_out = match rng.range_usize(0, 6) {
            0 => 0,
            1 => 1,
            2 => 2,
            3 => 4,
            4 => 8,
            _ => rng.range_usize(1, 20),
        };
        let tin = match rng.range_usize(0, 3) {
            0 => rng.range_u64(0, 200) * 500,
            1 => rng.range_u64(0, 100_000) * 500,
            2 => rng.next_u64(),
            _ => rng.range_u64(0, VALUE_BOUND / 500) * 500,
        };
        let amt = match rng.range_usize(0, 3) {
            0 => rng.range_u64(0, 1_500),
            1 => tin.min(rng.range_u64(330, 100_000)),
            2 => rng.range_u64(0, tin.saturating_add(1_000)),
            _ => rng.next_u64(),
        };
        check_one(oracle, tin, amt, max_out, pol);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

fn run_mod500_pairs_suite(oracle: &mut LeanOracle, rng: &mut DeterministicRng) -> usize {
    oracle.reset_family();
    const TARGET: usize = 1_000;

    let check_one = |oracle: &mut LeanOracle, outs: &[u64]| {
        let expected = format!("OK {}", count_mod500_complement_pairs(outs));
        let cmd = if outs.is_empty() {
            "MOD500_PAIRS".to_string()
        } else {
            let csv = outs
                .iter()
                .map(u64::to_string)
                .collect::<Vec<_>>()
                .join(",");
            format!("MOD500_PAIRS {csv}")
        };
        oracle.assert_eq_cmd("MOD500_PAIRS", &cmd, &expected);
    };

    check_one(oracle, &[]);
    check_one(oracle, &[5_000, 2_000, 1_000, 500]);
    check_one(oracle, &[5_000, 500, 623, 2_000, 1_000, 500, 377]);
    check_one(oracle, &[623, 377, 800, 700]);
    check_one(oracle, &[750, 750]);
    check_one(oracle, &[1_500, 3_000]);
    check_one(oracle, &[0, 0]);
    check_one(oracle, &[1_500, 3_000, 623, 377]);

    while oracle.family_count() < TARGET {
        let len = rng.range_usize(0, 12);
        let mut outs = Vec::with_capacity(len);
        for _ in 0..len {
            let v = match rng.range_usize(0, 3) {
                0 => CANONICAL_DENOMS_SAT[rng.range_usize(0, CANONICAL_DENOMS_SAT.len() - 1)],
                1 => rng.range_u64(330, 2_000),
                2 => rng.range_u64(0, 500) + rng.range_u64(0, 10) * 500,
                _ => rng.next_u64(),
            };
            outs.push(v);
        }
        check_one(oracle, &outs);
    }

    assert_eq!(oracle.family_count(), TARGET);
    oracle.family_count()
}

#[test]
fn lean_refinement_differential_suite() {
    let start = Instant::now();
    let mut oracle = LeanOracle::spawn();
    let mut rng = DeterministicRng::new(0xB42F_5E1D_A90C_7731);

    let counts = [
        ("DENOM", run_denom_suite(&mut oracle, &mut rng)),
        ("WAKEUP", run_wakeup_suite(&mut oracle, &mut rng)),
        ("LN_SPEND", run_ln_spend_suite(&mut oracle, &mut rng)),
        ("CHANGE_KEY", run_change_key_suite(&mut oracle, &mut rng)),
        ("MPP_TRACE", run_mpp_trace_suite(&mut oracle, &mut rng)),
        ("NONCE_TRACE", run_nonce_trace_suite(&mut oracle, &mut rng)),
        ("SHRINCS_TRACE", run_shrincs_trace_suite(&mut oracle, &mut rng)),
        ("GATE_TRACE", run_gate_trace_suite(&mut oracle, &mut rng)),
        ("KOALA_LIMB", run_koala_limb_suite(&mut oracle, &mut rng)),
        ("MERKLE_SWAP", run_merkle_swap_suite(&mut oracle, &mut rng)),
        ("BSHW", run_bshw_suite(&mut oracle, &mut rng)),
        ("BSPQ", run_bspq_suite(&mut oracle, &mut rng)),
        ("VEC_LEN", run_vec_len_suite(&mut oracle, &mut rng)),
        ("PR1_REFRESH", run_pr1_refresh_suite(&mut oracle, &mut rng)),
        ("ARB_SEND", run_arb_send_suite(&mut oracle, &mut rng)),
        ("MOD500_PAIRS", run_mod500_pairs_suite(&mut oracle, &mut rng)),
    ];

    let total_cases: usize = counts.iter().map(|&(_, n)| n).sum();
    let total_queries = oracle.total_queries;
    oracle.close();
    let elapsed = start.elapsed();

    assert_eq!(total_cases, total_queries);
    assert!(
        total_cases >= 19_500,
        "expected >= 19,500 verified cases, got {total_cases}"
    );

    println!("==========================================================================");
    println!("Rust <-> Lean 4 Executable Differential Refinement Verification Summary");
    println!("==========================================================================");
    for (family, n) in counts {
        println!("  {family:<15} : {n:>6} / {n:<6}  (100.000% bit-exact, 0 mismatches)");
    }
    println!("--------------------------------------------------------------------------");
    println!(
        "  TOTAL VERIFIED  : {total_cases} / {total_cases}  (100.000% bit-exact, 0 mismatches)"
    );
    println!("  ELAPSED TIME    : {:.3}s", elapsed.as_secs_f64());
    println!("==========================================================================");
}
