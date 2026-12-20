//! Comprehensive Fuzzing, Crash-Recovery, and Chaos Fault-Injection Verification Suite
//! for `ark-shield-core`.
//!
//! Covers:
//! 1. `test_exhaustive_panic_freedom_fuzz_all_decoders_and_verifiers`:
//!    12,000+ deterministic adversarial & mutated trials wrapped in `std::panic::catch_unwind`
//!    across EVERY `CanonicalWire::from_wire_bytes` decoder and cryptographic verifier/validator.
//! 2. `test_multi_round_chaos_crash_recovery_and_fault_injection`:
//!    8-user `WS-Ark` + `InteractiveConnectorForfeitGate` + `SHRINCS` chaos test with WAL fault
//!    injection, 20 disk crash-reloads, SHRINCS 256-leaf exhaustion + strictly one-time 128-bit PQ
//!    FORS fallback (persisted across crash-reload), wallet journal crash-recovery (MPP guard +
//!    post-crash `EquivocationFraudProof`), 2-Sybil tree-staller signed blame round with compact
//!    `Bulletproof51` (`688 B`), and pre-broadcast `InteractiveConnectorForfeitGate` 6/6 gating.
//! 3. `test_full_wire_boundary_e2e_round_compact_bulletproof51`:
//!    Complete 4-user `WS-Ark` round with `Bulletproof51` where EVERY client<->ASP message crosses
//!    a simulated `to_wire_bytes()` / `from_wire_bytes()` network boundary, verifying exact compact
//!    vs AOS51 wire byte totals and final TRUC v3 Bitcoin transactions & MuSig2 signatures against
//!    `libsecp256k1`.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use bitcoin::hashes::Hash;
use bitcoin::secp256k1::XOnlyPublicKey;
use bitcoin::{OutPoint, Txid};
use rand::RngCore;

use ark_shield_core::bulletproof::{
    AggBpGens, AggregatedBulletproof51, BpGens, BulletproofRange51,
};
use ark_shield_core::cred_backend::{
    pq_serial_commit, pq_voucher_nullifier, AnonCredentialBackend, HashStarkVoucherBackend,
    PqAntiDosSpendProof, PqVoucherInputWitness, PqVoucherSpendProof, PqVoucherStarkStatement,
    StarkVoucherVerifier,
};
use ark_shield_core::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use ark_shield_core::kvac::{
    create_blind_issue_request, issuer_blind_issue, prove_value_reissue,
    prove_value_reissue_aggregated, prove_value_reissue_compact, user_verify_and_unblind,
    verify_blind_issue_request, verify_value_reissue, AntiDosPresentation, BlindIssueResponse,
    Credential, IssuerPublicParams, IssuerSecretKey, KvacGens, ValueReissueProof,
};
use ark_shield_core::p521_group::P521Group;
use ark_shield_core::ptlc::{
    adaptor_pre_sign, adaptor_verify_pre_sig, generic_adaptor_pre_sign, sign_bip340,
    verify_bip340_with_libsecp256k1, AdaptorPreSig, GenericAdaptorPreSig, KeyAggContext, LockMode,
    MuSig2AggNonce, MuSig2PubNonce, MuSig2SecNonce, PtlcVtxoPolicy,
};
use ark_shield_core::secp_group::{tagged_hash, Point, Scalar, Secp256k1Group, VALUE_BOUND};
use ark_shield_core::session::bark_adapter::{
    BarkAntiDosArm, ConnectorGateOutcome, InteractiveConnectorForfeitGate,
};
use ark_shield_core::session::{
    ClientRoundPhase, FileWal, InMemoryWal, PersistentNonceWal, PersistentShrincsWal,
    PersistentWalletJournal, WalBackend,
};
use ark_shield_core::signer::{
    Bip340SchnorrSigner, P521SchnorrSigner, ReceiptSigner, ShrincsHashSigner,
    SHRINCS_FORS_SPENT_ERR,
};
use ark_shield_core::wallet_policy::{EphemeralMailbox, VtxoTaint, WalletVtxo};
use ark_shield_core::whir_stark::voucher_circuit::{
    PqStarkProfile, PqVoucherPrivateWitness, VoucherCircuitShape, WhirStarkVoucherProver,
    WhirStarkVoucherVerifier, PQ_VOUCHER_PROOF_MAGIC, PQ_VOUCHER_PROOF_VERSION,
};
use ark_shield_core::wire::{
    CanonicalWire, WireWriter, MAX_WIRE_BYTES, RANGE_MODE_BULLETPROOF51, WIRE_MAGIC, WIRE_VERSION,
};
use ark_shield_core::ws_ark::{
    build_connector_forfeit_tx, client_sign_tree_partials, input_attestation_digest,
    p2a_fee_anchor_script, proposal_digest, pubkey_vtxo_txout, pubkey_vtxo_txout_checked,
    sign_forfeit_musig2_pair, verify_proposal_and_signed_tree, AnonOutputSpec,
    CrashSafeNonceStore, EquivocationFraudProof, OutputInclusionReceipt, Phase1InputRegistration,
    Phase3Outcome, RoundParams, RoundProposal, TreeSigningOutcome, WsArkCoordinator,
};

// ============================================================================
// Deterministic Seeded PRNG (SHA-256 Seeded Xorshift64* Stream)
// ============================================================================

#[derive(Clone)]
struct FuzzPrng {
    state: u64,
}

impl FuzzPrng {
    fn from_label(label: &str) -> Self {
        let digest = tagged_hash("BarkShield/FuzzChaos/Seed/v1", &[label.as_bytes()]);
        let mut s = u64::from_be_bytes(digest[0..8].try_into().unwrap());
        if s == 0 {
            s = 0x9E37_79B9_7F4A_7C15;
        }
        Self { state: s }
    }

    fn next_u64_val(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        (self.next_u64_val() as usize) % bound
    }

    fn rand32(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.fill_bytes(&mut out);
        out
    }

    fn random_vec(&mut self, len: usize) -> Vec<u8> {
        let mut v = vec![0u8; len];
        self.fill_bytes(&mut v);
        v
    }

    fn flip_random_bit(&mut self, src: &[u8]) -> Vec<u8> {
        let mut out = src.to_vec();
        if !out.is_empty() {
            let idx = self.next_usize(out.len());
            let bit = 1u8 << (self.next_usize(8) as u8);
            out[idx] ^= bit;
        }
        out
    }

    fn mutate_multi_bytes(&mut self, src: &[u8], count: usize) -> Vec<u8> {
        let mut out = src.to_vec();
        if out.is_empty() {
            return out;
        }
        for _ in 0..count {
            let idx = self.next_usize(out.len());
            let mask = ((self.next_u64_val() as u8) | 1).rotate_left(self.next_usize(8) as u32);
            out[idx] ^= mask;
        }
        if out == src {
            let last = out.len() - 1;
            out[last] ^= 0x81;
        }
        out
    }
}

impl RngCore for FuzzPrng {
    fn next_u32(&mut self) -> u32 {
        (self.next_u64_val() >> 32) as u32
    }

    fn next_u64(&mut self) -> u64 {
        self.next_u64_val()
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        let mut i = 0;
        while i < dest.len() {
            let w = self.next_u64_val().to_le_bytes();
            let take = (dest.len() - i).min(8);
            dest[i..i + take].copy_from_slice(&w[..take]);
            i += take;
        }
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}

// ============================================================================
// RAII Temporary Directory Guard & Fault-Injecting FileWal Wrapper
// ============================================================================

static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("ark_shield_chaos_{label}_{pid}_{seq}"));
        fs::create_dir_all(&path).expect("create temp WAL dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct FaultyWal<W: WalBackend> {
    inner: W,
    fail_next_save: bool,
}

impl<W: WalBackend> FaultyWal<W> {
    fn new(inner: W) -> Self {
        Self {
            inner,
            fail_next_save: false,
        }
    }

    fn set_fail_next_save(&mut self, fail: bool) {
        self.fail_next_save = fail;
    }
}

impl<W: WalBackend> WalBackend for FaultyWal<W> {
    fn save_atomic(&mut self, key: &str, data: &[u8]) -> Result<(), &'static str> {
        if self.fail_next_save {
            self.fail_next_save = false;
            return Err("injected disk WAL atomic save/fsync failure");
        }
        self.inner.save_atomic(key, data)
    }

    fn load(&self, key: &str) -> Result<Option<Vec<u8>>, &'static str> {
        self.inner.load(key)
    }
}

// ============================================================================
// Fuzzing Statistics & Generic Wire-Decoder Fuzz Harness
// ============================================================================

#[derive(Default)]
struct FuzzStats {
    wire_trials: usize,
    verifier_trials: usize,
    panics: usize,
    rejections: usize,
    canonical_mutated_ok: usize,
}

impl FuzzStats {
    fn total(&self) -> usize {
        self.wire_trials + self.verifier_trials
    }
}

fn run_wire_expect_err<T: CanonicalWire>(
    name: &str,
    case_tag: &str,
    input: &[u8],
    stats: &mut FuzzStats,
) {
    stats.wire_trials += 1;
    let res = catch_unwind(AssertUnwindSafe(|| T::from_wire_bytes(input)));
    match res {
        Err(_) => {
            stats.panics += 1;
            panic!("PANIC in {name}::from_wire_bytes on {case_tag} (len={})", input.len());
        }
        Ok(Err(_)) => {
            stats.rejections += 1;
        }
        Ok(Ok(_)) => {
            panic!(
                "UNEXPECTED Ok in {name}::from_wire_bytes on malformed input {case_tag} (len={})",
                input.len()
            );
        }
    }
}

fn run_wire_mutation_checked<T: CanonicalWire, V: Fn(&T) -> bool>(
    name: &str,
    case_tag: &str,
    original_wire: &[u8],
    mutated: &[u8],
    verifier: Option<&V>,
    stats: &mut FuzzStats,
) {
    stats.wire_trials += 1;
    let res = catch_unwind(AssertUnwindSafe(|| {
        match T::from_wire_bytes(mutated) {
            Err(_) => (false, true),
            Ok(decoded) => {
                // Canonical bijection: any accepted frame must re-encode byte-for-byte identically.
                assert_eq!(
                    decoded.to_wire_bytes(),
                    mutated,
                    "non-canonical decode accepted in {name} ({case_tag})"
                );
                if let Some(check) = verifier {
                    let valid = check(&decoded);
                    (valid, !valid)
                } else {
                    // Pure structural container without embedded MAC/sig: must differ from original.
                    assert_ne!(mutated, original_wire);
                    (true, false)
                }
            }
        }
    }));
    match res {
        Err(_) => {
            stats.panics += 1;
            panic!("PANIC in {name} mutation {case_tag} (len={})", mutated.len());
        }
        Ok((accepted_by_verifier, rejected)) => {
            if verifier.is_some() {
                assert!(
                    !accepted_by_verifier && rejected,
                    "MUTATED INPUT ACCEPTED BY VERIFIER in {name} ({case_tag})"
                );
                stats.rejections += 1;
            } else if rejected {
                stats.rejections += 1;
            } else {
                stats.canonical_mutated_ok += 1;
            }
        }
    }
}

/// Exhaustively fuzz a `CanonicalWire` decoder across empty, 1-byte, bad-magic, bad-version,
/// every/sampled prefix truncation, trailing bytes, huge `u32` length prefixes, random garbage,
/// and single-byte / multi-byte mutations.
fn fuzz_canonical_wire_decoder<T: CanonicalWire, V: Fn(&T) -> bool>(
    name: &str,
    valid_wire: &[u8],
    rng: &mut FuzzPrng,
    stats: &mut FuzzStats,
    verifier: Option<&V>,
    point_offsets: &[(usize, usize)],
    scalar_offsets: &[(usize, usize)],
    bad_tag_offsets: &[(usize, u8)],
) {
    // Baseline round-trip sanity
    let decoded = T::from_wire_bytes(valid_wire)
        .unwrap_or_else(|e| panic!("{name} valid baseline failed decode: {e}"));
    assert_eq!(decoded.to_wire_bytes(), valid_wire);
    if let Some(check) = verifier {
        assert!(check(&decoded), "{name} valid baseline failed verifier");
    }

    // 1. Empty input
    run_wire_expect_err::<T>(name, "empty", &[], stats);

    // 2. 1-byte inputs (boundary + seeded values)
    let fixed_1b = [0x00u8, 0x01, 0x02, 0x03, 0x04, b'B', 0x7F, 0xFE, 0xFF];
    for b in fixed_1b {
        run_wire_expect_err::<T>(name, "1-byte-fixed", &[b], stats);
    }
    for _ in 0..16 {
        let b = (rng.next_u64_val() & 0xFF) as u8;
        run_wire_expect_err::<T>(name, "1-byte-rand", &[b], stats);
    }

    // 3. Bad magic (all 4 magic byte positions x 3 masks)
    for pos in 0..4 {
        for mask in [0x01u8, 0x80, 0xFF] {
            let mut bad = valid_wire.to_vec();
            bad[pos] ^= mask;
            run_wire_expect_err::<T>(name, "bad-magic", &bad, stats);
        }
    }

    // 4. Bad version (offset 4)
    for ver in [0u8, 2, 3, 7, 16, 127, 254, 255] {
        let mut bad = valid_wire.to_vec();
        bad[4] = ver;
        run_wire_expect_err::<T>(name, "bad-version", &bad, stats);
    }

    // 5. Truncation at EVERY prefix (or full boundary + dense interior sampling for huge frames)
    let n = valid_wire.len();
    if n <= 320 {
        for cut in 0..n {
            run_wire_expect_err::<T>(name, "trunc-every-prefix", &valid_wire[..cut], stats);
        }
    } else {
        // Every prefix in first 100 bytes and last 100 bytes + 120 evenly/random interior prefixes
        let mut cuts: Vec<usize> = (0..100).chain((n - 100)..n).collect();
        for i in 0..120 {
            let interior = 100 + ((n - 200) * i) / 120;
            cuts.push(interior);
        }
        cuts.sort_unstable();
        cuts.dedup();
        for cut in cuts {
            run_wire_expect_err::<T>(name, "trunc-sampled-prefix", &valid_wire[..cut], stats);
        }
    }

    // 6. Trailing bytes (1, 2, 4, 16, 64 bytes)
    for extra in [
        vec![0x00],
        vec![0x01],
        vec![0xFF],
        vec![0xDE, 0xAD],
        vec![0x00, 0x00, 0x00, 0x00],
        rng.random_vec(16),
        rng.random_vec(64),
    ] {
        let mut trailed = valid_wire.to_vec();
        trailed.extend_from_slice(&extra);
        run_wire_expect_err::<T>(name, "trailing-bytes", &trailed, stats);
    }

    // 7. Huge u32 length-prefix bombs (`0xFFFF_FFFF` & `0x0001_0000`) in framed header & body
    for huge_len in [u32::MAX, 0x7FFF_FFFFu32, 0x0001_0000u32] {
        for pad in [0usize, 1, 4, 8, 12, 32, 36, 40] {
            let mut bomb = WireWriter::new_framed();
            bomb.write_raw_slice(&vec![0x02u8; pad]);
            bomb.write_u32(huge_len);
            bomb.write_raw_slice(&[0xAA, 0xBB, 0xCC, 0xDD]);
            run_wire_expect_err::<T>(name, "huge-u32-len-bomb", &bomb.into_bytes(), stats);
        }
    }
    // Overwrite 4-byte aligned offsets in valid frame with 0xFFFF_FFFF and truncate short -> must Err
    for k in 0..12 {
        if n > 12 {
            let off = 5 + rng.next_usize(n - 9);
            let mut bomb = valid_wire[..off + 4].to_vec();
            bomb[off..off + 4].copy_from_slice(&u32::MAX.to_be_bytes());
            run_wire_expect_err::<T>(name, "huge-u32-in-frame", &bomb, stats);
        } else {
            let _ = k;
        }
    }

    // 8. Random unframed garbage (50 trials, guaranteed non-BSHW magic)
    for _ in 0..50 {
        let len = 1 + rng.next_usize(256);
        let mut junk = rng.random_vec(len);
        if junk.len() >= 4 && junk[0..4] == WIRE_MAGIC {
            junk[0] ^= 0xFF;
        }
        run_wire_expect_err::<T>(name, "random-garbage", &junk, stats);
    }

    // 9. `BSHW\x01`-prefixed random garbage (40 trials, wrong lengths / random body)
    for _ in 0..40 {
        let mut body_len = rng.next_usize(240);
        if body_len + 5 == valid_wire.len() {
            body_len = body_len.wrapping_add(13) % 240;
        }
        let mut junk = Vec::with_capacity(5 + body_len);
        junk.extend_from_slice(&WIRE_MAGIC);
        junk.push(WIRE_VERSION);
        junk.extend_from_slice(&rng.random_vec(body_len));
        // Framed random garbage of non-matching length must either fail decode or fail verifier
        run_wire_mutation_checked::<T, V>(name, "framed-random-garbage", valid_wire, &junk, verifier, stats);
    }

    // 10. Targeted identity/bad-prefix curve points, non-canonical scalars (>= q), and invalid tags
    for &(off, pt_len) in point_offsets {
        if off + pt_len <= valid_wire.len() {
            // Identity encoding (all zeroes)
            let mut id_buf = valid_wire.to_vec();
            for b in &mut id_buf[off..off + pt_len] {
                *b = 0x00;
            }
            run_wire_expect_err::<T>(name, "identity-point", &id_buf, stats);

            // Invalid compressed prefix byte (`0x04` and `0xFF`)
            for bad_pfx in [0x00u8, 0x01, 0x04, 0xFF] {
                let mut pfx_buf = valid_wire.to_vec();
                pfx_buf[off] = bad_pfx;
                run_wire_expect_err::<T>(name, "bad-point-prefix", &pfx_buf, stats);
            }
        }
    }
    for &(off, sc_len) in scalar_offsets {
        if off + sc_len <= valid_wire.len() {
            let mut big_sc = valid_wire.to_vec();
            for b in &mut big_sc[off..off + sc_len] {
                *b = 0xFF;
            }
            run_wire_expect_err::<T>(name, "noncanonical-scalar", &big_sc, stats);
        }
    }
    for &(off, bad_tag) in bad_tag_offsets {
        if off < valid_wire.len() {
            let mut bad_buf = valid_wire.to_vec();
            bad_buf[off] = bad_tag;
            run_wire_expect_err::<T>(name, "invalid-tag-byte", &bad_buf, stats);
        }
    }

    // 11. Single-bit mutations across the valid frame (60 trials)
    for _ in 0..60 {
        let mut_buf = rng.flip_random_bit(valid_wire);
        run_wire_mutation_checked::<T, V>(name, "single-bit-flip", valid_wire, &mut_buf, verifier, stats);
    }

    // 12. Multi-byte mutations across the valid frame (40 trials)
    for _ in 0..40 {
        let k = 2 + rng.next_usize(6);
        let mut_buf = rng.mutate_multi_bytes(valid_wire, k);
        run_wire_mutation_checked::<T, V>(name, "multi-byte-mut", valid_wire, &mut_buf, verifier, stats);
    }
}

fn expect_verifier_reject<F: FnOnce() -> bool>(label: &str, stats: &mut FuzzStats, f: F) {
    stats.verifier_trials += 1;
    let res = catch_unwind(AssertUnwindSafe(f));
    match res {
        Err(_) => {
            stats.panics += 1;
            panic!("PANIC in verifier/validator during {label}");
        }
        Ok(false) => {
            stats.rejections += 1;
        }
        Ok(true) => {
            panic!("MALFORMED/MUTATED INPUT ACCEPTED in {label}");
        }
    }
}

// ============================================================================
// TEST 1: Exhaustive Panic-Freedom Fuzzing (12,000+ Trials)
// ============================================================================


fn test_det_eph(pk: Point) -> Point {
    let mut b = pk.to_compressed_bytes();
    b[0] ^= 0x01;
    let s = Scalar::hash_to_scalar("BarkShield/TestEph", &[&b]);
    Point::GENERATOR.smul(if s.is_zero() { Scalar::ONE } else { s })
}

#[test]
fn test_exhaustive_panic_freedom_fuzz_all_decoders_and_verifiers() {
    let mut rng = FuzzPrng::from_label("test1-exhaustive-fuzz-v1");
    let mut stats = FuzzStats::default();

    // ---- Setup genuine baseline objects for every wire type & verifier ----

    // A. Secp256k1 & P-521 KVAC issuers, credentials, Bulletproofs, ValueReissueProofs, AntiDoS
    let secp_gens = KvacGens::<Secp256k1Group>::standard();
    let secp_sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
    let secp_pp = secp_sk.public_params(&secp_gens);

    let p521_gens = KvacGens::<P521Group>::standard();
    let p521_sk = IssuerSecretKey::<P521Group>::random(&mut rng);
    let p521_pp = p521_sk.public_params(&p521_gens);

    let ctx_issue = b"fuzz-kvac-issue";
    let secp_serial = Scalar::random(&mut rng);
    let (v_req, v_st) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(100_000),
        secp_serial,
        true,
        ctx_issue,
    );
    let v_resp = issuer_blind_issue(&mut rng, &secp_gens, &secp_sk, &v_req, ctx_issue).unwrap();
    let v_cred =
        user_verify_and_unblind(&secp_gens, &secp_pp, &v_req, &v_resp, &v_st, ctx_issue).unwrap();

    // Both AOS51 and Compact Bulletproof51 ValueReissueProofs
    let ctx_aos = b"fuzz-reissue-aos";
    let chg_ser_aos = Scalar::random(&mut rng);
    let (reissue_aos, _) = prove_value_reissue(
        &mut rng,
        &secp_gens,
        &secp_pp,
        &[v_cred.clone()],
        &[(40_000, chg_ser_aos)],
        59_000,
        1_000,
        ctx_aos,
    )
    .unwrap();

    let ctx_bp = b"fuzz-reissue-bp";
    let chg_ser_bp = Scalar::random(&mut rng);
    let (reissue_bp, _) = prove_value_reissue_compact(
        &mut rng,
        &secp_gens,
        &secp_pp,
        &[v_cred.clone()],
        &[(40_000, chg_ser_bp)],
        59_000,
        1_000,
        ctx_bp,
    )
    .unwrap();
    assert_eq!(
        reissue_bp.outputs[0]
            .bulletproof
            .as_ref()
            .unwrap()
            .to_bytes()
            .len(),
        688
    );

    // AntiDosPresentation<Secp256k1Group>
    let ad_ser = Scalar::random(&mut rng);
    let (ad_req, ad_st) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(700),
        ad_ser,
        true,
        b"fuzz-ad-issue",
    );
    let ad_resp =
        issuer_blind_issue(&mut rng, &secp_gens, &secp_sk, &ad_req, b"fuzz-ad-issue").unwrap();
    let ad_cred = user_verify_and_unblind(
        &secp_gens,
        &secp_pp,
        &ad_req,
        &ad_resp,
        &ad_st,
        b"fuzz-ad-issue",
    )
    .unwrap();
    let ad_pay_hash = rng.rand32();
    let ad_pres =
        AntiDosPresentation::build(&mut rng, &secp_gens, &secp_pp, &ad_cred, 700, ad_pay_hash);

    // BulletproofRange51 on Secp256k1 & P-521
    let bp_gens_secp = BpGens::<Secp256k1Group>::cached_or_generate();
    let bp_rho_secp = Scalar::random(&mut rng);
    let (bp_ped_secp, bp_secp) = BulletproofRange51::<Secp256k1Group>::prove(
        &mut rng,
        &bp_gens_secp,
        &secp_gens.g,
        &secp_gens.h,
        123_456,
        bp_rho_secp,
        b"fuzz-bp-secp",
    )
    .unwrap();

    let bp_gens_p521 = BpGens::<P521Group>::cached_or_generate();
    let bp_rho_p521 = <P521Group as PrimeGroup>::Scalar::random(&mut rng);
    let (bp_ped_p521, bp_p521) = BulletproofRange51::<P521Group>::prove(
        &mut rng,
        &bp_gens_p521,
        &p521_gens.g,
        &p521_gens.h,
        987_654,
        bp_rho_p521,
        b"fuzz-bp-p521",
    )
    .unwrap();

    // B. RoundParams (Secp256k1+BIP340 and P521+P521Schnorr), Phase1, AnonOutputSpec, Receipt, FraudProof
    let asp_sec = Scalar::random(&mut rng);
    let bip340_signer = Bip340SchnorrSigner::random(&mut rng);
    let coord_secp = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        501,
        0,
        700,
        1_000,
        900_000,
        2,
        LockMode::PtlcAdaptor,
        asp_sec,
        bip340_signer.clone(),
        HashSet::new(),
    );

    let p521_signer = P521SchnorrSigner::random(&mut rng);
    let asp_sec_p521 = Scalar::random(&mut rng);
    let coord_p521 = WsArkCoordinator::<P521Group, _>::new(
        &mut rng,
        502,
        1,
        700,
        1_000,
        900_000,
        2,
        LockMode::PureHashHtlc,
        asp_sec_p521,
        p521_signer.clone(),
        HashSet::new(),
    );

    let owner_sk = Scalar::random(&mut rng);
    let owner_pk = Point::GENERATOR.smul(owner_sk);
    let cosigner_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let vtxo_id = rng.rand32();
    let prev_outpoint = OutPoint::new(Txid::from_byte_array(rng.rand32()), 1);
    let amount_sat = 100_000u64;
    let p1_ctx = coord_secp.phase1_context();
    let ad_ctx = coord_secp.antidos_context();
    let p1_v_serial = Scalar::random(&mut rng);
    let (p1_vreq, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(99_000),
        p1_v_serial,
        true,
        &p1_ctx,
    );
    let p1_ad_serial = Scalar::random(&mut rng);
    let (p1_adreq, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(700),
        p1_ad_serial,
        true,
        &ad_ctx,
    );
    let anti_dos_reqs = vec![p1_adreq];
    let own_msg = input_attestation_digest(
        &coord_secp.params.digest(),
        &vtxo_id,
        prev_outpoint,
        amount_sat,
        12,
        0,
        cosigner_pk,
        &p1_vreq,
        &anti_dos_reqs,
    );
    let own_sig = sign_bip340(&mut rng, owner_sk, &own_msg);
    let p1_reg = Phase1InputRegistration {
        vtxo_id,
        prev_outpoint,
        amount_sat,
        input_exit_delta: 12,
        remaining_blocks: 0,
        owner_pk,
        cosigner_pk,
        ownership_sig: own_sig,
        value_cred_req: p1_vreq,
        anti_dos_reqs,
    };

    let mut shrincs_signer = ShrincsHashSigner::from_seed(rng.rand32());
    let shrincs_pk = shrincs_signer.public_key_bytes();
    let out_spec = AnonOutputSpec {
        output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        amount_sat: 50_000,
        ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
    };
    let mut receipt = OutputInclusionReceipt {
        round_id: 501,
        attempt_seq: 0,
        output: out_spec.clone(),
        idempotency_nf: Point::GENERATOR
            .smul(Scalar::random(&mut rng))
            .to_compressed_bytes()
            .to_vec(),
        asp_sig: Vec::new(),
    };
    receipt.asp_sig = shrincs_signer.sign_digest(&mut rng, &receipt.digest());

    let other_out = AnonOutputSpec {
        output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        amount_sat: 25_000,
        ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
    };
    let tx_round_txid = Txid::from_byte_array([0xA1; 32]);
    let tree_root_txid = Txid::from_byte_array([0xA2; 32]);
    let prop_d = proposal_digest(
        501,
        0,
        tx_round_txid,
        tree_root_txid,
        std::slice::from_ref(&other_out),
    );
    let fraud_proof = EquivocationFraudProof {
        receipt: receipt.clone(),
        proposal_round_id: 501,
        proposal_attempt_seq: 0,
        proposal_tx_round_txid: tx_round_txid,
        proposal_vtxo_tree_root_txid: tree_root_txid,
        proposal_outputs: vec![other_out],
        proposal_asp_sig: shrincs_signer.sign_digest(&mut rng, &prop_d),
    };
    assert!(fraud_proof.verify::<ShrincsHashSigner>(&shrincs_pk));

    // C. PTLC, AdaptorPreSig, MuSig2PubNonce, WalletVtxo, EphemeralMailbox
    let policy = PtlcVtxoPolicy {
        alice_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        gateway_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        server_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        expiry_height: 910_000,
        exit_delta: 144,
        claim_exit_delta: 24,
    };
    policy.validate().unwrap();

    let aps_d = Scalar::random(&mut rng);
    let (aps_qx, _) = Point::GENERATOR.smul(aps_d).to_xonly_with_parity().unwrap();
    let aps_t = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let aps_msg = rng.rand32();
    let aps = adaptor_pre_sign(&mut rng, aps_d, aps_t, &aps_msg).unwrap();
    assert!(adaptor_verify_pre_sig(&aps_qx, aps_t, &aps_msg, &aps));

    let (_sec_n, pub_n) = MuSig2SecNonce::random(&mut rng);
    let wallet_vtxo = WalletVtxo {
        id: rng.rand32(),
        amount_sat: 50_000,
        pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        taint: VtxoTaint::Clean,
    };
    let (_mb_sk, mailbox) = EphemeralMailbox::generate(&mut rng);

    let gaps_d = <P521Group as PrimeGroup>::Scalar::random(&mut rng);
    let gaps_t = <P521Group as PrimeGroup>::Point::GENERATOR
        .smul(<P521Group as PrimeGroup>::Scalar::random(&mut rng));
    let gaps_msg = rng.rand32();
    let (gaps_p521, _) =
        generic_adaptor_pre_sign::<P521Group, _>(&mut rng, gaps_d, gaps_t, &gaps_msg).unwrap();

    // D. Real ZK WHIR-STARK PQ Voucher proof (depth 4 = 16 leaves, fast & full Spartan-WHIR-GKR)
    let whir_verifier = WhirStarkVoucherVerifier::new(PqStarkProfile::Pq100);
    let pq_shape = VoucherCircuitShape {
        n_in: 1,
        n_chg: 0,
        merkle_depth: 4,
    };
    whir_verifier.prewarm_shape(pq_shape).unwrap();
    // Prewarm mismatched depth 5 so mismatched-depth fuzz check is instant
    whir_verifier
        .prewarm_shape(VoucherCircuitShape {
            n_in: 1,
            n_chg: 0,
            merkle_depth: 5,
        })
        .unwrap();

    let mut pq_backend = HashStarkVoucherBackend::new(WhirStarkVoucherVerifier::new(PqStarkProfile::Pq100));
    let pq_ser = rng.rand32();
    let pq_salt = rng.rand32();
    let pq_sc = pq_serial_commit(&pq_ser, &pq_salt);
    let mut target_idx = 0usize;
    for i in 0..12usize {
        if i == 5 {
            target_idx = pq_backend
                .issue_value_credential(&mut rng, &pq_sc, 50_000, b"fuzz-pq")
                .unwrap();
        } else {
            let dummy = rng.rand32();
            pq_backend
                .issue_value_credential(&mut rng, &dummy, 50_000, b"fuzz-pq")
                .unwrap();
        }
    }
    let pq_root = pq_backend.value_merkle_root();
    let pq_path = HashStarkVoucherBackend::<WhirStarkVoucherVerifier>::merkle_path_for(
        &pq_backend.value_leaves,
        target_idx,
    );
    assert_eq!(pq_path.len(), 4);

    let pq_stmt = PqVoucherStarkStatement {
        merkle_root: pq_root,
        nullifiers: vec![pq_voucher_nullifier(&pq_ser)],
        public_out_sat: 49_500,
        fee_sat: 500,
        change_leaf_commits: vec![],
        context_digest: tagged_hash("BarkShield/PQ/Ctx/v1", &[b"fuzz-pq"]),
    };
    let pq_wit = PqVoucherPrivateWitness {
        inputs: vec![PqVoucherInputWitness {
            amount_sat: 50_000,
            serial: pq_ser,
            salt: pq_salt,
            leaf_index: target_idx,
            merkle_path: pq_path.clone(),
        }],
        change_amounts: vec![],
        change_serial_commits: vec![],
    };
    let pq_prover = WhirStarkVoucherProver::new(PqStarkProfile::Pq100);
    let (pq_stark_bytes, _) = pq_prover.prove_voucher_spend(&pq_stmt, &pq_wit).unwrap();
    whir_verifier
        .verify_voucher_stark(&pq_stmt, &pq_stark_bytes)
        .expect("baseline WHIR-STARK proof must verify");

    let pq_spend_proof = PqVoucherSpendProof {
        stmt: pq_stmt.clone(),
        stark_proof_bytes: pq_stark_bytes.clone(),
    };

    // Valid PQ Anti-DoS proof (epoch_expiry = 700, 1 input leaf committing to 700)
    let pq_ad_ser = rng.rand32();
    let pq_ad_salt = rng.rand32();
    let pq_ad_sc = pq_serial_commit(&pq_ad_ser, &pq_ad_salt);
    let pq_ad_pay_hash = rng.rand32();
    let mut ad_leaf_idx = 0usize;
    for i in 0..12usize {
        if i == 3 {
            ad_leaf_idx = pq_backend.issue_antidos_voucher(700, pq_ad_sc).unwrap();
        } else {
            pq_backend.issue_antidos_voucher(700, rng.rand32()).unwrap();
        }
    }
    let pq_ad_root = pq_backend.antidos_merkle_root();
    let pq_ad_path = HashStarkVoucherBackend::<WhirStarkVoucherVerifier>::merkle_path_for(
        &pq_backend.antidos_leaves,
        ad_leaf_idx,
    );
    let pq_ad_ctx = tagged_hash(
        "BarkShield/PQ/AntiDoS/v1",
        &[&pq_ad_pay_hash, &700u64.to_be_bytes()],
    );
    let pq_ad_stmt = PqVoucherStarkStatement {
        merkle_root: pq_ad_root,
        nullifiers: vec![pq_voucher_nullifier(&pq_ad_ser)],
        public_out_sat: 700,
        fee_sat: 0,
        change_leaf_commits: vec![],
        context_digest: pq_ad_ctx,
    };
    let pq_ad_wit = PqVoucherPrivateWitness {
        inputs: vec![PqVoucherInputWitness {
            amount_sat: 700,
            serial: pq_ad_ser,
            salt: pq_ad_salt,
            leaf_index: ad_leaf_idx,
            merkle_path: pq_ad_path,
        }],
        change_amounts: vec![],
        change_serial_commits: vec![],
    };
    let (pq_ad_stark_bytes, _) = pq_prover
        .prove_voucher_spend(&pq_ad_stmt, &pq_ad_wit)
        .unwrap();
    let pq_antidos_proof = PqAntiDosSpendProof {
        epoch_expiry: 700,
        payment_hash: pq_ad_pay_hash,
        stmt: pq_ad_stmt.clone(),
        stark_proof_bytes: pq_ad_stark_bytes.clone(),
    };
    let arm_kvac = BarkAntiDosArm::<Secp256k1Group>::BlindedKvac(ad_pres.clone());
    let arm_pq = BarkAntiDosArm::<Secp256k1Group>::PqWhirStark(pq_antidos_proof.clone());

    // ---- Part 1: Fuzz EVERY CanonicalWire::from_wire_bytes decoder ----

    let no_ver: Option<&fn(&IssuerPublicParams<Secp256k1Group>) -> bool> = None;
    fuzz_canonical_wire_decoder::<IssuerPublicParams<Secp256k1Group>, _>(
        "IssuerPublicParams<Secp256k1>",
        &secp_pp.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver,
        &[(5, 33), (38, 33), (71, 33)],
        &[],
        &[],
    );

    let no_ver_p521: Option<&fn(&IssuerPublicParams<P521Group>) -> bool> = None;
    fuzz_canonical_wire_decoder::<IssuerPublicParams<P521Group>, _>(
        "IssuerPublicParams<P521>",
        &p521_pp.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_p521,
        &[(5, 67), (72, 67), (139, 67)],
        &[],
        &[],
    );

    let verify_rp_secp = |rp: &RoundParams<Secp256k1Group>| rp.verify_asp_sig::<Bip340SchnorrSigner>();
    fuzz_canonical_wire_decoder::<RoundParams<Secp256k1Group>, _>(
        "RoundParams<Secp256k1>",
        &coord_secp.params.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_rp_secp),
        &[(66, 33), (99, 33), (132, 33), (165, 33), (198, 33), (231, 33)],
        &[],
        &[(55, 7), (64, 0x03), (65, 0x04), (264, 0x09)], // wakeup_prefix_bits, LockMode, RangeProofMode, signer_scheme tags
    );

    let verify_rp_p521 = |rp: &RoundParams<P521Group>| rp.verify_asp_sig::<P521SchnorrSigner>();
    fuzz_canonical_wire_decoder::<RoundParams<P521Group>, _>(
        "RoundParams<P521>",
        &coord_p521.params.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_rp_p521),
        &[(66, 67), (133, 67), (200, 67), (267, 67), (334, 67), (401, 67)],
        &[],
        &[(55, 13), (64, 0x00), (65, 0x00), (468, 0xFF)], // wakeup_prefix_bits, LockMode, RangeProofMode, signer_scheme tags
    );

    let p1_orig_outpoint = p1_reg.prev_outpoint;
    let coord_secp_digest = coord_secp.params.digest();
    let verify_p1 = |reg: &Phase1InputRegistration<Secp256k1Group>| {
        if reg.prev_outpoint != p1_orig_outpoint {
            return false;
        }
        let Some((ox, _)) = reg.owner_pk.to_xonly_with_parity() else {
            return false;
        };
        let msg = input_attestation_digest(
            &coord_secp_digest,
            &reg.vtxo_id,
            reg.prev_outpoint,
            reg.amount_sat,
            reg.input_exit_delta,
            reg.remaining_blocks,
            reg.cosigner_pk,
            &reg.value_cred_req,
            &reg.anti_dos_reqs,
        );
        if !verify_bip340_with_libsecp256k1(&ox, &msg, &reg.ownership_sig) {
            return false;
        }
        let Some(net) = reg.amount_sat.checked_sub(1_000) else {
            return false;
        };
        if reg.value_cred_req.revealed_m1 != Some(Scalar::from_u64(net)) {
            return false;
        }
        if !verify_blind_issue_request(&reg.value_cred_req, &p1_ctx) {
            return false;
        }
        if reg.anti_dos_reqs.len() != 1 {
            return false;
        }
        reg.anti_dos_reqs[0].revealed_m1 == Some(Scalar::from_u64(700))
            && verify_blind_issue_request(&reg.anti_dos_reqs[0], &ad_ctx)
    };
    fuzz_canonical_wire_decoder::<Phase1InputRegistration<Secp256k1Group>, _>(
        "Phase1InputRegistration<Secp256k1>",
        &p1_reg.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_p1),
        &[(87, 33), (120, 33)], // owner_pk, cosigner_pk
        &[(185, 32)],           // ownership_sig s scalar
        &[],
    );

    let no_ver_out: Option<&fn(&AnonOutputSpec) -> bool> = None;
    fuzz_canonical_wire_decoder::<AnonOutputSpec, _>(
        "AnonOutputSpec",
        &out_spec.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_out,
        &[(5, 33)],
        &[],
        &[],
    );

    let verify_rcpt = |r: &OutputInclusionReceipt| r.verify::<ShrincsHashSigner>(&shrincs_pk);
    fuzz_canonical_wire_decoder::<OutputInclusionReceipt, _>(
        "OutputInclusionReceipt",
        &receipt.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_rcpt),
        &[(17, 33)],
        &[],
        &[],
    );

    let verify_fraud = |fp: &EquivocationFraudProof| fp.verify::<ShrincsHashSigner>(&shrincs_pk);
    fuzz_canonical_wire_decoder::<EquivocationFraudProof, _>(
        "EquivocationFraudProof",
        &fraud_proof.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_fraud),
        &[(17, 33)],
        &[],
        &[],
    );

    let verify_aos = |p: &ValueReissueProof<Secp256k1Group>| {
        verify_value_reissue(&secp_gens, &secp_sk, p, ctx_aos).is_ok()
    };
    fuzz_canonical_wire_decoder::<ValueReissueProof<Secp256k1Group>, _>(
        "ValueReissueProof<Secp256k1>::Aos51",
        &reissue_aos.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_aos),
        &[(9, 33)],
        &[],
        &[],
    );

    let bp_reissue_wire = reissue_bp.to_wire_bytes();
    let bp_mode_tag_offset = bp_reissue_wire.len()
        - (2 * 32 + 16 + 1) // trailing agg_bulletproof tag (1) + public_out + fee + bal_chal + bal_s_rho
        - (4 * 32)          // eq_chal + eq_s_m1 + eq_s_r1 + eq_s_rho
        - BulletproofRange51::<Secp256k1Group>::WIRE_BYTES
        - 1;
    assert_eq!(bp_reissue_wire[bp_mode_tag_offset], RANGE_MODE_BULLETPROOF51);
    let verify_bp_reissue = |p: &ValueReissueProof<Secp256k1Group>| {
        verify_value_reissue(&secp_gens, &secp_sk, p, ctx_bp).is_ok()
    };
    fuzz_canonical_wire_decoder::<ValueReissueProof<Secp256k1Group>, _>(
        "ValueReissueProof<Secp256k1>::Bulletproof51",
        &bp_reissue_wire,
        &mut rng,
        &mut stats,
        Some(&verify_bp_reissue),
        &[(9, 33)],
        &[(bp_reissue_wire.len() - 32, 32)],
        &[(bp_mode_tag_offset, 0x00), (bp_mode_tag_offset, 0x04), (bp_mode_tag_offset, 0xFF)],
    );

    // AggregatedBulletproof51 (m = 4, 820 B) & ValueReissueProof::AggregatedBulletproof51 fuzzing!
    let agg_bp_gens_secp = AggBpGens::<Secp256k1Group>::cached_or_generate();
    let agg_b0 = Scalar::random(&mut rng);
    let agg_b1 = Scalar::random(&mut rng);
    let agg_b2 = Scalar::random(&mut rng);
    let agg_b3 = Scalar::random(&mut rng);
    let (agg_bp_commits, agg_bp_secp) = AggregatedBulletproof51::<Secp256k1Group>::prove(
        &mut rng,
        &agg_bp_gens_secp,
        &secp_gens.g,
        &secp_gens.h,
        &[
            (10_000, agg_b0),
            (20_000, agg_b1),
            (30_000, agg_b2),
            (40_000, agg_b3),
        ],
        b"fuzz-agg-bp-secp",
    )
    .unwrap();
    assert_eq!(agg_bp_secp.to_bytes().len(), 820);
    let verify_agg_bp = |bp: &AggregatedBulletproof51<Secp256k1Group>| {
        bp.verify(
            &agg_bp_gens_secp,
            &secp_gens.g,
            &secp_gens.h,
            &agg_bp_commits,
            b"fuzz-agg-bp-secp",
        )
    };
    fuzz_canonical_wire_decoder::<AggregatedBulletproof51<Secp256k1Group>, _>(
        "AggregatedBulletproof51<Secp256k1>",
        &agg_bp_secp.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_agg_bp),
        &[(9, 33), (42, 33), (75, 33), (108, 33)],
        &[(9 + 20 * 33, 32), (9 + 20 * 33 + 32, 32)],
        &[(8, 0x33), (8, 0xFF)], // invalid length byte in u32 prefix (0x334 = 820 B)
    );

    let ctx_agg = b"fuzz-reissue-agg";
    let agg_s0 = Scalar::random(&mut rng);
    let agg_s1 = Scalar::random(&mut rng);
    let (reissue_agg, _) = prove_value_reissue_aggregated(
        &mut rng,
        &secp_gens,
        &secp_pp,
        &[v_cred.clone()],
        &[(20_000, agg_s0), (20_000, agg_s1)],
        60_000,
        0,
        ctx_agg,
    )
    .unwrap();
    let verify_agg_reissue = |p: &ValueReissueProof<Secp256k1Group>| {
        verify_value_reissue(&secp_gens, &secp_sk, p, ctx_agg).is_ok()
    };
    fuzz_canonical_wire_decoder::<ValueReissueProof<Secp256k1Group>, _>(
        "ValueReissueProof<Secp256k1>::AggregatedBulletproof51",
        &reissue_agg.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_agg_reissue),
        &[(9, 33)],
        &[],
        &[],
    );

    let verify_ad = |p: &AntiDosPresentation<Secp256k1Group>| {
        let mut spent = HashSet::new();
        p.verify(&secp_gens, &secp_sk, 700, &mut spent).is_ok()
    };
    fuzz_canonical_wire_decoder::<AntiDosPresentation<Secp256k1Group>, _>(
        "AntiDosPresentation<Secp256k1>",
        &ad_pres.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_ad),
        &[(45, 33), (78, 33)],
        &[],
        &[],
    );

    let verify_bp_secp = |bp: &BulletproofRange51<Secp256k1Group>| {
        bp.verify(&bp_gens_secp, &secp_gens.g, &secp_gens.h, bp_ped_secp, b"fuzz-bp-secp")
    };
    fuzz_canonical_wire_decoder::<BulletproofRange51<Secp256k1Group>, _>(
        "BulletproofRange51<Secp256k1>",
        &bp_secp.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_bp_secp),
        &[(5, 33), (38, 33), (71, 33), (104, 33)],
        &[(137, 32), (169, 32), (201, 32)],
        &[],
    );

    let verify_bp_p521 = |bp: &BulletproofRange51<P521Group>| {
        bp.verify(&bp_gens_p521, &p521_gens.g, &p521_gens.h, bp_ped_p521, b"fuzz-bp-p521")
    };
    fuzz_canonical_wire_decoder::<BulletproofRange51<P521Group>, _>(
        "BulletproofRange51<P521>",
        &bp_p521.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_bp_p521),
        &[(5, 67), (72, 67)],
        &[(5 + 4 * 67, 66)],
        &[],
    );

    let no_ver_pol: Option<&fn(&PtlcVtxoPolicy) -> bool> = None;
    fuzz_canonical_wire_decoder::<PtlcVtxoPolicy, _>(
        "PtlcVtxoPolicy",
        &policy.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_pol,
        &[(5, 33), (38, 33), (71, 33)],
        &[],
        &[],
    );

    let verify_aps = |p: &AdaptorPreSig| adaptor_verify_pre_sig(&aps_qx, aps_t, &aps_msg, p);
    fuzz_canonical_wire_decoder::<AdaptorPreSig, _>(
        "AdaptorPreSig",
        &aps.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_aps),
        &[(5, 33)],
        &[(38, 32)],
        &[(70, 0x02), (70, 0xFF)], // Parity tag
    );

    let no_ver_nonce: Option<&fn(&MuSig2PubNonce) -> bool> = None;
    fuzz_canonical_wire_decoder::<MuSig2PubNonce, _>(
        "MuSig2PubNonce",
        &pub_n.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_nonce,
        &[(5, 33), (38, 33)],
        &[],
        &[],
    );

    let agg_n_sample = MuSig2AggNonce {
        r1: Point::IDENTITY,
        r2: pub_n.r2,
    };
    let no_ver_agg_nonce: Option<&fn(&MuSig2AggNonce) -> bool> = None;
    fuzz_canonical_wire_decoder::<MuSig2AggNonce, _>(
        "MuSig2AggNonce",
        &agg_n_sample.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_agg_nonce,
        &[],
        &[],
        &[(5, 0x04), (38, 0xFF)],
    );

    let no_ver_pq_stmt: Option<&fn(&PqVoucherStarkStatement) -> bool> = None;
    fuzz_canonical_wire_decoder::<PqVoucherStarkStatement, _>(
        "PqVoucherStarkStatement",
        &pq_stmt.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_pq_stmt,
        &[],
        &[],
        &[],
    );

    let verify_pq_spend = |p: &PqVoucherSpendProof| {
        whir_verifier
            .verify_voucher_stark(&p.stmt, &p.stark_proof_bytes)
            .is_ok()
    };
    fuzz_canonical_wire_decoder::<PqVoucherSpendProof, _>(
        "PqVoucherSpendProof",
        &pq_spend_proof.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_pq_spend),
        &[],
        &[],
        &[],
    );

    let verify_pq_ad = |p: &PqAntiDosSpendProof| {
        if p.stmt.public_out_sat != p.epoch_expiry || p.stmt.nullifiers.len() != 1 {
            return false;
        }
        let expected_ctx = tagged_hash(
            "BarkShield/PQ/AntiDoS/v1",
            &[&p.payment_hash, &p.epoch_expiry.to_be_bytes()],
        );
        if p.stmt.context_digest != expected_ctx {
            return false;
        }
        whir_verifier
            .verify_voucher_stark(&p.stmt, &p.stark_proof_bytes)
            .is_ok()
    };
    fuzz_canonical_wire_decoder::<PqAntiDosSpendProof, _>(
        "PqAntiDosSpendProof",
        &pq_antidos_proof.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_pq_ad),
        &[],
        &[],
        &[],
    );

    let no_ver_vtxo: Option<&fn(&WalletVtxo) -> bool> = None;
    fuzz_canonical_wire_decoder::<WalletVtxo, _>(
        "WalletVtxo",
        &wallet_vtxo.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_vtxo,
        &[(45, 33)],
        &[],
        &[(78, 0x03), (78, 0xFF)], // VtxoTaint tag
    );

    let verify_arm = |arm: &BarkAntiDosArm<Secp256k1Group>| match arm {
        BarkAntiDosArm::BlindedKvac(p) => {
            let mut spent = HashSet::new();
            p.verify(&secp_gens, &secp_sk, 700, &mut spent).is_ok()
        }
        BarkAntiDosArm::PqWhirStark(p) => verify_pq_ad(p),
    };
    fuzz_canonical_wire_decoder::<BarkAntiDosArm<Secp256k1Group>, _>(
        "BarkAntiDosArm<Secp256k1>::BlindedKvac",
        &arm_kvac.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_arm),
        &[(46, 33)],
        &[],
        &[(5, 0x00), (5, 0x03), (5, 0xFF)],
    );
    fuzz_canonical_wire_decoder::<BarkAntiDosArm<Secp256k1Group>, _>(
        "BarkAntiDosArm<Secp256k1>::PqWhirStark",
        &arm_pq.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_arm),
        &[],
        &[],
        &[(5, 0x00), (5, 0x03), (5, 0xFF)],
    );

    // Bonus wire decoders: BlindIssueResponse, EphemeralMailbox, GenericAdaptorPreSig<P521>
    let verify_bir = |r: &BlindIssueResponse<Secp256k1Group>| {
        user_verify_and_unblind(&secp_gens, &secp_pp, &v_req, r, &v_st, ctx_issue).is_ok()
    };
    fuzz_canonical_wire_decoder::<BlindIssueResponse<Secp256k1Group>, _>(
        "BlindIssueResponse<Secp256k1>",
        &v_resp.to_wire_bytes(),
        &mut rng,
        &mut stats,
        Some(&verify_bir),
        &[(5, 33), (38, 33), (71, 33)],
        &[(5 + 6 * 33, 32)],
        &[],
    );

    let no_ver_mb: Option<&fn(&EphemeralMailbox) -> bool> = None;
    fuzz_canonical_wire_decoder::<EphemeralMailbox, _>(
        "EphemeralMailbox",
        &mailbox.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_mb,
        &[(5, 33)],
        &[],
        &[(38, 0xFF)], // out-of-range 12-bit wakeup bucket
    );

    let no_ver_gaps: Option<&fn(&GenericAdaptorPreSig<P521Group>) -> bool> = None;
    fuzz_canonical_wire_decoder::<GenericAdaptorPreSig<P521Group>, _>(
        "GenericAdaptorPreSig<P521>",
        &gaps_p521.to_wire_bytes(),
        &mut rng,
        &mut stats,
        no_ver_gaps,
        &[(5, 67)],
        &[(72, 66)],
        &[(138, 0x02), (138, 0xFF)],
    );

    // Oversized payload > MAX_WIRE_BYTES rejected cleanly without OOM or panic
    let oversized = vec![0x42u8; MAX_WIRE_BYTES + 1];
    run_wire_expect_err::<AnonOutputSpec>("AnonOutputSpec", "oversized>1MiB", &oversized, &mut stats);
    run_wire_expect_err::<PqVoucherSpendProof>("PqVoucherSpendProof", "oversized>1MiB", &oversized, &mut stats);

    // ---- Part 2: Direct Verifier & Validator Fuzzing ----

    // 2A. ShrincsHashSigner::verify_digest (2,048-leaf stateful 1,461 B + one-time FORS 2,369 B)
    let mut shrincs_fuzz = ShrincsHashSigner::from_seed(rng.rand32());
    let spk = shrincs_fuzz.public_key_bytes();
    let msg_s0 = rng.rand32();
    let sig_stateful = shrincs_fuzz.try_sign_digest(&mut rng, &msg_s0).unwrap();
    assert_eq!(sig_stateful[0], 0x00);
    assert_eq!(sig_stateful.len(), 1461);
    assert!(ShrincsHashSigner::verify_digest(&spk, &msg_s0, &sig_stateful));

    // Exhaust leaves 1..2048 to reach strictly one-time FORS fallback (128-bit classical / 64-bit PQ)
    for _ in 1..ShrincsHashSigner::MAX_LEAVES {
        let m = rng.rand32();
        let _ = shrincs_fuzz.try_sign_digest(&mut rng, &m).unwrap();
    }
    let msg_s1 = rng.rand32();
    let sig_stateless = shrincs_fuzz.try_sign_digest(&mut rng, &msg_s1).unwrap();
    assert_eq!(sig_stateless[0], 0x01);
    assert_eq!(sig_stateless.len(), 2369);
    assert!(ShrincsHashSigner::verify_digest(&spk, &msg_s1, &sig_stateless));
    // 2nd FORS signature MUST be refused!
    assert_eq!(
        shrincs_fuzz.try_sign_digest(&mut rng, &msg_s0),
        Err(SHRINCS_FORS_SPENT_ERR)
    );

    // Empty, wrong-mode, bad-leaf-index, truncated, trailing, bit-flipped, mutated pk, random
    expect_verifier_reject("shrincs:empty", &mut stats, || {
        ShrincsHashSigner::verify_digest(&spk, &msg_s0, &[])
    });
    for mode in [0x02u8, 0x03, 0x7F, 0x80, 0xFF] {
        let mut s = sig_stateful.clone();
        s[0] = mode;
        expect_verifier_reject("shrincs:wrong-mode", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s0, &s)
        });
    }
    for bad_leaf in [2048u32, 2049, 4096, 65535, u32::MAX] {
        let mut s = sig_stateful.clone();
        s[1..5].copy_from_slice(&bad_leaf.to_be_bytes());
        expect_verifier_reject("shrincs:bad-leaf-idx", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s0, &s)
        });
    }
    for cut in (0..100).map(|i| (i * sig_stateful.len()) / 100) {
        expect_verifier_reject("shrincs:stateful-trunc", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s0, &sig_stateful[..cut])
        });
    }
    for cut in (0..100).map(|i| (i * sig_stateless.len()) / 100) {
        expect_verifier_reject("shrincs:stateless-trunc", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s1, &sig_stateless[..cut])
        });
    }
    for extra in [1usize, 4, 32] {
        let mut s0 = sig_stateful.clone();
        s0.extend_from_slice(&rng.random_vec(extra));
        expect_verifier_reject("shrincs:stateful-trailing", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s0, &s0)
        });
        let mut s1 = sig_stateless.clone();
        s1.extend_from_slice(&rng.random_vec(extra));
        expect_verifier_reject("shrincs:stateless-trailing", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s1, &s1)
        });
    }
    for _ in 0..100 {
        let m0 = rng.flip_random_bit(&sig_stateful);
        expect_verifier_reject("shrincs:stateful-bitflip", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s0, &m0)
        });
        let m1 = rng.flip_random_bit(&sig_stateless);
        expect_verifier_reject("shrincs:stateless-bitflip", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s1, &m1)
        });
    }
    // Mutated pk_bytes & wrong digest
    for bad_pk_len in [0usize, 1, 16, 32, 47, 49, 64] {
        let bad_pk = rng.random_vec(bad_pk_len);
        expect_verifier_reject("shrincs:bad-pk-len", &mut stats, || {
            ShrincsHashSigner::verify_digest(&bad_pk, &msg_s0, &sig_stateful)
        });
    }
    for idx in [0usize, 15, 16, 31, 47] {
        let mut bpk = spk.clone();
        bpk[idx] ^= 0x01;
        expect_verifier_reject("shrincs:pk-bitflip", &mut stats, || {
            ShrincsHashSigner::verify_digest(&bpk, &msg_s0, &sig_stateful)
        });
    }
    for _ in 0..120 {
        let len = match rng.next_usize(4) {
            0 => 1461,
            1 => 2369,
            _ => rng.next_usize(3000),
        };
        let mut rsig = rng.random_vec(len);
        if len == 1461 {
            rsig[0] = 0x00;
            let leaf = (rng.next_usize(2048) as u32).to_be_bytes();
            rsig[1..5].copy_from_slice(&leaf);
        } else if len == 2369 {
            rsig[0] = 0x01;
        }
        expect_verifier_reject("shrincs:random-bytes", &mut stats, || {
            ShrincsHashSigner::verify_digest(&spk, &msg_s0, &rsig)
        });
    }

    // 2B. Bip340SchnorrSigner::verify_digest
    let mut bip_s = Bip340SchnorrSigner::random(&mut rng);
    let bip_pk = bip_s.public_key_bytes();
    let bip_msg = rng.rand32();
    let bip_sig = bip_s.sign_digest(&mut rng, &bip_msg);
    assert!(Bip340SchnorrSigner::verify_digest(&bip_pk, &bip_msg, &bip_sig));

    for cut in 0..64 {
        expect_verifier_reject("bip340:trunc", &mut stats, || {
            Bip340SchnorrSigner::verify_digest(&bip_pk, &bip_msg, &bip_sig[..cut])
        });
    }
    for pos in 0..64 {
        let mut mut_s = bip_sig.clone();
        mut_s[pos] ^= 0x01 << (pos % 8);
        expect_verifier_reject("bip340:every-byte-flip", &mut stats, || {
            Bip340SchnorrSigner::verify_digest(&bip_pk, &bip_msg, &mut_s)
        });
    }
    for bad_sig in [
        [0xFFu8; 64].to_vec(),
        [0x00u8; 64].to_vec(),
        {
            let mut v = bip_sig.clone();
            v.push(0);
            v
        },
    ] {
        expect_verifier_reject("bip340:edge-sig", &mut stats, || {
            Bip340SchnorrSigner::verify_digest(&bip_pk, &bip_msg, &bad_sig)
        });
    }
    for bad_pk in [vec![], vec![0xFF; 32], vec![0x00; 32], rng.random_vec(31), rng.random_vec(33)] {
        expect_verifier_reject("bip340:bad-pk", &mut stats, || {
            Bip340SchnorrSigner::verify_digest(&bad_pk, &bip_msg, &bip_sig)
        });
    }
    for _ in 0..150 {
        let len = if rng.next_usize(2) == 0 { 64 } else { rng.next_usize(128) };
        let rsig = rng.random_vec(len);
        expect_verifier_reject("bip340:random", &mut stats, || {
            Bip340SchnorrSigner::verify_digest(&bip_pk, &bip_msg, &rsig)
        });
    }

    // 2C. P521SchnorrSigner::verify_digest (packed66: 66 B pk, 132 B sig)
    let mut p521_s = P521SchnorrSigner::random(&mut rng);
    let p521_pk = p521_s.public_key_bytes();
    let p521_msg = rng.rand32();
    let p521_sig = p521_s.sign_digest(&mut rng, &p521_msg);
    assert_eq!(p521_pk.len(), 66);
    assert_eq!(p521_sig.len(), 132);
    assert!(P521SchnorrSigner::verify_digest(&p521_pk, &p521_msg, &p521_sig));

    for cut in 0..132 {
        expect_verifier_reject("p521:trunc", &mut stats, || {
            P521SchnorrSigner::verify_digest(&p521_pk, &p521_msg, &p521_sig[..cut])
        });
    }
    for _ in 0..60 {
        let ms = rng.flip_random_bit(&p521_sig);
        expect_verifier_reject("p521:bitflip", &mut stats, || {
            P521SchnorrSigner::verify_digest(&p521_pk, &p521_msg, &ms)
        });
    }
    // Zero R, zero s, non-canonical s (>= n), reserved bits in packed66 R/pk, trailing byte
    let mut id_r = p521_sig.clone();
    id_r[0..66].fill(0);
    let mut zero_s = p521_sig.clone();
    zero_s[66..132].fill(0);
    let mut big_s = p521_sig.clone();
    big_s[66..132].fill(0xFF);
    let mut res_r = p521_sig.clone();
    res_r[0] |= 0x04; // reserved bit 522 set in packed66 R
    let mut trail_s = p521_sig.clone();
    trail_s.push(0x00);
    for bad in [id_r, zero_s, big_s, res_r, trail_s] {
        expect_verifier_reject("p521:edge-sig", &mut stats, || {
            P521SchnorrSigner::verify_digest(&p521_pk, &p521_msg, &bad)
        });
    }
    let mut res_pk = p521_pk.clone();
    res_pk[0] |= 0x20; // reserved bit 525 set in packed66 pk
    for bad_pk in [vec![], vec![0u8; 66], vec![0xFFu8; 66], res_pk, rng.random_vec(65), rng.random_vec(67)] {
        expect_verifier_reject("p521:bad-pk", &mut stats, || {
            P521SchnorrSigner::verify_digest(&bad_pk, &p521_msg, &p521_sig)
        });
    }
    for _ in 0..100 {
        let len = if rng.next_usize(2) == 0 { 132 } else { rng.next_usize(200) };
        let rsig = rng.random_vec(len);
        expect_verifier_reject("p521:random", &mut stats, || {
            P521SchnorrSigner::verify_digest(&p521_pk, &p521_msg, &rsig)
        });
    }

    // 2D. WhirStarkVoucherVerifier::verify_voucher_stark
    // Corrupted magic, wrong version, wrong profile, depth 0 / depth 17 / mismatched depth,
    // truncated at 120 offsets, bit-flipped across header/SC1/GKR/SC3/WHIR, trailing bytes, random
    for cut in 0..8 {
        expect_verifier_reject("whir:short-hdr", &mut stats, || {
            whir_verifier
                .verify_voucher_stark(&pq_stmt, &pq_stark_bytes[..cut])
                .is_ok()
        });
    }
    for pos in 0..4 {
        let mut bad = pq_stark_bytes.clone();
        bad[pos] ^= 0x55;
        expect_verifier_reject("whir:bad-magic", &mut stats, || {
            whir_verifier.verify_voucher_stark(&pq_stmt, &bad).is_ok()
        });
    }
    for ver in [0u8, 2, 3, 255] {
        let mut bad = pq_stark_bytes.clone();
        bad[4] = ver;
        expect_verifier_reject("whir:bad-version", &mut stats, || {
            whir_verifier.verify_voucher_stark(&pq_stmt, &bad).is_ok()
        });
    }
    for prof in [0u8, 2, 3, 4, 255] {
        let mut bad = pq_stark_bytes.clone();
        bad[5] = prof;
        expect_verifier_reject("whir:bad-profile", &mut stats, || {
            whir_verifier.verify_voucher_stark(&pq_stmt, &bad).is_ok()
        });
    }
    // depth 0, depth 17, depth 255, and valid-but-mismatched depth 5
    for bad_depth in [0u8, 5, 17, 18, 255] {
        let mut bad = pq_stark_bytes.clone();
        bad[6] = bad_depth;
        expect_verifier_reject("whir:bad-or-mismatched-depth", &mut stats, || {
            whir_verifier.verify_voucher_stark(&pq_stmt, &bad).is_ok()
        });
    }
    // Truncated at 120 distinct offsets spanning the entire proof!
    let p_len = pq_stark_bytes.len();
    for i in 0..120 {
        let cut = (i * (p_len - 1)) / 119;
        expect_verifier_reject("whir:trunc-120", &mut stats, || {
            whir_verifier
                .verify_voucher_stark(&pq_stmt, &pq_stark_bytes[..cut])
                .is_ok()
        });
    }
    // Bit-flips evenly distributed across header / root_w / SC1 / GKR / SC3 / WHIR (160 trials!)
    for i in 0..160 {
        let off = (i * p_len) / 160;
        let bit = 1u8 << ((i % 8) as u8);
        let mut bad = pq_stark_bytes.clone();
        bad[off] ^= bit;
        expect_verifier_reject("whir:section-bitflip", &mut stats, || {
            whir_verifier.verify_voucher_stark(&pq_stmt, &bad).is_ok()
        });
    }
    // Trailing bytes
    for extra in [1usize, 4, 32, 256] {
        let mut trailed = pq_stark_bytes.clone();
        trailed.extend_from_slice(&rng.random_vec(extra));
        expect_verifier_reject("whir:trailing", &mut stats, || {
            whir_verifier.verify_voucher_stark(&pq_stmt, &trailed).is_ok()
        });
    }
    // Statement mutations (root, nullifier, amount, fee, VALUE_BOUND overflow, context, empty nfs)
    {
        let mut s_root = pq_stmt.clone();
        s_root.merkle_root[0] ^= 1;
        let mut s_nf = pq_stmt.clone();
        s_nf.nullifiers[0][31] ^= 1;
        let mut s_out = pq_stmt.clone();
        s_out.public_out_sat += 1;
        let mut s_fee = pq_stmt.clone();
        s_fee.fee_sat += 1;
        let mut s_ovf = pq_stmt.clone();
        s_ovf.public_out_sat = VALUE_BOUND;
        let mut s_ctx = pq_stmt.clone();
        s_ctx.context_digest[15] ^= 0x80;
        let mut s_empty = pq_stmt.clone();
        s_empty.nullifiers.clear();
        for bad_stmt in [s_root, s_nf, s_out, s_fee, s_ovf, s_ctx, s_empty] {
            expect_verifier_reject("whir:bad-stmt", &mut stats, || {
                whir_verifier
                    .verify_voucher_stark(&bad_stmt, &pq_stark_bytes)
                    .is_ok()
            });
        }
    }
    // Random byte vectors (100 arbitrary + 100 with valid `"BSPQ\x01\x01\x04"` header penetrating Spartan-WHIR!)
    for _ in 0..100 {
        let len = rng.next_usize(1024);
        let junk = rng.random_vec(len);
        expect_verifier_reject("whir:random-raw", &mut stats, || {
            whir_verifier.verify_voucher_stark(&pq_stmt, &junk).is_ok()
        });
    }
    for _ in 0..100 {
        let body_len = 1 + rng.next_usize(4096);
        let mut junk = Vec::with_capacity(7 + body_len);
        junk.extend_from_slice(&PQ_VOUCHER_PROOF_MAGIC);
        junk.push(PQ_VOUCHER_PROOF_VERSION);
        junk.push(PqStarkProfile::Pq100 as u8);
        junk.push(4u8);
        junk.extend_from_slice(&rng.random_vec(body_len));
        expect_verifier_reject("whir:random-with-valid-hdr", &mut stats, || {
            whir_verifier.verify_voucher_stark(&pq_stmt, &junk).is_ok()
        });
    }

    // 2E. EquivocationFraudProof::verify (mutated receipt sig, proposal sig, outputs, round params, pk)
    // Test across BOTH ShrincsHashSigner AND Bip340SchnorrSigner!
    let mut bip_fp_signer = Bip340SchnorrSigner::random(&mut rng);
    let bip_fp_pk = bip_fp_signer.public_key_bytes();
    let mut bip_rcpt = receipt.clone();
    bip_rcpt.asp_sig = bip_fp_signer.sign_digest(&mut rng, &bip_rcpt.digest());
    let bip_prop_d = proposal_digest(
        fraud_proof.proposal_round_id,
        fraud_proof.proposal_attempt_seq,
        fraud_proof.proposal_tx_round_txid,
        fraud_proof.proposal_vtxo_tree_root_txid,
        &fraud_proof.proposal_outputs,
    );
    let bip_fraud = EquivocationFraudProof {
        receipt: bip_rcpt,
        proposal_round_id: fraud_proof.proposal_round_id,
        proposal_attempt_seq: fraud_proof.proposal_attempt_seq,
        proposal_tx_round_txid: fraud_proof.proposal_tx_round_txid,
        proposal_vtxo_tree_root_txid: fraud_proof.proposal_vtxo_tree_root_txid,
        proposal_outputs: fraud_proof.proposal_outputs.clone(),
        proposal_asp_sig: bip_fp_signer.sign_digest(&mut rng, &bip_prop_d),
    };
    assert!(bip_fraud.verify::<Bip340SchnorrSigner>(&bip_fp_pk));

    // False accusation: proposal ACTUALLY INCLUDES the receipted output!
    {
        let mut honest_outs = fraud_proof.proposal_outputs.clone();
        honest_outs.push(fraud_proof.receipt.output.clone());
        let hd = proposal_digest(
            fraud_proof.proposal_round_id,
            fraud_proof.proposal_attempt_seq,
            fraud_proof.proposal_tx_round_txid,
            fraud_proof.proposal_vtxo_tree_root_txid,
            &honest_outs,
        );
        let false_fp = EquivocationFraudProof {
            receipt: bip_fraud.receipt.clone(),
            proposal_round_id: bip_fraud.proposal_round_id,
            proposal_attempt_seq: bip_fraud.proposal_attempt_seq,
            proposal_tx_round_txid: bip_fraud.proposal_tx_round_txid,
            proposal_vtxo_tree_root_txid: bip_fraud.proposal_vtxo_tree_root_txid,
            proposal_outputs: honest_outs,
            proposal_asp_sig: bip_fp_signer.sign_digest(&mut rng, &hd),
        };
        expect_verifier_reject("fraud:false-accusation", &mut stats, || {
            false_fp.verify::<Bip340SchnorrSigner>(&bip_fp_pk)
        });
    }
    // Mutate receipt sig, proposal sig, outputs, round_id, attempt_seq, amount, pubkey, wrong pk (120 trials)
    for i in 0..120 {
        let mut fp = if i % 2 == 0 {
            fraud_proof.clone()
        } else {
            bip_fraud.clone()
        };
        match i % 8 {
            0 => fp.receipt.asp_sig = rng.flip_random_bit(&fp.receipt.asp_sig),
            1 => fp.proposal_asp_sig = rng.flip_random_bit(&fp.proposal_asp_sig),
            2 => fp.proposal_outputs[0].amount_sat ^= 1,
            3 => fp.proposal_round_id = fp.proposal_round_id.wrapping_add(1),
            4 => fp.proposal_attempt_seq = fp.proposal_attempt_seq.wrapping_add(1),
            5 => fp.receipt.output.amount_sat ^= 0x10,
            6 => fp.receipt.idempotency_nf[0] ^= 0x40,
            _ => {
                fp.receipt.asp_sig.truncate(fp.receipt.asp_sig.len() / 2);
            }
        }
        if i % 2 == 0 {
            expect_verifier_reject("fraud:mut-shrincs", &mut stats, || {
                fp.verify::<ShrincsHashSigner>(&shrincs_pk)
            });
        } else {
            expect_verifier_reject("fraud:mut-bip340", &mut stats, || {
                fp.verify::<Bip340SchnorrSigner>(&bip_fp_pk)
            });
        }
    }

    // 2F. KeyAggContext::aggregate_unique (empty, duplicate keys, identity keys, negated keys)
    expect_verifier_reject("keyagg:empty", &mut stats, || {
        KeyAggContext::aggregate_unique(vec![]).is_ok()
    });
    expect_verifier_reject("keyagg:single-identity", &mut stats, || {
        KeyAggContext::aggregate_unique(vec![Point::IDENTITY]).is_ok()
    });
    for _ in 0..50 {
        let p1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2 = Point::GENERATOR.smul(Scalar::random(&mut rng));
        // Duplicate keys
        expect_verifier_reject("keyagg:duplicate-2", &mut stats, || {
            KeyAggContext::aggregate_unique(vec![p1, p1]).is_ok()
        });
        expect_verifier_reject("keyagg:duplicate-3", &mut stats, || {
            KeyAggContext::aggregate_unique(vec![p1, p2, p1]).is_ok()
        });
        // Identity keys
        expect_verifier_reject("keyagg:identity-with-valid", &mut stats, || {
            KeyAggContext::aggregate_unique(vec![p1, Point::IDENTITY, p2]).is_ok()
        });
        // Negated / opposite keys sharing x-only coordinate!
        expect_verifier_reject("keyagg:negated-pair", &mut stats, || {
            KeyAggContext::aggregate_unique(vec![p1, p1.neg()]).is_ok()
        });
        expect_verifier_reject("keyagg:negated-in-triple", &mut stats, || {
            KeyAggContext::aggregate_unique(vec![p1, p2, p1.neg()]).is_ok()
        });
    }

    // 2G. PtlcVtxoPolicy::validate (identity / duplicate / opposite keys, zero timeouts)
    for _ in 0..50 {
        let a = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let g = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let s = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let bad_policies = [
            // Identity keys in each slot
            PtlcVtxoPolicy { alice_pk: Point::IDENTITY, gateway_pk: g, server_pk: s, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: Point::IDENTITY, server_pk: s, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: Point::IDENTITY, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            // Duplicate keys across each pair
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: a, server_pk: s, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: g, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: a, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            // Opposite/negated keys across each pair (x-only key aliasing!)
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: a.neg(), server_pk: s, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: g.neg(), expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: a.neg(), expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 6 },
            // Zero / inverted / timestamp timeouts (CLTV >= 500_000_000, claim_exit_delta >= exit_delta, expiry <= claim_exit_delta)
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: s, expiry_height: 0, exit_delta: 12, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: s, expiry_height: 900_000, exit_delta: 0, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: s, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 0 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: s, expiry_height: 900_000, exit_delta: 12, claim_exit_delta: 12 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: s, expiry_height: 900_000, exit_delta: 6, claim_exit_delta: 12 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: s, expiry_height: 6, exit_delta: 12, claim_exit_delta: 6 },
            PtlcVtxoPolicy { alice_pk: a, gateway_pk: g, server_pk: s, expiry_height: 500_000_000, exit_delta: 12, claim_exit_delta: 6 },
        ];
        for bp in bad_policies {
            expect_verifier_reject("ptlc-policy:validate", &mut stats, || bp.validate().is_ok());
        }
    }

    assert_eq!(stats.panics, 0, "MUST have ZERO panics across all fuzz trials!");
    assert!(
        stats.total() >= 12_000,
        "Expected >= 12,000 total fuzz trials, ran {}",
        stats.total()
    );
    println!(
        "[FUZZ PASS] total_trials={} (wire_trials={}, verifier_trials={}) | panics={} | clean_rejections={} | canonical_struct_muts={}",
        stats.total(),
        stats.wire_trials,
        stats.verifier_trials,
        stats.panics,
        stats.rejections,
        stats.canonical_mutated_ok
    );
}

// ============================================================================
// TEST 2: Multi-Round Chaos Crash-Recovery & Fault-Injection Suite
// ============================================================================

#[test]
fn test_multi_round_chaos_crash_recovery_and_fault_injection() {
    let mut rng = FuzzPrng::from_label("test2-chaos-crash-recovery-v1");

    // ------------------------------------------------------------------------
    // 2A. WAL Fault Injection & 20 Arbitrary Crash-Reloads (PersistentNonceWal)
    // ------------------------------------------------------------------------
    {
        // Fault injection on InMemoryWal: disk-write failure during consume_once_durable
        let mut mem_wal = PersistentNonceWal::new(InMemoryWal::new());
        let (id_f, _) = mem_wal.allocate_fresh_durable(&mut rng).unwrap();
        let b_coef = Scalar::random(&mut rng);
        mem_wal.wal_mut().set_fail_next_save(true);
        let consume_res = mem_wal.consume_once_durable(id_f, rng.rand32(), b_coef);
        assert!(
            consume_res.is_err(),
            "Disk-write failure during consume_once_durable MUST return Err and NOT release nonce!"
        );
        // Even after WAL recovers, that nonce ID was burned in RAM and MUST NOT be usable!
        assert!(
            mem_wal.consume_once_durable(id_f, rng.rand32(), b_coef).is_err(),
            "Burned nonce ID MUST never be released on retry after WAL failure!"
        );

        // Real FileWal across 20 random crash-reload cycles
        let nonce_dir = TempDirGuard::new("nonce_chaos");
        let mut nwal = PersistentNonceWal::new(FaultyWal::new(FileWal::new(nonce_dir.path()).unwrap()));

        let mut all_seen_ids: Vec<u64> = Vec::new();
        let mut consumed_count = 0usize;
        let mut prev_next_id = 0u64;

        for crash_round in 0..20usize {
            let alloc_n = 1 + rng.next_usize(3); // 1..=3 allocations per cycle
            let mut round_ids = Vec::new();
            for _ in 0..alloc_n {
                let (id, pub_n) = nwal.allocate_fresh_durable(&mut rng).unwrap();
                pub_n.validate().unwrap();
                assert!(
                    id >= prev_next_id,
                    "Nonce ID must stay strictly monotonic across crashes"
                );
                prev_next_id = id + 1;
                all_seen_ids.push(id);
                round_ids.push(id);
            }

            // Inject an occasional disk-write failure before consuming
            if crash_round % 4 == 0 {
                let victim = round_ids[0];
                nwal.wal_mut().set_fail_next_save(true);
                assert!(nwal
                    .consume_once_durable(victim, rng.rand32(), Scalar::random(&mut rng))
                    .is_err());
                // Retrying victim after failure MUST also fail (0 reuse!)
                assert!(nwal
                    .consume_once_durable(victim, rng.rand32(), Scalar::random(&mut rng))
                    .is_err());
            } else {
                // Consume 1..=round_ids.len() nonces, possibly leaving some pending before crash
                let to_consume = 1 + rng.next_usize(round_ids.len());
                for &cid in &round_ids[..to_consume] {
                    let k = nwal
                        .consume_once_durable(cid, rng.rand32(), Scalar::random(&mut rng))
                        .unwrap();
                    assert!(!k.is_zero());
                    consumed_count += 1;
                    // Immediate double-consume before crash MUST fail!
                    assert!(nwal
                        .consume_once_durable(cid, rng.rand32(), Scalar::random(&mut rng))
                        .is_err());
                }
            }

            // Simulate sudden hard power-loss crash -> drop RAM state & reload purely from FileWal!
            drop(nwal);
            nwal = PersistentNonceWal::reload_after_crash(FaultyWal::new(
                FileWal::new(nonce_dir.path()).unwrap(),
            ))
            .expect("FileWal reload after crash");

            let (reloaded_next_id, _) = nwal.snapshot_wal();
            assert!(
                reloaded_next_id >= prev_next_id,
                "Reloaded next_id ({reloaded_next_id}) must never regress below {prev_next_id}"
            );
            prev_next_id = reloaded_next_id;

            // Every single pre-crash ID (both spent AND pending) MUST fail if retried -> 0 reuse!
            for &old_id in &all_seen_ids {
                assert!(
                    nwal.consume_once_durable(old_id, rng.rand32(), Scalar::random(&mut rng))
                        .is_err(),
                    "Pre-crash nonce id={old_id} MUST be rejected after crash-reload #{crash_round}!"
                );
            }
        }

        // Clean continuation after all 20 crashes
        let (post_id, _) = nwal.allocate_fresh_durable(&mut rng).unwrap();
        assert_eq!(post_id, prev_next_id);
        let k_post = nwal
            .consume_once_durable(post_id, rng.rand32(), Scalar::random(&mut rng))
            .unwrap();
        assert!(!k_post.is_zero());
        println!(
            "[CHAOS 2A | PersistentNonceWal] 20 FileWal crash-reloads | allocated={} | consumed={} | next_id={} | 0 nonce reuse",
            all_seen_ids.len() + 1,
            consumed_count + 1,
            post_id + 1
        );
    }

    // ------------------------------------------------------------------------
    // 2B. SHRINCS Durable WAL Crash-Reload + 256 Stateful Leaves + One-Time FORS Fallback
    // ------------------------------------------------------------------------
    {
        let shrincs_dir = TempDirGuard::new("shrincs_chaos");
        let seed = rng.rand32();
        let init_signer = ShrincsHashSigner::from_seed(seed);
        let pk = init_signer.public_key_bytes();
        let mut swal = PersistentShrincsWal::new(
            FaultyWal::new(FileWal::new(shrincs_dir.path()).unwrap()),
            init_signer,
        )
        .unwrap();

        let mut seen_leaf_indices = HashSet::new();
        let mut injected_failures = 0usize;
        let mut disk_reloads = 0usize;

        // Exercise real FileWal fsync + faults + crash-reloads over leaves 0..64, then jump to
        // near-exhaustion (`MAX_LEAVES - 16..MAX_LEAVES`) to test exact 2,048-leaf rollover!
        for leaf_step in 0..64usize {
            let msg = tagged_hash(
                "BarkShield/Chaos/SHRINCS",
                &[&(leaf_step as u32).to_be_bytes()],
            );

            if leaf_step % 16 == 0 {
                let before_leaf = swal.next_leaf();
                swal.wal_mut().set_fail_next_save(true);
                assert!(
                    swal.sign_digest_durable(&mut rng, &msg).is_err(),
                    "WAL failure MUST prevent releasing stateful SHRINCS signature!"
                );
                assert_eq!(
                    swal.next_leaf(),
                    before_leaf,
                    "Leaf counter must NOT advance in memory on failed WAL save"
                );
                injected_failures += 1;
            }

            let sig = swal.sign_digest_durable(&mut rng, &msg).unwrap();
            assert_eq!(sig[0], 0x00, "Must emit stateful WOTS+C mode before exhaustion");
            assert_eq!(sig.len(), 1461);
            assert!(ShrincsHashSigner::verify_digest(&pk, &msg, &sig));
            let leaf_idx = u32::from_be_bytes(sig[1..5].try_into().unwrap());
            assert!(
                seen_leaf_indices.insert(leaf_idx),
                "CRITICAL: duplicate SHRINCS stateful leaf_idx={leaf_idx}!"
            );

            if leaf_step % 16 == 15 {
                drop(swal);
                swal = PersistentShrincsWal::reload_after_crash(
                    FaultyWal::new(FileWal::new(shrincs_dir.path()).unwrap()),
                    seed,
                )
                .expect("reload SHRINCS WAL from FileWal");
                assert_eq!(swal.next_leaf(), leaf_step + 1);
                disk_reloads += 1;
            }
        }
        assert_eq!(seen_leaf_indices.len(), 64);
        assert_eq!(swal.remaining_stateful_leaves(), ShrincsHashSigner::MAX_LEAVES - 64);
        drop(swal);

        // Fresh WAL starting at `MAX_LEAVES - 16` -> sign final 16 stateful leaves through exact
        // 2,048-leaf boundary with disk faults & reloads, then verify 1-time FORS!
        let shrincs_tail_dir = TempDirGuard::new("shrincs_wal_tail");
        let tail_start = ShrincsHashSigner::MAX_LEAVES - 16;
        let tail_signer = ShrincsHashSigner::from_seed_and_leaf(seed, tail_start).unwrap();
        let mut swal = PersistentShrincsWal::new(
            FaultyWal::new(FileWal::new(shrincs_tail_dir.path()).unwrap()),
            tail_signer,
        )
        .unwrap();
        for leaf_step in tail_start..ShrincsHashSigner::MAX_LEAVES {
            let msg = tagged_hash(
                "BarkShield/Chaos/SHRINCS",
                &[&(leaf_step as u32).to_be_bytes()],
            );
            if leaf_step == tail_start {
                swal.wal_mut().set_fail_next_save(true);
                assert!(swal.sign_digest_durable(&mut rng, &msg).is_err());
                injected_failures += 1;
            }
            let sig = swal.sign_digest_durable(&mut rng, &msg).unwrap();
            assert_eq!(sig[0], 0x00);
            assert_eq!(sig.len(), 1461);
            assert!(ShrincsHashSigner::verify_digest(&pk, &msg, &sig));
            let leaf_idx = u32::from_be_bytes(sig[1..5].try_into().unwrap());
            assert!(seen_leaf_indices.insert(leaf_idx));
        }
        assert_eq!(swal.remaining_stateful_leaves(), 0);

        // Final crash-reload after all 2,048 leaves are exhausted -> strictly ONE-TIME FORS!
        drop(swal);
        let mut reloaded_shrincs = PersistentShrincsWal::reload_after_crash(
            FaultyWal::new(FileWal::new(shrincs_tail_dir.path()).unwrap()),
            seed,
        )
        .unwrap();
        assert_eq!(reloaded_shrincs.next_leaf(), 2048);
        assert!(!reloaded_shrincs.fors_spent());

        // WAL failure before releasing 1st FORS sig MUST leave fors_spent == false and block release!
        let fb_msg0 = tagged_hash("BarkShield/Chaos/FORS", &[&0u32.to_be_bytes()]);
        reloaded_shrincs.wal_mut().set_fail_next_save(true);
        assert!(reloaded_shrincs.sign_digest_durable(&mut rng, &fb_msg0).is_err());
        assert!(!reloaded_shrincs.fors_spent());

        // 1st emergency FORS signature succeeds (mode=0x01, 2,369 B)
        let fors_sig = reloaded_shrincs.sign_digest_durable(&mut rng, &fb_msg0).unwrap();
        assert_eq!(fors_sig[0], 0x01, "Expected FORS fallback mode 0x01");
        assert_eq!(fors_sig.len(), 2_369, "Expected exact 2,369-byte FORS signature");
        assert!(ShrincsHashSigner::verify_digest(&pk, &fb_msg0, &fors_sig));
        let wrong_msg = tagged_hash("BarkShield/Chaos/FORS-Wrong", &[&0u32.to_be_bytes()]);
        assert!(!ShrincsHashSigner::verify_digest(&pk, &wrong_msg, &fors_sig));
        assert!(reloaded_shrincs.fors_spent());

        // 2nd FORS attempt MUST be refused in RAM AND after another hard crash-reload!
        let fb_msg1 = tagged_hash("BarkShield/Chaos/FORS", &[&1u32.to_be_bytes()]);
        assert_eq!(
            reloaded_shrincs.sign_digest_durable(&mut rng, &fb_msg1),
            Err(SHRINCS_FORS_SPENT_ERR)
        );
        drop(reloaded_shrincs);
        let mut reloaded_after_fors = PersistentShrincsWal::reload_after_crash(
            FaultyWal::new(FileWal::new(shrincs_tail_dir.path()).unwrap()),
            seed,
        )
        .unwrap();
        assert!(reloaded_after_fors.fors_spent());
        assert_eq!(
            reloaded_after_fors.sign_digest_durable(&mut rng, &fb_msg1),
            Err(SHRINCS_FORS_SPENT_ERR)
        );
        println!(
            "[CHAOS 2B | PersistentShrincsWal] height-11 (2,048 leaves, 1,461 B sig, faults={}, reloads={}) -> 1-time FORS (2,369 B) + 2nd FORS blocked across crash-reload!",
            injected_failures, disk_reloads
        );
    }

    // ------------------------------------------------------------------------
    // 2C. Wallet Journal Crash-Reload + MPP Guard + Post-Crash Equivocation Fraud Proof
    // ------------------------------------------------------------------------
    {
        let journal_dir = TempDirGuard::new("wallet_journal_chaos");
        let asp_sec = Scalar::random(&mut rng);
        let asp_signer = ShrincsHashSigner::from_seed(rng.rand32());
        let mut evil_coord = WsArkCoordinator::<Secp256k1Group, ShrincsHashSigner>::new(
            &mut rng,
            880,
            0,
            40,
            500,
            920_000,
            2,
            LockMode::PureHashHtlc,
            asp_sec,
            asp_signer,
            HashSet::new(),
        );
        let p1_ctx = evil_coord.phase1_context();
        let val_pp = evil_coord.params.kvac_params;

        // Client initializes PersistentWalletJournal on real FileWal
        let mut journal = PersistentWalletJournal::new(FileWal::new(journal_dir.path()).unwrap());
        let clean_v1 = WalletVtxo {
            id: rng.rand32(),
            amount_sat: 100_000,
            pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            taint: VtxoTaint::Clean,
        };
        let clean_v2 = WalletVtxo {
            id: rng.rand32(),
            amount_sat: 80_000,
            pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            taint: VtxoTaint::Clean,
        };
        journal.add_vtxo_durable(clean_v1).unwrap();
        journal.add_vtxo_durable(clean_v2).unwrap();

        // Spend 1st HTLC shard on gateway "gw-mpp-chaos" with payment_hash `mpp_hash`
        let mpp_hash = rng.rand32();
        let _spent = journal
            .inventory
            .select_for_ln_send(40_000, "gw-mpp-chaos", mpp_hash, false)
            .unwrap();
        journal.persist().unwrap();

        // Register 2 users in Phase 1 FIRST (respecting strict Phase-1 -> Phase-2 barrier!)
        let mut phase1_creds = Vec::new();
        for _ in 0..2usize {
            let owner_sk = Scalar::random(&mut rng);
            let owner_pk = Point::GENERATOR.smul(owner_sk);
            let cosigner_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let vid = rng.rand32();
            let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
            let amount_sat = 50_500u64;
            let vreq_ser = Scalar::random(&mut rng);
            let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
                &mut rng,
                Scalar::from_u64(50_000),
                vreq_ser,
                true,
                &p1_ctx,
            );
            let own_msg = input_attestation_digest(
                &evil_coord.params.digest(),
                &vid,
                prev_outpoint,
                amount_sat,
                12,
                0,
                cosigner_pk,
                &vreq,
                &[],
            );
            let own_sig = sign_bip340(&mut rng, owner_sk, &own_msg);
            let (vresp, _) = evil_coord
                .register_input(
                    &mut rng,
                    Phase1InputRegistration {
                        vtxo_id: vid,
                        prev_outpoint,
                        amount_sat,
                        input_exit_delta: 12,
                        remaining_blocks: 0,
                        owner_pk,
                        cosigner_pk,
                        ownership_sig: own_sig,
                        value_cred_req: vreq.clone(),
                        anti_dos_reqs: vec![],
                    },
                )
                .unwrap();
            let cred =
                user_verify_and_unblind(&evil_coord.gens, &val_pp, &vreq, &vresp, &vst, &p1_ctx)
                    .unwrap();
            phase1_creds.push(cred);
        }

        // Phase 2 AFTER Phase 1 completes (Client 0 is our crashing wallet; User 1 is peer)
        let mut phase2_outputs = Vec::new();
        for (idx, cred) in phase1_creds.into_iter().enumerate() {
            let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2_ctx = evil_coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
            let chg_ser_2c = Scalar::random(&mut rng);
            let (reissue, _) = prove_value_reissue_compact(
                &mut rng,
                &evil_coord.gens,
                &val_pp,
                &[cred],
                &[(10_000, chg_ser_2c)],
                40_000,
                0,
                &p2_ctx,
            )
            .unwrap();
            let (rcpt, _) = evil_coord
                .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
                .unwrap();
            assert!(rcpt.verify::<ShrincsHashSigner>(&evil_coord.params.asp_receipt_pk));
            phase2_outputs.push(rcpt.output.clone());

            if idx == 0 {
                journal
                    .set_round_phase(Some(880), 0, ClientRoundPhase::Phase2Registered)
                    .unwrap();
                journal.record_inclusion_receipt(rcpt).unwrap();
                let (_mb_sk, mb) = EphemeralMailbox::generate(&mut rng);
                journal.register_ephemeral_mailbox(mb).unwrap();
            }
        }

        // CLIENT CRASHES BEFORE PHASE 3!
        drop(journal);

        // Reload client wallet strictly from disk!
        let mut reloaded_journal =
            PersistentWalletJournal::reload_after_crash(FileWal::new(journal_dir.path()).unwrap())
                .expect("reload wallet journal from disk");
        assert_eq!(reloaded_journal.round_phase, ClientRoundPhase::Phase2Registered);
        assert_eq!(reloaded_journal.active_round_id, Some(880));

        // 1. MPP Anti-Hash-Link Guard MUST survive crash!
        assert!(
            reloaded_journal
                .inventory
                .select_for_ln_send(20_000, "gw-mpp-chaos", mpp_hash, false)
                .is_err(),
            "Reloaded wallet MUST still reject 2nd same-payment_hash HTLC on same gateway!"
        );

        // 2. Malicious ASP omits Client 0's receipted output from tx_round / proposal!
        evil_coord
            .registered_outputs
            .retain(|o| o != &phase2_outputs[0]);
        evil_coord.total_registered_output_sat -= phase2_outputs[0].amount_sat;
        let evil_proposal: RoundProposal = evil_coord.build_proposal(&mut rng).unwrap();
        assert!(!evil_proposal.outputs.contains(&phase2_outputs[0]));

        // Reloaded client STILL builds a publicly verifiable EquivocationFraudProof!
        let fraud = reloaded_journal
            .build_fraud_proof_if_omitted(&evil_proposal)
            .expect("reloaded client MUST detect omission and construct fraud proof");
        assert!(
            fraud.verify::<ShrincsHashSigner>(&evil_coord.params.asp_receipt_pk),
            "Post-crash EquivocationFraudProof MUST publicly verify!"
        );
        println!(
            "[CHAOS 2C | PersistentWalletJournal] Crash before Phase 3 -> MPP guard survived + post-crash SHRINCS EquivocationFraudProof verified!"
        );
    }

    // ------------------------------------------------------------------------
    // 2D. 8-User Sybil Tree-Staller Blame Round (Compact Bulletproof51 688 B) +
    //     InteractiveConnectorForfeitGate Pre-Broadcast 6/6 Gating
    // ------------------------------------------------------------------------
    {
        struct ChaosUser {
            vtxo_id: [u8; 32],
            prev_outpoint: OutPoint,
            amount_sat: u64,
            owner_secret: Scalar,
            owner_pk: Point,
            cosigner_secret: Scalar,
            cosigner_pk: Point,
            is_sybil: bool,
            nonce_wal: PersistentNonceWal<InMemoryWal>,
        }

        let mut users = Vec::with_capacity(8);
        for i in 0..8usize {
            let owner_secret = Scalar::random(&mut rng);
            let owner_pk = Point::GENERATOR.smul(owner_secret);
            let cosigner_secret = Scalar::random(&mut rng);
            let cosigner_pk = Point::GENERATOR.smul(cosigner_secret);
            let vtxo_id = rng.rand32();
            users.push(ChaosUser {
                vtxo_id,
                prev_outpoint: OutPoint::new(Txid::from_byte_array(vtxo_id), 0),
                amount_sat: 101_000, // net 100,000 sat after 1,000 sat fee
                owner_secret,
                owner_pk,
                cosigner_secret,
                cosigner_pk,
                is_sybil: i == 2 || i == 6, // exact 2 Sybil stallers
                nonce_wal: PersistentNonceWal::new(InMemoryWal::new()),
            });
        }

        let asp_sec = Scalar::random(&mut rng);
        let round_id = 9_001u64;

        // ---- Attempt 0 (all 8 users register; 2 Sybil users stall Phase 3!) ----
        let signer0 = ShrincsHashSigner::from_seed(rng.rand32());
        let mut coord0 = WsArkCoordinator::<Secp256k1Group, ShrincsHashSigner>::new(
            &mut rng,
            round_id,
            0,
            50,
            1_000,
            950_000,
            6,
            LockMode::PtlcAdaptor,
            asp_sec,
            signer0,
            HashSet::new(),
        );
        let p1_ctx0 = coord0.phase1_context();
        let val_pp0 = coord0.params.kvac_params;

        let mut creds0: Vec<Credential<Secp256k1Group>> = Vec::with_capacity(8);
        for u in &users {
            let vreq_ser0 = Scalar::random(&mut rng);
            let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
                &mut rng,
                Scalar::from_u64(100_000),
                vreq_ser0,
                true,
                &p1_ctx0,
            );
            let own_msg = input_attestation_digest(
                &coord0.params.digest(),
                &u.vtxo_id,
                u.prev_outpoint,
                u.amount_sat,
                12,
                0,
                u.cosigner_pk,
                &vreq,
                &[],
            );
            let own_sig = sign_bip340(&mut rng, u.owner_secret, &own_msg);
            let (vresp, _) = coord0
                .register_input(
                    &mut rng,
                    Phase1InputRegistration {
                        vtxo_id: u.vtxo_id,
                        prev_outpoint: u.prev_outpoint,
                        amount_sat: u.amount_sat,
                        input_exit_delta: 12,
                        remaining_blocks: 0,
                        owner_pk: u.owner_pk,
                        cosigner_pk: u.cosigner_pk,
                        ownership_sig: own_sig,
                        value_cred_req: vreq.clone(),
                        anti_dos_reqs: vec![],
                    },
                )
                .unwrap();
            let cred =
                user_verify_and_unblind(&coord0.gens, &val_pp0, &vreq, &vresp, &vst, &p1_ctx0)
                    .unwrap();
            creds0.push(cred);
        }

        // Phase 2 with compact Bulletproof51 (688 B) for all 8 users!
        for cred in &creds0 {
            let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2_ctx = coord0.phase2_context_for_output(out_pk, test_det_eph(out_pk));
            let chg_ser0 = Scalar::random(&mut rng);
            let (reissue, _) = prove_value_reissue_compact(
                &mut rng,
                &coord0.gens,
                &val_pp0,
                std::slice::from_ref(cred),
                &[(50_000, chg_ser0)],
                50_000,
                0,
                &p2_ctx,
            )
            .unwrap();
            assert_eq!(
                reissue.outputs[0]
                    .bulletproof
                    .as_ref()
                    .unwrap()
                    .to_bytes()
                    .len(),
                688
            );
            let (rcpt, _) = coord0
                .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
                .unwrap();
            assert!(rcpt.verify::<ShrincsHashSigner>(&coord0.params.asp_receipt_pk));
        }

        let proposal0 = coord0.build_proposal(&mut rng).unwrap();
        let n_nodes0 = proposal0.vtxo_tree.nodes.len();
        assert_eq!(n_nodes0, 3, "8 outputs -> 3 internal radix-4 tree nodes");

        // Honest 6 submit nonces across all 3 nodes; 2 Sybil users stall (withhold Phase-3 nonces)!
        let mut node_nonces0: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> =
            vec![BTreeMap::new(); n_nodes0];
        for u in &mut users {
            if !u.is_sybil {
                for node_map in &mut node_nonces0 {
                    let (_nid, pub_n) = u.nonce_wal.allocate_fresh_durable(&mut rng).unwrap();
                    node_map.insert(u.vtxo_id, pub_n);
                }
            }
        }

        let expected_culprits: HashSet<[u8; 32]> = users
            .iter()
            .filter(|u| u.is_sybil)
            .map(|u| u.vtxo_id)
            .collect();
        let (blamed_vec, _) = coord0
            .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &proposal0, &node_nonces0)
            .expect_err("2 missing Sybil signers MUST fail ASP-last nonce lock with exact blame!");
        let blamed: HashSet<[u8; 32]> = blamed_vec.iter().copied().collect();
        assert_eq!(
            blamed, expected_culprits,
            "ASP MUST attribute the EXACT 2 Sybil tree-stallers before revealing ASP nonces!"
        );
        for vid in &blamed_vec {
            coord0.banned_vtxos.insert(*vid);
        }
        assert_eq!(coord0.banned_vtxos, expected_culprits);

        // ---- Attempt 1: Blame Round (`attempt_seq = 1`) banning the 2 Sybil culprits ----
        let signer1 = ShrincsHashSigner::from_seed(rng.rand32());
        let mut coord1 = WsArkCoordinator::<Secp256k1Group, ShrincsHashSigner>::new(
            &mut rng,
            round_id,
            1,
            50,
            1_000,
            950_000,
            6,
            LockMode::PtlcAdaptor,
            asp_sec,
            signer1,
            coord0.banned_vtxos.clone(),
        );
        let p1_ctx1 = coord1.phase1_context();
        let val_pp1 = coord1.params.kvac_params;

        let mut honest_indices = Vec::new();
        let mut honest_creds = Vec::new();
        for (idx, u) in users.iter().enumerate() {
            let vreq_ser1 = Scalar::random(&mut rng);
            let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
                &mut rng,
                Scalar::from_u64(100_000),
                vreq_ser1,
                true,
                &p1_ctx1,
            );
            let own_msg = input_attestation_digest(
                &coord1.params.digest(),
                &u.vtxo_id,
                u.prev_outpoint,
                u.amount_sat,
                12,
                0,
                u.cosigner_pk,
                &vreq,
                &[],
            );
            let own_sig = sign_bip340(&mut rng, u.owner_secret, &own_msg);
            let reg = Phase1InputRegistration {
                vtxo_id: u.vtxo_id,
                prev_outpoint: u.prev_outpoint,
                amount_sat: u.amount_sat,
                input_exit_delta: 12,
                remaining_blocks: 0,
                owner_pk: u.owner_pk,
                cosigner_pk: u.cosigner_pk,
                ownership_sig: own_sig,
                value_cred_req: vreq.clone(),
                anti_dos_reqs: vec![],
            };
            if u.is_sybil {
                // Banned Sybil MUST be rejected at Phase 1!
                assert!(coord1.register_input(&mut rng, reg).is_err());
            } else {
                let (vresp, _) = coord1.register_input(&mut rng, reg).unwrap();
                let cred =
                    user_verify_and_unblind(&coord1.gens, &val_pp1, &vreq, &vresp, &vst, &p1_ctx1)
                        .unwrap();
                honest_indices.push(idx);
                honest_creds.push(cred);
            }
        }
        assert_eq!(honest_indices.len(), 6);

        // Phase 2 for 6 honest users with compact Bulletproof51 (688 B) + hidden change redemption
        let mut honest_output_pks = Vec::new();
        for cred in &honest_creds {
            let out_pk1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2_ctx1 = coord1.phase2_context_for_output(out_pk1, test_det_eph(out_pk1));
            let chg_ser1 = Scalar::random(&mut rng);
            let (reissue1, chg_states) = prove_value_reissue_compact(
                &mut rng,
                &coord1.gens,
                &val_pp1,
                std::slice::from_ref(cred),
                &[(50_000, chg_ser1)],
                50_000,
                0,
                &p2_ctx1,
            )
            .unwrap();
            assert_eq!(
                reissue1.outputs[0]
                    .bulletproof
                    .as_ref()
                    .unwrap()
                    .to_bytes()
                    .len(),
                688
            );
            let (rcpt1, chg_resps) = coord1
                .register_anonymous_output(&mut rng, &reissue1, out_pk1, test_det_eph(out_pk1))
                .unwrap();
            assert!(rcpt1.verify::<ShrincsHashSigner>(&coord1.params.asp_receipt_pk));
            honest_output_pks.push(out_pk1);

            // Redeem hidden 50,000 sat change output
            let chg_cred = user_verify_and_unblind(
                &coord1.gens,
                &val_pp1,
                &reissue1.outputs[0].issue_req,
                &chg_resps[0],
                &chg_states[0],
                &p2_ctx1,
            )
            .unwrap();
            let out_pk2 = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2_ctx2 = coord1.phase2_context_for_output(out_pk2, test_det_eph(out_pk2));
            let (reissue2, _) = prove_value_reissue_compact(
                &mut rng,
                &coord1.gens,
                &val_pp1,
                &[chg_cred],
                &[],
                50_000,
                0,
                &p2_ctx2,
            )
            .unwrap();
            let (rcpt2, _) = coord1
                .register_anonymous_output(&mut rng, &reissue2, out_pk2, test_det_eph(out_pk2))
                .unwrap();
            assert!(rcpt2.verify::<ShrincsHashSigner>(&coord1.params.asp_receipt_pk));
            honest_output_pks.push(out_pk2);
        }

        let proposal1 = coord1.build_proposal(&mut rng).unwrap();
        let n_nodes1 = proposal1.vtxo_tree.nodes.len();
        assert_eq!(n_nodes1, 4, "12 outputs -> 4 internal radix-4 tree nodes");

        let mut user_node_nonces1: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> =
            vec![BTreeMap::new(); n_nodes1];
        let mut nids1: HashMap<[u8; 32], Vec<u64>> = HashMap::new();
        for &idx in &honest_indices {
            let u = &mut users[idx];
            let mut my_nids = Vec::with_capacity(n_nodes1);
            for node_map in &mut user_node_nonces1 {
                let (nid, pub_n) = u.nonce_wal.allocate_fresh_durable(&mut rng).unwrap();
                node_map.insert(u.vtxo_id, pub_n);
                my_nids.push(nid);
            }
            nids1.insert(u.vtxo_id, my_nids);
        }
        let (_asp_pub_n1, agg_n1) = coord1
            .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &proposal1, &user_node_nonces1)
            .expect("ASP-last multi-node nonce lock must succeed for all 4 tree nodes");

        let mut user_node_partials1: Vec<BTreeMap<[u8; 32], Scalar>> =
            vec![BTreeMap::new(); n_nodes1];
        for &idx in &honest_indices {
            let u = &mut users[idx];
            let my_partials = u
                .nonce_wal
                .sign_tree_partials_durable(
                    &nids1[&u.vtxo_id],
                    u.cosigner_secret,
                    u.cosigner_pk,
                    &proposal1,
                    &agg_n1,
                )
                .unwrap();
            for (k, p) in my_partials.into_iter().enumerate() {
                user_node_partials1[k].insert(u.vtxo_id, p);
            }
        }
        let signed_tree1 = match coord1.finalize_tree_signing(&mut rng, &proposal1, &user_node_partials1) {
            TreeSigningOutcome::TreeSigned(st) => st,
            TreeSigningOutcome::BlameAbort { reason, .. } => {
                panic!("Multi-node radix-4 tree signing failed unexpectedly: {reason}");
            }
        };
        verify_proposal_and_signed_tree::<ShrincsHashSigner>(
            &coord1.params.asp_receipt_pk,
            coord1.asp_l1_pk,
            coord1.params.vtxo_exit_delta,
            coord1.params.expiry_height,
            Some(users[honest_indices[0]].cosigner_pk),
            &proposal1,
            &signed_tree1,
        )
        .expect("Every node of the 12-output 4-node radix-4 tree MUST verify before forfeits!");

        let asp_xonly = XOnlyPublicKey::from_slice(&coord1.asp_l1_xonly).unwrap();
        let mut user_forfeits1 = HashMap::new();
        for &idx in &honest_indices {
            let u = &mut users[idx];
            let (vtxo_txout, _, tap_tweak) =
                pubkey_vtxo_txout(u.owner_pk, coord1.asp_l1_pk, 12, u.amount_sat);
            let conn = proposal1.connector_outpoints[&u.vtxo_id];
            let (ff_tx, ff_sh) = build_connector_forfeit_tx(
                u.prev_outpoint,
                u.amount_sat,
                vtxo_txout.script_pubkey,
                conn,
                asp_xonly,
            );
            let (ff_sig, _) =
                sign_forfeit_musig2_pair(&mut rng, u.owner_secret, asp_sec, tap_tweak, &ff_sh);
            user_forfeits1.insert(u.vtxo_id, (ff_tx, ff_sig));
        }

        let outcome1 = coord1.submit_forfeits_and_broadcast(&mut rng, &proposal1, &user_forfeits1);
        match outcome1 {
            Phase3Outcome::BroadcastReady {
                tx_round,
                vtxo_tree_root_sig,
                vtxo_tree_root_xonly,
                signed_forfeits,
                unredeemed_dust_burn_sat,
            } => {
                assert_eq!(unredeemed_dust_burn_sat, 0);
                assert_eq!(tx_round.version, bitcoin::transaction::Version(3));
                assert_eq!(signed_forfeits.len(), 6);
                assert!(verify_bip340_with_libsecp256k1(
                    &vtxo_tree_root_xonly,
                    &proposal1.vtxo_tree_root_sighash,
                    &vtxo_tree_root_sig
                ));
            }
            Phase3Outcome::BlameAbort { reason, .. }
            | Phase3Outcome::NonceCancellationRetry { reason, .. } => {
                panic!("Honest 6-user blame round MUST finalize cleanly: {reason}");
            }
        }

        // ---- Pre-broadcast InteractiveConnectorForfeitGate (1-output ConnectorChain root, 6/6 gating) ----
        let _ = honest_output_pks.len();
        let honest_vtxo_ids: Vec<[u8; 32]> =
            honest_indices.iter().map(|&i| users[i].vtxo_id).collect();
        let conn_root = OutPoint::new(Txid::from_byte_array(rng.rand32()), 1);
        let mut gate = InteractiveConnectorForfeitGate::new(
            round_id,
            conn_root,
            honest_vtxo_ids.clone(),
        )
        .unwrap();

        // Unknown VTXO ID rejected
        assert!(gate.submit_forfeit([0xEE; 32], rng.rand32(), true).is_err());

        // Forfeits 0..5 (5 of 6 honest inputs): pre-broadcast gate MUST abort blaming exact 6th holdout!
        for i in 0..5usize {
            gate.submit_forfeit(honest_vtxo_ids[i], rng.rand32(), true)
                .unwrap();
            assert_eq!(gate.verified_count(), i + 1);
            // Duplicate forfeit MUST be rejected!
            assert!(
                gate.submit_forfeit(honest_vtxo_ids[i], rng.rand32(), true)
                    .is_err(),
                "InteractiveConnectorForfeitGate MUST reject duplicate forfeit for input #{i}!"
            );
            // Unknown Sybil input MUST be rejected!
            assert!(gate.submit_forfeit(users[2].vtxo_id, rng.rand32(), true).is_err());
            assert!(
                !gate.is_ready_to_broadcast(),
                "Broadcast MUST NOT be authorized with only {}/6 forfeits!",
                i + 1
            );
        }
        // Check exact 1-holdout pre-broadcast blame abort (0 hostage deadlock, 0 server theft!)
        match gate.finalize_pre_broadcast() {
            ConnectorGateOutcome::PreBroadcastBlameAbort {
                culprit_vtxo_ids, ..
            } => {
                assert_eq!(culprit_vtxo_ids, vec![honest_vtxo_ids[5]]);
            }
            ConnectorGateOutcome::BroadcastAuthorized { .. } => {
                panic!("5/6 forfeits MUST trigger PreBroadcastBlameAbort!");
            }
        }
        // Invalid sig for 6th input rejected, then valid 6th forfeit authorizes L1 broadcast!
        assert!(gate
            .submit_forfeit(honest_vtxo_ids[5], rng.rand32(), false)
            .is_err());
        gate.submit_forfeit(honest_vtxo_ids[5], rng.rand32(), true)
            .unwrap();
        assert!(gate.is_ready_to_broadcast());
        assert_eq!(
            gate.finalize_pre_broadcast(),
            ConnectorGateOutcome::BroadcastAuthorized {
                round_id,
                connector_chain_root: conn_root,
                forfeited_count: 6,
            }
        );
        println!(
            "[CHAOS 2D | Blame Round + InteractiveConnectorForfeitGate] 8-user -> 2 Sybils blamed & banned -> 6-user Bulletproof51 (688 B) Blame Round (attempt=1) libsecp256k1 verified -> Pre-Broadcast ConnectorChain 6/6 authorized!"
        );
    }
}

// ============================================================================
// TEST 3: Full Wire-Boundary E2E 4-User WS-Ark Round (Compact Bulletproof51)
// ============================================================================

fn wire_hop<T: CanonicalWire>(msg: &T, byte_counter: &mut usize) -> T {
    let bytes = msg.to_wire_bytes();
    *byte_counter += bytes.len();
    let decoded = T::from_wire_bytes(&bytes).expect("canonical wire decode across boundary");
    assert_eq!(
        decoded.to_wire_bytes(),
        bytes,
        "wire re-encoding must be byte-exact canonical"
    );
    decoded
}

#[test]
fn test_full_wire_boundary_e2e_round_compact_bulletproof51() {
    let mut rng = FuzzPrng::from_label("test3-full-wire-boundary-bp51-v1");
    let num_users = 4usize;

    let asp_l1_secret = Scalar::random(&mut rng);
    let bip340_signer = Bip340SchnorrSigner::random(&mut rng);
    let mut coord = WsArkCoordinator::<Secp256k1Group, Bip340SchnorrSigner>::new(
        &mut rng,
        2026,
        0,
        300,
        1_000, // 1,000 sat fee per input
        960_000,
        num_users,
        LockMode::PtlcAdaptor,
        asp_l1_secret,
        bip340_signer,
        HashSet::new(),
    );

    let mut bytes_round_params = 0usize;
    let mut bytes_phase1_reg = 0usize;
    let mut bytes_blind_resp = 0usize;
    let mut bytes_phase2_reissue_bp51 = 0usize;
    let mut bytes_phase2_reissue_aos51_equiv = 0usize;
    let mut bytes_anon_output_spec = 0usize;
    let mut bytes_receipts = 0usize;
    let mut bytes_musig2_nonces = 0usize;
    let mut bytes_antidos_arm = 0usize;
    let mut bytes_fraud_proof = 0usize;

    // ------------------------------------------------------------------------
    // Phase 0: ASP broadcasts signed `RoundParams` (committing BOTH kvac_params & antidos_kvac_params!)
    // ------------------------------------------------------------------------
    let mut client_params_list = Vec::with_capacity(num_users);
    for _ in 0..num_users {
        let client_rp: RoundParams<Secp256k1Group> = wire_hop(&coord.params, &mut bytes_round_params);
        assert!(client_rp.verify_asp_sig::<Bip340SchnorrSigner>());
        client_params_list.push(client_rp);
    }
    let ad_pp_wire = client_params_list[0].antidos_kvac_params;

    struct WireUser {
        vtxo_id: [u8; 32],
        prev_outpoint: OutPoint,
        amount_sat: u64,
        owner_secret: Scalar,
        owner_pk: Point,
        cosigner_secret: Scalar,
        cosigner_pk: Point,
        nonce_store: CrashSafeNonceStore,
        tree_nonce_id: u64,
        tree_pub_nonce: MuSig2PubNonce,
        val_cred: Credential<Secp256k1Group>,
        antidos_cred: Credential<Secp256k1Group>,
        receipts: Vec<OutputInclusionReceipt>,
    }

    let p1_ctx = coord.phase1_context();
    let ad_ctx = coord.antidos_context();

    // ------------------------------------------------------------------------
    // Phase 1: Every `Phase1InputRegistration` & `BlindIssueResponse` crosses wire!
    // ------------------------------------------------------------------------
    let mut users = Vec::with_capacity(num_users);
    for u_idx in 0..num_users {
        let client_rp = &client_params_list[u_idx];
        let owner_secret = Scalar::random(&mut rng);
        let owner_pk = Point::GENERATOR.smul(owner_secret);
        let cosigner_secret = Scalar::random(&mut rng);
        let cosigner_pk = Point::GENERATOR.smul(cosigner_secret);
        let vtxo_id = rng.rand32();
        let prev_outpoint = OutPoint::new(Txid::from_byte_array(vtxo_id), 0);
        let amount_sat = 101_000u64; // net = 100,000 sat

        let val_ser = Scalar::random(&mut rng);
        let (val_req, val_st) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(100_000),
            val_ser,
            true,
            &p1_ctx,
        );
        let ad_ser = Scalar::random(&mut rng);
        let (ad_req, ad_st) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(client_rp.epoch),
            ad_ser,
            true,
            &ad_ctx,
        );
        let anti_dos_reqs = vec![ad_req.clone()];
        let own_msg = input_attestation_digest(
            &client_rp.digest(),
            &vtxo_id,
            prev_outpoint,
            amount_sat,
            12,
            0,
            cosigner_pk,
            &val_req,
            &anti_dos_reqs,
        );
        let ownership_sig = sign_bip340(&mut rng, owner_secret, &own_msg);

        let reg_local = Phase1InputRegistration {
            vtxo_id,
            prev_outpoint,
            amount_sat,
            input_exit_delta: 12,
            remaining_blocks: 0,
            owner_pk,
            cosigner_pk,
            ownership_sig,
            value_cred_req: val_req.clone(),
            anti_dos_reqs,
        };
        // Client -> ASP over wire
        let reg_recv = wire_hop(&reg_local, &mut bytes_phase1_reg);
        let (val_resp_srv, ad_resps_srv) = coord.register_input(&mut rng, reg_recv).unwrap();

        // ASP -> Client over wire
        let val_resp_cli: BlindIssueResponse<Secp256k1Group> =
            wire_hop(&val_resp_srv, &mut bytes_blind_resp);
        let ad_resp_cli: BlindIssueResponse<Secp256k1Group> =
            wire_hop(&ad_resps_srv[0], &mut bytes_blind_resp);

        let val_cred = user_verify_and_unblind(
            &coord.gens,
            &client_rp.kvac_params,
            &val_req,
            &val_resp_cli,
            &val_st,
            &p1_ctx,
        )
        .unwrap();
        let antidos_cred = user_verify_and_unblind(
            &coord.gens,
            &ad_pp_wire,
            &ad_req,
            &ad_resp_cli,
            &ad_st,
            &ad_ctx,
        )
        .unwrap();

        let mut nonce_store = CrashSafeNonceStore::new();
        let (tree_nonce_id, tree_pub_nonce) = nonce_store.allocate_fresh(&mut rng);

        users.push(WireUser {
            vtxo_id,
            prev_outpoint,
            amount_sat,
            owner_secret,
            owner_pk,
            cosigner_secret,
            cosigner_pk,
            nonce_store,
            tree_nonce_id,
            tree_pub_nonce,
            val_cred,
            antidos_cred,
            receipts: Vec::new(),
        });
    }

    // ------------------------------------------------------------------------
    // Phase 2: Compact Bulletproof51 `ValueReissueProof` + `AnonOutputSpec` +
    //          `OutputInclusionReceipt` + change `BlindIssueResponse` ALL over wire!
    // ------------------------------------------------------------------------
    let mut single_bp51_reissue_wire_len = 0usize;
    let mut single_aos51_reissue_wire_len = 0usize;

    for (u_idx, u) in users.iter_mut().enumerate() {
        let client_rp = &client_params_list[u_idx];
        let out_pk1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let out_spec1_local = AnonOutputSpec {
            output_pubkey: out_pk1,
            amount_sat: 50_000,
            ephemeral_pk: test_det_eph(out_pk1),
        };
        let p2_ctx1 = coord.phase2_context_for_output(out_pk1, test_det_eph(out_pk1));
        let chg_ser = Scalar::random(&mut rng);

        // Compact Bulletproof51 split: 100k -> 50k public + 50k hidden change
        let (reissue1_bp_local, chg_states) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &client_rp.kvac_params,
            std::slice::from_ref(&u.val_cred),
            &[(50_000, chg_ser)],
            50_000,
            0,
            &p2_ctx1,
        )
        .unwrap();
        assert_eq!(
            reissue1_bp_local.outputs[0]
                .bulletproof
                .as_ref()
                .unwrap()
                .to_bytes()
                .len(),
            688
        );

        // Compute apples-to-apples legacy AOS51 wire length for comparison!
        let (reissue1_aos_cmp, _) = prove_value_reissue(
            &mut rng,
            &coord.gens,
            &client_rp.kvac_params,
            std::slice::from_ref(&u.val_cred),
            &[(50_000, chg_ser)],
            50_000,
            0,
            &p2_ctx1,
        )
        .unwrap();
        let aos_len = reissue1_aos_cmp.to_wire_bytes().len();
        let bp_len = reissue1_bp_local.to_wire_bytes().len();
        assert!(
            bp_len < aos_len,
            "Compact Bulletproof51 Phase-2 wire payload ({bp_len} B) MUST be much smaller than AOS51 ({aos_len} B)!"
        );
        bytes_phase2_reissue_aos51_equiv += aos_len;
        if u_idx == 0 {
            single_bp51_reissue_wire_len = bp_len;
            single_aos51_reissue_wire_len = aos_len;
        }

        // Client -> ASP over wire
        let reissue1_recv: ValueReissueProof<Secp256k1Group> =
            wire_hop(&reissue1_bp_local, &mut bytes_phase2_reissue_bp51);
        let out_spec1_recv: AnonOutputSpec =
            wire_hop(&out_spec1_local, &mut bytes_anon_output_spec);
        assert_eq!(reissue1_recv.public_out_sats, out_spec1_recv.amount_sat);

        let (rcpt1_srv, chg_resps_srv) = coord
            .register_anonymous_output(&mut rng, &reissue1_recv, out_spec1_recv.output_pubkey, out_spec1_recv.ephemeral_pk)
            .unwrap();

        // ASP -> Client over wire
        let rcpt1_cli: OutputInclusionReceipt = wire_hop(&rcpt1_srv, &mut bytes_receipts);
        let chg_resp_cli: BlindIssueResponse<Secp256k1Group> =
            wire_hop(&chg_resps_srv[0], &mut bytes_blind_resp);
        assert!(rcpt1_cli.verify::<Bip340SchnorrSigner>(&client_rp.asp_receipt_pk));
        u.receipts.push(rcpt1_cli);

        // Unblind hidden 50k change credential and redeem over 2nd anonymous wire hop!
        let chg_cred = user_verify_and_unblind(
            &coord.gens,
            &client_rp.kvac_params,
            &reissue1_bp_local.outputs[0].issue_req,
            &chg_resp_cli,
            &chg_states[0],
            &p2_ctx1,
        )
        .unwrap();
        let out_pk2 = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let out_spec2_local = AnonOutputSpec {
            output_pubkey: out_pk2,
            amount_sat: 50_000,
            ephemeral_pk: test_det_eph(out_pk2),
        };
        let p2_ctx2 = coord.phase2_context_for_output(out_pk2, test_det_eph(out_pk2));
        let (reissue2_local, _) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &client_rp.kvac_params,
            &[chg_cred],
            &[],
            50_000,
            0,
            &p2_ctx2,
        )
        .unwrap();
        let r2_len = reissue2_local.to_wire_bytes().len();
        bytes_phase2_reissue_aos51_equiv += r2_len;

        let reissue2_recv = wire_hop(&reissue2_local, &mut bytes_phase2_reissue_bp51);
        let out_spec2_recv = wire_hop(&out_spec2_local, &mut bytes_anon_output_spec);
        let (rcpt2_srv, _) = coord
            .register_anonymous_output(&mut rng, &reissue2_recv, out_spec2_recv.output_pubkey, out_spec2_recv.ephemeral_pk)
            .unwrap();
        let rcpt2_cli = wire_hop(&rcpt2_srv, &mut bytes_receipts);
        assert!(rcpt2_cli.verify::<Bip340SchnorrSigner>(&client_rp.asp_receipt_pk));
        u.receipts.push(rcpt2_cli);
    }

    // ------------------------------------------------------------------------
    // Phase 3: Every `MuSig2PubNonce` crosses wire -> finalize TRUC v3 & libsecp256k1!
    // ------------------------------------------------------------------------
    let proposal = coord.build_proposal(&mut rng).unwrap();
    assert_eq!(proposal.outputs.len(), num_users * 2);
    let n_nodes = proposal.vtxo_tree.nodes.len();
    assert_eq!(n_nodes, 3, "8 outputs -> 3 internal radix-4 tree nodes");
    for u in &users {
        for r in &u.receipts {
            assert!(proposal.outputs.contains(&r.output));
        }
    }

    // Every client sends its per-node `MuSig2PubNonce` over wire -> ASP locks all user nonces
    // and broadcasts its per-node `MuSig2PubNonce` over wire!
    let mut user_node_nonces: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> =
        vec![BTreeMap::new(); n_nodes];
    let mut user_node_nids: HashMap<[u8; 32], Vec<u64>> = HashMap::new();
    for u in &mut users {
        let mut nids = Vec::with_capacity(n_nodes);
        nids.push(u.tree_nonce_id);
        let pn0_wire = wire_hop(&u.tree_pub_nonce, &mut bytes_musig2_nonces);
        user_node_nonces[0].insert(u.vtxo_id, pn0_wire);
        for node_map in user_node_nonces.iter_mut().skip(1) {
            let (nid, pn) = u.nonce_store.allocate_fresh(&mut rng);
            let pn_wire = wire_hop(&pn, &mut bytes_musig2_nonces);
            node_map.insert(u.vtxo_id, pn_wire);
            nids.push(nid);
        }
        user_node_nids.insert(u.vtxo_id, nids);
    }
    let (asp_pub_nonces_local, agg_tree_nonces) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &proposal, &user_node_nonces)
        .expect("ASP-last multi-node nonce lock must succeed");
    for asp_pn in &asp_pub_nonces_local {
        let _ = wire_hop(asp_pn, &mut bytes_musig2_nonces);
    }

    let mut user_node_partials: Vec<BTreeMap<[u8; 32], Scalar>> = vec![BTreeMap::new(); n_nodes];
    for u in &mut users {
        let partials = client_sign_tree_partials(
            &mut u.nonce_store,
            &user_node_nids[&u.vtxo_id],
            u.cosigner_secret,
            u.cosigner_pk,
            &proposal,
            &agg_tree_nonces,
        )
        .unwrap();
        for (k, p) in partials.into_iter().enumerate() {
            user_node_partials[k].insert(u.vtxo_id, p);
        }
    }
    let signed_tree = match coord.finalize_tree_signing(&mut rng, &proposal, &user_node_partials) {
        TreeSigningOutcome::TreeSigned(st) => st,
        TreeSigningOutcome::BlameAbort { reason, .. } => {
            panic!("4-user wire-boundary multi-node tree signing failed: {reason}");
        }
    };
    verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &client_params_list[0].asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].cosigner_pk),
        &proposal,
        &signed_tree,
    )
    .expect("Every node of the wire-boundary signed radix-4 tree MUST verify before forfeits!");

    let asp_xonly = XOnlyPublicKey::from_slice(&coord.asp_l1_xonly).unwrap();
    let mut user_forfeits = HashMap::new();
    for u in &mut users {
        let (vtxo_txout, _, tap_tweak) =
            pubkey_vtxo_txout(u.owner_pk, coord.asp_l1_pk, 12, u.amount_sat);
        let conn = proposal.connector_outpoints[&u.vtxo_id];
        let (ff_tx, ff_sh) = build_connector_forfeit_tx(
            u.prev_outpoint,
            u.amount_sat,
            vtxo_txout.script_pubkey,
            conn,
            asp_xonly,
        );
        let (ff_sig, _) =
            sign_forfeit_musig2_pair(&mut rng, u.owner_secret, asp_l1_secret, tap_tweak, &ff_sh);
        user_forfeits.insert(u.vtxo_id, (ff_tx, ff_sig));
    }

    let outcome = coord.submit_forfeits_and_broadcast(&mut rng, &proposal, &user_forfeits);
    match outcome {
        Phase3Outcome::BroadcastReady {
            tx_round,
            vtxo_tree_root_sig,
            vtxo_tree_root_xonly,
            signed_forfeits,
            unredeemed_dust_burn_sat,
        } => {
            assert_eq!(unredeemed_dust_burn_sat, 0);
            // Verify TRUC v3 Bitcoin transactions & libsecp256k1 MuSig2 signatures!
            assert_eq!(tx_round.version, bitcoin::transaction::Version(3));
            assert_eq!(proposal.vtxo_tree_root_tx.version, bitcoin::transaction::Version(3));
            assert_eq!(signed_forfeits.len(), num_users);
            assert!(
                verify_bip340_with_libsecp256k1(
                    &vtxo_tree_root_xonly,
                    &proposal.vtxo_tree_root_sighash,
                    &vtxo_tree_root_sig
                ),
                "Final N-of-N VTXO tree root MuSig2 signature MUST verify under libsecp256k1!"
            );

            // Independently re-verify every signed TRUC v3 connector forfeit tx under libsecp256k1!
            for (vid, ff_tx, ff_sig) in &signed_forfeits {
                assert_eq!(ff_tx.version, bitcoin::transaction::Version(3));
                assert_eq!(ff_tx.output[1].script_pubkey, p2a_fee_anchor_script());
                let u = users.iter().find(|u| &u.vtxo_id == vid).unwrap();
                let (vtxo_txout, _, _, expected_qx) =
                    pubkey_vtxo_txout_checked(u.owner_pk, coord.asp_l1_pk, 12, u.amount_sat)
                        .unwrap();
                let (_, sh) = build_connector_forfeit_tx(
                    u.prev_outpoint,
                    u.amount_sat,
                    vtxo_txout.script_pubkey,
                    proposal.connector_outpoints[vid],
                    asp_xonly,
                );
                assert!(
                    verify_bip340_with_libsecp256k1(&expected_qx, &sh, ff_sig),
                    "Connector forfeit MuSig2 signature MUST verify under libsecp256k1!"
                );
            }
        }
        Phase3Outcome::BlameAbort { reason, .. }
        | Phase3Outcome::NonceCancellationRetry { reason, .. } => {
            panic!("4-user wire-boundary round failed unexpectedly: {reason}");
        }
    }

    // Also exercise Anti-DoS ticket across wire (`BarkAntiDosArm`)
    let ad_pay_hash_wire = rng.rand32();
    let ad_pres = AntiDosPresentation::build(
        &mut rng,
        &coord.gens,
        &ad_pp_wire,
        &users[0].antidos_cred,
        300,
        ad_pay_hash_wire,
    );
    let arm_wire = wire_hop(
        &BarkAntiDosArm::<Secp256k1Group>::BlindedKvac(ad_pres),
        &mut bytes_antidos_arm,
    );
    let mut spent_ad = HashSet::new();
    match arm_wire {
        BarkAntiDosArm::BlindedKvac(p) => {
            p.verify(&coord.gens, &coord.kvac_antidos_sk, 300, &mut spent_ad)
                .expect("wire-decoded AntiDoS arm must verify");
        }
        BarkAntiDosArm::PqWhirStark(_) => panic!("unexpected variant"),
    }

    // ------------------------------------------------------------------------
    // EquivocationFraudProof across wire boundary (simulated ASP omission)
    // ------------------------------------------------------------------------
    let omitted_outputs: Vec<AnonOutputSpec> = proposal
        .outputs
        .iter()
        .filter(|o| *o != &users[0].receipts[0].output)
        .cloned()
        .collect();
    let prop_tx_round_txid = proposal.tx_round.compute_txid();
    let prop_tree_root_txid = proposal.vtxo_tree.root_tx.compute_txid();
    let bad_prop_digest = proposal_digest(
        2026,
        0,
        prop_tx_round_txid,
        prop_tree_root_txid,
        &omitted_outputs,
    );
    let bad_prop_sig = coord.receipt_signer.sign_digest(&mut rng, &bad_prop_digest);
    let fraud_local = EquivocationFraudProof {
        receipt: users[0].receipts[0].clone(),
        proposal_round_id: 2026,
        proposal_attempt_seq: 0,
        proposal_tx_round_txid: prop_tx_round_txid,
        proposal_vtxo_tree_root_txid: prop_tree_root_txid,
        proposal_outputs: omitted_outputs,
        proposal_asp_sig: bad_prop_sig,
    };
    let fraud_wire = wire_hop(&fraud_local, &mut bytes_fraud_proof);
    assert!(
        fraud_wire.verify::<Bip340SchnorrSigner>(&client_params_list[0].asp_receipt_pk),
        "Wire-decoded EquivocationFraudProof MUST publicly verify!"
    );

    let total_compact_round_bytes = bytes_round_params
        + bytes_phase1_reg
        + bytes_blind_resp
        + bytes_phase2_reissue_bp51
        + bytes_anon_output_spec
        + bytes_receipts
        + bytes_musig2_nonces;
    let total_aos51_round_bytes =
        total_compact_round_bytes - bytes_phase2_reissue_bp51 + bytes_phase2_reissue_aos51_equiv;
    let phase2_savings_ratio =
        (single_aos51_reissue_wire_len as f64) / (single_bp51_reissue_wire_len as f64);

    println!(
        "[WIRE-BOUNDARY E2E | 4-User WS-Ark Compact Bulletproof51]\n  \
         RoundParams(+ad_pp): {} B | Phase1Reg(x4): {} B | BlindIssueResp(x12): {} B\n  \
         Phase2 ValueReissueProof (1-in/1-chg split): BP51={} B vs AOS51={} B ({:.2}x smaller!)\n  \
         Phase2 Total (8 anon outputs): BP51={} B vs AOS51={} B | AnonOutputSpec(x8): {} B | Receipts(x8): {} B\n  \
         Phase3 MuSig2PubNonce(x5): {} B | BarkAntiDosArm: {} B | EquivocationFraudProof: {} B\n  \
         TOTAL 4-User Round Wire Traffic: BP51={} B vs AOS51={} B (saved {} B) — TRUC v3 & libsecp256k1 VERIFIED!",
        bytes_round_params,
        bytes_phase1_reg,
        bytes_blind_resp,
        single_bp51_reissue_wire_len,
        single_aos51_reissue_wire_len,
        phase2_savings_ratio,
        bytes_phase2_reissue_bp51,
        bytes_phase2_reissue_aos51_equiv,
        bytes_anon_output_spec,
        bytes_receipts,
        bytes_musig2_nonces,
        bytes_antidos_arm,
        bytes_fraud_proof,
        total_compact_round_bytes,
        total_aos51_round_bytes,
        total_aos51_round_bytes - total_compact_round_bytes
    );
}
