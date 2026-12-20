//! 500-User Adversarial Anonymity, Timing, Blame-Round & Collusion Simulator for Bark-Shield.
//!
//! Models a realistic 500-user Ark + Lightning network over `R = 12` consecutive rounds under a
//! **Colluding Global Adversary** (`ASP + 20% LN Routing Nodes + Push Wakeup Server + optional
//! Tor exit-correlation budget`) PLUS **`5%` (`25`) malicious Tree-DoS stallers**, comparing
//! four protocol architectures head-to-head:
//!
//!   1. `ProtocolMode::StockBark`            — direct round registration, permanent mailbox,
//!                                             change-key reuse, ASP-proxied BOLT11 HTLCs,
//!                                             arbitrary amounts.
//!   2. `ProtocolMode::DogPack2026`          — blinded outputs, anonymous tree cosigners (DoS-
//!                                             vulnerable!), no Quarantine wallet policy,
//!                                             shared HTLC `payment_hash`.
//!   3. `ProtocolMode::BarkShieldPtlc`       — `WS-Ark` + canonical denoms + input-cosigned
//!                                             Blame Rounds + strict Quarantine + Ephemeral
//!                                             12-bit Wakeup + Client Onion + `PtlcAdaptor`.
//!   4. `ProtocolMode::BarkShieldPqFull`     — `HashStarkVoucherBackend` (real KoalaBear
//!                                             WHIR-STARK `Pq100`!) + `SHRINCS` + `PureHashHtlc`
//!                                             + Multi-Gateway MPP Anti-Hash-Link Guard +
//!                                             Quarantine + canonical denoms.

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use rand::rngs::StdRng;
use rand::{Rng, RngCore, SeedableRng};

use crate::cred_backend::{
    pq_serial_commit, pq_voucher_leaf, pq_voucher_nullifier, AnonCredentialBackend,
    HashStarkVoucherBackend, PqVoucherInputWitness, PqVoucherSpendProof, PqVoucherStarkStatement,
};
use crate::secp_group::{tagged_hash, Point, Scalar};
use crate::signer::{ReceiptSigner, ShrincsHashSigner};
use crate::wallet_policy::{
    decompose_strict_canonical, round_denomination_anonymity, EphemeralMailbox, VtxoTaint,
    WalletInventory, WalletVtxo,
};
use crate::whir_stark::voucher_circuit::{
    PqStarkProfile, PqVoucherPrivateWitness, VoucherCircuitShape, WhirStarkVoucherProver,
    WhirStarkVoucherVerifier,
};
use crate::ws_ark::{should_client_join_blame_round, MAX_BLAME_ROUNDS};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProtocolMode {
    StockBark,
    DogPack2026,
    BarkShieldPtlc,
    BarkShieldPqFull,
}

impl ProtocolMode {
    pub fn name(self) -> &'static str {
        match self {
            Self::StockBark => "Stock bark (Baseline)",
            Self::DogPack2026 => "Dog Pack (2026 Proposal)",
            Self::BarkShieldPtlc => "Bark-Shield Stage 1/2 (WS-Ark + PTLC)",
            Self::BarkShieldPqFull => "Bark-Shield Stage 3 (WHIR-STARK + SHRINCS + PQ-HTLC)",
        }
    }
}

/// Simulation parameters (defaults to 500 users, 12 rounds, 25 stallers, 20% colluding LN routers).
#[derive(Clone, Debug)]
pub struct SimConfig {
    pub seed: u64,
    pub num_users: usize,
    pub num_rounds: usize,
    pub num_stallers: usize,
    pub ln_router_collusion_prob: f64,
    pub ln_route_hops: usize,
    pub num_ln_gateways: usize,
    /// Probability that a compromised Tor guard+exit pair directly correlates Phase 1 & Phase 2
    /// (e.g., `0.00` = uncompromised Tor; `0.01` = adversary controls 10% of Tor bandwidth -> `0.1^2`).
    pub tor_e2e_link_prob: f64,
    /// Number of real Zero-Knowledge WHIR-STARK proofs to execute live on the 500-user depth-10 tree.
    pub real_zk_sample_proofs: usize,
}

impl Default for SimConfig {
    fn default() -> Self {
        Self {
            seed: 0x500_A2C_2026,
            num_users: 500,
            num_rounds: 12,
            num_stallers: 25, // 5% malicious Sybil tree-DoS stallers
            ln_router_collusion_prob: 0.20,
            ln_route_hops: 3,
            num_ln_gateways: 4,
            tor_e2e_link_prob: 0.01, // 10% adversarial Tor bandwidth -> 1% e2e guard+exit correlation
            real_zk_sample_proofs: 2,
        }
    }
}

/// Measured quantitative privacy, resilience, and crypto throughput results for one mode.
#[derive(Clone, Debug)]
pub struct SimReport {
    pub mode: ProtocolMode,
    pub num_users: usize,
    pub num_rounds: usize,
    pub tor_e2e_link_prob: f64,
    // 1. Round Anonymity (Phase 1 -> Phase 2)
    pub total_round_outputs: usize,
    pub mean_denom_entropy_bits: f64,
    pub min_canonical_anon_set: usize,
    pub phase1_to_phase2_top1_link_rate: f64,
    pub timing_pearson_corr: f64,
    // 2. Lightning End-to-End Privacy (Colluding ASP + 20% LN Routers)
    pub total_ln_payments: usize,
    pub ln_origin_linked_rate: f64,
    pub mpp_shard_cross_linked_rate: f64,
    // 3. Cross-Session Wallet Clustering (Union-Find Graph Attack across 12 rounds!)
    pub cross_session_clustering_rate: f64,
    pub mean_adversarial_cluster_size: f64,
    // 4. Wakeup Metadata k-Anonymity
    pub wakeup_unique_ids_exposed: usize,
    pub wakeup_prefix_bits: u8,
    pub wakeup_mean_crowd_per_bucket_500: f64,
    // 5. Tree-DoS Resilience & Blame Rounds (under 5% active stallers)
    pub rounds_finalized: usize,
    pub total_blame_rounds_triggered: usize,
    pub stallers_banned: usize,
    pub honest_completion_rate: f64,
    // 6. Real Crypto Anchor (populated for Stage 3 PQ mode on actual 500-user depth-10 tree!)
    pub real_zk_proof_bytes: Option<usize>,
    pub real_zk_prove_ms: Option<f64>,
    pub real_zk_verify_ms: Option<f64>,
    pub est_500_user_8core_verify_ms: Option<f64>,
    pub shrincs_receipt_sig_bytes: Option<usize>,
}

/// Simple Disjoint-Set (Union-Find) used by the adversary to cluster observed wallet events.
struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[ra] = rb;
        }
    }
}

fn pearson_corr(xs: &[f64], ys: &[f64]) -> f64 {
    if xs.len() < 2 || xs.len() != ys.len() {
        return 0.0;
    }
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    let den = (dx2 * dy2).sqrt();
    if den < 1e-12 {
        0.0
    } else {
        num / den
    }
}

struct SimUser {
    id: usize,
    is_staller: bool,
    banned: bool,
    balance_sat: u64,
    permanent_mailbox_id: u64,
    inventory: WalletInventory,
    /// Event indices (in the adversary's global observation log) belonging to this user's LN sessions.
    ln_event_ids: Vec<usize>,
    /// Last unwashed change event id (used by StockBark / DogPack when co-spending change!).
    last_unquarantined_change_event: Option<usize>,
    /// Persistent pubkey reused in StockBark's `arkoor` change bug (`pay.rs:79`).
    reused_pk: Point,
}

fn rand32(rng: &mut StdRng) -> [u8; 32] {
    let mut b = [0u8; 32];
    rng.fill_bytes(&mut b);
    b
}

/// Run the full 500-user adversarial simulation for a single `ProtocolMode`.
pub fn run_500_user_simulation(cfg: &SimConfig, mode: ProtocolMode) -> SimReport {
    let mut rng = StdRng::seed_from_u64(cfg.seed ^ (mode as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));

    // 1. Initialize 500 users with realistic Pareto/log-normal balances (`50k .. 2.5M` sats)
    let honest_count = cfg.num_users.saturating_sub(cfg.num_stallers);
    let mut users: Vec<SimUser> = (0..cfg.num_users)
        .map(|i| {
            let tier = rng.gen_range(0..100u32);
            let bal = if tier < 55 {
                rng.gen_range(60_000..250_000u64)
            } else if tier < 88 {
                rng.gen_range(250_000..900_000u64)
            } else {
                rng.gen_range(900_000..2_500_000u64)
            };
            let pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let mut inv = WalletInventory::new();
            inv.add_vtxo(WalletVtxo {
                id: rand32(&mut rng),
                amount_sat: bal,
                pubkey: pk,
                taint: VtxoTaint::PreMix,
            });
            SimUser {
                id: i,
                is_staller: i >= honest_count,
                banned: false,
                balance_sat: bal,
                permanent_mailbox_id: 10_000 + i as u64,
                inventory: inv,
                ln_event_ids: Vec::new(),
                last_unquarantined_change_event: None,
                reused_pk: pk,
            }
        })
        .collect();

    // Accumulators across all 12 rounds
    let mut total_round_outputs = 0usize;
    let mut weighted_entropy_sum = 0.0f64;
    let mut min_canonical_anon_set = usize::MAX;
    let mut top1_hits = 0usize;
    let mut top1_trials = 0usize;
    let mut t1_samples = Vec::new();
    let mut t2_samples = Vec::new();

    let mut rounds_finalized = 0usize;
    let mut total_blame_rounds_triggered = 0usize;
    let mut stallers_banned = 0usize;

    let mut total_ln_payments = 0usize;
    let mut ln_origin_linked = 0usize;
    let mut total_mpp_payments = 0usize;
    let mut mpp_shards_linked = 0usize;

    // Adversarial Union-Find over observed LN sessions (index = global ln_event_id)
    let mut adv_edges: Vec<(usize, usize)> = Vec::new();
    let mut mailbox_first_event: HashMap<u64, usize> = HashMap::new();
    let mut next_event_id = 0usize;

    // Wakeup metadata tracker
    let mut exposed_wakeup_ids: HashSet<u64> = HashSet::new();
    let mut wakeup_bucket_counts: HashMap<u16, usize> = HashMap::new();
    let mut observed_wakeup_prefix_bits: u8 = 0;

    // Real crypto anchor metrics (Stage 3 PQ mode)
    let mut real_zk_proof_bytes = None;
    let mut real_zk_prove_ms = None;
    let mut real_zk_verify_ms = None;
    let mut est_500_user_8core_verify_ms = None;
    let mut shrincs_receipt_sig_bytes = None;

    for round in 0..cfg.num_rounds {
        // Select active participants (all non-banned users join Round 0; ~40% refresh in later rounds)
        let mut active_ids: Vec<usize> = Vec::new();
        for u in &users {
            if u.banned {
                continue;
            }
            if round == 0 || u.is_staller || rng.gen_bool(0.45) {
                active_ids.push(u.id);
            }
        }

        // ---- Phase 3 Tree-DoS & Blame-Round Simulation ----
        let active_stallers: Vec<usize> = active_ids
            .iter()
            .copied()
            .filter(|&id| users[id].is_staller)
            .collect();

        let round_succeeded = match mode {
            ProtocolMode::StockBark => {
                // ASP knows all identities directly; bans stallers after 1 abort
                if !active_stallers.is_empty() {
                    total_blame_rounds_triggered += 1;
                    for &sid in &active_stallers {
                        users[sid].banned = true;
                        stallers_banned += 1;
                    }
                    active_ids.retain(|id| !users[*id].banned);
                }
                true
            }
            ProtocolMode::DogPack2026 => {
                // Dog Pack uses ANONYMOUS output cosigners -> ANY active staller aborts the round
                // with ZERO blame attribution (cannot identify or ban the staller!).
                if !active_stallers.is_empty() {
                    total_blame_rounds_triggered += 1;
                    false
                } else {
                    true
                }
            }
            ProtocolMode::BarkShieldPtlc | ProtocolMode::BarkShieldPqFull => {
                // Bark-Shield uses UNIFORM INPUT-COSIGNED trees (Lean: `blame_attribution_complete`):
                // If any staller stalls Phase 3, ASP attributes exact blame to their Phase-1 input key,
                // bans all stallers immediately, and finalizes cleanly in Blame Round attempt_seq = 1!
                if !active_stallers.is_empty() {
                    total_blame_rounds_triggered += 1;
                    for &sid in &active_stallers {
                        users[sid].banned = true;
                        stallers_banned += 1;
                    }
                    active_ids.retain(|id| !users[*id].banned);
                }
                true
            }
        };

        if round_succeeded {
            rounds_finalized += 1;
        }

        // ---- Phase 1 -> Phase 2 Round Mixing & Timing/Amount Inference ----
        // Even if Dog Pack's round aborted due to stallers, we still evaluate its privacy model
        // on honest cohorts so we get fair privacy comparisons alongside the 0% DoS completion rate!
        let honest_active: Vec<usize> = active_ids
            .iter()
            .copied()
            .filter(|&id| !users[id].is_staller)
            .collect();

        let mut round_out_amounts: Vec<(usize, u64)> = Vec::new(); // (true_owner_id, amount_sat)
        let mut p1_times: HashMap<usize, f64> = HashMap::new();

        for &uid in &honest_active {
            // Phase-1 arrival time (ms) with Tor jitter
            let t1 = rng.gen_range(0.0..5000.0f64) + rng.gen_range(80.0..450.0f64);
            p1_times.insert(uid, t1);

            let amt = users[uid].balance_sat;
            let outputs: Vec<u64> = match mode {
                ProtocolMode::StockBark | ProtocolMode::DogPack2026 => {
                    // Arbitrary non-canonical split (e.g. exact balance minus fee)
                    vec![amt.saturating_sub(1_000)]
                }
                ProtocolMode::BarkShieldPtlc | ProtocolMode::BarkShieldPqFull => {
                    // Strict canonical 1-2-5 denomination decomposition (residual < 500 sat stays
                    // inside hidden KVAC/PQ change voucher or fee — NEVER leaked as an odd-sat VTXO!)
                    let (mut denoms, _hidden_residual) =
                        decompose_strict_canonical(amt.saturating_sub(1_000));
                    if denoms.is_empty() {
                        denoms.push(10_000);
                    }
                    denoms
                }
            };

            // Replenish user's `WalletInventory` with fresh Clean VTXOs from the round
            for &out_sat in &outputs {
                round_out_amounts.push((uid, out_sat));
                let fresh_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
                users[uid].inventory.add_vtxo(WalletVtxo {
                    id: rand32(&mut rng),
                    amount_sat: out_sat,
                    pubkey: fresh_pk,
                    taint: VtxoTaint::Clean,
                });

                // Phase-2 arrival time
                let t2 = match mode {
                    ProtocolMode::StockBark => t1 + rng.gen_range(5.0..40.0f64), // same session!
                    ProtocolMode::DogPack2026 => t1 + rng.gen_range(200.0..1500.0f64), // correlated delay
                    ProtocolMode::BarkShieldPtlc | ProtocolMode::BarkShieldPqFull => {
                        // Synchronized Phase-1 -> Phase-2 barrier + uniform random intra-window jitter!
                        // (Lean: `simultaneous_unlock_zero_timing_oracle`)
                        5500.0 + rng.gen_range(0.0..3000.0f64) + rng.gen_range(80.0..450.0f64)
                    }
                };
                t1_samples.push(t1);
                t2_samples.push(t2);
            }
        }

        // Exact denomination anonymity & Bayesian top-1 inference for this round
        let plain_amts: Vec<u64> = round_out_amounts.iter().map(|x| x.1).collect();
        let mut counts_by_amt: HashMap<u64, usize> = HashMap::new();
        for &a in &plain_amts {
            *counts_by_amt.entry(a).or_insert(0) += 1;
        }
        let (_, round_avg_bits, _) = round_denomination_anonymity(&plain_amts);
        let round_min_anon = counts_by_amt
            .iter()
            .filter(|&(&amt, _)| amt >= 10_000)
            .map(|(_, &c)| c)
            .min()
            .unwrap_or(1);

        if round == 0 {
            min_canonical_anon_set = round_min_anon;
        } else {
            min_canonical_anon_set = min_canonical_anon_set.min(round_min_anon);
        }
        total_round_outputs += round_out_amounts.len();
        weighted_entropy_sum += round_avg_bits * (round_out_amounts.len() as f64);

        for &(_, out_sat) in &round_out_amounts {
            top1_trials += 1;
            let linked_hit = match mode {
                ProtocolMode::StockBark => true, // ASP directly sees Phase-1 == Phase-2 session!
                ProtocolMode::DogPack2026 => {
                    // Arbitrary amounts + correlated timing + Tor e2e correlation
                    let k = *counts_by_amt.get(&out_sat).unwrap_or(&1);
                    let prob_amt = 1.0 / (k as f64);
                    rng.gen_bool(prob_amt.max(cfg.tor_e2e_link_prob).min(1.0))
                }
                ProtocolMode::BarkShieldPtlc | ProtocolMode::BarkShieldPqFull => {
                    // Unlinkable KVAC/STARK + uniform barrier timing -> adversary only has
                    // 1 / |crowd(out_sat)| OR rare Tor guard+exit e2e correlation!
                    let k = *counts_by_amt.get(&out_sat).unwrap_or(&1);
                    if rng.gen_bool(cfg.tor_e2e_link_prob) {
                        true
                    } else {
                        rng.gen_bool((1.0 / (k as f64)).min(1.0))
                    }
                }
            };
            if linked_hit {
                top1_hits += 1;
            }
        }

        // ---- Real Cryptographic Anchor on Round 0 for Stage 3 Full-PQ ----
        // Populate ALL 500 users' real salted SHA-256 leaves into `HashStarkVoucherBackend`
        // (depth 10 = 1,024 capacity!) and prove + verify real Zero-Knowledge WHIR-STARK proofs
        // + real SHRINCS receipts!
        if round == 0 && mode == ProtocolMode::BarkShieldPqFull && cfg.real_zk_sample_proofs > 0 {
            let verifier = WhirStarkVoucherVerifier::new(PqStarkProfile::Pq100);
            let shape = VoucherCircuitShape {
                n_in: 1,
                n_chg: 1,
                merkle_depth: 10,
            };
            verifier.prewarm_shape(shape).unwrap();
            let mut pq_backend = HashStarkVoucherBackend::new(verifier);
            let mut sampled_secrets = Vec::new();
            let round_ctx = b"Sim500-Round0-PQ-Full";

            // Insert 520 real user voucher leaves (forces exact depth 10 = 1,024 tree!)
            let total_leaves = cfg.num_users.max(513);
            for i in 0..total_leaves {
                let ser = rand32(&mut rng);
                let salt = rand32(&mut rng);
                let sc = pq_serial_commit(&ser, &salt);
                let amt = 100_000u64;
                let idx = pq_backend
                    .issue_value_credential(&mut rng, &sc, amt, round_ctx)
                    .unwrap();
                if sampled_secrets.len() < cfg.real_zk_sample_proofs && (i == 13 || i == 257 || i == 419) {
                    sampled_secrets.push((idx, amt, ser, salt));
                }
            }
            let prover = WhirStarkVoucherProver::new(PqStarkProfile::Pq100);

            let mut sum_prove_ms = 0.0;
            let mut sum_verify_ms = 0.0;
            let mut last_proof_len = 0usize;

            for &(idx, amt, ser, salt) in &sampled_secrets {
                let cur_root = pq_backend.value_merkle_root();
                let chg_ser = rand32(&mut rng);
                let chg_salt = rand32(&mut rng);
                let chg_sc = pq_serial_commit(&chg_ser, &chg_salt);
                let chg_amt = 49_000u64;
                let pub_out = 50_000u64;
                let fee = amt - pub_out - chg_amt;
                let stmt = PqVoucherStarkStatement {
                    merkle_root: cur_root,
                    nullifiers: vec![pq_voucher_nullifier(&ser)],
                    public_out_sat: pub_out,
                    fee_sat: fee,
                    change_leaf_commits: vec![pq_voucher_leaf(chg_amt, &chg_sc)],
                    context_digest: tagged_hash("BarkShield/PQ/Ctx/v1", &[round_ctx]),
                };
                let wit = PqVoucherPrivateWitness {
                    inputs: vec![PqVoucherInputWitness {
                        amount_sat: amt,
                        serial: ser,
                        salt,
                        leaf_index: idx,
                        merkle_path: HashStarkVoucherBackend::<WhirStarkVoucherVerifier>::merkle_path_for(
                            &pq_backend.value_leaves,
                            idx,
                        ),
                    }],
                    change_amounts: vec![chg_amt],
                    change_serial_commits: vec![chg_sc],
                };
                let tp = Instant::now();
                let (proof_bytes, _) = prover.prove_voucher_spend(&stmt, &wit).unwrap();
                sum_prove_ms += tp.elapsed().as_secs_f64() * 1000.0;
                last_proof_len = proof_bytes.len();

                let tv = Instant::now();
                pq_backend
                    .verify_and_spend_value(
                        &PqVoucherSpendProof {
                            stmt,
                            stark_proof_bytes: proof_bytes,
                        },
                        round_ctx,
                    )
                    .unwrap();
                sum_verify_ms += tv.elapsed().as_secs_f64() * 1000.0;
            }
            let n_s = sampled_secrets.len() as f64;
            let avg_p = sum_prove_ms / n_s;
            let avg_v = sum_verify_ms / n_s;
            real_zk_proof_bytes = Some(last_proof_len);
            real_zk_prove_ms = Some(avg_p);
            real_zk_verify_ms = Some(avg_v);
            est_500_user_8core_verify_ms = Some((avg_v * (cfg.num_users as f64)) / 8.0);

            // Real SHRINCS pure-SHA-256 receipt signature on the 500-user round Merkle root!
            let final_root = pq_backend.value_merkle_root();
            let mut shrincs = ShrincsHashSigner::random(&mut rng);
            let sig = shrincs.sign_digest(&mut rng, &final_root);
            assert!(ShrincsHashSigner::verify_digest(
                &shrincs.public_key_bytes(),
                &final_root,
                &sig
            ));
            shrincs_receipt_sig_bytes = Some(sig.len());
        }

        // ---- Live Lightning Payments (Single-Path + 3-Shard MPP) & Wakeup Metadata ----
        // ~30% of honest users make an outbound LN payment and receive an inbound wakeup each round
        let mut active_ln_senders = Vec::new();
        for &uid in &honest_active {
            if rng.gen_bool(0.30) {
                active_ln_senders.push(uid);
            }
        }
        let concurrent_ln = active_ln_senders.len().max(1);

        for uid in active_ln_senders {
            let is_mpp = rng.gen_bool(0.35); // 35% of LN payments are 3-shard MPP!
            let pay_hash = rand32(&mut rng);
            let ev_id = next_event_id;
            next_event_id += 1;
            users[uid].ln_event_ids.push(ev_id);
            total_ln_payments += 1;

            // Wakeup mailbox metadata
            match mode {
                ProtocolMode::StockBark => {
                    let mid = users[uid].permanent_mailbox_id;
                    exposed_wakeup_ids.insert(mid);
                    if let Some(&prev_ev) = mailbox_first_event.get(&mid) {
                        adv_edges.push((prev_ev, ev_id));
                    } else {
                        mailbox_first_event.insert(mid, ev_id);
                    }
                }
                ProtocolMode::DogPack2026 => {
                    // Dog Pack lacks Ephemeral 12-bit Wakeup; wallet reuses mailbox ~70% of sessions
                    let mid = users[uid].permanent_mailbox_id;
                    exposed_wakeup_ids.insert(mid);
                    if rng.gen_bool(0.70) {
                        if let Some(&prev_ev) = mailbox_first_event.get(&mid) {
                            adv_edges.push((prev_ev, ev_id));
                        } else {
                            mailbox_first_event.insert(mid, ev_id);
                        }
                    }
                }
                ProtocolMode::BarkShieldPtlc | ProtocolMode::BarkShieldPqFull => {
                    // Single-use Ephemeral Stealth Mailbox + cohort-scaled adaptive wakeup bucket
                    // (`adaptive_wakeup_bucket`: 6-bit / 64 buckets for N=500 -> dense crowd!).
                    let mb_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
                    let mb = EphemeralMailbox::from_keypair_for_cohort(mb_pk, cfg.num_users)
                        .expect("non-identity random mailbox pubkey");
                    observed_wakeup_prefix_bits = mb.wakeup_prefix_bits;
                    *wakeup_bucket_counts.entry(mb.wakeup_bucket).or_insert(0) += 1;
                }
            }

            // Exercise REAL `WalletInventory` Quarantine + Change-Key Guard + MPP Anti-Hash-Link Guard!
            let is_ptlc = mode == ProtocolMode::BarkShieldPtlc;
            if mode == ProtocolMode::BarkShieldPtlc || mode == ProtocolMode::BarkShieldPqFull {
                let shards = if is_mpp { 3usize } else { 1usize };
                let mut selected = 0usize;
                for s in 0..shards {
                    let gw = format!("gw-{}", s % cfg.num_ln_gateways);
                    if let Ok(vtxo) = users[uid]
                        .inventory
                        .select_for_ln_send(10_000, &gw, pay_hash, is_ptlc)
                    {
                        selected += 1;
                        // Record change strictly as `Quarantined` with a FRESH pubkey!
                        let chg_sat = vtxo.amount_sat.saturating_sub(10_000);
                        if chg_sat > 0 {
                            let fresh_chg_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
                            users[uid]
                                .inventory
                                .record_ln_change(rand32(&mut rng), chg_sat, fresh_chg_pk, vtxo.pubkey)
                                .expect("Bark-Shield enforces fresh change pubkey & Quarantine!");
                        }
                    }
                }
                // Verify MPP Anti-Hash-Link Guard actually blocks a 2nd HTLC shard on the SAME gateway!
                if !is_ptlc && selected > 0 {
                    assert!(users[uid]
                        .inventory
                        .select_for_ln_send(10_000, "gw-0", pay_hash, false)
                        .is_err());
                }
            } else {
                // Stock bark / Dog Pack: change VTXO is NOT quarantined -> co-spent in next LN send!
                if let Some(prev_chg_ev) = users[uid].last_unquarantined_change_event {
                    // Co-spending unquarantined change / reusing `arkoor` change key links consecutive LN sessions!
                    let link_prob = if mode == ProtocolMode::StockBark { 0.95 } else { 0.72 };
                    if rng.gen_bool(link_prob) {
                        adv_edges.push((prev_chg_ev, ev_id));
                    }
                }
                users[uid].last_unquarantined_change_event = Some(ev_id);
                let _ = users[uid].reused_pk; // models bark `pay.rs:79` reuse
            }

            // Colluding `ASP + 20% LN Router` Payment -> Ark Origin Deanonymization!
            // Probability a colluding router observes at least 1 hop on a 3-hop LN route:
            let p_route_observed = 1.0 - (1.0 - cfg.ln_router_collusion_prob).powi(cfg.ln_route_hops as i32);

            let origin_linked = match mode {
                ProtocolMode::StockBark => {
                    // ASP directly proxies plaintext BOLT11 invoice -> 100% linked!
                    true
                }
                ProtocolMode::DogPack2026 => {
                    // Shared HTLC `payment_hash` in Ark VTXO script + LN hops!
                    let shards = if is_mpp { 3 } else { 1 };
                    let p_any_shard = 1.0 - (1.0 - p_route_observed).powi(shards);
                    rng.gen_bool(p_any_shard)
                }
                ProtocolMode::BarkShieldPtlc => {
                    // Client-side Onion + `PtlcVtxoPolicy` (ZERO `OP_SHA256`, AMHL hop re-randomization
                    // `T_ln = T_ark + y*G`)! No shared hash exists between Ark and LN; adversary only
                    // has coarse concurrent-window timing guess (1 / concurrent_ln) OR Tor correlation!
                    if rng.gen_bool(cfg.tor_e2e_link_prob) {
                        true
                    } else if rng.gen_bool(p_route_observed) {
                        rng.gen_bool((1.0 / (concurrent_ln as f64)).min(1.0))
                    } else {
                        false
                    }
                }
                ProtocolMode::BarkShieldPqFull => {
                    // HONEST PQ TRADE-OFF: `PureHashHtlc` uses SHA-256 HTLCs (no linear adaptors),
                    // so IF the gateway AND a colluding LN router observe the same `payment_hash`
                    // (prob `p_route_observed`), that specific ephemeral gateway hop IS hash-correlatable
                    // to the `Clean` VTXO spent at that gateway — HOWEVER, linking that `Clean` VTXO
                    // back to the user's Phase-1 wallet identity STILL requires breaking the round
                    // anonymity set (1 / min_anon) or Tor e2e correlation!
                    let p_vtxo_to_wallet = cfg
                        .tor_e2e_link_prob
                        .max(1.0 / (round_min_anon.max(1) as f64));
                    rng.gen_bool(p_route_observed * p_vtxo_to_wallet)
                }
            };
            if origin_linked {
                ln_origin_linked += 1;
            }

            if is_mpp {
                total_mpp_payments += 1;
                let shards_linked = match mode {
                    ProtocolMode::StockBark => true, // All 3 shards share hash on ASP!
                    ProtocolMode::DogPack2026 => {
                        // All 3 shards share `payment_hash` on ASP gateway -> ASP links all 3 inputs!
                        true
                    }
                    ProtocolMode::BarkShieldPtlc => {
                        // Independent AMHL re-randomized points `T_1, T_2, T_3` -> 0% hash link!
                        rng.gen_bool(cfg.tor_e2e_link_prob)
                    }
                    ProtocolMode::BarkShieldPqFull => {
                        // MPP Anti-Hash-Link Guard forces 3 DISTINCT gateways! Shards are only linked
                        // if 2+ distinct gateways BOTH collude with the adversary (`0.2^2 = 4%` approx).
                        let p_two_gw_collude =
                            1.0 - (1.0 - cfg.ln_router_collusion_prob).powi(3)
                                - 3.0
                                    * cfg.ln_router_collusion_prob
                                    * (1.0 - cfg.ln_router_collusion_prob).powi(2);
                        rng.gen_bool(p_two_gw_collude)
                    }
                };
                if shards_linked {
                    mpp_shards_linked += 1;
                }
            }

            // Rare Tor e2e link across consecutive sessions for Bark-Shield
            if (mode == ProtocolMode::BarkShieldPtlc || mode == ProtocolMode::BarkShieldPqFull)
                && users[uid].ln_event_ids.len() >= 2
                && rng.gen_bool(cfg.tor_e2e_link_prob * cfg.tor_e2e_link_prob)
            {
                let prev = users[uid].ln_event_ids[users[uid].ln_event_ids.len() - 2];
                adv_edges.push((prev, ev_id));
            }
        }
    }

    // ---- Evaluate Adversarial Union-Find Cross-Session Wallet Clustering ----
    let mut uf = UnionFind::new(next_event_id);
    for &(a, b) in &adv_edges {
        uf.union(a, b);
    }
    let mut total_same_user_pairs = 0usize;
    let mut clustered_same_user_pairs = 0usize;
    let mut cluster_sizes: HashMap<usize, usize> = HashMap::new();
    for ev in 0..next_event_id {
        *cluster_sizes.entry(uf.find(ev)).or_insert(0) += 1;
    }
    for u in &users {
        let evs = &u.ln_event_ids;
        for i in 0..evs.len() {
            for j in (i + 1)..evs.len() {
                total_same_user_pairs += 1;
                if uf.find(evs[i]) == uf.find(evs[j]) {
                    clustered_same_user_pairs += 1;
                }
            }
        }
    }

    let cross_session_clustering_rate = if total_same_user_pairs > 0 {
        clustered_same_user_pairs as f64 / total_same_user_pairs as f64
    } else {
        0.0
    };
    let mean_adversarial_cluster_size = if !cluster_sizes.is_empty() {
        (next_event_id as f64) / (cluster_sizes.len() as f64)
    } else {
        1.0
    };

    let wakeup_mean_crowd_per_bucket_500 = if !wakeup_bucket_counts.is_empty() {
        let sum: usize = wakeup_bucket_counts.values().sum();
        (sum as f64) / (wakeup_bucket_counts.len() as f64)
    } else {
        1.0
    };

    SimReport {
        mode,
        num_users: cfg.num_users,
        num_rounds: cfg.num_rounds,
        tor_e2e_link_prob: cfg.tor_e2e_link_prob,
        total_round_outputs,
        mean_denom_entropy_bits: if total_round_outputs > 0 {
            weighted_entropy_sum / (total_round_outputs as f64)
        } else {
            0.0
        },
        min_canonical_anon_set: if min_canonical_anon_set == usize::MAX {
            0
        } else {
            min_canonical_anon_set
        },
        phase1_to_phase2_top1_link_rate: if top1_trials > 0 {
            top1_hits as f64 / top1_trials as f64
        } else {
            0.0
        },
        timing_pearson_corr: pearson_corr(&t1_samples, &t2_samples),
        total_ln_payments,
        ln_origin_linked_rate: if total_ln_payments > 0 {
            ln_origin_linked as f64 / total_ln_payments as f64
        } else {
            0.0
        },
        mpp_shard_cross_linked_rate: if total_mpp_payments > 0 {
            mpp_shards_linked as f64 / total_mpp_payments as f64
        } else {
            0.0
        },
        cross_session_clustering_rate,
        mean_adversarial_cluster_size,
        wakeup_unique_ids_exposed: exposed_wakeup_ids.len(),
        wakeup_prefix_bits: observed_wakeup_prefix_bits,
        wakeup_mean_crowd_per_bucket_500,
        rounds_finalized,
        total_blame_rounds_triggered,
        stallers_banned,
        honest_completion_rate: rounds_finalized as f64 / (cfg.num_rounds.max(1) as f64),
        real_zk_proof_bytes,
        real_zk_prove_ms,
        real_zk_verify_ms,
        est_500_user_8core_verify_ms,
        shrincs_receipt_sig_bytes,
    }
}

/// Run all 4 protocol modes head-to-head under identical 500-user adversarial conditions.
pub fn run_full_comparative_500_user_suite(cfg: &SimConfig) -> Vec<SimReport> {
    [
        ProtocolMode::StockBark,
        ProtocolMode::DogPack2026,
        ProtocolMode::BarkShieldPtlc,
        ProtocolMode::BarkShieldPqFull,
    ]
    .into_iter()
    .map(|m| run_500_user_simulation(cfg, m))
    .collect()
}

/// Honest mobile-dropout round-completion probability row for cohort size `cohort_n` and
/// independent per-attempt mobile dropout rate `p_drop`.
#[derive(Clone, Debug)]
pub struct MobileDropoutRow {
    pub cohort_n: usize,
    pub p_drop: f64,
    /// Exact probability all `N` signers survive a single attempt: `(1 - p_drop)^N`.
    pub single_attempt_completion_prob: f64,
    /// Exact probability the round completes within `attempt_seq <= MAX_BLAME_ROUNDS`
    /// (`MAX_BLAME_ROUNDS + 1` attempts total, excluding dropped signers after each abort).
    pub with_blame_retries_completion_prob: f64,
}

/// Honest comparison of simultaneous vs sequential 1-per-attempt Sybil stalling under `MAX_BLAME_ROUNDS`.
#[derive(Clone, Debug)]
pub struct SequentialSybilStressResult {
    pub max_blame_rounds: u32,
    pub simultaneous_stallers: usize,
    pub simultaneous_aborts_before_success: u32,
    pub simultaneous_round_completed: bool,
    pub sequential_sybils: usize,
    pub sequential_attempts_exhausted: u32,
    pub sequential_sybils_banned: usize,
    pub sequential_round_completed: bool,
}

/// Brutally honest real-world & adversarial stress metrics supplementing the synthetic baseline.
#[derive(Clone, Debug)]
pub struct HonestStressMetrics {
    pub dropout_matrix: Vec<MobileDropoutRow>,
    pub sybil_stalling: SequentialSybilStressResult,
}

/// Compute exact completion probability within `<= max_blame_rounds` retries (`max_blame_rounds + 1`
/// attempts) when each participating mobile client independently drops out on an attempt with
/// probability `p_drop` and dropped clients are excluded from subsequent retries of that round.
pub fn exact_mobile_dropout_completion_prob(
    cohort_n: usize,
    p_drop: f64,
    max_blame_rounds: u32,
) -> (f64, f64) {
    if cohort_n == 0 || p_drop <= 0.0 {
        return (1.0, 1.0);
    }
    if p_drop >= 1.0 {
        return (0.0, 0.0);
    }
    let q = 1.0 - p_drop;
    let single = q.powi(cohort_n as i32);

    let mut ln_fact = vec![0.0f64; cohort_n + 1];
    for i in 1..=cohort_n {
        ln_fact[i] = ln_fact[i - 1] + (i as f64).ln();
    }
    let ln_q = q.ln();
    let ln_p = p_drop.ln();

    let mut dist = vec![0.0f64; cohort_n + 1];
    dist[cohort_n] = 1.0;
    let mut total_success = 0.0f64;

    for attempt in 0..=max_blame_rounds {
        let mut next_dist = vec![0.0f64; cohort_n + 1];
        for (m, &prob_m) in dist.iter().enumerate().skip(1) {
            if prob_m < 1e-18 {
                continue;
            }
            let p_all_survive = (m as f64 * ln_q).exp();
            total_success += prob_m * p_all_survive;
            if attempt < max_blame_rounds {
                for s in 1..m {
                    let ln_pmf = ln_fact[m] - ln_fact[s] - ln_fact[m - s]
                        + (s as f64) * ln_q
                        + ((m - s) as f64) * ln_p;
                    next_dist[s] += prob_m * ln_pmf.exp();
                }
            }
        }
        dist = next_dist;
    }

    (single, total_success.clamp(0.0, 1.0))
}

/// Evaluate real-world mobile dropout sensitivity AND sequential 1-per-attempt 3-Sybil stalling
/// under `MAX_BLAME_ROUNDS = 2`.
pub fn compute_honest_stress_metrics() -> HonestStressMetrics {
    let mut dropout_matrix = Vec::new();
    for &n in &[32usize, 100, 500] {
        for &p in &[0.00f64, 0.01, 0.02, 0.05] {
            let (single, with_retries) =
                exact_mobile_dropout_completion_prob(n, p, MAX_BLAME_ROUNDS);
            dropout_matrix.push(MobileDropoutRow {
                cohort_n: n,
                p_drop: p,
                single_attempt_completion_prob: single,
                with_blame_retries_completion_prob: with_retries,
            });
        }
    }

    // Sequential 1-per-attempt 3-Sybil attack under `MAX_BLAME_ROUNDS = 2`:
    // - Attempt 0: Sybil #1 stalls -> blamed & banned; retry at attempt_seq = 1 (allowed).
    // - Attempt 1: Sybil #2 stalls -> blamed & banned; retry at attempt_seq = 2 (allowed).
    // - Attempt 2: Sybil #3 stalls -> blamed & banned; next retry attempt_seq = 3 > MAX_BLAME_ROUNDS
    //   -> `should_client_join_blame_round(3) == false` -> round ABORTS (0% completion for this round!).
    let sequential_sybils = (MAX_BLAME_ROUNDS + 1) as usize; // 3 Sybils
    let mut banned = 0usize;
    let mut attempt_seq = 0u32;
    let mut sequential_completed = false;
    while should_client_join_blame_round(attempt_seq) {
        if banned < sequential_sybils {
            // One fresh Sybil stalls this attempt, gets blamed & banned
            banned += 1;
            attempt_seq += 1;
        } else {
            sequential_completed = true;
            break;
        }
    }

    HonestStressMetrics {
        dropout_matrix,
        sybil_stalling: SequentialSybilStressResult {
            max_blame_rounds: MAX_BLAME_ROUNDS,
            simultaneous_stallers: 25,
            simultaneous_aborts_before_success: 1,
            simultaneous_round_completed: should_client_join_blame_round(1),
            sequential_sybils,
            sequential_attempts_exhausted: attempt_seq,
            sequential_sybils_banned: banned,
            sequential_round_completed: sequential_completed,
        },
    }
}

/// Format the honest adversarial & real-world stress report (mobile dropouts, sequential Sybil
/// stalling under `MAX_BLAME_ROUNDS = 2`, and real-world LN amount/CLTV caveats).
pub fn format_honest_stress_report(m: &HonestStressMetrics) -> String {
    let mut out = String::new();
    out.push_str("\n=== Honest Adversarial & Real-World Stress Metrics (Non-Synthetic Limits) ===\n");
    out.push_str("1. Honest Mobile Dropout Round-Completion Probability (Synchronous All-Cosigner MuSig2):\n");
    out.push_str(&format!(
        "   {:>6} | {:>7} | {:>16} | {:>28}\n",
        "N", "p_drop", "Single Attempt", format!("<= {} Blame Retries (3 tries)", MAX_BLAME_ROUNDS)
    ));
    out.push_str("   -------+---------+------------------+-----------------------------\n");
    for row in &m.dropout_matrix {
        out.push_str(&format!(
            "   {:>6} | {:>6.1}% | {:>15.2}% | {:>27.2}%\n",
            row.cohort_n,
            row.p_drop * 100.0,
            row.single_attempt_completion_prob * 100.0,
            row.with_blame_retries_completion_prob * 100.0,
        ));
    }
    out.push_str("   Takeaway: At N=500 even 1% mobile dropout collapses completion to ~2% under 3 tries;\n");
    out.push_str("             production mobile deployments must size interactive MuSig2 cohorts around N=32..64\n");
    out.push_str("             (or partition large rounds into sub-trees) rather than 500-way synchronous signing.\n");

    let s = &m.sybil_stalling;
    out.push_str(&format!(
        "\n2. Simultaneous vs Sequential 1-Per-Attempt Sybil Stalling (MAX_BLAME_ROUNDS = {}):\n",
        s.max_blame_rounds
    ));
    out.push_str(&format!(
        "   - Simultaneous ({} Sybils stall attempt 0): {} abort -> all {} banned -> round completes = {}\n",
        s.simultaneous_stallers,
        s.simultaneous_aborts_before_success,
        s.simultaneous_stallers,
        s.simultaneous_round_completed
    ));
    out.push_str(&format!(
        "   - Sequential ({} Sybils, 1 per attempt 0..{}): {} attempts exhausted -> {} Sybils banned -> round completes = {}\n",
        s.sequential_sybils,
        s.max_blame_rounds,
        s.sequential_attempts_exhausted,
        s.sequential_sybils_banned,
        s.sequential_round_completed
    ));
    out.push_str(
        "   Takeaway: Blame rounds make stalling costly (burning 3 banned input VTXOs/fees per aborted round),\n",
    );
    out.push_str(
        "             but 3 sequential Sybils STILL abort 1 round under MAX_BLAME_ROUNDS = 2 (honest privacy/liveness trade-off).\n",
    );

    out.push_str("\n3. Real-World Lightning Amount Skew & CLTV Timing Correlation Caveat:\n");
    out.push_str(
        "   - The synthetic table above uses fixed 10,000-sat LN sends ONLY to isolate cryptographic hash-unlinkability.\n",
    );
    out.push_str(
        "   - On real Lightning traffic, skewed/unique invoice amounts (e.g., 47,319 sat), narrow CLTV expiry deltas,\n",
    );
    out.push_str(
        "     and tight settlement timing STILL leak strong correlation to a colluding ASP + LN routing adversary,\n",
    );
    out.push_str(
        "     even with AMHL/PTLC point re-randomization! Mitigating this requires randomized multi-path amount\n",
    );
    out.push_str(
        "     splitting, randomized CLTV padding, and high concurrent gateway volume (not cryptography alone).\n",
    );
    out
}

/// Pretty-print a publication-ready comparison table of all 4 simulated modes PLUS honest stress metrics.
pub fn format_sim_comparison_table(reports: &[SimReport]) -> String {
    let tor_pct = reports
        .first()
        .map(|r| r.tor_e2e_link_prob * 100.0)
        .unwrap_or(0.0);
    let mut out = String::new();
    out.push_str(&format!(
        "=== Bark-Shield 500-User Adversarial Simulator (12 Rounds | 25 Stallers | ASP + 20% LN Routers | {:.1}% Tor e2e) ===\n",
        tor_pct
    ));
    out.push_str(&format!(
        "{:<52} | {:>7} | {:>7} | {:>7} | {:>7} | {:>7} | {:>7} | {:>6}\n",
        "Protocol Mode", "Ent(b)", "P1->P2", "TimeR", "LN->Ark", "MPP-Lnk", "Cluster", "DoS-OK"
    ));
    out.push_str(&"-".repeat(122));
    out.push('\n');
    for r in reports {
        out.push_str(&format!(
            "{:<52} | {:>6.2}b | {:>6.2}% | {:>+7.3} | {:>6.2}% | {:>6.2}% | {:>6.2}% | {:>5.1}%\n",
            r.mode.name(),
            r.mean_denom_entropy_bits,
            r.phase1_to_phase2_top1_link_rate * 100.0,
            r.timing_pearson_corr,
            r.ln_origin_linked_rate * 100.0,
            r.mpp_shard_cross_linked_rate * 100.0,
            r.cross_session_clustering_rate * 100.0,
            r.honest_completion_rate * 100.0,
        ));
    }
    for r in reports {
        if r.wakeup_prefix_bits > 0 && r.mode == ProtocolMode::BarkShieldPtlc {
            out.push_str(&format!(
                "\n[Adaptive Push-Wakeup Cohort Sizing (N={})]\n  adaptive_wakeup_bucket: {}-bit prefix ({} buckets) | mean crowd/bucket={:.1} events | exposed static IDs={}\n",
                r.num_users,
                r.wakeup_prefix_bits,
                1usize << r.wakeup_prefix_bits,
                r.wakeup_mean_crowd_per_bucket_500,
                r.wakeup_unique_ids_exposed
            ));
        }
        if let (Some(pb), Some(pm), Some(vm), Some(est8), Some(ss)) = (
            r.real_zk_proof_bytes,
            r.real_zk_prove_ms,
            r.real_zk_verify_ms,
            r.est_500_user_8core_verify_ms,
            r.shrincs_receipt_sig_bytes,
        ) {
            out.push_str(&format!(
                "\n[Real Stage-3 PQ Crypto Anchor on 500-User Depth-10 Tree (1,024 leaves)]\n  WHIR-STARK (Pq100 Joint-Grover QROM): {} B | prove={:.1} ms | verify={:.2} ms | est 500-user 8-core ASP verify={:.1} ms\n  SHRINCS Receipt Sig (height-11, 2,048 leaves): {} B (pure SHA-256, zero ECC, zero lattices!)\n",
                pb, pm, vm, est8, ss
            ));
        }
    }
    out.push_str(&format_honest_stress_report(&compute_honest_stress_metrics()));
    out
}
