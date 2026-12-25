use ark_shield_core::simulator::{
    compute_honest_stress_metrics, format_sim_comparison_table,
    run_full_comparative_500_user_suite, ProtocolMode, SimConfig,
};

#[test]
fn test_500_user_adversarial_privacy_timing_and_dos_simulator() {
    // Run full 500-user, 12-round, 25-staller adversarial simulation with 20% colluding LN routers
    // + 1% Tor e2e guard+exit compromise AND real Zero-Knowledge WHIR-STARK + SHRINCS anchor!
    let cfg = SimConfig {
        seed: 0x500_A2C_2026,
        num_users: 500,
        num_rounds: 12,
        num_stallers: 25,
        ln_router_collusion_prob: 0.20,
        ln_route_hops: 3,
        num_ln_gateways: 4,
        tor_e2e_link_prob: 0.01,
        real_zk_sample_proofs: 1, // executes a real depth-10 (1,024-leaf) Pq100 WHIR-STARK proof + SHRINCS sig!
    };

    let reports = run_full_comparative_500_user_suite(&cfg);
    println!("\n{}", format_sim_comparison_table(&reports));

    let r_bark = reports.iter().find(|r| r.mode == ProtocolMode::StockBark).unwrap();
    let r_dog = reports.iter().find(|r| r.mode == ProtocolMode::DogPack2026).unwrap();
    let r_ptlc = reports.iter().find(|r| r.mode == ProtocolMode::BarkShieldPtlc).unwrap();
    let r_pq = reports.iter().find(|r| r.mode == ProtocolMode::BarkShieldPqFull).unwrap();

    // 1. Stock bark baseline exposes near-total deanonymization & wallet clustering
    assert!(r_bark.phase1_to_phase2_top1_link_rate > 0.99);
    assert!(r_bark.ln_origin_linked_rate > 0.99);
    assert!(r_bark.cross_session_clustering_rate > 0.95);
    assert!(r_bark.timing_pearson_corr > 0.95);

    // 2. Dog Pack (2026) suffers catastrophic anonymous Tree-DoS (0% completion under 25 stallers!)
    //    plus heavy LN HTLC hash-linking & cross-session clustering!
    assert_eq!(r_dog.rounds_finalized, 0);
    assert_eq!(r_dog.stallers_banned, 0);
    assert!(r_dog.ln_origin_linked_rate > 0.45);
    assert!(r_dog.mpp_shard_cross_linked_rate > 0.99);
    assert!(r_dog.cross_session_clustering_rate > 0.50);

    // 3. Bark-Shield Stage 1/2 (WS-Ark + Quarantine + PTLC) crushes EVERY attack vector!
    assert_eq!(r_ptlc.rounds_finalized, cfg.num_rounds, "100% Blame-Round convergence!");
    assert_eq!(r_ptlc.stallers_banned, cfg.num_stallers, "100% staller attribution & ban!");
    assert!(r_ptlc.mean_denom_entropy_bits >= 6.0, "High canonical denomination entropy!");
    assert!(r_ptlc.timing_pearson_corr.abs() < 0.05, "Synchronized Phase-2 barrier kills timing oracle!");
    assert!(r_ptlc.phase1_to_phase2_top1_link_rate < 0.04);
    assert!(r_ptlc.ln_origin_linked_rate < 0.03);
    assert!(r_ptlc.mpp_shard_cross_linked_rate < 0.03);
    assert!(r_ptlc.cross_session_clustering_rate < 0.01, "Quarantine + Ephemeral Mailbox kills clustering!");
    assert_eq!(r_ptlc.wakeup_unique_ids_exposed, 0);
    assert_eq!(
        r_ptlc.wakeup_prefix_bits, 6,
        "500-user cohort MUST use 6-bit (64-bucket) adaptive_wakeup_bucket!"
    );
    assert!(
        r_ptlc.wakeup_mean_crowd_per_bucket_500 > 5.0,
        "6-bit adaptive wakeup bucket MUST keep crowd dense!"
    );

    // 4. Bark-Shield Stage 3 Full-PQ (WHIR-STARK + SHRINCS + PureHashHtlc + MPP Guard)
    //    preserves 100% Blame-Round DoS resilience, ~0% cross-session clustering, low LN->Ark
    //    linkage, AND anchors real Zero-Knowledge Pq100 Joint-Grover QROM WHIR-STARK + height-11 SHRINCS!
    assert_eq!(r_pq.rounds_finalized, cfg.num_rounds);
    assert_eq!(r_pq.stallers_banned, cfg.num_stallers);
    assert!(r_pq.mean_denom_entropy_bits >= 6.0);
    assert!(r_pq.timing_pearson_corr.abs() < 0.05);
    assert!(r_pq.ln_origin_linked_rate < 0.05);
    assert!(r_pq.mpp_shard_cross_linked_rate < 0.15, "Multi-gateway MPP guard slashes hash-linking vs 100%!");
    assert!(r_pq.cross_session_clustering_rate < 0.01);
    assert_eq!(r_pq.wakeup_unique_ids_exposed, 0);
    assert_eq!(r_pq.wakeup_prefix_bits, 6);
    assert!(
        r_pq.real_zk_proof_bytes.unwrap() < 75_000,
        "Real Pq100 Joint-Grover QROM WHIR-STARK proof < 75 KB!"
    );
    let verify_ms = r_pq.real_zk_verify_ms.unwrap();
    assert!(
        verify_ms.is_finite() && verify_ms > 0.0 && verify_ms < 250.0,
        "Real cached WHIR-STARK verify took {verify_ms:.2} ms (expected < 250 ms; catches uncached rebuilds without flaking on shared CI runners)"
    );
    assert_eq!(r_pq.shrincs_receipt_sig_bytes.unwrap(), 1_461);

    // 5. Verify honest adversarial & real-world stress metrics (mobile dropouts + 3 sequential Sybils)
    let stress = compute_honest_stress_metrics();
    assert_eq!(stress.dropout_matrix.len(), 12);
    let n500_p5 = stress
        .dropout_matrix
        .iter()
        .find(|r| r.cohort_n == 500 && (r.p_drop - 0.05).abs() < 1e-9)
        .unwrap();
    assert!(n500_p5.single_attempt_completion_prob < 1e-6);
    assert!(n500_p5.with_blame_retries_completion_prob < 1e-4);
    assert!(stress.sybil_stalling.simultaneous_round_completed);
    assert!(!stress.sybil_stalling.sequential_round_completed);
    assert_eq!(stress.sybil_stalling.sequential_sybils, 3);
    assert_eq!(stress.sybil_stalling.sequential_sybils_banned, 3);
}
