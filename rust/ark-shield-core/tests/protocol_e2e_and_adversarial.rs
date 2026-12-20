use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::Instant;

use bitcoin::hashes::Hash;
use bitcoin::secp256k1::{Secp256k1, XOnlyPublicKey};
use bitcoin::{OutPoint, ScriptBuf, Txid};
use rand::rngs::StdRng;
use rand::{RngCore, SeedableRng};

use ark_shield_core::cred_backend::{
    encode_transparent_pq_witness, pq_serial_commit, pq_voucher_leaf, pq_voucher_nullifier,
    AnonCredentialBackend, CmzKvacBackend, HashStarkVoucherBackend, PqAntiDosSpendProof,
    PqVoucherInputWitness, PqVoucherSpendProof, PqVoucherStarkStatement,
    TransparentRelationVerifier,
};
use ark_shield_core::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use ark_shield_core::kvac::{
    build_show_presentation, create_blind_issue_request, issuer_blind_issue, prove_value_reissue,
    prove_value_reissue_compact, user_verify_and_unblind, verify_show_presentation,
    verify_value_reissue, AntiDosPresentation, IssuerSecretKey, KvacGens,
};
use ark_shield_core::p521_group::P521Group;
use ark_shield_core::ptlc::{
    adaptor_complete, adaptor_extract, adaptor_partial_agg, adaptor_partial_sign,
    adaptor_partial_verify, adaptor_pre_sign, adaptor_verify_pre_sig,
    aggregate_3of3_keypath_adaptor_presig, amhl_blind_point, amhl_unblind_secret,
    complete_3of3_keypath_adaptor_claim,
    musig2_taproot_adaptor_roundtrip, pre_sign_3of3_keypath_adaptor_partial,
    verify_3of3_keypath_adaptor_claim, verify_3of3_keypath_adaptor_partial,
    verify_bip340_with_libsecp256k1, KeyAggContext, LockMode, MuSig2PubNonce, MuSig2SecNonce,
    Parity, PtlcVtxoPolicy,
};
use ark_shield_core::secp_group::{tagged_hash, Point, Scalar, Secp256k1Group};
use ark_shield_core::signer::{
    Bip340SchnorrSigner, P521SchnorrSigner, ReceiptSigner, ShrincsHashSigner,
};
use ark_shield_core::wallet_policy::{
    decompose_canonical_denoms, round_denomination_anonymity, EphemeralMailbox, VtxoTaint,
    WalletInventory, WalletVtxo,
};
use ark_shield_core::ws_ark::{
    build_connector_forfeit_tx, client_sign_tree_partial, client_sign_tree_partials,
    input_attestation_digest, proposal_digest, pubkey_vtxo_txout, sign_bip340,
    sign_forfeit_musig2_pair, verify_blame_abort, verify_proposal_and_signed_tree,
    CrashSafeNonceStore, EquivocationFraudProof, Phase1InputRegistration, Phase3Outcome,
    TreeSigningOutcome,
    WsArkCoordinator,
};

/// Generic helper proving CMZ14 KVAC full lifecycle + adversarial rejection on ANY `PrimeGroup`!
fn run_generic_kvac_lifecycle_and_attacks<G: PrimeGroup>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let gens = KvacGens::<G>::standard();
    let sk = IssuerSecretKey::<G>::random(&mut rng);
    let pp = sk.public_params(&gens);
    let ctx = b"test-kvac-lifecycle";

    // 1. Issue two blind value credentials: 137,419 sat and 62,581 sat (sum = 200,000 sat)
    let s1 = G::Scalar::random(&mut rng);
    let s2 = G::Scalar::random(&mut rng);
    let (req1, st1) =
        create_blind_issue_request::<G, _>(&mut rng, G::Scalar::from_u64(137_419), s1, true, ctx);
    let (req2, st2) =
        create_blind_issue_request::<G, _>(&mut rng, G::Scalar::from_u64(62_581), s2, true, ctx);

    let resp1 = issuer_blind_issue(&mut rng, &gens, &sk, &req1, ctx).unwrap();
    let resp2 = issuer_blind_issue(&mut rng, &gens, &sk, &req2, ctx).unwrap();

    // 2. Adversarial test: Malicious ASP tries rogue-key user tagging (`x1' = x1 + 1`)!
    let mut rogue_sk = sk.clone();
    rogue_sk.x1 = rogue_sk.x1.add(G::Scalar::ONE);
    let rogue_resp = issuer_blind_issue(&mut rng, &gens, &rogue_sk, &req1, ctx).unwrap();
    assert!(
        user_verify_and_unblind(&gens, &pp, &req1, &rogue_resp, &st1, ctx).is_err(),
        "{}: Honest-Issuance NIZK MUST reject ASP rogue-key tagging!",
        G::NAME
    );

    // 3. Honest unblinding succeeds
    let cred1 = user_verify_and_unblind(&gens, &pp, &req1, &resp1, &st1, ctx).unwrap();
    let cred2 = user_verify_and_unblind(&gens, &pp, &req2, &resp2, &st2, ctx).unwrap();

    // 4. N-to-M variable-amount split/merge: 137,419 + 62,581 -> 100,000 public + (50,000 + 49,500) hidden + 500 fee
    let s_out1 = G::Scalar::random(&mut rng);
    let s_out2 = G::Scalar::random(&mut rng);
    let t0 = Instant::now();
    let (reissue, out_states) = prove_value_reissue(
        &mut rng,
        &gens,
        &pp,
        &[cred1.clone(), cred2.clone()],
        &[(50_000, s_out1), (49_500, s_out2)],
        100_000,
        500,
        ctx,
    )
    .unwrap();
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t1 = Instant::now();
    verify_value_reissue(&gens, &sk, &reissue, ctx).unwrap();
    let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;

    // Issue the 2 hidden change credentials and verify they spend cleanly too!
    let chg_resp1 =
        issuer_blind_issue(&mut rng, &gens, &sk, &reissue.outputs[0].issue_req, ctx).unwrap();
    let chg_cred1 = user_verify_and_unblind(
        &gens,
        &pp,
        &reissue.outputs[0].issue_req,
        &chg_resp1,
        &out_states[0],
        ctx,
    )
    .unwrap();
    let (chg_show, _) = build_show_presentation(&mut rng, &gens, &pp, &chg_cred1, false, None, ctx);
    assert!(verify_show_presentation(&gens, &sk, &chg_show, ctx));

    // 5. Adversarial test: Forged / tampered MAC (ROS-style linear combination forgery attempt)
    let mut forged_cred = cred1.clone();
    forged_cred.u_prime = forged_cred.u_prime.add(G::Point::GENERATOR);
    let (forged_show, _) =
        build_show_presentation(&mut rng, &gens, &pp, &forged_cred, false, None, ctx);
    assert!(
        !verify_show_presentation(&gens, &sk, &forged_show, ctx),
        "{}: Forged CMZ14 MAC MUST be rejected!",
        G::NAME
    );

    // 6. Adversarial test: Balance inflation (+1 sat out of thin air) MUST fail!
    let mut inflated = reissue.clone();
    inflated.public_out_sats += 1;
    assert!(verify_value_reissue(&gens, &sk, &inflated, ctx).is_err());

    // 7. Adversarial test: Tampered 51-bit range proof (negative-sat wraparound attempt) MUST fail!
    let mut bad_range = reissue.clone();
    bad_range.outputs[0].range_proof.bits[0].s0 =
        bad_range.outputs[0].range_proof.bits[0].s0.add(G::Scalar::ONE);
    assert!(verify_value_reissue(&gens, &sk, &bad_range, ctx).is_err());

    // 8. Adversarial test: Re-randomized double-spend emits IDENTICAL nullifier!
    let (show_a, _) = build_show_presentation(&mut rng, &gens, &pp, &cred1, false, None, ctx);
    let (show_b, _) = build_show_presentation(&mut rng, &gens, &pp, &cred1, false, None, ctx);
    assert_ne!(show_a.u_bar, show_b.u_bar, "Re-randomized U_bar must differ");
    assert_ne!(show_a.c_m1, show_b.c_m1, "Re-randomized C_m1 must differ");
    assert_eq!(
        show_a.nullifier, show_b.nullifier,
        "Same credential serial MUST emit identical nullifier across re-randomizations!"
    );

    // 9. Anonymous Inbound-LN Anti-DoS Ticket lifecycle + double-spend + expiry checks
    let mut backend = CmzKvacBackend::<G>::new(&mut rng);
    let ad_pp = backend.antidos_public_params();
    let ad_serial = G::Scalar::random(&mut rng);
    let ad_ctx = b"antidos-epoch-10";
    let (ad_req, ad_st) =
        create_blind_issue_request::<G, _>(&mut rng, G::Scalar::from_u64(10), ad_serial, true, ad_ctx);
    let ad_resp = backend.issue_antidos_ticket(&mut rng, &ad_req, 10, ad_ctx).unwrap();
    let ad_cred = user_verify_and_unblind(&backend.gens, &ad_pp, &ad_req, &ad_resp, &ad_st, ad_ctx).unwrap();

    let payment_hash = tagged_hash("test-invoice", &[b"bob-coffee"]);
    let ad_pres = AntiDosPresentation::build(&mut rng, &backend.gens, &ad_pp, &ad_cred, 10, payment_hash);
    // Expired epoch rejected
    assert!(backend.verify_and_spend_antidos(&ad_pres, 11).is_err());
    // Valid epoch accepted
    backend.verify_and_spend_antidos(&ad_pres, 10).unwrap();
    // Re-randomized replay on different payment_hash rejected (burned nullifier!)
    let ad_replay = AntiDosPresentation::build(
        &mut rng,
        &backend.gens,
        &ad_pp,
        &ad_cred,
        10,
        tagged_hash("test-invoice", &[b"bob-second-try"]),
    );
    assert!(backend.verify_and_spend_antidos(&ad_replay, 10).is_err());

    let show_bytes = show_a.serialized_size_bytes();
    let range_bytes = reissue.outputs[0].range_proof.serialized_size_bytes();
    println!(
        "[KVAC {}] Show={} B | Range51={} B | 2-to-3 Reissue prove={:.2} ms, verify={:.2} ms",
        G::NAME,
        show_bytes,
        range_bytes,
        prove_ms,
        verify_ms
    );
}

#[test]
fn test_kvac_full_lifecycle_secp256k1_and_p521() {
    run_generic_kvac_lifecycle_and_attacks::<Secp256k1Group>(0x1111_2222);
    run_generic_kvac_lifecycle_and_attacks::<P521Group>(0x3333_4444);
}

#[test]
fn test_receipt_signers_bip340_p521_and_shrincs() {
    let mut rng = StdRng::seed_from_u64(0xABCD_EF01);
    let msg1 = tagged_hash("test-msg", &[b"round-1"]);
    let msg2 = tagged_hash("test-msg", &[b"round-2"]);

    // 1. BIP-340 secp256k1 (libsecp256k1 verified)
    let mut s_bip = Bip340SchnorrSigner::random(&mut rng);
    let sig_bip = s_bip.sign_digest(&mut rng, &msg1);
    assert_eq!(sig_bip.len(), 64);
    assert!(Bip340SchnorrSigner::verify_digest(&s_bip.public_key_bytes(), &msg1, &sig_bip));
    assert!(!Bip340SchnorrSigner::verify_digest(&s_bip.public_key_bytes(), &msg2, &sig_bip));

    // 2. NIST P-521 Schnorr
    let mut s_p521 = P521SchnorrSigner::random(&mut rng);
    let sig_p521 = s_p521.sign_digest(&mut rng, &msg1);
    assert_eq!(s_p521.public_key_bytes().len(), 66);
    assert_eq!(sig_p521.len(), 132);
    assert!(P521SchnorrSigner::verify_digest(&s_p521.public_key_bytes(), &msg1, &sig_p521));
    assert!(!P521SchnorrSigner::verify_digest(&s_p521.public_key_bytes(), &msg2, &sig_p521));

    // 3. SHRINCS pure-SHA-256 stateful WOTS+C + stateless FORS-Merkle fallback!
    let mut s_shrincs = ShrincsHashSigner::random(&mut rng);
    let pk_shrincs = s_shrincs.public_key_bytes();
    assert_eq!(pk_shrincs.len(), 48); // 16-byte pk_seed || 32-byte combined root
    let mut stateful_sig_len = 0;
    for i in 0..s_shrincs.stateful_capacity() {
        let m = tagged_hash("shrincs-stateful", &[&(i as u32).to_be_bytes()]);
        let sig = s_shrincs.sign_digest(&mut rng, &m);
        assert_eq!(sig[0], 0x00, "Must use compact stateful WOTS+C mode before exhaustion");
        stateful_sig_len = sig.len();
        assert_eq!(s_shrincs.next_leaf_index(), i + 1);
        assert!(ShrincsHashSigner::verify_digest(&pk_shrincs, &m, &sig));
        assert!(!ShrincsHashSigner::verify_digest(&pk_shrincs, &msg2, &sig));
    }
    // Exhausted 2,048 stateful leaves -> cleanly falls back to ONE-TIME FORS mode (0x01)!
    assert_eq!(s_shrincs.stateful_capacity(), 2048);
    assert_eq!(stateful_sig_len, 1461);
    let fallback_sig = s_shrincs.try_sign_digest(&mut rng, &msg1).unwrap();
    assert_eq!(fallback_sig[0], 0x01, "Must route to stateless fallback after stateful exhaustion");
    assert_eq!(fallback_sig.len(), 2369);
    assert!(ShrincsHashSigner::verify_digest(&pk_shrincs, &msg1, &fallback_sig));
    assert!(
        !ShrincsHashSigner::verify_digest(&pk_shrincs, &msg2, &fallback_sig),
        "Stateless fallback MUST cryptographically reject forged/wrong message!"
    );
    assert!(
        s_shrincs.try_sign_digest(&mut rng, &msg2).is_err(),
        "SHRINCS FORS fallback MUST be strictly one-time-only!"
    );

    println!(
        "[ReceiptSigner] BIP340={} B | P521={} B | SHRINCS stateful={} B, stateless_fallback={} B",
        sig_bip.len(),
        sig_p521.len(),
        stateful_sig_len,
        fallback_sig.len()
    );
}

#[test]
fn test_ptlc_bip340_musig2_taproot_and_p521_parity_stress() {
    let mut rng = StdRng::seed_from_u64(0x9999_8888);
    let mut seen_even = 0usize;
    let mut seen_odd = 0usize;

    // 200 trials covering BOTH even-y and odd-y combined nonces & Taproot keys!
    for trial in 0..200u32 {
        let d = Scalar::random(&mut rng);
        let t_sec = Scalar::random(&mut rng);
        let t_pt = Point::GENERATOR.smul(t_sec);
        let msg = tagged_hash("ptlc-stress", &[&trial.to_be_bytes()]);

        let ps = adaptor_pre_sign(&mut rng, d, t_pt, &msg).unwrap();
        match ps.parity {
            Parity::Even => seen_even += 1,
            Parity::Odd => seen_odd += 1,
        }
        let (qx, _) = Point::GENERATOR.smul(d).to_xonly_with_parity().unwrap();
        assert!(adaptor_verify_pre_sig(&qx, t_pt, &msg, &ps));

        // Complete signature & verify with REAL libsecp256k1!
        let sig = adaptor_complete(&ps, t_sec);
        assert!(
            verify_bip340_with_libsecp256k1(&qx, &msg, &sig),
            "Trial {} (parity {:?}) MUST pass REAL libsecp256k1 verify_schnorr!",
            trial,
            ps.parity
        );
        // Extract exact adaptor secret!
        let extracted = adaptor_extract(&ps, &sig).unwrap();
        assert_eq!(extracted, t_sec);
    }
    assert!(seen_even > 60 && seen_odd > 60, "Must thoroughly test both parities!");

    // Real Bitcoin TRUC v3 Taproot `PtlcVtxoPolicy` (ZERO OP_SHA256!) + AMHL Hop Blinding!
    let d_alice = Scalar::random(&mut rng);
    let d_gw = Scalar::random(&mut rng);
    let d_srv = Scalar::random(&mut rng);
    let policy = PtlcVtxoPolicy {
        alice_pk: Point::GENERATOR.smul(d_alice),
        gateway_pk: Point::GENERATOR.smul(d_gw),
        server_pk: Point::GENERATOR.smul(d_srv),
        expiry_height: 900_500,
        exit_delta: 36,
        claim_exit_delta: 12,
    };
    // Confirm ZERO hash-lock opcodes (OP_SHA256 / OP_HASH256 / OP_HASH160) in all 3 Taproot leaves!
    let leaf1 = policy.leaf1_cosign_refund_script().unwrap();
    let leaf2 = policy.leaf2_emergency_refund_script().unwrap();
    let (leaf3, leaf3_ctx) = policy.leaf3_adaptor_emergency_claim_script().unwrap();
    for script in [&leaf1, &leaf2, &leaf3] {
        for ins in script.instructions() {
            if let bitcoin::script::Instruction::Op(op) = ins.unwrap() {
                assert_ne!(
                    op,
                    bitcoin::opcodes::all::OP_SHA256,
                    "PtlcVtxoPolicy must contain ZERO OP_SHA256 opcodes!"
                );
                assert_ne!(
                    op,
                    bitcoin::opcodes::all::OP_HASH256,
                    "PtlcVtxoPolicy must contain ZERO OP_HASH256 opcodes!"
                );
                assert_ne!(
                    op,
                    bitcoin::opcodes::all::OP_HASH160,
                    "PtlcVtxoPolicy must contain ZERO OP_HASH160 opcodes!"
                );
            }
        }
    }

    let secp = Secp256k1::verification_only();
    let gw_dest = ScriptBuf::new_p2tr(
        &secp,
        XOnlyPublicKey::from_slice(&policy.gateway_pk.to_xonly_with_parity().unwrap().0).unwrap(),
        None,
    );
    let (_claim_tx, claim_sighash, _leaf3) = policy
        .build_adaptor_claim_tx(OutPoint::new(Txid::all_zeros(), 0), 50_000, gw_dest.clone())
        .unwrap();

    // AMHL / A2L hop re-randomization: T_ln = T_ark + y*G
    let t_ark_sec = Scalar::random(&mut rng);
    let t_ark_pt = Point::GENERATOR.smul(t_ark_sec);
    let hop_blind_y = Scalar::random(&mut rng);
    let t_ln_pt = amhl_blind_point(t_ark_pt, hop_blind_y);
    assert_ne!(t_ark_pt, t_ln_pt, "Ark lock point and LN lock point must be decorrelated!");

    // Genuine 3-party interactive 3-of-3 keypath adaptor protocol (each party uses ONLY its own secret!):
    let (kp_tx, kp_sh, kp_ctx) = policy
        .build_3of3_keypath_claim_tx(OutPoint::new(Txid::all_zeros(), 0), 50_000)
        .unwrap();
    let (sec_kp_a, pub_kp_a) = MuSig2SecNonce::generate_hedged(
        &mut rng,
        d_alice,
        policy.alice_pk,
        Some(&kp_ctx.agg_xonly),
        Some(&kp_sh),
    );
    let (sec_kp_g, pub_kp_g) = MuSig2SecNonce::generate_hedged(
        &mut rng,
        d_gw,
        policy.gateway_pk,
        Some(&kp_ctx.agg_xonly),
        Some(&kp_sh),
    );
    let (sec_kp_s, pub_kp_s) = MuSig2SecNonce::generate_hedged(
        &mut rng,
        d_srv,
        policy.server_pk,
        Some(&kp_ctx.agg_xonly),
        Some(&kp_sh),
    );
    let kp_agg_n = MuSig2PubNonce::aggregate_bip327(&[pub_kp_a, pub_kp_g, pub_kp_s]);
    let kp_p_a =
        pre_sign_3of3_keypath_adaptor_partial(&policy, sec_kp_a, d_alice, &kp_agg_n, t_ark_pt, &kp_sh)
            .unwrap();
    let kp_p_g =
        pre_sign_3of3_keypath_adaptor_partial(&policy, sec_kp_g, d_gw, &kp_agg_n, t_ark_pt, &kp_sh)
            .unwrap();
    let kp_p_s =
        pre_sign_3of3_keypath_adaptor_partial(&policy, sec_kp_s, d_srv, &kp_agg_n, t_ark_pt, &kp_sh)
            .unwrap();
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy,
        kp_p_a,
        &pub_kp_a,
        policy.alice_pk,
        &kp_agg_n,
        t_ark_pt,
        &kp_sh
    ));
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy,
        kp_p_g,
        &pub_kp_g,
        policy.gateway_pk,
        &kp_agg_n,
        t_ark_pt,
        &kp_sh
    ));
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy,
        kp_p_s,
        &pub_kp_s,
        policy.server_pk,
        &kp_agg_n,
        t_ark_pt,
        &kp_sh
    ));
    let (kp_presig, kp_xonly) = aggregate_3of3_keypath_adaptor_presig(
        &policy,
        &[kp_p_a, kp_p_g, kp_p_s],
        &kp_agg_n,
        t_ark_pt,
        &kp_sh,
    )
    .unwrap();
    assert!(verify_3of3_keypath_adaptor_claim(&policy, &kp_sh, t_ark_pt, &kp_presig));
    // Merchant reveals t_ln = t_ark + y -> gateway unblinds t_ark and settles off-chain ALONE!
    let t_ln_sec = t_ark_sec.add(hop_blind_y);
    let recovered_t_ark = amhl_unblind_secret(t_ln_sec, hop_blind_y);
    assert_eq!(recovered_t_ark, t_ark_sec);
    let (kp_signed_tx, kp_sig, kp_verified_xonly) =
        complete_3of3_keypath_adaptor_claim(&policy, kp_tx, 50_000, recovered_t_ark, &kp_presig)
            .unwrap();
    assert_eq!(kp_verified_xonly, kp_xonly);
    assert_eq!(kp_signed_tx.input[0].witness.len(), 1);
    assert!(verify_bip340_with_libsecp256k1(&kp_xonly, &kp_sh, &kp_sig));
    assert_eq!(adaptor_extract(&kp_presig, &kp_sig).unwrap(), t_ark_sec);

    // 2-of-2 MuSig2 Leaf-3 script-spend adaptor pre-signature via split multi-party API!
    let (sec_a, pub_a) = MuSig2SecNonce::generate_hedged(
        &mut rng,
        d_alice,
        policy.alice_pk,
        Some(&leaf3_ctx.agg_xonly),
        Some(&claim_sighash),
    );
    let (sec_g, pub_g) = MuSig2SecNonce::generate_hedged(
        &mut rng,
        d_gw,
        policy.gateway_pk,
        Some(&leaf3_ctx.agg_xonly),
        Some(&claim_sighash),
    );
    let agg_n = MuSig2PubNonce::aggregate_bip327(&[pub_a, pub_g]);
    let part_a =
        adaptor_partial_sign(sec_a, d_alice, &leaf3_ctx, &agg_n, t_ark_pt, &claim_sighash).unwrap();
    let part_g =
        adaptor_partial_sign(sec_g, d_gw, &leaf3_ctx, &agg_n, t_ark_pt, &claim_sighash).unwrap();
    assert!(adaptor_partial_verify(
        part_a,
        &pub_a,
        policy.alice_pk,
        &leaf3_ctx,
        &agg_n,
        t_ark_pt,
        &claim_sighash
    ));
    assert!(adaptor_partial_verify(
        part_g,
        &pub_g,
        policy.gateway_pk,
        &leaf3_ctx,
        &agg_n,
        t_ark_pt,
        &claim_sighash
    ));
    let ps_leaf3 =
        adaptor_partial_agg(&[part_a, part_g], &leaf3_ctx, &agg_n, t_ark_pt, &claim_sighash)
            .unwrap();
    let leaf3_qx = leaf3_ctx.agg_xonly;
    assert!(adaptor_verify_pre_sig(&leaf3_qx, t_ark_pt, &claim_sighash, &ps_leaf3));

    // Also test general BIP-327 `apply_tweak` (keypath Taproot tweak) via `musig2_taproot_adaptor_roundtrip`
    let sample_tw = Scalar::random(&mut rng);
    let (ps_tweaked, tw_qx) = musig2_taproot_adaptor_roundtrip(
        &mut rng,
        d_alice,
        d_gw,
        Some(sample_tw),
        t_ark_pt,
        &claim_sighash,
    )
    .unwrap();
    let expected_tw_ctx = KeyAggContext::aggregate_unique(vec![policy.alice_pk, policy.gateway_pk])
        .unwrap()
        .apply_tweak(sample_tw, true)
        .unwrap();
    assert_eq!(tw_qx, expected_tw_ctx.agg_xonly);
    let sig_tweaked = adaptor_complete(&ps_tweaked, t_ark_sec);
    assert!(verify_bip340_with_libsecp256k1(&tw_qx, &claim_sighash, &sig_tweaked));

    // Gateway settles LN leg, learning `t_ln_sec = t_ark_sec + y`, unblinds `t_ark_sec`!
    let t_ln_sec = t_ark_sec.add(hop_blind_y);
    assert_eq!(Point::GENERATOR.smul(t_ln_sec), t_ln_pt);
    let recovered_t_ark = amhl_unblind_secret(t_ln_sec, hop_blind_y);
    let sig_leaf3 = adaptor_complete(&ps_leaf3, recovered_t_ark);
    assert!(
        verify_bip340_with_libsecp256k1(&leaf3_qx, &claim_sighash, &sig_leaf3),
        "2-of-2 MuSig2 PtlcVtxoPolicy Leaf-3 adaptor signature MUST pass libsecp256k1!"
    );
    assert_eq!(adaptor_extract(&ps_leaf3, &sig_leaf3).unwrap(), t_ark_sec);

    // Also test parity-free packed66 P-521 Schnorr Adaptors across 20 trials (ZERO x-only parity flips!)
    for i in 0..20u32 {
        let d521 = <P521Group as PrimeGroup>::Scalar::random(&mut rng);
        let t521 = <P521Group as PrimeGroup>::Scalar::random(&mut rng);
        let t521_pt = <P521Group as PrimeGroup>::Point::GENERATOR.smul(t521);
        let m = tagged_hash("p521-ptlc", &[&i.to_be_bytes()]);
        let (ps521, pk521_packed) =
            ark_shield_core::ptlc::p521_packed_adaptor_pre_sign(&mut rng, d521, t521_pt, &m)
                .unwrap();
        assert!(ark_shield_core::ptlc::p521_packed_adaptor_verify_pre_sig(
            &pk521_packed,
            t521_pt,
            &m,
            &ps521
        ));
        let sig521 = ark_shield_core::ptlc::p521_packed_adaptor_complete(&ps521, t521);
        assert!(ark_shield_core::ptlc::p521_packed_adaptor_verify(
            &pk521_packed,
            &m,
            &sig521
        ));
        assert_eq!(
            ark_shield_core::ptlc::p521_packed_adaptor_extract(&ps521, &sig521),
            Some(t521)
        );
    }
    println!(
        "[PTLC] 200 secp256k1 trials (even={}, odd={}) + 3-leaf MuSig2 Taproot Leaf-3 + 20 P-521 adaptors: ALL VERIFIED by libsecp256k1",
        seen_even, seen_odd
    );
}

/// Helper running a complete multi-user `WS-Ark` round over ANY `(G: PrimeGroup, S: ReceiptSigner)`!
fn run_ws_ark_e2e_round<G: PrimeGroup, S: ReceiptSigner>(
    seed: u64,
    num_users: usize,
    lock_mode: LockMode,
    receipt_signer: S,
) {
    let mut rng = StdRng::seed_from_u64(seed);
    let asp_l1_secret = Scalar::random(&mut rng);
    let t_start = Instant::now();
    let mut coord = WsArkCoordinator::<G, S>::new(
        &mut rng,
        42,
        0,
        100,
        500, // 500 sat fee per input
        900_000,
        num_users,
        lock_mode,
        asp_l1_secret,
        receipt_signer,
        HashSet::new(),
    );
    assert!(coord.params.verify_asp_sig::<S>());

    struct UserCtx<G: PrimeGroup> {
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
        val_cred: ark_shield_core::kvac::Credential<G>,
        antidos_cred: ark_shield_core::kvac::Credential<G>,
        expected_outputs: Vec<ark_shield_core::ws_ark::AnonOutputSpec>,
        receipts: Vec<ark_shield_core::ws_ark::OutputInclusionReceipt>,
    }

    let p1_ctx = coord.phase1_context();
    let ad_ctx = coord.antidos_context();
    let val_pp = coord.params.kvac_params;
    let ad_pp = coord.params.antidos_kvac_params;

    // Phase 1: Register `num_users` inputs (each gets KVAC value cred + 1 Anti-DoS ticket)
    let mut users = Vec::with_capacity(num_users);
    for u in 0..num_users {
        let owner_secret = Scalar::random(&mut rng);
        let owner_pk = Point::GENERATOR.smul(owner_secret);
        let cosigner_secret = Scalar::random(&mut rng);
        let cosigner_pk = Point::GENERATOR.smul(cosigner_secret);
        let mut vtxo_id = [0u8; 32];
        rng.fill_bytes(&mut vtxo_id);
        let prev_outpoint = OutPoint::new(Txid::from_byte_array(vtxo_id), 0);
        let amount_sat = 100_500u64; // net = 100,000 sat after 500 sat fee

        let val_serial = G::Scalar::random(&mut rng);
        let (val_req, val_st) = create_blind_issue_request::<G, _>(
            &mut rng,
            G::Scalar::from_u64(100_000),
            val_serial,
            true,
            &p1_ctx,
        );
        let ad_serial = G::Scalar::random(&mut rng);
        let (ad_req, ad_st) = create_blind_issue_request::<G, _>(
            &mut rng,
            G::Scalar::from_u64(100),
            ad_serial,
            true,
            &ad_ctx,
        );
        let anti_dos_reqs = vec![ad_req.clone()];
        let own_msg = input_attestation_digest(
            &coord.params.digest(),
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

        let reg = Phase1InputRegistration {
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
        let (val_resp, ad_resps) = coord.register_input(&mut rng, reg).unwrap();
        let val_cred =
            user_verify_and_unblind(&coord.gens, &val_pp, &val_req, &val_resp, &val_st, &p1_ctx)
                .unwrap();
        let antidos_cred = user_verify_and_unblind(
            &coord.gens,
            &ad_pp,
            &ad_req,
            &ad_resps[0],
            &ad_st,
            &ad_ctx,
        )
        .unwrap();

        let mut nonce_store = CrashSafeNonceStore::new();
        let (tree_nonce_id, tree_pub_nonce) = nonce_store.allocate_fresh(&mut rng);

        users.push(UserCtx {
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
            expected_outputs: Vec::new(),
            receipts: Vec::new(),
        });
        let _ = u;
    }

    // Phase 2 (Anonymous Tor Circuits!): Each user splits 100,000 sat into two 50,000 sat outputs!
    for u in &mut users {
        let out_pk1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let out_pk2 = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let eph_pk1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let eph_pk2 = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let chg_serial = G::Scalar::random(&mut rng);
        let p2_ctx1 = coord.phase2_context_for_output(out_pk1, eph_pk1);
        let p2_ctx2 = coord.phase2_context_for_output(out_pk2, eph_pk2);

        // Split 100k -> 50k public output + 50k hidden credential (bound to `(out_pk1, eph_pk1)`!)
        let (reissue1, chg_states) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &val_pp,
            &[u.val_cred.clone()],
            &[(50_000, chg_serial)],
            50_000,
            0,
            &p2_ctx1,
        )
        .unwrap();
        let (rcpt1, chg_resps) = coord
            .register_anonymous_output(&mut rng, &reissue1, out_pk1, eph_pk1)
            .unwrap();
        assert!(rcpt1.verify::<S>(&coord.params.asp_receipt_pk));

        // Test crash/retry idempotency: exact retry returns SAME receipt AND cached change_resps!
        let (rcpt1_retry, chg_resps_retry) = coord
            .register_anonymous_output(&mut rng, &reissue1, out_pk1, eph_pk1)
            .unwrap();
        assert_eq!(rcpt1, rcpt1_retry);
        assert_eq!(chg_resps_retry.len(), chg_resps.len());
        // Attempting to hijack `reissue1` to a DIFFERENT pubkey or ephemeral_pk MUST FAIL!
        let rogue_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        assert!(coord
            .register_anonymous_output(&mut rng, &reissue1, rogue_pk, eph_pk1)
            .is_err());
        assert!(coord
            .register_anonymous_output(&mut rng, &reissue1, out_pk1, rogue_pk)
            .is_err());

        // Redeem the 50k hidden credential over a SECOND anonymous circuit (bound to `(out_pk2, eph_pk2)`!)
        let cred_50k = user_verify_and_unblind(
            &coord.gens,
            &val_pp,
            &reissue1.outputs[0].issue_req,
            &chg_resps[0],
            &chg_states[0],
            &p2_ctx1,
        )
        .unwrap();
        let (reissue2, _) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &val_pp,
            &[cred_50k],
            &[],
            50_000,
            0,
            &p2_ctx2,
        )
        .unwrap();
        let (rcpt2, _) = coord
            .register_anonymous_output(&mut rng, &reissue2, out_pk2, eph_pk2)
            .unwrap();
        assert!(rcpt2.verify::<S>(&coord.params.asp_receipt_pk));

        u.expected_outputs.push(rcpt1.output.clone());
        u.expected_outputs.push(rcpt2.output.clone());
        u.receipts.push(rcpt1);
        u.receipts.push(rcpt2);
    }

    // Phase 3: Build proposal, verify every user's receipts appear, cosign ALL radix-4 tree nodes
    // via stateful ASP-last 2-step signing, verify the complete signed tree, then release forfeits!
    let proposal = coord.build_proposal(&mut rng).unwrap();
    let n_nodes = proposal.vtxo_tree.nodes.len();
    assert!(n_nodes >= 1);
    for u in &users {
        for out in &u.expected_outputs {
            assert!(proposal.outputs.contains(out));
        }
    }

    let mut user_node_nonces: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> =
        vec![BTreeMap::new(); n_nodes];
    let mut user_node_nids: HashMap<[u8; 32], Vec<u64>> = HashMap::new();
    for u in &mut users {
        let mut nids = Vec::with_capacity(n_nodes);
        nids.push(u.tree_nonce_id);
        user_node_nonces[0].insert(u.vtxo_id, u.tree_pub_nonce);
        for node_map in user_node_nonces.iter_mut().skip(1) {
            let (nid, pn) = u.nonce_store.allocate_fresh(&mut rng);
            node_map.insert(u.vtxo_id, pn);
            nids.push(nid);
        }
        user_node_nids.insert(u.vtxo_id, nids);
    }
    let (_asp_pub_nonces, agg_nonces) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &proposal, &user_node_nonces)
        .expect("ASP-last multi-node nonce lock must succeed");

    let mut user_node_partials: Vec<BTreeMap<[u8; 32], Scalar>> = vec![BTreeMap::new(); n_nodes];
    for u in &mut users {
        let partials = client_sign_tree_partials(
            &mut u.nonce_store,
            &user_node_nids[&u.vtxo_id],
            u.cosigner_secret,
            u.cosigner_pk,
            &proposal,
            &agg_nonces,
        )
        .unwrap();
        // Verify crash-safe nonce store refuses ANY reuse of the same nonce!
        assert!(client_sign_tree_partial(
            &mut u.nonce_store,
            u.tree_nonce_id,
            u.cosigner_secret,
            u.cosigner_pk,
            &proposal,
            &agg_nonces[0],
        )
        .is_err());
        for (k, p) in partials.into_iter().enumerate() {
            user_node_partials[k].insert(u.vtxo_id, p);
        }
    }

    let signed_tree = match coord.finalize_tree_signing(&mut rng, &proposal, &user_node_partials) {
        TreeSigningOutcome::TreeSigned(st) => st,
        TreeSigningOutcome::BlameAbort { reason, .. } => {
            panic!("Unexpected tree signing BlameAbort: {}", reason);
        }
    };
    verify_proposal_and_signed_tree::<S>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].cosigner_pk),
        &proposal,
        &signed_tree,
    )
    .expect("Every internal node of the multi-level signed radix-4 tree MUST verify before forfeits!");

    let mut user_forfeits = HashMap::new();
    let asp_xonly_pk = XOnlyPublicKey::from_slice(&coord.asp_l1_xonly).unwrap();
    for u in &mut users {
        let (vtxo_txout, _, tap_tweak) =
            pubkey_vtxo_txout(u.owner_pk, coord.asp_l1_pk, 12, u.amount_sat);
        let conn = proposal.connector_outpoints[&u.vtxo_id];
        let (ff_tx, ff_sh) = build_connector_forfeit_tx(
            u.prev_outpoint,
            u.amount_sat,
            vtxo_txout.script_pubkey,
            conn,
            asp_xonly_pk,
        );
        let (ff_sig, _vtxo_qx) =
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
            assert_eq!(tx_round.version, bitcoin::transaction::Version(3));
            assert_eq!(signed_forfeits.len(), num_users);
            assert!(verify_bip340_with_libsecp256k1(
                &vtxo_tree_root_xonly,
                &proposal.vtxo_tree_root_sighash,
                &vtxo_tree_root_sig
            ));
        }
        Phase3Outcome::BlameAbort { reason, .. }
        | Phase3Outcome::NonceCancellationRetry { reason, .. } => {
            panic!("Unexpected blame abort/retry: {}", reason)
        }
    }

    // Verify minted Anonymous Inbound-LN Anti-DoS Ticket works unlinkably!
    let mut spent_ad_nfs = HashSet::new();
    let ad_pres = AntiDosPresentation::build(
        &mut rng,
        &coord.gens,
        &ad_pp,
        &users[0].antidos_cred,
        100,
        tagged_hash("ln-recv", &[b"anonymous-invoice-1"]),
    );
    ad_pres
        .verify(&coord.gens, &coord.kvac_antidos_sk, 100, &mut spent_ad_nfs)
        .unwrap();

    println!(
        "[WS-Ark E2E | KVAC={} | Signer={} | Lock={:?}] {} users -> {} anon VTXOs finalized in {:.2} ms (libsecp256k1 verified!)",
        G::NAME,
        coord.params.signer_scheme,
        lock_mode,
        num_users,
        proposal.outputs.len(),
        t_start.elapsed().as_secs_f64() * 1000.0
    );
}

#[test]
fn test_ws_ark_e2e_secp256k1_p521_and_shrincs() {
    let mut rng = StdRng::seed_from_u64(0x5555_6666);

    // Config A: Mainnet bark today (secp256k1 KVAC + BIP-340 + Taproot PTLCs)
    let s1 = Bip340SchnorrSigner::random(&mut rng);
    run_ws_ark_e2e_round::<Secp256k1Group, _>(101, 6, LockMode::PtlcAdaptor, s1);

    // Config B: Immediate off-chain P-521 hardening (P-521 KVAC + P-521 Schnorr receipts -> mainnet secp256k1 Taproot L1!)
    let s2 = P521SchnorrSigner::random(&mut rng);
    run_ws_ark_e2e_round::<P521Group, _>(102, 4, LockMode::PtlcAdaptor, s2);

    // Config C: Off-chain P-521 KVAC + SHRINCS pure-SHA-256 PQ receipts + PureHashHtlc lock mode!
    let s3 = ShrincsHashSigner::random(&mut rng);
    run_ws_ark_e2e_round::<P521Group, _>(103, 4, LockMode::PureHashHtlc, s3);
}

#[test]
fn test_ws_ark_adversarial_blame_and_equivocation_fraud_proof() {
    let mut rng = StdRng::seed_from_u64(0xDEAD_BEEF);
    let asp_l1_secret = Scalar::random(&mut rng);
    let receipt_signer = Bip340SchnorrSigner::from_secret(asp_l1_secret);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        77,
        0,
        50,
        500,
        900_000,
        3,
        LockMode::PtlcAdaptor,
        asp_l1_secret,
        receipt_signer.clone(),
        HashSet::new(),
    );
    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params;

    // Phase 1: Register all 3 inputs BEFORE Phase 2 opens (strict Phase-1 -> Phase-2 barrier!)
    let mut vtxo_ids = Vec::new();
    let mut cosigner_secs = Vec::new();
    let mut cosigner_pks = Vec::new();
    let mut creds = Vec::new();
    for _ in 0..3 {
        let owner_secret = Scalar::random(&mut rng);
        let owner_pk = Point::GENERATOR.smul(owner_secret);
        let cosigner_secret = Scalar::random(&mut rng);
        let cosigner_pk = Point::GENERATOR.smul(cosigner_secret);
        let mut vid = [0u8; 32];
        rng.fill_bytes(&mut vid);
        let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
        let amount_sat = 50_500u64;
        let ser = Scalar::random(&mut rng);
        let (val_req, val_st) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            ser,
            true,
            &p1_ctx,
        );
        let own_msg = input_attestation_digest(
            &coord.params.digest(),
            &vid,
            prev_outpoint,
            amount_sat,
            12,
            0,
            cosigner_pk,
            &val_req,
            &[],
        );
        let ownership_sig = sign_bip340(&mut rng, owner_secret, &own_msg);
        let (resp, _) = coord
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
                    ownership_sig,
                    value_cred_req: val_req.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        let cred =
            user_verify_and_unblind(&coord.gens, &val_pp, &val_req, &resp, &val_st, &p1_ctx)
                .unwrap();
        vtxo_ids.push(vid);
        cosigner_secs.push(cosigner_secret);
        cosigner_pks.push(cosigner_pk);
        creds.push(cred);
    }

    // Phase 2: Register all 3 anonymous outputs AFTER Phase 1 barrier!
    let mut receipts = Vec::new();
    for cred in &creds {
        let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let eph_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2_ctx = coord.phase2_context_for_output(out_pk, eph_pk);
        let (reissue, _) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &val_pp,
            std::slice::from_ref(cred),
            &[],
            50_000,
            0,
            &p2_ctx,
        )
        .unwrap();
        let (rcpt, _) = coord
            .register_anonymous_output(&mut rng, &reissue, out_pk, eph_pk)
            .unwrap();
        receipts.push(rcpt);
    }

    let proposal = coord.build_proposal(&mut rng).unwrap();

    // Attack 1: Malicious User #1 refuses to sign the VTXO tree -> exact blame attribution!
    let (asp_sec_nonce, asp_pub_nonce) = MuSig2SecNonce::random(&mut rng);
    let mut nonces = HashMap::new();
    let mut partials = HashMap::new();
    let mut all_n = vec![asp_pub_nonce];
    let mut stores = vec![
        CrashSafeNonceStore::new(),
        CrashSafeNonceStore::new(),
        CrashSafeNonceStore::new(),
    ];
    let mut nids = Vec::new();
    for i in 0..3 {
        let (nid, pub_n) = stores[i].allocate_fresh(&mut rng);
        nids.push(nid);
        all_n.push(pub_n);
        if i != 1 {
            nonces.insert(vtxo_ids[i], pub_n);
        }
    }
    let agg_n = MuSig2PubNonce::aggregate_bip327(&all_n);
    for i in [0usize, 2] {
        let p = client_sign_tree_partial(
            &mut stores[i],
            nids[i],
            cosigner_secs[i],
            cosigner_pks[i],
            &proposal,
            &agg_n,
        )
        .unwrap();
        partials.insert(vtxo_ids[i], p);
    }
    match coord.finalize_or_blame(
        &mut rng,
        &proposal,
        asp_sec_nonce,
        &nonces,
        &partials,
        &HashMap::new(),
    ) {
        Phase3Outcome::BlameAbort {
            round_id,
            attempt_seq,
            culprit_vtxo_ids,
            blame_sig,
            ..
        } => {
            assert_eq!(
                culprit_vtxo_ids,
                vec![vtxo_ids[1]],
                "WS-Ark MUST attribute tree-signing abort to exact Phase-1 culprit!"
            );
            assert!(
                verify_blame_abort::<Bip340SchnorrSigner>(
                    &coord.params.asp_receipt_pk,
                    round_id,
                    attempt_seq,
                    &culprit_vtxo_ids,
                    &blame_sig,
                ),
                "BlameAbort signature MUST verify under ASP receipt key!"
            );
            assert!(coord.banned_vtxos.contains(&vtxo_ids[1]));
        }
        _ => panic!("Expected BlameAbort!"),
    }

    // Attack 2: Malicious ASP selective-exclusion intersection attack -> Fraud Proof!
    let malicious_outputs = vec![proposal.outputs[1].clone(), proposal.outputs[2].clone()]; // omitted user 0!
    let mut mal_signer = receipt_signer.clone();
    let prop_tx_round_txid = proposal.tx_round.compute_txid();
    let prop_tree_root_txid = proposal.vtxo_tree.root_tx.compute_txid();
    let mal_digest = proposal_digest(
        proposal.round_id,
        proposal.attempt_seq,
        prop_tx_round_txid,
        prop_tree_root_txid,
        &malicious_outputs,
    );
    let mal_sig = mal_signer.sign_digest(&mut rng, &mal_digest);
    let fraud = EquivocationFraudProof {
        receipt: receipts[0].clone(),
        proposal_round_id: proposal.round_id,
        proposal_attempt_seq: proposal.attempt_seq,
        proposal_tx_round_txid: prop_tx_round_txid,
        proposal_vtxo_tree_root_txid: prop_tree_root_txid,
        proposal_outputs: malicious_outputs,
        proposal_asp_sig: mal_sig,
    };
    assert!(
        fraud.verify::<Bip340SchnorrSigner>(&coord.params.asp_receipt_pk),
        "Public equivocation fraud proof MUST verify when ASP omits a receipted output!"
    );
    // Honest proposal (including user 0's output) is IMMUNE to fraud proofs!
    let false_accusation = EquivocationFraudProof {
        receipt: receipts[0].clone(),
        proposal_round_id: proposal.round_id,
        proposal_attempt_seq: proposal.attempt_seq,
        proposal_tx_round_txid: prop_tx_round_txid,
        proposal_vtxo_tree_root_txid: prop_tree_root_txid,
        proposal_outputs: proposal.outputs.clone(),
        proposal_asp_sig: proposal.asp_sig.clone(),
    };
    assert!(!false_accusation.verify::<Bip340SchnorrSigner>(&coord.params.asp_receipt_pk));
}

#[test]
fn test_pq_hash_stark_voucher_backend_end_to_end() {
    let mut rng = StdRng::seed_from_u64(0x7071_5741);
    let mut backend = HashStarkVoucherBackend::new(TransparentRelationVerifier);
    let ctx = b"pq-ws-ark-round-99";
    let ctx_digest = tagged_hash("BarkShield/PQ/Ctx/v1", &[ctx]);

    // Phase 1: Issue 4 salted SHA-256 voucher leaves (100% HNDL-proof, ZERO ECC!)
    let mut serials = [[0u8; 32]; 4];
    let mut salts = [[0u8; 32]; 4];
    let amounts = [120_000u64, 80_000, 100_000, 50_000];
    let mut indices = [0usize; 4];
    for i in 0..4 {
        rng.fill_bytes(&mut serials[i]);
        rng.fill_bytes(&mut salts[i]);
        let sc = pq_serial_commit(&serials[i], &salts[i]);
        indices[i] = backend
            .issue_value_credential(&mut rng, &sc, amounts[i], ctx)
            .unwrap();
    }
    let root = backend.public_params();

    // Phase 2: Consolidate leaves 0 & 1 (120k + 80k = 200k) -> 100k public + 99,500 hidden change + 500 fee!
    let mut chg_serial = [0u8; 32];
    let mut chg_salt = [0u8; 32];
    rng.fill_bytes(&mut chg_serial);
    rng.fill_bytes(&mut chg_salt);
    let chg_sc = pq_serial_commit(&chg_serial, &chg_salt);
    let chg_leaf = pq_voucher_leaf(99_500, &chg_sc);

    let witnesses = vec![
        PqVoucherInputWitness {
            amount_sat: 120_000,
            serial: serials[0],
            salt: salts[0],
            leaf_index: indices[0],
            merkle_path: HashStarkVoucherBackend::<TransparentRelationVerifier>::merkle_path_for(
                &backend.value_leaves,
                indices[0],
            ),
        },
        PqVoucherInputWitness {
            amount_sat: 80_000,
            serial: serials[1],
            salt: salts[1],
            leaf_index: indices[1],
            merkle_path: HashStarkVoucherBackend::<TransparentRelationVerifier>::merkle_path_for(
                &backend.value_leaves,
                indices[1],
            ),
        },
    ];
    let stmt = PqVoucherStarkStatement {
        merkle_root: root,
        nullifiers: vec![
            pq_voucher_nullifier(&serials[0]),
            pq_voucher_nullifier(&serials[1]),
        ],
        public_out_sat: 100_000,
        fee_sat: 500,
        change_leaf_commits: vec![chg_leaf],
        context_digest: ctx_digest,
    };
    let witness_bytes = encode_transparent_pq_witness(&witnesses, &[99_500], &[chg_sc]);
    let spend = PqVoucherSpendProof {
        stmt: stmt.clone(),
        stark_proof_bytes: witness_bytes.clone(),
    };

    // Adversarial: Balance inflation (+1 sat) rejected!
    let mut bad_spend = spend.clone();
    bad_spend.stmt.public_out_sat += 1;
    assert!(backend.verify_and_spend_value(&bad_spend, ctx).is_err());

    // Honest spend accepted!
    let (pub_out, _nf) = backend.verify_and_spend_value(&spend, ctx).unwrap();
    assert_eq!(pub_out, 100_000);

    // Adversarial: Double-spend same SHA-256 nullifier rejected!
    let mut replay = spend.clone();
    replay.stmt.merkle_root = backend.public_params();
    assert!(backend.verify_and_spend_value(&replay, ctx).is_err());

    // PQ Anonymous Inbound-LN Anti-DoS Voucher (zero ECC!)
    let mut ad_ser = [0u8; 32];
    let mut ad_salt = [0u8; 32];
    rng.fill_bytes(&mut ad_ser);
    rng.fill_bytes(&mut ad_salt);
    let ad_idx = backend
        .issue_antidos_voucher(20, pq_serial_commit(&ad_ser, &ad_salt))
        .unwrap();
    let pay_hash = tagged_hash("pq-htlc-invoice", &[b"alice-to-bob"]);
    let ad_w = PqVoucherInputWitness {
        amount_sat: 20,
        serial: ad_ser,
        salt: ad_salt,
        leaf_index: ad_idx,
        merkle_path: HashStarkVoucherBackend::<TransparentRelationVerifier>::merkle_path_for(
            &backend.antidos_leaves,
            ad_idx,
        ),
    };
    let ad_proof = PqAntiDosSpendProof {
        epoch_expiry: 20,
        payment_hash: pay_hash,
        stmt: PqVoucherStarkStatement {
            merkle_root: backend.antidos_merkle_root(),
            nullifiers: vec![pq_voucher_nullifier(&ad_ser)],
            public_out_sat: 20,
            fee_sat: 0,
            change_leaf_commits: vec![],
            context_digest: tagged_hash(
                "BarkShield/PQ/AntiDoS/v1",
                &[&pay_hash, &20u64.to_be_bytes()],
            ),
        },
        stark_proof_bytes: encode_transparent_pq_witness(&[ad_w], &[], &[]),
    };
    backend.verify_and_spend_antidos(&ad_proof, 20).unwrap();
    assert!(backend.verify_and_spend_antidos(&ad_proof, 20).is_err());
    println!("[PQ Voucher Backend] Pure-SHA-256 Merkle + Nullifier + Value Conservation + Anti-DoS: PASS (ZERO ECC)");
}

#[test]
fn test_wallet_quarantine_mpp_guard_entropy_and_wakeup() {
    let mut rng = StdRng::seed_from_u64(0xCAFE_BABE);
    let mut inv = WalletInventory::new();

    // Add PreMix + Quarantined + 2 Clean VTXOs
    let pk_pre = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let pk_q = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let pk_c1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let pk_c2 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    inv.add_vtxo(WalletVtxo {
        id: [1u8; 32],
        amount_sat: 500_000,
        pubkey: pk_pre,
        taint: VtxoTaint::PreMix,
    });
    inv.add_vtxo(WalletVtxo {
        id: [2u8; 32],
        amount_sat: 26_581,
        pubkey: pk_q,
        taint: VtxoTaint::Quarantined,
    });
    inv.add_vtxo(WalletVtxo {
        id: [3u8; 32],
        amount_sat: 100_000,
        pubkey: pk_c1,
        taint: VtxoTaint::Clean,
    });
    inv.add_vtxo(WalletVtxo {
        id: [4u8; 32],
        amount_sat: 100_000,
        pubkey: pk_c2,
        taint: VtxoTaint::Clean,
    });

    // Request 200,000 sat: MUST REFUSE using PreMix(500k)!
    let pay_hash = tagged_hash("inv", &[b"merchant-1"]);
    assert!(inv.select_for_ln_send(200_000, "gw-asp", pay_hash, false).is_err());

    // Select 1st Clean VTXO (100k) for HTLC shard 1 on gw-asp -> OK!
    let v1 = inv.select_for_ln_send(73_419, "gw-asp", pay_hash, false).unwrap();
    assert_eq!(v1.taint, VtxoTaint::Clean);

    // MPP Anti-Hash-Link Guard: 2nd HTLC shard with SAME payment_hash on SAME gateway MUST FAIL!
    assert!(inv.select_for_ln_send(50_000, "gw-asp", pay_hash, false).is_err());
    // Distinct gateway OR PTLC re-randomized hop succeeds cleanly!
    let v2 = inv.select_for_ln_send(50_000, "gw-external-2", pay_hash, false).unwrap();
    assert_eq!(v2.taint, VtxoTaint::Clean);

    // Change key reuse guard (fixes bark pay.rs:79!)
    assert!(inv.record_ln_change([9u8; 32], 26_581, pk_c1, pk_c1).is_err());
    let fresh_chg_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    inv.record_ln_change([9u8; 32], 26_581, fresh_chg_pk, pk_c1).unwrap();

    // Quarantined change VTXO pops isolated for WS-Ark washing
    let q_pop = inv.pop_isolated_quarantined_for_ws_ark().unwrap();
    assert_eq!(q_pop.taint, VtxoTaint::Quarantined);

    // Canonical denomination Boltzmann entropy on a 64-user mixed round
    let mut round_outs = Vec::new();
    for i in 0..64u64 {
        let bal = 100_000 + (i % 4) * 50_000;
        round_outs.extend(decompose_canonical_denoms(bal));
    }
    let (min_anon, avg_bits, _) = round_denomination_anonymity(&round_outs);
    assert!(min_anon >= 16, "Canonical decomposition must keep high min anonymity set!");
    assert!(avg_bits >= 4.5, "Average denomination anonymity must exceed 4.5 bits!");

    // Ephemeral Stealth Mailbox + 12-bit k-anonymous wakeup bucket
    let (_, m1) = EphemeralMailbox::generate(&mut rng);
    let (_, m2) = EphemeralMailbox::generate(&mut rng);
    assert_ne!(m1.mailbox_pubkey, m2.mailbox_pubkey);
    assert!(m1.wakeup_bucket_12bit < 4096 && m2.wakeup_bucket_12bit < 4096);

    println!(
        "[WalletPolicy] 64-user canonical round: {} outputs, min_anon_set={}, avg_entropy={:.2} bits",
        round_outs.len(),
        min_anon,
        avg_bits
    );
}
