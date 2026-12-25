//! Comprehensive E2E, multi-curve (`secp256k1` + `NIST P-521`), and red-team regression
//! suite for `[H1]` `HA-KVAC` OAFE inside `ark-shield-core`.

use ark_shield_core::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use ark_shield_core::kvac::KvacGens;
use ark_shield_core::oafe::round::sign_oafe_input_attestations;
use ark_shield_core::oafe::{
    build_oafe_round_tx, check_expiry_guard, check_single_root_batch,
    complete_and_verify_leaf_claim, estimate_flat_connector_round_vsize, estimated_signed_vsize,
    ha_build_reissue_request, ha_build_show_direct, ha_create_blind_issue_request,
    ha_issuer_blind_issue, ha_process_reissue, ha_user_verify_and_unblind,
    ha_verify_blind_issue_request, ha_verify_show_direct, merge_weight, run_user_phase1_and_2b,
    run_user_phase4_forfeit, verify_all_leaf_adaptors, ForfeitWalEntry, HaBlindIssueRequest,
    HaBlindIssueResponse, HaCredential, HaIssuerPublicParams, HaIssuerSecretKey, HaShowDirect,
    HaShowHidden, HarkAdaptorLeafPolicy, OafeCoordinator, OafeReissueRequest, OldVtxo,
    TRUC_V3_MAX_CHILD_VSIZE, TRUC_V3_MAX_PARENT_VSIZE,
};
use ark_shield_core::ptlc::{
    adaptor_complete, adaptor_partial_sign, sign_bip340, verify_bip340_with_libsecp256k1,
    MuSig2AggNonce, MuSig2PubNonce, MuSig2SecNonce,
};
use ark_shield_core::secp_group::{Point, Scalar, Secp256k1Group, VALUE_BOUND};
use ark_shield_core::wire::{CanonicalWire, MAX_WIRE_BYTES};
use ark_shield_core::ws_ark::{p2a_fee_anchor_script, P2TR_DUST_SAT};
use bitcoin::hashes::Hash;
use bitcoin::secp256k1::Secp256k1;
use bitcoin::{OutPoint, ScriptBuf, Txid};
use rand::rngs::StdRng;
use rand::{RngCore, SeedableRng};
use zeroize::Zeroize;

fn dummy_outpoint(idx: u32) -> OutPoint {
    let mut b = [0u8; 32];
    b[0..4].copy_from_slice(&idx.to_be_bytes());
    b[31] = 0xA5;
    OutPoint {
        txid: Txid::from_byte_array(b),
        vout: idx & 3,
    }
}

fn p2tr_spk(pk: Point) -> ScriptBuf {
    let secp = Secp256k1::verification_only();
    let xonly = pk.to_xonly_pk().expect("non-identity pk");
    ScriptBuf::new_p2tr(&secp, xonly, None)
}

fn make_old_vtxo(idx: u32, amt: u64, user_pk: Point, asp_pk: Point, exp: u32) -> OldVtxo {
    OldVtxo::new(dummy_outpoint(idx), amt, user_pk, asp_pk, exp, 12).expect("valid OldVtxo")
}

#[test]
fn oafe_e2e_zero_connector_taproot_and_truc_policy() {
    let mut rng = StdRng::seed_from_u64(0x0AFE_1001);
    let mut coord = OafeCoordinator::new(&mut rng, b"oafe-e2e-round");
    let u_sk = Scalar::random(&mut rng);
    let u_pk = Point::GENERATOR.smul(u_sk);
    let asp_sweep = p2tr_spk(coord.asp_pk);
    let old = vec![make_old_vtxo(1, 50_000, u_pk, coord.asp_pk, 1_000)];

    // Zero-connector TRUC v3 tx_round is constant 154 vB regardless of N.
    let round_tx = build_oafe_round_tx(
        dummy_outpoint(999),
        p2tr_spk(coord.asp_pk),
        50_000,
        p2tr_spk(u_pk),
        10_000,
    )
    .unwrap();
    let vsize = estimated_signed_vsize(&round_tx);
    assert_eq!(vsize, 154);
    assert!(vsize <= TRUC_V3_MAX_PARENT_VSIZE);
    assert_eq!(
        estimate_flat_connector_round_vsize(500, vsize),
        154 + 21_500
    );

    // Phase 1 -> 2b -> 3 -> 4
    let run = run_user_phase1_and_2b(&mut rng, &mut coord, old.clone(), u_sk, 2_000).unwrap();
    let leaf_op = dummy_outpoint(50);
    let dest = p2tr_spk(u_pk);
    let _ = coord
        .phase3_publish_proposal(
            &mut rng,
            Txid::from_byte_array([0x40; 32]),
            Txid::from_byte_array([0x49; 32]),
        )
        .unwrap();
    let pre_sigs = coord
        .phase3_sign_all_leaves(
            &mut rng,
            std::slice::from_ref(&run.leaf),
            &[leaf_op],
            std::slice::from_ref(&dest),
        )
        .unwrap();
    assert!(verify_all_leaf_adaptors(
        std::slice::from_ref(&run.leaf),
        &[leaf_op],
        std::slice::from_ref(&dest),
        &pre_sigs
    ));

    let (wal, ff_sigs, y_opt) = run_user_phase4_forfeit(
        &mut rng,
        &mut coord,
        run.batch_id,
        &old,
        u_sk,
        &asp_sweep,
        900,
        12,
        10,
        2_000,
        true,
    )
    .unwrap();
    let y_batch = y_opt.unwrap();
    assert_eq!(wal[0].extract_y_batch(&ff_sigs[0]).unwrap(), y_batch);

    // Check TRUC v3 forfeit tx policy (fee == 0, 0 sat P2A, vsize <= 1000 vB).
    let mut ff_tx = old[0].build_forfeit_tx(asp_sweep).unwrap();
    ff_tx.input[0].witness.push(ff_sigs[0].as_ref());
    assert_eq!(ff_tx.output[1].script_pubkey, p2a_fee_anchor_script());
    assert_eq!(ff_tx.output[1].value.to_sat(), 0);
    assert!(ff_tx.vsize() <= TRUC_V3_MAX_CHILD_VSIZE);

    // Complete HarkAdaptorLeaf claim witness & verify both BIP-340 sigs on libsecp256k1.
    let t_secret = run.alpha_out.mul(y_batch).add(run.beta_out);
    assert_eq!(Point::GENERATOR.smul(t_secret), run.leaf.adaptor_pt);
    let claim_unsigned = run.leaf.build_claim_tx(leaf_op, dest.clone()).unwrap();
    let claim_sh = run.leaf.unlock_sighash(&claim_unsigned).unwrap();
    let user_sig = sign_bip340(&mut rng, u_sk, &claim_sh);
    let (claim_signed, _) =
        complete_and_verify_leaf_claim(&run.leaf, leaf_op, dest, &pre_sigs[0], t_secret, &user_sig)
            .unwrap();
    assert_eq!(claim_signed.input[0].witness.len(), 4);
    assert!(claim_signed.vsize() <= TRUC_V3_MAX_CHILD_VSIZE);
}

fn reissue_splits_and_merge_for_group<G: PrimeGroup>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let ctx = b"oafe-reissue-matrix";
    let gens = KvacGens::<G>::standard();
    let sk = HaIssuerSecretKey::<G>::random_locked(&mut rng);
    let pp = sk.public_params(&gens);

    let y = G::Scalar::random(&mut rng);
    let y_pt = G::Point::GENERATOR.smul(y);
    let batch_id = [0x33u8; 32];
    let (req1, st1, mut r1) =
        ha_create_blind_issue_request::<G, _>(&mut rng, 100_000, true, ctx).unwrap();
    r1.zeroize();
    let resp1 = ha_issuer_blind_issue(&mut rng, &sk, &req1, Some(y_pt), Some(y), ctx).unwrap();
    let root_cred = ha_user_verify_and_unblind(
        &pp,
        &req1,
        &resp1,
        &st1,
        100_000,
        true,
        Some(y_pt),
        G::Scalar::ONE,
        G::Scalar::ZERO,
        Some(batch_id),
        ctx,
    )
    .unwrap();

    // Test 1->1, 1->2, 1->3, and 1->4 splits using AggregatedBulletproof51<G>.
    let cases: &[&[u64]] = &[
        &[100_000],
        &[40_000, 60_000],
        &[20_000, 30_000, 50_000],
        &[10_000, 20_000, 30_000, 40_000],
    ];
    let mut two_out_creds: Option<(HaCredential<G>, HaCredential<G>)> = None;

    for outs in cases {
        let mut asp_nonce = [0u8; 32];
        rng.fill_bytes(&mut asp_nonce);
        let (re_req, re_st) =
            ha_build_reissue_request(&mut rng, &pp, asp_nonce, &[&root_cred], outs, ctx).unwrap();
        let (resps, nfs) = ha_process_reissue(&mut rng, &sk, &asp_nonce, &re_req, ctx).unwrap();
        assert_eq!(nfs.len(), 1);
        assert_eq!(resps.len(), outs.len());
        let mut out_creds = Vec::new();
        for (j, &amt) in outs.iter().enumerate() {
            let out_ctx = [ctx.as_slice(), b"out", &(j as u32).to_be_bytes()].concat();
            let c = ha_user_verify_and_unblind(
                &pp,
                &re_req.out_requests[j],
                &resps[j],
                &re_st.out_states[j],
                amt,
                false,
                Some(re_st.expected_t_comb),
                re_st.combined_alpha,
                re_st.combined_beta,
                re_st.root_batch_id,
                &out_ctx,
            )
            .unwrap();
            let (show, alpha_out, beta_out) = ha_build_show_direct(&mut rng, &pp, &c, ctx).unwrap();
            assert!(ha_verify_show_direct(&sk, &show, true, ctx));
            let t_sec = alpha_out.mul(y).add(beta_out);
            assert_eq!(G::Point::GENERATOR.smul(t_sec), show.t_pt.unwrap());
            out_creds.push(c);
        }
        if outs.len() == 2 {
            // Sibling credentials MUST have distinct issuer-randomized m2.
            assert_ne!(out_creds[0].m2, out_creds[1].m2);
            assert_ne!(resps[0].s_asp, resps[1].s_asp);
            let c1 = out_creds.pop().unwrap();
            let c0 = out_creds.pop().unwrap();
            two_out_creds = Some((c0, c1));
        }
    }

    // 2->1 single-root merge back to 100,000 sat!
    let (c0, c1) = two_out_creds.unwrap();
    let mut asp_nonce = [0u8; 32];
    rng.fill_bytes(&mut asp_nonce);
    let (merge_req, merge_st) =
        ha_build_reissue_request(&mut rng, &pp, asp_nonce, &[&c0, &c1], &[100_000], ctx).unwrap();
    let (merge_resps, merge_nfs) =
        ha_process_reissue(&mut rng, &sk, &asp_nonce, &merge_req, ctx).unwrap();
    assert_eq!(merge_nfs.len(), 2);
    let merged = ha_user_verify_and_unblind(
        &pp,
        &merge_req.out_requests[0],
        &merge_resps[0],
        &merge_st.out_states[0],
        100_000,
        false,
        Some(merge_st.expected_t_comb),
        merge_st.combined_alpha,
        merge_st.combined_beta,
        merge_st.root_batch_id,
        &[ctx.as_slice(), b"out", &0u32.to_be_bytes()].concat(),
    )
    .unwrap();
    let (show_m, a_m, b_m) = ha_build_show_direct(&mut rng, &pp, &merged, ctx).unwrap();
    assert!(ha_verify_show_direct(&sk, &show_m, true, ctx));
    assert_eq!(G::Point::GENERATOR.smul(a_m.mul(y).add(b_m)), show_m.t_pt.unwrap());
}

#[test]
fn oafe_reissue_matrix_secp256k1() {
    reissue_splits_and_merge_for_group::<Secp256k1Group>(0x0AFE_2001);
}

#[cfg(feature = "p521")]
#[test]
fn oafe_reissue_matrix_p521() {
    reissue_splits_and_merge_for_group::<ark_shield_core::p521_group::P521Group>(0x0AFE_2521);
}

#[test]
fn oafe_coordinator_phase2a_stateful_nonce_and_replay_rejection() {
    let mut rng = StdRng::seed_from_u64(0x0AFE_3001);
    let mut coord = OafeCoordinator::new(&mut rng, b"oafe-p2a-coord");
    let u_sk = Scalar::random(&mut rng);
    let u_pk = Point::GENERATOR.smul(u_sk);
    let old = vec![make_old_vtxo(1, 50_000, u_pk, coord.asp_pk, 1_000)];
    let p1_ctx = coord.phase1_context();
    let (req1, st1, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 50_000, true, &p1_ctx)
            .unwrap();
    let ow_sigs = sign_oafe_input_attestations(&coord.params.digest(), &old, u_sk, &req1.user_pk);
    let (batch_id, resp1) = coord
        .phase1_register_batch(&mut rng, old, &ow_sigs, &req1)
        .unwrap();
    let y_pt = coord.batches[&batch_id].y_pt;
    let cred = ha_user_verify_and_unblind(
        &coord.issuer_pp,
        &req1,
        &resp1,
        &st1,
        50_000,
        true,
        Some(y_pt),
        Scalar::ONE,
        Scalar::ZERO,
        Some(batch_id),
        &p1_ctx,
    )
    .unwrap();

    let asp_nonce = coord.phase2a_issue_reissue_nonce(&mut rng).unwrap();
    let p2a_ctx = coord.phase2a_context();
    let (re_req, re_st) = ha_build_reissue_request(
        &mut rng,
        &coord.issuer_pp,
        asp_nonce,
        &[&cred],
        &[20_000, 30_000],
        &p2a_ctx,
    )
    .unwrap();
    let resps = coord.phase2a_process_reissue(&mut rng, &re_req).unwrap();
    assert_eq!(resps.len(), 2);
    // Exact identical retry is idempotent and returns the cached responses.
    let resps_retry = coord.phase2a_process_reissue(&mut rng, &re_req).unwrap();
    assert_eq!(resps_retry, resps);

    // Even with a fresh nonce, reusing the spent nullifier MUST be rejected.
    let asp_nonce2 = coord.phase2a_issue_reissue_nonce(&mut rng).unwrap();
    let (re_req2, _) = ha_build_reissue_request(
        &mut rng,
        &coord.issuer_pp,
        asp_nonce2,
        &[&cred],
        &[20_000, 30_000],
        &p2a_ctx,
    )
    .unwrap();
    assert!(coord.phase2a_process_reissue(&mut rng, &re_req2).is_err());

    // Output credential unlocks using expected_t_comb and registers via bound Phase 2b.
    let c0 = ha_user_verify_and_unblind(
        &coord.issuer_pp,
        &re_req.out_requests[0],
        &resps[0],
        &re_st.out_states[0],
        20_000,
        false,
        Some(re_st.expected_t_comb),
        re_st.combined_alpha,
        re_st.combined_beta,
        re_st.root_batch_id,
        &[p2a_ctx.as_slice(), b"out", &0u32.to_be_bytes()].concat(),
    )
    .unwrap();
    let out_pk0 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let eph_pk0 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2b_ctx0 = coord.phase2b_context_for_output(out_pk0, eph_pk0);
    let (show0, _, _) =
        ha_build_show_direct(&mut rng, &coord.issuer_pp, &c0, &p2b_ctx0).unwrap();
    let rcpt0 = coord
        .phase2b_register_output(&mut rng, &show0, out_pk0, eph_pk0)
        .unwrap();
    // Exact identical retry is idempotent; Tor-exit output substitution MUST be rejected!
    assert_eq!(
        coord
            .phase2b_register_output(&mut rng, &show0, out_pk0, eph_pk0)
            .unwrap(),
        rcpt0
    );
    let attacker_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    assert!(coord
        .phase2b_register_output(&mut rng, &show0, attacker_pk, eph_pk0)
        .is_err());
}

#[test]
fn oafe_consolidated_2_input_withholding_wal_and_dummy() {
    let mut rng = StdRng::seed_from_u64(0x0AFE_4001);
    let mut coord = OafeCoordinator::new(&mut rng, b"oafe-2in-withhold");
    let u_sk = Scalar::random(&mut rng);
    let u_pk = Point::GENERATOR.smul(u_sk);
    let asp_sweep = p2tr_spk(coord.asp_pk);
    let old = vec![
        make_old_vtxo(1, 30_000, u_pk, coord.asp_pk, 1_000),
        make_old_vtxo(2, 20_000, u_pk, coord.asp_pk, 1_010),
    ];
    let run = run_user_phase1_and_2b(&mut rng, &mut coord, old.clone(), u_sk, 2_000).unwrap();
    let _ = coord
        .phase3_publish_proposal(
            &mut rng,
            Txid::from_byte_array([0x40; 32]),
            Txid::from_byte_array([0x49; 32]),
        )
        .unwrap();

    // Rogue ASP withholds y_batch off-chain but sweeps input 0 on-chain.
    let (wal, ff_sigs, y_opt) = run_user_phase4_forfeit(
        &mut rng,
        &mut coord,
        run.batch_id,
        &old,
        u_sk,
        &asp_sweep,
        900,
        12,
        10,
        2_000,
        false,
    )
    .unwrap();
    assert!(y_opt.is_none());

    // WAL roundtrips through BSHW wire and extracts exact y_batch from input 0's forfeit sig.
    let wal0_rt = ForfeitWalEntry::from_wire_bytes(&wal[0].to_wire_bytes()).unwrap();
    let y_ext = wal0_rt.extract_y_batch(&ff_sigs[0]).unwrap();
    let t_out = run.alpha_out.mul(y_ext).add(run.beta_out);
    assert_eq!(Point::GENERATOR.smul(t_out), run.leaf.adaptor_pt);

    // 0-sat dummy credential passes single-root batch guard.
    let dummy = HaCredential::<Secp256k1Group> {
        m1: 0,
        m2: Scalar::random(&mut rng),
        u: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        v: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        lock_point: Point::IDENTITY,
        alpha: Scalar::ZERO,
        beta: Scalar::ZERO,
        root_batch_id: None,
    };
    assert!(dummy.is_dummy());
    assert_eq!(
        check_single_root_batch(&[&run.cred, &dummy]).unwrap(),
        Some(run.batch_id)
    );
}

#[test]
fn oafe_50pct_holdout_zero_hostage_and_zero_theft() {
    let mut rng = StdRng::seed_from_u64(0x0AFE_5001);
    let n = 16usize;
    let mut coord = OafeCoordinator::new(&mut rng, b"oafe-holdout-16");
    let asp_sweep = p2tr_spk(coord.asp_pk);
    let mut p1_items = Vec::with_capacity(n);
    let mut olds = Vec::with_capacity(n);
    let p1_ctx = coord.phase1_context();
    for i in 0..n {
        let sk = Scalar::random(&mut rng);
        let pk = Point::GENERATOR.smul(sk);
        let old = vec![make_old_vtxo(i as u32 + 1, 10_000, pk, coord.asp_pk, 1_000)];
        let (req, u_st, mut r1) =
            ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 10_000, true, &p1_ctx)
                .unwrap();
        r1.zeroize();
        let ow = sign_oafe_input_attestations(&coord.params.digest(), &old, sk, &req.user_pk);
        let (batch_id, resp) = coord
            .phase1_register_batch(&mut rng, old.clone(), &ow, &req)
            .unwrap();
        let y_pt = coord.batches[&batch_id].y_pt;
        let cred = ha_user_verify_and_unblind(
            &coord.issuer_pp,
            &req,
            &resp,
            &u_st,
            10_000,
            true,
            Some(y_pt),
            Scalar::ONE,
            Scalar::ZERO,
            Some(batch_id),
            &p1_ctx,
        )
        .unwrap();
        p1_items.push((sk, pk, batch_id, cred));
        olds.push(old);
    }
    coord.close_input_phase().unwrap();
    let mut runs = Vec::with_capacity(n);
    for (sk, pk, batch_id, cred) in p1_items {
        let eph_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2b_ctx = coord.phase2b_context_for_output(pk, eph_pk);
        let (show, alpha_out, beta_out) =
            ha_build_show_direct(&mut rng, &coord.issuer_pp, &cred, &p2b_ctx).unwrap();
        let receipt = coord
            .phase2b_register_output(&mut rng, &show, pk, eph_pk)
            .unwrap();
        let leaf =
            HarkAdaptorLeafPolicy::new(pk, coord.asp_pk, 2_000, 10_000, show.t_pt.unwrap()).unwrap();
        runs.push(ark_shield_core::oafe::OafeUserRun {
            cred,
            show,
            receipt,
            alpha_out,
            beta_out,
            batch_id,
            leaf,
            user_sk: sk,
        });
    }
    let ops: Vec<OutPoint> = (0..n).map(|i| dummy_outpoint(100 + i as u32)).collect();
    let leaves: Vec<HarkAdaptorLeafPolicy> = runs.iter().map(|r| r.leaf.clone()).collect();
    let dests: Vec<ScriptBuf> = runs.iter().map(|r| p2tr_spk(r.leaf.user_pk)).collect();
    let _ = coord
        .phase3_publish_proposal(
            &mut rng,
            Txid::from_byte_array([0x40; 32]),
            Txid::from_byte_array([0x49; 32]),
        )
        .unwrap();
    let pre_sigs = coord
        .phase3_sign_all_leaves(&mut rng, &leaves, &ops, &dests)
        .unwrap();
    assert!(verify_all_leaf_adaptors(&leaves, &ops, &dests, &pre_sigs));

    for i in 0..n / 2 {
        let (_, _, y_opt) = run_user_phase4_forfeit(
            &mut rng,
            &mut coord,
            runs[i].batch_id,
            &olds[i],
            runs[i].user_sk,
            &asp_sweep,
            900,
            12,
            10,
            2_000,
            true,
        )
        .unwrap();
        let y = y_opt.unwrap();
        let t = runs[i].alpha_out.mul(y).add(runs[i].beta_out);
        assert_eq!(Point::GENERATOR.smul(t), runs[i].leaf.adaptor_pt);
        let asp_sig = adaptor_complete(&pre_sigs[i], t);
        let tx = leaves[i].build_claim_tx(ops[i], dests[i].clone()).unwrap();
        let sh = leaves[i].unlock_sighash(&tx).unwrap();
        let (asp_x, _) = coord.asp_pk.to_xonly_with_parity().unwrap();
        assert!(verify_bip340_with_libsecp256k1(&asp_x, &sh, &asp_sig));
    }
    for i in n / 2..n {
        assert!(coord.batches[&runs[i].batch_id].finalized_sigs.is_empty());
    }
}

fn check_e1_tilde_inflation_rejected_for_group<G: PrimeGroup>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let ctx = b"oafe-atk-1";
    let gens = KvacGens::<G>::standard();
    let sk = HaIssuerSecretKey::<G>::random_locked(&mut rng);
    let pp = sk.public_params(&gens);
    let y = G::Scalar::random(&mut rng);
    let y_pt = G::Point::GENERATOR.smul(y);
    let (req, st, r1) = ha_create_blind_issue_request::<G, _>(&mut rng, 10_000, true, ctx).unwrap();
    let resp = ha_issuer_blind_issue(&mut rng, &sk, &req, Some(y_pt), Some(y), ctx).unwrap();
    let cred = ha_user_verify_and_unblind(
        &pp,
        &req,
        &resp,
        &st,
        10_000,
        true,
        Some(y_pt),
        G::Scalar::ONE,
        G::Scalar::ZERO,
        None,
        ctx,
    )
    .unwrap();

    let lam = G::Scalar::from_u64(777);
    let forged_v = cred.v.add(resp.e1_tilde.smul(lam));
    let forged_m1 = G::Scalar::from_u64(10_000).add(lam.mul(r1));
    let z = G::Scalar::random(&mut rng);
    let delta = G::Scalar::random(&mut rng);
    let r_v = G::Scalar::random(&mut rng);
    let u_p = cred.u.smul(z);
    let t_pt = cred.lock_point.smul(z).add(gens.g.smul(delta));
    let c_v = forged_v.smul(z).add(gens.g.smul(r_v));
    let c_m2 = u_p.smul(cred.m2).add(gens.h.smul(G::Scalar::ONE));
    let z_asp = u_p
        .smul(sk.x0.add(sk.x1.mul(forged_m1)))
        .add(c_m2.smul(sk.x2))
        .add(t_pt.smul(sk.x3))
        .sub(c_v);
    let z_user = pp.x2_pub.add(pp.x3_g.smul(delta)).sub(gens.g.smul(r_v));
    assert_ne!(z_asp, z_user);
}

#[test]
fn oafe_redteam_all_9_attack_classes_rejected() {
    // 1. `e1_tilde` inflation rejected on secp256k1 (and P-521 when enabled).
    check_e1_tilde_inflation_rejected_for_group::<Secp256k1Group>(0x0AFE_9001);
    #[cfg(feature = "p521")]
    check_e1_tilde_inflation_rejected_for_group::<ark_shield_core::p521_group::P521Group>(
        0x0AFE_9521,
    );

    let mut rng = StdRng::seed_from_u64(0x0AFE_9002);
    let mut coord = OafeCoordinator::new(&mut rng, b"oafe-redteam");
    let gens = KvacGens::<Secp256k1Group>::standard();
    let asp_sweep = p2tr_spk(coord.asp_pk);
    let u_sk = Scalar::random(&mut rng);
    let u_pk = Point::GENERATOR.smul(u_sk);
    let old = vec![make_old_vtxo(1, 50_000, u_pk, coord.asp_pk, 1_000)];
    let run = run_user_phase1_and_2b(&mut rng, &mut coord, old.clone(), u_sk, 2_000).unwrap();

    // 2. Sibling-credential subtraction blocked by distinct s_asp (and spending already-used
    //    nullifier from Phase 2b via coordinator MUST be rejected as double spend).
    let asp_nonce = coord.phase2a_issue_reissue_nonce(&mut rng).unwrap();
    let p2a_ctx = coord.phase2a_context();
    let (re_req, re_st) = ha_build_reissue_request(
        &mut rng,
        &coord.issuer_pp,
        asp_nonce,
        &[&run.cred],
        &[25_000, 25_000],
        &p2a_ctx,
    )
    .unwrap();
    assert!(coord.phase2a_process_reissue(&mut rng, &re_req).is_err());
    let (re_resps, _) = ha_process_reissue(
        &mut rng,
        &coord.issuer_sk,
        &asp_nonce,
        &re_req,
        &p2a_ctx,
    )
    .unwrap();
    assert_ne!(re_resps[0].s_asp, re_resps[1].s_asp);

    // 3. Merge cancellation T'_A + T'_B = O blocked by asp_nonce-derived merge_weight.
    let y_pt = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let t_pts = [y_pt, y_pt.neg()];
    assert!(t_pts[0].add(t_pts[1]).is_identity());
    let w0 = merge_weight::<Secp256k1Group>(&asp_nonce, 0, &t_pts);
    let w1 = merge_weight::<Secp256k1Group>(&asp_nonce, 1, &t_pts);
    assert!(!t_pts[0].smul(w0).add(t_pts[1].smul(w1)).is_identity());

    // 4. Rogue x3 rejected by 8-eq HonestIssueProof.
    let (req_x3, st_x3, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 10_000, true, b"x3-ctx")
            .unwrap();
    let mut rogue_sk = coord.issuer_sk.clone();
    rogue_sk.x3 = Scalar::random(&mut rng);
    let y_x3 = Scalar::random(&mut rng);
    let resp_x3 = ha_issuer_blind_issue(
        &mut rng,
        &rogue_sk,
        &req_x3,
        Some(Point::GENERATOR.smul(y_x3)),
        Some(y_x3),
        b"x3-ctx",
    )
    .unwrap();
    assert!(ha_user_verify_and_unblind(
        &coord.issuer_pp,
        &req_x3,
        &resp_x3,
        &st_x3,
        10_000,
        true,
        None,
        Scalar::ONE,
        Scalar::ZERO,
        None,
        b"x3-ctx",
    )
    .is_err());

    // 5. Rogue ASP Phase-2a y_pt substitution & non-zero s_y when !expect_y_dlog rejected.
    let wrong_lock = re_st.expected_t_comb.add(Point::GENERATOR);
    let out_ctx0 = [p2a_ctx.as_slice(), b"out", &0u32.to_be_bytes()].concat();
    let rogue_p2a = ha_issuer_blind_issue(
        &mut rng,
        &coord.issuer_sk,
        &re_req.out_requests[0],
        Some(wrong_lock),
        None,
        &out_ctx0,
    )
    .unwrap();
    assert!(ha_user_verify_and_unblind(
        &coord.issuer_pp,
        &re_req.out_requests[0],
        &rogue_p2a,
        &re_st.out_states[0],
        25_000,
        false,
        Some(re_st.expected_t_comb),
        re_st.combined_alpha,
        re_st.combined_beta,
        re_st.root_batch_id,
        &out_ctx0,
    )
    .is_err());
    let mut bad_sy = re_resps[0].clone();
    bad_sy.s_y = Scalar::ONE;
    assert!(ha_user_verify_and_unblind(
        &coord.issuer_pp,
        &re_req.out_requests[0],
        &bad_sy,
        &re_st.out_states[0],
        25_000,
        false,
        Some(re_st.expected_t_comb),
        re_st.combined_alpha,
        re_st.combined_beta,
        re_st.root_batch_id,
        &out_ctx0,
    )
    .is_err());

    // 6. Publish proposal first; Phase-4 user nonce swap rejected (session KEPT locked to prevent
    //    abort-retry MuSig2 pre-signing oracle), honest retry finishes, finalized re-sign rejected,
    //    and mismatched asp_pk rejected in Phase 1.
    let _ = coord
        .phase3_publish_proposal(
            &mut rng,
            Txid::from_byte_array([0x40; 32]),
            Txid::from_byte_array([0x49; 32]),
        )
        .unwrap();
    let (u_sn1, u_pn1) = MuSig2SecNonce::random(&mut rng);
    let (u_sn2, u_pn2) = MuSig2SecNonce::random(&mut rng);
    let (asp_pubs, _) = coord
        .phase4_asp_first_pre_sign(&mut rng, run.batch_id, &asp_sweep, &[u_pn1])
        .unwrap();
    let (agg_tw, _) = old[0].key_agg_tweaked().unwrap();
    let ff_tx = old[0].build_forfeit_tx(asp_sweep.clone()).unwrap();
    let sh = old[0].forfeit_sighash(&ff_tx).unwrap();
    let agg2 = MuSig2PubNonce::aggregate(&[u_pn2, asp_pubs[0]]).unwrap();
    let u_part2 = adaptor_partial_sign(
        u_sn2,
        u_sk,
        &agg_tw,
        &agg2,
        coord.batches[&run.batch_id].y_pt,
        &sh,
    )
    .unwrap();
    // Wrong user nonce rejected AND pending session remains locked (no abort-retry oracle!).
    assert!(coord
        .phase4_finalize_and_release_y(run.batch_id, &asp_sweep, &[u_pn2], &[u_part2], true)
        .is_err());
    assert!(coord.pending_sessions.contains_key(&run.batch_id));
    // Re-requesting a fresh ASP nonce while session is locked MUST be rejected.
    assert!(coord
        .phase4_asp_first_pre_sign(&mut rng, run.batch_id, &asp_sweep, &[u_pn2])
        .is_err());
    // Wrong asp_sweep_spk MUST also be rejected without consuming the pending session.
    let other_sweep = p2tr_spk(u_pk);
    assert!(coord
        .phase4_finalize_and_release_y(run.batch_id, &other_sweep, &[u_pn1], &[u_part2], true)
        .is_err());
    assert!(coord.pending_sessions.contains_key(&run.batch_id));
    // Honest user finishes the locked session cleanly, then re-signing is rejected.
    let agg1 = MuSig2PubNonce::aggregate(&[u_pn1, asp_pubs[0]]).unwrap();
    let u_part1 = adaptor_partial_sign(
        u_sn1,
        u_sk,
        &agg_tw,
        &agg1,
        coord.batches[&run.batch_id].y_pt,
        &sh,
    )
    .unwrap();
    let _ = coord
        .phase4_finalize_and_release_y(run.batch_id, &asp_sweep, &[u_pn1], &[u_part1], true)
        .unwrap();
    assert!(!coord.pending_sessions.contains_key(&run.batch_id));
    let (_, u_pn3) = MuSig2SecNonce::random(&mut rng);
    assert!(coord
        .phase4_asp_first_pre_sign(&mut rng, run.batch_id, &asp_sweep, &[u_pn3])
        .is_err());
    // Mismatched asp_pk rejected in Phase 1 (use fresh coordinator in CollectingInputs).
    let mut coord_p1 = OafeCoordinator::new(&mut rng, b"oafe-redteam-p1");
    let wrong_asp_old = vec![make_old_vtxo(
        99,
        10_000,
        u_pk,
        u_pk.add(Point::GENERATOR),
        1_000,
    )];
    let p1_ctx_rt = coord_p1.phase1_context();
    let (req_m, _, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 10_000, true, &p1_ctx_rt)
            .unwrap();
    let ow_m =
        sign_oafe_input_attestations(&coord_p1.params.digest(), &wrong_asp_old, u_sk, &req_m.user_pk);
    assert!(coord_p1
        .phase1_register_batch(&mut rng, wrong_asp_old, &ow_m, &req_m)
        .is_err());

    // 7. Single-root batch guard + Expiry-Guard boundaries & u32::MAX overflow.
    let mut other_root = run.cred.clone();
    other_root.root_batch_id = Some([0xEE; 32]);
    assert!(check_single_root_batch(&[&run.cred, &other_root]).is_err());
    assert!(check_expiry_guard(978, 12, 10, &old, 2_000).is_err());
    assert!(check_expiry_guard(900, 12, 10, &old, 1_012).is_err());
    assert!(check_expiry_guard(u32::MAX - 5, 12, 10, &old, u32::MAX).is_err());
    assert!(check_expiry_guard(900, 0, 10, &old, 2_000).is_err());

    // 8. Dust, VALUE_BOUND, duplicate/negated keys, and user_pk ∈ {H, H_nf}.
    assert!(
        HarkAdaptorLeafPolicy::new(u_pk, coord.asp_pk, 2_000, P2TR_DUST_SAT - 1, y_pt).is_err()
    );
    assert!(HarkAdaptorLeafPolicy::new(u_pk, coord.asp_pk, 2_000, VALUE_BOUND, y_pt).is_err());
    assert!(HarkAdaptorLeafPolicy::new(u_pk, u_pk, 2_000, 10_000, y_pt).is_err());
    assert!(HarkAdaptorLeafPolicy::new(u_pk, u_pk.neg(), 2_000, 10_000, y_pt).is_err());
    assert!(OldVtxo::new(dummy_outpoint(7), 10_000, u_pk, u_pk.neg(), 1_000, 12).is_err());
    assert!(OldVtxo::new(
        dummy_outpoint(8),
        P2TR_DUST_SAT - 1,
        u_pk,
        coord.asp_pk,
        1_000,
        12
    )
    .is_err());
    let (mut req_h, _, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 10_000, true, b"h-ctx")
            .unwrap();
    req_h.user_pk = gens.h;
    assert!(!ha_verify_blind_issue_request(&req_h, b"h-ctx"));
    req_h.user_pk = gens.h_nf;
    assert!(!ha_verify_blind_issue_request(&req_h, b"h-ctx"));
    let mut bad_show = run.show.clone();
    bad_show.t_pt = Some(bad_show.t_pt.unwrap().add(Point::GENERATOR));
    assert!(!ha_verify_show_direct(
        &coord.issuer_sk,
        &bad_show,
        true,
        &coord.phase2b_context_for_output(run.leaf.user_pk, run.receipt.output.ephemeral_pk)
    ));
    // Post-proposal Phase-2b registration MUST be rejected (blocks framing honest ASP).
    let rand_out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let rand_eph_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    assert!(coord
        .phase2b_register_output(&mut rng, &run.show, rand_out_pk, rand_eph_pk)
        .is_err());

    // 9. CanonicalWire malformed/truncation/trailing/oversized checks across OAFE types.
    let pp_w = coord.issuer_pp.to_wire_bytes();
    assert!(
        HaIssuerPublicParams::<Secp256k1Group>::from_wire_bytes(&pp_w[..pp_w.len() - 1]).is_err()
    );
    let mut pp_tr = pp_w.clone();
    pp_tr.push(0x00);
    assert!(HaIssuerPublicParams::<Secp256k1Group>::from_wire_bytes(&pp_tr).is_err());
    assert!(
        HaBlindIssueRequest::<Secp256k1Group>::from_wire_bytes(&vec![0u8; MAX_WIRE_BYTES + 1])
            .is_err()
    );
    assert!(HaBlindIssueResponse::<Secp256k1Group>::from_wire_bytes(
        &re_resps[0].to_wire_bytes()[..10]
    )
    .is_err());
    assert!(
        HaShowDirect::<Secp256k1Group>::from_wire_bytes(&run.show.to_wire_bytes()[..10]).is_err()
    );
    assert!(HaShowHidden::<Secp256k1Group>::from_wire_bytes(
        &re_req.inputs[0].to_wire_bytes()[..10]
    )
    .is_err());
    assert!(
        OafeReissueRequest::<Secp256k1Group>::from_wire_bytes(&re_req.to_wire_bytes()[..16])
            .is_err()
    );
    assert!(HarkAdaptorLeafPolicy::from_wire_bytes(&run.leaf.to_wire_bytes()[..8]).is_err());
    assert!(OldVtxo::from_wire_bytes(&old[0].to_wire_bytes()[..8]).is_err());
    let dummy_agg = MuSig2AggNonce {
        r1: Point::GENERATOR,
        r2: Point::GENERATOR,
    };
    let _ = dummy_agg;
}

#[test]
fn oafe_coordinator_round_params_receipts_equivocation_and_antidos() {
    use ark_shield_core::kvac::{
        ha_build_show_direct, ha_user_verify_and_unblind_unlocked, AntiDosPresentation,
    };
    use ark_shield_core::signer::{Bip340SchnorrSigner, ReceiptSigner};
    use ark_shield_core::ws_ark::{AnonOutputSpec, EquivocationFraudProof, OutputInclusionReceipt};
    use bitcoin::hashes::Hash;
    use bitcoin::Txid;

    let mut rng = StdRng::seed_from_u64(0x0AFE_ACC7);
    let mut coord = OafeCoordinator::new(&mut rng, b"oafe-accountability");

    // 1. Signed RoundParams/v6 roundtrips & verifies
    assert!(coord.params.verify_asp_sig::<Bip340SchnorrSigner>());
    assert_eq!(coord.params.kvac_params, coord.issuer_pp);
    assert_eq!(coord.params.antidos_kvac_params, coord.antidos_pp);

    // 2. Unified unlocked Anti-DoS ticket (314 B wire) issue -> spend -> replay reject
    let ad_epoch = coord.params.antidos_epoch;
    let (ad_req, ad_st, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, ad_epoch, true, b"ad-oafe")
            .unwrap();
    let ad_resp = coord
        .issue_antidos_ticket(&mut rng, &ad_req, ad_epoch, b"ad-oafe")
        .unwrap();
    assert!(ad_resp.y_pt.is_none());
    let ad_cred = ha_user_verify_and_unblind_unlocked(
        &coord.antidos_pp,
        &ad_req,
        &ad_resp,
        &ad_st,
        ad_epoch,
        b"ad-oafe",
    )
    .unwrap();
    let ad_pres =
        AntiDosPresentation::build(&mut rng, &coord.antidos_pp, &ad_cred, ad_epoch, [0x91; 32])
            .unwrap();
    let ad_wire = ad_pres.to_wire_bytes();
    assert_eq!(ad_wire.len(), 314);
    let ad_dec = AntiDosPresentation::<Secp256k1Group>::from_wire_bytes(&ad_wire).unwrap();
    coord.verify_and_spend_antidos(&ad_dec, ad_epoch).unwrap();
    assert!(coord.verify_and_spend_antidos(&ad_dec, ad_epoch).is_err());

    // 3. Phase 2b receipt signing + EquivocationFraudProof when ASP omits a receipted output
    let u_sk = Scalar::random(&mut rng);
    let u_pk = Point::GENERATOR.smul(u_sk);
    let old = vec![make_old_vtxo(10, 50_000, u_pk, coord.asp_pk, 1_000)];
    let p1_ctx_acc = coord.phase1_context();
    let (req1, st1, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 50_000, true, &p1_ctx_acc)
            .unwrap();
    let ow_acc = sign_oafe_input_attestations(&coord.params.digest(), &old, u_sk, &req1.user_pk);
    let (batch_id, resp1) = coord
        .phase1_register_batch(&mut rng, old, &ow_acc, &req1)
        .unwrap();
    let y_pt = coord.batches[&batch_id].y_pt;
    let cred = ha_user_verify_and_unblind(
        &coord.issuer_pp,
        &req1,
        &resp1,
        &st1,
        50_000,
        true,
        Some(y_pt),
        Scalar::ONE,
        Scalar::ZERO,
        Some(batch_id),
        &p1_ctx_acc,
    )
    .unwrap();
    let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let eph_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2b_ctx_acc = coord.phase2b_context_for_output(out_pk, eph_pk);
    let (show, _, _) =
        ha_build_show_direct(&mut rng, &coord.issuer_pp, &cred, &p2b_ctx_acc).unwrap();
    let rcpt = coord
        .phase2b_register_output(&mut rng, &show, out_pk, eph_pk)
        .unwrap();
    let asp_pk_bytes = coord.receipt_signer.public_key_bytes();
    assert!(rcpt.verify::<Bip340SchnorrSigner>(&asp_pk_bytes));
    let rcpt_dec = OutputInclusionReceipt::from_wire_bytes(&rcpt.to_wire_bytes()).unwrap();
    assert_eq!(rcpt_dec, rcpt);

    // Honest proposal containing the output MUST NOT form a valid fraud proof.
    let tx_round_txid = Txid::from_byte_array([0x41; 32]);
    let root_txid = Txid::from_byte_array([0x42; 32]);
    let honest_sig = coord
        .phase3_publish_proposal(&mut rng, tx_round_txid, root_txid)
        .unwrap();
    let not_fraud = EquivocationFraudProof {
        receipt: rcpt.clone(),
        proposal_round_id: coord.params.round_id,
        proposal_attempt_seq: coord.params.attempt_seq,
        proposal_tx_round_txid: tx_round_txid,
        proposal_vtxo_tree_root_txid: root_txid,
        proposal_outputs: coord.registered_outputs.clone(),
        proposal_asp_sig: honest_sig,
    };
    assert!(!not_fraud.verify::<Bip340SchnorrSigner>(&asp_pk_bytes));

    // Equivocating proposal omitting the receipted output produces a verified fraud proof!
    let other_out = AnonOutputSpec {
        output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        amount_sat: 12_000,
        ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
    };
    let bad_digest = ark_shield_core::ws_ark::proposal_digest(
        coord.params.round_id,
        coord.params.attempt_seq,
        tx_round_txid,
        root_txid,
        std::slice::from_ref(&other_out),
    );
    let bad_sig = coord.receipt_signer.sign_digest(&mut rng, &bad_digest);
    let fraud = EquivocationFraudProof {
        receipt: rcpt,
        proposal_round_id: coord.params.round_id,
        proposal_attempt_seq: coord.params.attempt_seq,
        proposal_tx_round_txid: tx_round_txid,
        proposal_vtxo_tree_root_txid: root_txid,
        proposal_outputs: vec![other_out],
        proposal_asp_sig: bad_sig,
    };
    assert!(fraud.verify::<Bip340SchnorrSigner>(&asp_pk_bytes));
}

#[test]
fn oafe_fresh_audit_hardening_regressions() {
    use ark_shield_core::kvac::{
        ha_build_show_unlocked, ha_issuer_blind_issue_unlocked,
        ha_user_verify_and_unblind_unlocked, HaKeyMode,
    };
    use ark_shield_core::ptlc::BITCOIN_LOCKTIME_HEIGHT_LIMIT;
    use ark_shield_core::signer::Bip340SchnorrSigner;
    use ark_shield_core::ws_ark::RoundParams;

    let mut rng = StdRng::seed_from_u64(0x0AFE_A0D1);
    let u_sk = Scalar::random(&mut rng);
    let u_pk = Point::GENERATOR.smul(u_sk);
    let asp_sk = Scalar::random(&mut rng);
    let asp_pk = Point::GENERATOR.smul(asp_sk);
    let y_pt = Point::GENERATOR.smul(Scalar::random(&mut rng));

    // 1. BIP-65 height-vs-timestamp domain confusion blocked everywhere!
    assert!(HarkAdaptorLeafPolicy::new(
        u_pk,
        asp_pk,
        BITCOIN_LOCKTIME_HEIGHT_LIMIT,
        10_000,
        y_pt
    )
    .is_err());
    assert!(
        OldVtxo::new(dummy_outpoint(1), 10_000, u_pk, asp_pk, BITCOIN_LOCKTIME_HEIGHT_LIMIT, 12)
            .is_err()
    );
    let valid_old = vec![make_old_vtxo(1, 10_000, u_pk, asp_pk, 1_000)];
    assert!(check_expiry_guard(900, 12, 10, &valid_old, BITCOIN_LOCKTIME_HEIGHT_LIMIT).is_err());
    assert!(check_expiry_guard(
        BITCOIN_LOCKTIME_HEIGHT_LIMIT,
        12,
        10,
        &valid_old,
        2_000
    )
    .is_err());
    let rs = Bip340SchnorrSigner::random(&mut rng);
    assert!(OafeCoordinator::new_with_signer(
        &mut rng,
        1,
        1,
        1,
        0,
        0,
        BITCOIN_LOCKTIME_HEIGHT_LIMIT,
        12,
        8,
        1,
        asp_sk,
        rs,
        b"bad-exp",
    )
    .is_err());

    // RoundParams wire decoder rejects timestamp expiry_height & duplicate issuer/antidos pp.
    let coord_ok = OafeCoordinator::new(&mut rng, b"wire-check");
    let mut bad_params = coord_ok.params.clone();
    bad_params.expiry_height = BITCOIN_LOCKTIME_HEIGHT_LIMIT;
    let bad_w = bad_params.to_wire_bytes();
    assert!(RoundParams::<Secp256k1Group>::from_wire_bytes(&bad_w).is_err());
    let mut dup_pp_params = coord_ok.params.clone();
    dup_pp_params.antidos_kvac_params = dup_pp_params.kvac_params;
    assert!(RoundParams::<Secp256k1Group>::from_wire_bytes(&dup_pp_params.to_wire_bytes()).is_err());

    // 2. HaKeyMode cross-mode key-reuse isolation!
    let gens = KvacGens::<Secp256k1Group>::standard();
    let unlocked_sk = HaIssuerSecretKey::<Secp256k1Group>::random_unlocked(&mut rng);
    let locked_sk = HaIssuerSecretKey::<Secp256k1Group>::random_locked(&mut rng);
    assert_eq!(unlocked_sk.mode, HaKeyMode::Unlocked);
    assert_eq!(locked_sk.mode, HaKeyMode::Locked);
    let (req_u, st_u, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 10_000, true, b"mode-u")
            .unwrap();
    // Locked key refuses unlocked issuance; unlocked key refuses locked issuance.
    assert!(ha_issuer_blind_issue_unlocked(&mut rng, &locked_sk, &req_u, b"mode-u").is_err());
    let y_m = Scalar::random(&mut rng);
    let y_m_pt = Point::GENERATOR.smul(y_m);
    assert!(ha_issuer_blind_issue(
        &mut rng,
        &unlocked_sk,
        &req_u,
        Some(y_m_pt),
        Some(y_m),
        b"mode-u"
    )
    .is_err());
    let resp_u = ha_issuer_blind_issue_unlocked(&mut rng, &unlocked_sk, &req_u, b"mode-u").unwrap();
    let cred_u = ha_user_verify_and_unblind_unlocked(
        &unlocked_sk.public_params(&gens),
        &req_u,
        &resp_u,
        &st_u,
        10_000,
        b"mode-u",
    )
    .unwrap();
    let show_u =
        ha_build_show_unlocked(&mut rng, &unlocked_sk.public_params(&gens), &cred_u, b"mode-u")
            .unwrap();
    assert!(ha_verify_show_direct(&unlocked_sk, &show_u, false, b"mode-u"));
    assert!(!ha_verify_show_direct(&unlocked_sk, &show_u, true, b"mode-u"));

    // 3. min_anon_set barrier + ownership forgery + fee deduction + empty verify_all_leaf_adaptors.
    let rs2 = Bip340SchnorrSigner::random(&mut rng);
    let mut c2 = OafeCoordinator::new_with_signer(
        &mut rng,
        7,
        1,
        1,
        100, // 100 sat fee_per_input_sat
        0,
        2_000,
        12,
        8,
        2, // min_anon_set = 2
        asp_sk,
        rs2,
        b"oafe-audit-barrier",
    )
    .unwrap();
    let old1 = vec![make_old_vtxo(10, 50_000, u_pk, asp_pk, 1_000)];
    let p1_ctx = c2.phase1_context();
    let (req_bad_fee, _, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 50_000, true, &p1_ctx)
            .unwrap();
    let ow_bad_fee =
        sign_oafe_input_attestations(&c2.params.digest(), &old1, u_sk, &req_bad_fee.user_pk);
    // Ignoring signed fee_per_input_sat MUST fail!
    assert!(c2
        .phase1_register_batch(&mut rng, old1.clone(), &ow_bad_fee, &req_bad_fee)
        .is_err());
    // Forged ownership signature MUST fail!
    let (req_ok1, _, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 49_900, true, &p1_ctx)
            .unwrap();
    let bad_sk = Scalar::random(&mut rng);
    let bad_ow = sign_oafe_input_attestations(&c2.params.digest(), &old1, bad_sk, &req_ok1.user_pk);
    assert!(c2
        .phase1_register_batch(&mut rng, old1.clone(), &bad_ow, &req_ok1)
        .is_err());
    // Valid batch 1 registers cleanly, but closing input phase below min_anon_set=2 MUST fail!
    let ow_ok1 = sign_oafe_input_attestations(&c2.params.digest(), &old1, u_sk, &req_ok1.user_pk);
    c2.phase1_register_batch(&mut rng, old1, &ow_ok1, &req_ok1)
        .unwrap();
    assert!(c2.close_input_phase().is_err());
    assert!(c2.phase2a_issue_reissue_nonce(&mut rng).is_err());
    // Second batch unlocks Phase 2.
    let u2_sk = Scalar::random(&mut rng);
    let u2_pk = Point::GENERATOR.smul(u2_sk);
    let old2 = vec![make_old_vtxo(11, 40_000, u2_pk, asp_pk, 1_000)];
    let (req_ok2, _, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 39_900, true, &p1_ctx)
            .unwrap();
    let ow_ok2 = sign_oafe_input_attestations(&c2.params.digest(), &old2, u2_sk, &req_ok2.user_pk);
    c2.phase1_register_batch(&mut rng, old2, &ow_ok2, &req_ok2)
        .unwrap();
    assert!(c2.close_input_phase().is_ok());
    assert!(c2.phase2a_issue_reissue_nonce(&mut rng).is_ok());
    assert!(!verify_all_leaf_adaptors(&[], &[], &[], &[]));

    // 4. WsArkCoordinator global_cosign_pubkeys (±negation) collision rejected!
    use ark_shield_core::ws_ark::{
        input_attestation_digest, Phase1InputRegistration, WsArkCoordinator,
    };
    let ws_asp_sk = Scalar::random(&mut rng);
    let ws_rs = Bip340SchnorrSigner::random(&mut rng);
    let mut ws = WsArkCoordinator::<Secp256k1Group, Bip340SchnorrSigner>::new(
        &mut rng,
        1,
        0,
        1,
        0,
        2_000,
        1,
        ark_shield_core::ptlc::LockMode::PtlcAdaptor,
        ws_asp_sk,
        ws_rs,
        std::collections::HashSet::new(),
    );
    let owner_sk = Scalar::random(&mut rng);
    let owner_pk = Point::GENERATOR.smul(owner_sk);
    let cosign_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let (ad_req, ad_st, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 1, true, b"ws-ad").unwrap();
    let ad_resp =
        ha_issuer_blind_issue_unlocked(&mut rng, &ws.kvac_antidos_sk, &ad_req, b"ws-ad").unwrap();
    let ad_cred = ha_user_verify_and_unblind_unlocked(
        &ws.params.antidos_kvac_params,
        &ad_req,
        &ad_resp,
        &ad_st,
        1,
        b"ws-ad",
    )
    .unwrap();
    let _ad_pres = ark_shield_core::kvac::AntiDosPresentation::build(
        &mut rng,
        &ws.params.antidos_kvac_params,
        &ad_cred,
        1,
        [0x11; 32],
    )
    .unwrap();
    let p1c = ws.phase1_context();
    let (vr1, _, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 10_000, true, &p1c).unwrap();
    let op1 = dummy_outpoint(101);
    let dig1 = input_attestation_digest(
        &ws.params.digest(),
        &[1; 32],
        op1,
        10_000,
        144,
        500,
        cosign_pk,
        &vr1,
        &[],
    );
    let sig1 = sign_bip340(&mut rng, owner_sk, &dig1);
    let reg1 = Phase1InputRegistration {
        vtxo_id: [1; 32],
        prev_outpoint: op1,
        amount_sat: 10_000,
        input_exit_delta: 144,
        remaining_blocks: 500,
        owner_pk,
        cosigner_pk: cosign_pk,
        ownership_sig: sig1,
        value_cred_req: vr1,
        anti_dos_reqs: vec![],
    };
    ws.register_input(&mut rng, reg1).unwrap();
    let (vr2, _, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 10_000, true, &p1c).unwrap();
    let neg_cosign = cosign_pk.neg();
    let op2 = dummy_outpoint(102);
    let dig2 = input_attestation_digest(
        &ws.params.digest(),
        &[3; 32],
        op2,
        10_000,
        144,
        500,
        neg_cosign,
        &vr2,
        &[],
    );
    let sig2 = sign_bip340(&mut rng, owner_sk, &dig2);
    let reg2 = Phase1InputRegistration {
        vtxo_id: [3; 32],
        prev_outpoint: op2,
        amount_sat: 10_000,
        input_exit_delta: 144,
        remaining_blocks: 500,
        owner_pk,
        cosigner_pk: neg_cosign,
        ownership_sig: sig2,
        value_cred_req: vr2,
        anti_dos_reqs: vec![],
    };
    assert!(ws.register_input(&mut rng, reg2).is_err());
}
