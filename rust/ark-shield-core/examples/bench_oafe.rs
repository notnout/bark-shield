//! Benchmark for `[H1]` `HA-KVAC` OAFE inside `ark-shield-core`.
//!
//! Runs cleanly under both default features and `--no-default-features`.
//! Measures exact `BSHW\x01` wire sizes, TRUC v3 `tx_round` virtual sizes (OAFE vs flat connectors),
//! and Phase 1–4 end-to-end latency on `secp256k1`.

use std::time::Instant;

use ark_shield_core::oafe::round::sign_oafe_input_attestations;
use ark_shield_core::oafe::{
    build_oafe_round_tx, estimate_flat_connector_round_vsize, estimated_signed_vsize,
    ha_build_reissue_request, ha_create_blind_issue_request, ha_user_verify_and_unblind,
    run_user_phase1_and_2b, run_user_phase4_forfeit, HarkAdaptorLeafPolicy, OafeCoordinator,
    OldVtxo,
};
use ark_shield_core::secp_group::{Point, Scalar, Secp256k1Group};
use ark_shield_core::wire::CanonicalWire;
use bitcoin::hashes::Hash;
use bitcoin::secp256k1::Secp256k1;
use bitcoin::{OutPoint, ScriptBuf, Txid};
use rand::rngs::StdRng;
use rand::SeedableRng;

fn dummy_outpoint(idx: u32) -> OutPoint {
    let mut b = [0u8; 32];
    b[0..4].copy_from_slice(&idx.to_be_bytes());
    b[31] = 0x5A;
    OutPoint {
        txid: Txid::from_byte_array(b),
        vout: idx & 3,
    }
}

fn p2tr_spk(pk: Point) -> ScriptBuf {
    let secp = Secp256k1::verification_only();
    ScriptBuf::new_p2tr(&secp, pk.to_xonly_pk().expect("valid pk"), None)
}

fn main() {
    let mut rng = StdRng::seed_from_u64(0x0AFE_B34C);
    println!("=== Bark-Shield HA-KVAC OAFE Benchmark (secp256k1, BSHW v1) ===");

    // 1. Exact BSHW v1 wire sizes (1->1 direct + 1->2 reissue).
    let mut coord = OafeCoordinator::new(&mut rng, b"bench-wire");
    let u_sk = Scalar::random(&mut rng);
    let u_pk = Point::GENERATOR.smul(u_sk);
    let asp_pk = coord.asp_pk;
    let asp_sweep = p2tr_spk(asp_pk);
    let old = vec![OldVtxo::new(dummy_outpoint(1), 50_000, u_pk, asp_pk, 1_000, 12).unwrap()];
    let p1_ctx = coord.phase1_context();
    let (req1, st1, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 50_000, true, &p1_ctx)
            .unwrap();
    let ow1 = sign_oafe_input_attestations(&coord.params.digest(), &old, u_sk, &req1.user_pk);
    let (batch_id, resp1) = coord
        .phase1_register_batch(&mut rng, old.clone(), &ow1, &req1)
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
    let run_old = vec![OldVtxo::new(dummy_outpoint(2), 50_000, u_pk, asp_pk, 1_000, 12).unwrap()];
    let run = run_user_phase1_and_2b(&mut rng, &mut coord, run_old.clone(), u_sk, 2_000).unwrap();
    let leaf_op = dummy_outpoint(3);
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
            &[dest],
        )
        .unwrap();
    let (wal, _, _) = run_user_phase4_forfeit(
        &mut rng,
        &mut coord,
        run.batch_id,
        &run_old,
        u_sk,
        &asp_sweep,
        900,
        12,
        10,
        2_000,
        true,
    )
    .unwrap();

    let mut re_coord = OafeCoordinator::new(&mut rng, b"bench-reissue");
    let re_p1_ctx = re_coord.phase1_context();
    let re_old = vec![OldVtxo::new(dummy_outpoint(99), 50_000, u_pk, re_coord.asp_pk, 1_000, 12).unwrap()];
    let (re_r0, re_st0, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 50_000, true, &re_p1_ctx)
            .unwrap();
    let re_ow0 = sign_oafe_input_attestations(&re_coord.params.digest(), &re_old, u_sk, &re_r0.user_pk);
    let (re_bid0, re_resp0) = re_coord
        .phase1_register_batch(&mut rng, re_old, &re_ow0, &re_r0)
        .unwrap();
    let re_y_pt = re_coord.batches[&re_bid0].y_pt;
    let re_cred0 = ha_user_verify_and_unblind(
        &re_coord.issuer_pp,
        &re_r0,
        &re_resp0,
        &re_st0,
        50_000,
        true,
        Some(re_y_pt),
        Scalar::ONE,
        Scalar::ZERO,
        Some(re_bid0),
        &re_p1_ctx,
    )
    .unwrap();
    let re_nonce = re_coord.phase2a_issue_reissue_nonce(&mut rng).unwrap();
    let re_p2a_ctx = re_coord.phase2a_context();
    let t_re = Instant::now();
    let (re_req_ok, _) = ha_build_reissue_request(
        &mut rng,
        &re_coord.issuer_pp,
        re_nonce,
        &[&re_cred0],
        &[20_000, 30_000],
        &re_p2a_ctx,
    )
    .unwrap();
    let re_resps = re_coord
        .phase2a_process_reissue(&mut rng, &re_req_ok)
        .unwrap();
    let _ = cred;
    let re_ms = t_re.elapsed().as_secs_f64() * 1_000.0;

    let req1_len = req1.to_wire_bytes().len();
    let resp1_len = resp1.to_wire_bytes().len();
    let show_len = run.show.to_wire_bytes().len();
    let re_req_len = re_req_ok.to_wire_bytes().len();
    let re_resp_len = re_resps
        .iter()
        .map(|r| r.to_wire_bytes().len())
        .sum::<usize>();
    let pre_sig_len = pre_sigs[0].to_wire_bytes().len();
    let wal_len = wal[0].to_wire_bytes().len();
    println!(
        "Wire sizes (BSHW v1): BlindIssueReq={} B, BlindIssueResp={} B, ShowDirect={} B, OafeReissue(1->2)Req={} B, OafeReissue(1->2)Resps={} B ({:.2} ms), AdaptorPreSig={} B, ForfeitWalEntry={} B",
        req1_len, resp1_len, show_len, re_req_len, re_resp_len, re_ms, pre_sig_len, wal_len
    );
    println!(
        "Direct 1->1 core (Phase 1+2b+4 raw 162 B): {} B/user (wire-framed Phase 1+2b: {} B)",
        req1_len + resp1_len + show_len + 162,
        req1_len + resp1_len + show_len
    );

    // 2. Round tx_round vsize & Phase 1–4 latency across N = 32, 64, 128, 500.
    let round_tx = build_oafe_round_tx(
        dummy_outpoint(900),
        p2tr_spk(coord.asp_pk),
        1_000_000,
        p2tr_spk(u_pk),
        500_000,
    )
    .unwrap();
    let oafe_vb = estimated_signed_vsize(&round_tx);
    for &n in &[32usize, 64, 128, 500] {
        let mut c = OafeCoordinator::new(&mut rng, b"bench-round");
        let sweep = p2tr_spk(c.asp_pk);
        let t0 = Instant::now();
        let mut p1_items = Vec::with_capacity(n);
        let mut olds = Vec::with_capacity(n);
        let p1_ctx_n = c.phase1_context();
        for i in 0..n {
            let sk = Scalar::random(&mut rng);
            let pk = Point::GENERATOR.smul(sk);
            let ov = vec![OldVtxo::new(
                dummy_outpoint(i as u32 + 1),
                10_000,
                pk,
                c.asp_pk,
                1_000,
                12,
            )
            .unwrap()];
            let (req_i, st_i, _) =
                ha_create_blind_issue_request::<Secp256k1Group, _>(&mut rng, 10_000, true, &p1_ctx_n)
                    .unwrap();
            let ow_i = sign_oafe_input_attestations(&c.params.digest(), &ov, sk, &req_i.user_pk);
            let (bid, resp_i) = c
                .phase1_register_batch(&mut rng, ov.clone(), &ow_i, &req_i)
                .unwrap();
            let y_i = c.batches[&bid].y_pt;
            let cred_i = ha_user_verify_and_unblind(
                &c.issuer_pp,
                &req_i,
                &resp_i,
                &st_i,
                10_000,
                true,
                Some(y_i),
                Scalar::ONE,
                Scalar::ZERO,
                Some(bid),
                &p1_ctx_n,
            )
            .unwrap();
            p1_items.push((sk, pk, bid, cred_i));
            olds.push(ov);
        }
        c.close_input_phase().unwrap();
        let mut runs = Vec::with_capacity(n);
        for (sk, pk, bid, cred_i) in p1_items {
            let eph = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2b_ctx_i = c.phase2b_context_for_output(pk, eph);
            let (sh_i, a_i, b_i) =
                ark_shield_core::oafe::ha_build_show_direct(&mut rng, &c.issuer_pp, &cred_i, &p2b_ctx_i)
                    .unwrap();
            let rcpt_i = c.phase2b_register_output(&mut rng, &sh_i, pk, eph).unwrap();
            let leaf_i =
                HarkAdaptorLeafPolicy::new(pk, c.asp_pk, 2_000, 10_000, sh_i.t_pt.unwrap()).unwrap();
            runs.push(ark_shield_core::oafe::OafeUserRun {
                cred: cred_i,
                show: sh_i,
                receipt: rcpt_i,
                alpha_out: a_i,
                beta_out: b_i,
                batch_id: bid,
                leaf: leaf_i,
                user_sk: sk,
            });
        }
        let ops: Vec<OutPoint> = (0..n).map(|i| dummy_outpoint(10_000 + i as u32)).collect();
        let leaves: Vec<HarkAdaptorLeafPolicy> = runs.iter().map(|r| r.leaf.clone()).collect();
        let dests: Vec<ScriptBuf> = runs.iter().map(|r| p2tr_spk(r.leaf.user_pk)).collect();
        let _ = c
            .phase3_publish_proposal(
                &mut rng,
                Txid::from_byte_array([0x40; 32]),
                Txid::from_byte_array([0x49; 32]),
            )
            .unwrap();
        let _ = c
            .phase3_sign_all_leaves(&mut rng, &leaves, &ops, &dests)
            .unwrap();
        for i in 0..n {
            let _ = run_user_phase4_forfeit(
                &mut rng,
                &mut c,
                runs[i].batch_id,
                &olds[i],
                runs[i].user_sk,
                &sweep,
                900,
                12,
                10,
                2_000,
                true,
            )
            .unwrap();
        }
        let total_ms = t0.elapsed().as_secs_f64() * 1_000.0;
        let flat_vb = estimate_flat_connector_round_vsize(n, oafe_vb);
        println!(
            "N={:>3}: OAFE tx_round={} vB vs FlatConn={} vB (saved {} vB) | Phase 1-4 total={:.1} ms ({:.2} ms/user)",
            n,
            oafe_vb,
            flat_vb,
            flat_vb - oafe_vb,
            total_ms,
            total_ms / n as f64
        );
    }
}
