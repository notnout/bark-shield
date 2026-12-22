//! Dedicated Exploit Regression Test Suite for All 11 Red-Team Audit Findings
//! in `ark-shield-core`!
//!
//! Covers:
//! - CRITICAL-1: ROS forgery in MuSig2 adaptor signing (`T` bound into `b_coef`)
//! - CRITICAL-2: Connector forfeit tx malleability (`lock_time`, `sequence`, `script_sig`, canonical tx)
//! - HIGH-1: Phase-1 `InputAttest/v3` statement binding + `MAX_ANTIDOS_TICKETS_PER_INPUT` + dup `prev_outpoint`
//! - HIGH-2: Constant-time Bulletproof bit selection + hardened `smul`/`ct_select` + `normalize_even_y(0)` safety
//! - HIGH-3: Negated `cosigner_pk`/`output_pubkey` DoS + phase/proposal checks + nonce-cancellation attribution
//! - HIGH-4: `generic_adaptor_verify` key/parity binding + `generic_adaptor_verify_pre_sig`
//! - HIGH-5: PQ voucher statement/depth/bound validation + bounded verifier cache + `CmzKvacBackend` `VALUE_BOUND`
//! - MEDIUM-1: `ShrincsHashSigner` non-`Clone` + `PersistentShrincsWal::with_key` overwrite guard
//! - MEDIUM-2: WHIR-STARK `r_w != 1`, `WhirConfig`/`verify_octopus` validation, `checked_add`, PoW/squeeze domain sep
//! - MEDIUM-3: Phase-2 idempotency cache full nullifier-set key + full output ciphertext fingerprint
//! - LOW-1: `AggregatedBulletproof51` real commitment count binding (`k = 3` vs `k = 4` padded with `H`)

use std::collections::{BTreeMap, HashMap, HashSet};

use bitcoin::hashes::Hash;
use bitcoin::secp256k1::{Secp256k1, XOnlyPublicKey};
use bitcoin::taproot::ControlBlock;
use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, TxOut, Txid, Witness};
use rand::rngs::StdRng;
use rand::{RngCore, SeedableRng};

use ark_shield_core::bulletproof::{AggBpGens, AggregatedBulletproof51, BpGens, BulletproofRange51};
use ark_shield_core::cred_backend::{
    encode_transparent_pq_witness, pq_merkle_depth_for_len, pq_serial_commit, pq_voucher_leaf,
    pq_voucher_nullifier, AnonCredentialBackend, CmzKvacBackend, HashStarkVoucherBackend,
    PqAntiDosSpendProof, PqVoucherInputWitness, PqVoucherSpendProof, PqVoucherStarkStatement,
    TransparentRelationVerifier,
};
use ark_shield_core::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use ark_shield_core::kvac::{
    build_show_presentation, create_blind_issue_request, issuer_blind_issue,
    prove_value_reissue_compact, user_verify_and_unblind, verify_show_presentation,
    verify_value_reissue, BlindIssueRequest, BlindIssueUserState, Credential, ElGamalCt,
    IssuerSecretKey, KvacGens,
};
use ark_shield_core::p521_group::{P521Group, P521Point, P521Scalar};
use ark_shield_core::ptlc::{
    adaptor_complete, adaptor_extract, adaptor_partial_agg, adaptor_partial_sign,
    adaptor_partial_verify, adaptor_verify_pre_sig, aggregate_3of3_keypath_adaptor_presig,
    bip340_challenge, complete_3of3_keypath_adaptor_claim, generic_adaptor_complete,
    generic_adaptor_extract, generic_adaptor_pre_sign, generic_adaptor_verify,
    generic_adaptor_verify_pre_sig, musig2_adaptor_nonce_coef, musig2_effective_nonce,
    musig2_nonce_coef, musig2_taproot_adaptor_roundtrip, normalize_even_y,
    pre_sign_3of3_keypath_adaptor_partial, sign_bip340, try_sign_bip340,
    verify_bip340_with_libsecp256k1, KeyAggContext, LockMode, MuSig2AggNonce, MuSig2PubNonce,
    MuSig2SecNonce, Parity, PtlcRefundGuard, PtlcVtxoPolicy,
};
use ark_shield_core::secp_group::{tagged_hash, Point, Scalar, Secp256k1Group, VALUE_BOUND};
use ark_shield_core::session::bark_adapter::estimate_radix4_cosign_budget;
use ark_shield_core::session::{InMemoryWal, PersistentShrincsWal};
use ark_shield_core::signer::{
    Bip340SchnorrSigner, ReceiptSigner, ShrincsHashSigner, SHRINCS_FORS_SPENT_ERR,
};
use ark_shield_core::wallet_policy::EphemeralMailbox;
use ark_shield_core::whir_stark::koala::{Fp, Fp5};
use ark_shield_core::whir_stark::octopus_merkle::verify_octopus;
use ark_shield_core::whir_stark::r1cs::ConstraintSystem;
use ark_shield_core::whir_stark::spartan_whir::{
    mle_point_to_whir_pow_point, spartan_whir_verify,
};
use ark_shield_core::whir_stark::transcript::Transcript;
use ark_shield_core::whir_stark::voucher_circuit::{
    PqStarkProfile, VoucherCircuitShape, WhirStarkVoucherVerifier, MAX_PQ_VOUCHER_CHANGES,
    MAX_PQ_VOUCHER_INPUTS,
};
use ark_shield_core::whir_stark::whir_pcs::{whir_verify_chained, WhirConfig};
use ark_shield_core::wire::CanonicalWire;
use ark_shield_core::ws_ark::{
    build_connector_forfeit_tx, build_radix4_vtxo_tree, client_sign_tree_node_partial,
    client_sign_tree_partial, client_sign_tree_partials, estimated_signed_tx_vsize,
    input_attestation_digest, p2a_fee_anchor_script, pubkey_vtxo_txout, sign_forfeit_musig2_pair,
    verify_blame_abort, verify_proposal_and_signed_tree, AnonOutputSpec, CrashSafeNonceStore,
    Phase1InputRegistration, Phase3Outcome, RefreshFees, RoundPhase, TreeSigningOutcome,
    WsArkCoordinator, BIP433_P2A_DUST_SAT, MAX_ANTIDOS_TICKETS_PER_INPUT, MAX_BLAME_ROUNDS,
    MAX_TRUC_V3_CHILD_VBYTES, MAX_TRUC_V3_PARENT_VBYTES, P2TR_DUST_SAT,
};

fn rand32(rng: &mut StdRng) -> [u8; 32] {
    let mut b = [0u8; 32];
    rng.fill_bytes(&mut b);
    b
}

// ============================================================================
// 1. [CRITICAL-1] ROS Forgery in MuSig2 Adaptor Signing (`ptlc.rs`)
// ============================================================================


fn test_det_eph(pk: Point) -> Point {
    let mut b = pk.to_compressed_bytes();
    b[0] ^= 0x01;
    let s = Scalar::hash_to_scalar("BarkShield/TestEph", &[&b]);
    Point::GENERATOR.smul(if s.is_zero() { Scalar::ONE } else { s })
}

#[test]
fn test_critical_1_musig2_adaptor_ros_t_binding() {
    let mut rng = StdRng::seed_from_u64(0xC101_2026);
    let d1 = Scalar::random(&mut rng);
    let d2 = Scalar::random(&mut rng);
    let p1 = Point::GENERATOR.smul(d1);
    let p2 = Point::GENERATOR.smul(d2);
    let ctx = KeyAggContext::aggregate_unique(vec![p1, p2]).unwrap();
    let msg = tagged_hash("audit/crit1/msg", &[b"ros-adaptor-test"]);

    let t1 = Scalar::random(&mut rng);
    let t2 = Scalar::random(&mut rng);
    let t1_pt = Point::GENERATOR.smul(t1);
    let t2_pt = Point::GENERATOR.smul(t2);
    assert_ne!(t1_pt, t2_pt);

    let (sec1, pub1) = MuSig2SecNonce::generate_hedged(&mut rng, d1, p1, Some(&ctx.agg_xonly), Some(&msg));
    let (sec2, pub2) = MuSig2SecNonce::generate_hedged(&mut rng, d2, p2, Some(&ctx.agg_xonly), Some(&msg));
    let agg = MuSig2PubNonce::aggregate_bip327(&[pub1, pub2]);

    // 1. Changing T MUST change b_coef, and adaptor b_coef MUST differ from plain BIP-327 b_coef!
    let b_plain = musig2_nonce_coef(&agg, &ctx.agg_xonly, &msg);
    let b_t1 = musig2_adaptor_nonce_coef(&agg, &ctx.agg_xonly, t1_pt, &msg);
    let b_t2 = musig2_adaptor_nonce_coef(&agg, &ctx.agg_xonly, t2_pt, &msg);
    assert_ne!(b_t1, b_t2, "Changing adaptor point T MUST change b_coef!");
    assert_ne!(b_t1, b_plain, "Adaptor b_coef MUST be domain-separated from plain MuSig2 b_coef!");

    // 2. Partial sigs computed under T1 MUST verify under T1, FAIL under T2!
    let s1 = adaptor_partial_sign(sec1, d1, &ctx, &agg, t1_pt, &msg).unwrap();
    let s2 = adaptor_partial_sign(sec2, d2, &ctx, &agg, t1_pt, &msg).unwrap();
    assert!(adaptor_partial_verify(s1, &pub1, p1, &ctx, &agg, t1_pt, &msg));
    assert!(adaptor_partial_verify(s2, &pub2, p2, &ctx, &agg, t1_pt, &msg));
    assert!(
        !adaptor_partial_verify(s1, &pub1, p1, &ctx, &agg, t2_pt, &msg),
        "Partial sig computed under T1 MUST be rejected when verified under T2!"
    );
    assert!(
        adaptor_partial_agg(&[s1, s2], &ctx, &agg, t2_pt, &msg).is_err(),
        "Aggregating T1 partial sigs under swapped T2 MUST fail!"
    );

    // 3. Honest aggregation + completion under T1 MUST remain 100% L1 BIP-340 libsecp256k1 valid!
    let pre_sig = adaptor_partial_agg(&[s1, s2], &ctx, &agg, t1_pt, &msg).unwrap();
    assert!(adaptor_verify_pre_sig(&ctx.agg_xonly, t1_pt, &msg, &pre_sig));
    assert!(!adaptor_verify_pre_sig(&ctx.agg_xonly, t2_pt, &msg, &pre_sig));
    let completed = adaptor_complete(&pre_sig, t1);
    assert!(
        verify_bip340_with_libsecp256k1(&ctx.agg_xonly, &msg, &completed),
        "Completed MuSig2 adaptor signature MUST pass BIP-340 L1 consensus verification!"
    );
    assert_eq!(adaptor_extract(&pre_sig, &completed).unwrap(), t1);
}

// ============================================================================
// 2. [CRITICAL-2] Connector Forfeit Transaction Malleability (`ws_ark.rs`)
// ============================================================================

#[test]
fn test_critical_2_connector_forfeit_tx_malleability_rejected() {
    let mut rng = StdRng::seed_from_u64(0xC202_2026);
    let asp_sk = Scalar::random(&mut rng);

    struct U {
        vid: [u8; 32],
        prev: OutPoint,
        o_sk: Scalar,
        o_pk: Point,
        c_sk: Scalar,
        c_pk: Point,
    }
    let build_ready_round = |rng: &mut StdRng, round_id: u64| {
        let mut c = WsArkCoordinator::<Secp256k1Group, _>::new(
            rng,
            round_id,
            0,
            10,
            500,
            900_000,
            2,
            LockMode::PtlcAdaptor,
            asp_sk,
            Bip340SchnorrSigner::from_secret(asp_sk),
            HashSet::new(),
        );
        let p1_ctx = c.phase1_context();
        let val_pp = c.params.kvac_params;
        let mut us = Vec::new();
        let mut creds = Vec::new();
        for _ in 0..2 {
            let o_sk = Scalar::random(rng);
            let o_pk = Point::GENERATOR.smul(o_sk);
            let c_sk = Scalar::random(rng);
            let c_pk = Point::GENERATOR.smul(c_sk);
            let vid = rand32(rng);
            let prev = OutPoint::new(Txid::from_byte_array(vid), 0);
            let ser = Scalar::random(rng);
            let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
                rng,
                Scalar::from_u64(50_000),
                ser,
                true,
                &p1_ctx,
            );
            let own_msg = input_attestation_digest(
                &c.params.digest(),
                &vid,
                prev,
                50_500,
                12,
                0,
                c_pk,
                &vreq,
                &[],
            );
            let own_sig = sign_bip340(rng, o_sk, &own_msg);
            let (resp, _) = c
                .register_input(
                    rng,
                    Phase1InputRegistration {
                        vtxo_id: vid,
                        prev_outpoint: prev,
                        amount_sat: 50_500,
                        input_exit_delta: 12,
                        remaining_blocks: 0,
                        owner_pk: o_pk,
                        cosigner_pk: c_pk,
                        ownership_sig: own_sig,
                        value_cred_req: vreq.clone(),
                        anti_dos_reqs: vec![],
                    },
                )
                .unwrap();
            let cred =
                user_verify_and_unblind(&c.gens, &val_pp, &vreq, &resp, &vst, &p1_ctx).unwrap();
            us.push(U {
                vid,
                prev,
                o_sk,
                o_pk,
                c_sk,
                c_pk,
            });
            creds.push(cred);
        }
        for cred in &creds {
            let out_pk = Point::GENERATOR.smul(Scalar::random(rng));
            let p2_ctx = c.phase2_context_for_output(out_pk, test_det_eph(out_pk));
            let (reissue, _) = prove_value_reissue_compact(
                rng,
                &c.gens,
                &val_pp,
                std::slice::from_ref(cred),
                &[],
                50_000,
                0,
                &p2_ctx,
            )
            .unwrap();
            c.register_anonymous_output(rng, &reissue, out_pk, test_det_eph(out_pk)).unwrap();
        }
        let prop = c.build_proposal(rng).unwrap();
        (c, us, prop)
    };

    // Verify strict 2-step `SigningTree -> TreeSigned -> Finalized` ordering AND `RoundPhase::Aborted`:
    // Calling `submit_forfeits_and_broadcast` BEFORE `finalize_tree_signing` MUST abort and lock `Aborted`!
    {
        let (mut aborted_coord, _us, prop) = build_ready_round(&mut rng, 5000);
        match aborted_coord.submit_forfeits_and_broadcast(&mut rng, &prop, &HashMap::new()) {
            Phase3Outcome::BlameAbort { reason, .. } => {
                assert!(reason.contains("TreeSigned"), "unexpected reason: {reason}");
                assert_eq!(aborted_coord.phase, RoundPhase::Aborted);
            }
            other => panic!("submit_forfeits_and_broadcast outside TreeSigned MUST abort, got {other:?}"),
        }
        // Subsequent finalize_tree_signing on an Aborted attempt MUST be rejected!
        match aborted_coord.finalize_tree_signing(&mut rng, &prop, &[BTreeMap::new()]) {
            TreeSigningOutcome::BlameAbort { reason, .. } => {
                assert!(reason.contains("SigningTree"), "unexpected reason: {reason}");
                assert_eq!(aborted_coord.phase, RoundPhase::Aborted);
            }
            TreeSigningOutcome::TreeSigned(_) => {
                panic!("Aborted coordinator MUST refuse finalize_tree_signing!");
            }
        }
    }

    let build_tree_signed_round = |rng: &mut StdRng, round_id: u64| {
        let (mut c, us, prop) = build_ready_round(rng, round_id);
        let asp_xonly = XOnlyPublicKey::from_slice(&c.asp_l1_xonly).unwrap();
        let mut canonical_forfeits = Vec::new();
        for u in &us {
            let (vtxo_txout, _, tweak) = pubkey_vtxo_txout(u.o_pk, c.asp_l1_pk, 12, 50_500);
            let conn = prop.connector_outpoints[&u.vid];
            let (ff_tx, sh) =
                build_connector_forfeit_tx(u.prev, 50_500, vtxo_txout.script_pubkey, conn, asp_xonly);
            let (ff_sig, _) = sign_forfeit_musig2_pair(rng, u.o_sk, asp_sk, tweak, &sh);
            canonical_forfeits.push((ff_tx, ff_sig));
        }
        let mut s0 = CrashSafeNonceStore::new();
        let mut s1 = CrashSafeNonceStore::new();
        let (id0, p0) = s0.allocate_fresh(rng);
        let (id1, p1) = s1.allocate_fresh(rng);
        let mut locked_user_nonces = BTreeMap::new();
        locked_user_nonces.insert(us[0].vid, p0);
        locked_user_nonces.insert(us[1].vid, p1);
        let (_asp_pub_n, agg_vec) = c
            .lock_user_tree_nonces_and_reveal_asp_nonce(rng, &prop, &[locked_user_nonces])
            .expect("ASP-last nonce lock must succeed");
        let mut tree_partials = BTreeMap::new();
        tree_partials.insert(
            us[0].vid,
            client_sign_tree_partial(&mut s0, id0, us[0].c_sk, us[0].c_pk, &prop, &agg_vec[0])
                .unwrap(),
        );
        tree_partials.insert(
            us[1].vid,
            client_sign_tree_partial(&mut s1, id1, us[1].c_sk, us[1].c_pk, &prop, &agg_vec[0])
                .unwrap(),
        );
        match c.finalize_tree_signing(rng, &prop, &[tree_partials]) {
            TreeSigningOutcome::TreeSigned(signed_tree) => {
                assert_eq!(c.phase, RoundPhase::TreeSigned);
                verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
                    &c.params.asp_receipt_pk,
                    c.asp_l1_pk,
                    c.params.vtxo_exit_delta,
                    c.params.expiry_height,
                    Some(us[0].c_pk),
                    &prop,
                    &signed_tree,
                )
                .unwrap();
            }
            TreeSigningOutcome::BlameAbort { reason, .. } => {
                panic!("Expected TreeSigned, got BlameAbort: {reason}");
            }
        }
        (c, us, prop, canonical_forfeits)
    };

    // Attacks A..E: Each runs on a clean TreeSigned coordinator, MUST blame users[1], and MUST
    // transition to terminal RoundPhase::Aborted (refusing further submissions)!
    let attacks: [(&str, fn(&mut bitcoin::Transaction)); 5] = [
        ("Mutated lock_time", |tx| {
            tx.lock_time = bitcoin::absolute::LockTime::from_consensus(u32::MAX);
        }),
        ("Mutated input[0].sequence", |tx| {
            tx.input[0].sequence = Sequence::MAX;
        }),
        ("Mutated input[1].sequence", |tx| {
            tx.input[1].sequence = Sequence::from_height(5);
        }),
        ("Non-empty input[0].script_sig", |tx| {
            tx.input[0].script_sig = ScriptBuf::from_bytes(vec![0x51]);
        }),
        ("Non-empty input[1].script_sig", |tx| {
            tx.input[1].script_sig = ScriptBuf::from_bytes(vec![0x51]);
        }),
    ];
    for (idx, (label, mutate)) in attacks.iter().enumerate() {
        let (mut c, us, prop, canonical_forfeits) =
            build_tree_signed_round(&mut rng, 5010 + idx as u64);
        let mut bad_tx = canonical_forfeits[1].0.clone();
        mutate(&mut bad_tx);
        let mut forfeits = HashMap::new();
        forfeits.insert(us[0].vid, canonical_forfeits[0].clone());
        forfeits.insert(us[1].vid, (bad_tx, canonical_forfeits[1].1));
        match c.submit_forfeits_and_broadcast(&mut rng, &prop, &forfeits) {
            Phase3Outcome::BlameAbort { culprit_vtxo_ids, .. } => {
                assert_eq!(culprit_vtxo_ids, vec![us[1].vid], "{label} MUST blame user 1!");
                assert_eq!(c.phase, RoundPhase::Aborted);
            }
            _ => panic!("{label} MUST be rejected & blamed!"),
        }
        // Continuing with canonical forfeits on the ALREADY-ABORTED attempt MUST be refused!
        let mut good_forfeits = HashMap::new();
        good_forfeits.insert(us[0].vid, canonical_forfeits[0].clone());
        good_forfeits.insert(us[1].vid, canonical_forfeits[1].clone());
        match c.submit_forfeits_and_broadcast(&mut rng, &prop, &good_forfeits) {
            Phase3Outcome::BlameAbort { culprit_vtxo_ids, .. } => {
                assert!(culprit_vtxo_ids.is_empty());
                assert_eq!(c.phase, RoundPhase::Aborted);
            }
            other => panic!("Aborted attempt MUST refuse subsequent broadcast, got {other:?}"),
        }
    }

    // Canonical tx on a clean TreeSigned round MUST succeed and store exact canonical forfeits!
    let (mut c_ok, us_ok, prop_ok, canonical_forfeits_ok) = build_tree_signed_round(&mut rng, 5099);
    let mut forfeits_ok = HashMap::new();
    forfeits_ok.insert(us_ok[0].vid, canonical_forfeits_ok[0].clone());
    forfeits_ok.insert(us_ok[1].vid, canonical_forfeits_ok[1].clone());
    match c_ok.submit_forfeits_and_broadcast(&mut rng, &prop_ok, &forfeits_ok) {
        Phase3Outcome::BroadcastReady { signed_forfeits, .. } => {
            assert_eq!(signed_forfeits.len(), 2);
            assert_eq!(signed_forfeits[0].1, canonical_forfeits_ok[0].0);
            assert_eq!(signed_forfeits[1].1, canonical_forfeits_ok[1].0);
            // Ephemeral Dust rule: output[0] == vtxo + 330 sat, output[1] == 0 sat P2A -> fee == 0!
            assert_eq!(signed_forfeits[0].1.output[0].value.to_sat(), 50_500 + P2TR_DUST_SAT);
            assert_eq!(signed_forfeits[0].1.output[1].value, Amount::ZERO);
            assert_eq!(c_ok.phase, RoundPhase::Finalized);
        }
        other => panic!("Expected BroadcastReady for canonical forfeits, got {other:?}"),
    }
}

// ============================================================================
// 3. [HIGH-1] InputAttest/v3 MITM Binding + Anti-DoS Cap + Dup prev_outpoint
// ============================================================================

#[test]
fn test_high_1_input_attest_v3_mitm_antidos_cap_and_duplicate_outpoint() {
    let mut rng = StdRng::seed_from_u64(0xA101_2026);
    let asp_sk = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        5002,
        0,
        10,
        500,
        900_000,
        2,
        LockMode::PtlcAdaptor,
        asp_sk,
        signer,
        HashSet::new(),
    );
    let p1_ctx = coord.phase1_context();
    let ad_ctx = coord.antidos_context();

    let o_sk = Scalar::random(&mut rng);
    let o_pk = Point::GENERATOR.smul(o_sk);
    let c_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let vid = rand32(&mut rng);
    let prev = OutPoint::new(Txid::from_byte_array(vid), 0);
    let v_ser_a = Scalar::random(&mut rng);
    let (vreq_alice, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(50_000),
        v_ser_a,
        true,
        &p1_ctx,
    );
    let ad_ser_a = Scalar::random(&mut rng);
    let (ad_alice, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(coord.params.antidos_epoch),
        ad_ser_a,
        true,
        &ad_ctx,
    );
    let own_msg = input_attestation_digest(
        &coord.params.digest(),
        &vid,
        prev,
        50_500,
        12,
        0,
        c_pk,
        &vreq_alice,
        std::slice::from_ref(&ad_alice),
    );
    let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);

    // Attack 1: MITM swaps `value_cred_req` (same revealed 50,000 sat, attacker's own ElGamal key!)
    let v_ser_m = Scalar::random(&mut rng);
    let (vreq_mitm, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(50_000),
        v_ser_m,
        true,
        &p1_ctx,
    );
    assert!(
        coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: own_sig,
                    value_cred_req: vreq_mitm,
                    anti_dos_reqs: vec![ad_alice.clone()],
                },
            )
            .is_err(),
        "MITM swapping value_cred_req while keeping ownership_sig MUST be rejected!"
    );

    // Attack 2: MITM swaps `anti_dos_reqs` keeping Alice's valid `ownership_sig`!
    let ad_ser_m = Scalar::random(&mut rng);
    let (ad_mitm, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(coord.params.antidos_epoch),
        ad_ser_m,
        true,
        &ad_ctx,
    );
    assert!(
        coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: own_sig,
                    value_cred_req: vreq_alice.clone(),
                    anti_dos_reqs: vec![ad_mitm],
                },
            )
            .is_err(),
        "MITM swapping anti_dos_reqs while keeping ownership_sig MUST be rejected!"
    );

    // Attack 3: > MAX_ANTIDOS_TICKETS_PER_INPUT (5 > 4) rejected by BOTH register_input AND wire decode!
    assert_eq!(MAX_ANTIDOS_TICKETS_PER_INPUT, 4);
    let mut five_ads = Vec::new();
    for _ in 0..5 {
        let s = Scalar::random(&mut rng);
        let (ad, _) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(coord.params.antidos_epoch),
            s,
            true,
            &ad_ctx,
        );
        five_ads.push(ad);
    }
    let own_msg_5 = input_attestation_digest(
        &coord.params.digest(),
        &vid,
        prev,
        50_500,
        12,
        0,
        c_pk,
        &vreq_alice,
        &five_ads,
    );
    let reg_5 = Phase1InputRegistration {
        vtxo_id: vid,
        prev_outpoint: prev,
        amount_sat: 50_500,
        input_exit_delta: 12,
        remaining_blocks: 0,
        owner_pk: o_pk,
        cosigner_pk: c_pk,
        ownership_sig: sign_bip340(&mut rng, o_sk, &own_msg_5),
        value_cred_req: vreq_alice.clone(),
        anti_dos_reqs: five_ads,
    };
    let wire_5 = reg_5.to_wire_bytes();
    assert!(
        Phase1InputRegistration::<Secp256k1Group>::from_wire_bytes(&wire_5).is_err(),
        "Wire decoder MUST reject > MAX_ANTIDOS_TICKETS_PER_INPUT!"
    );
    assert!(
        coord.register_input(&mut rng, reg_5).is_err(),
        "register_input MUST reject > MAX_ANTIDOS_TICKETS_PER_INPUT!"
    );

    // Honest Alice registration with 1 Anti-DoS request succeeds!
    coord
        .register_input(
            &mut rng,
            Phase1InputRegistration {
                vtxo_id: vid,
                prev_outpoint: prev,
                amount_sat: 50_500,
                input_exit_delta: 12,
                remaining_blocks: 0,
                owner_pk: o_pk,
                cosigner_pk: c_pk,
                ownership_sig: own_sig,
                value_cred_req: vreq_alice,
                anti_dos_reqs: vec![ad_alice],
            },
        )
        .unwrap();

    // Attack 4: Duplicate `prev_outpoint` with a DIFFERENT `vtxo_id` MUST be rejected!
    let vid2 = rand32(&mut rng);
    assert_ne!(vid2, vid);
    let c_pk2 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let v_ser2 = Scalar::random(&mut rng);
    let (vreq2, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(50_000),
        v_ser2,
        true,
        &p1_ctx,
    );
    let own_msg2 = input_attestation_digest(
        &coord.params.digest(),
        &vid2,
        prev, // SAME prev_outpoint!
        50_500,
        12,
        0,
        c_pk2,
        &vreq2,
        &[],
    );
    let own_sig2 = sign_bip340(&mut rng, o_sk, &own_msg2);
    assert!(
        coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid2,
                    prev_outpoint: prev,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk2,
                    ownership_sig: own_sig2,
                    value_cred_req: vreq2,
                    anti_dos_reqs: vec![],
                },
            )
            .is_err(),
        "Duplicate prev_outpoint under different vtxo_id MUST be rejected!"
    );
}

// ============================================================================
// 4. [HIGH-2] Constant-Time Bulletproof Bit Selection + Hardened smul + Zero-Key
// ============================================================================

#[test]
fn test_high_2_ct_bulletproof_bit_selection_and_zero_key_safety() {
    let mut rng = StdRng::seed_from_u64(0xA202_2026);

    // 1. Zero secret key must return Err cleanly without panicking!
    assert!(normalize_even_y(Scalar::ZERO).is_err());
    assert!(try_sign_bip340(&mut rng, Scalar::ZERO, &[0x42; 32]).is_err());
    assert!(Bip340SchnorrSigner::try_from_secret(Scalar::ZERO).is_err());

    // 2. Constant-time point selection & edge-scalar `smul` on secp256k1 and P-521
    let g_secp = Point::GENERATOR;
    let h_secp = Point::hash_to_curve("audit/h2/secp", b"H");
    assert_eq!(Point::ct_select(g_secp, h_secp.neg(), true), g_secp);
    assert_eq!(Point::ct_select(g_secp, h_secp.neg(), false), h_secp.neg());
    for v in [0u64, 1, 2, 15, 16, 17, 255, 256, 0x1000] {
        let sc = Scalar::from_u64(v);
        let p = g_secp.smul(sc);
        let mut naive = Point::IDENTITY;
        for _ in 0..v.min(20) {
            naive = naive.add(g_secp);
        }
        if v <= 20 {
            assert_eq!(p, naive);
        }
    }
    assert_eq!(g_secp.smul(Scalar::ONE.neg()).add(g_secp), Point::IDENTITY);

    let g_p521 = P521Point::GENERATOR;
    let h_p521 = P521Point::hash_to_curve("audit/h2/p521", b"H");
    assert_eq!(P521Point::ct_select(g_p521, h_p521.neg(), true), g_p521);
    assert_eq!(P521Point::ct_select(g_p521, h_p521.neg(), false), h_p521.neg());
    assert_eq!(g_p521.smul(P521Scalar::ZERO), P521Point::IDENTITY);
    assert_eq!(g_p521.smul(P521Scalar::ONE), g_p521);
    assert_eq!(g_p521.smul(P521Scalar::ONE.neg()).add(g_p521), P521Point::IDENTITY);

    // 3. BulletproofRange51 & AggregatedBulletproof51 on extreme bit patterns (all-0, all-1, alt)
    let gens_s = KvacGens::<Secp256k1Group>::standard();
    let bp_gens_s = BpGens::<Secp256k1Group>::cached_or_generate();
    let agg_gens_s = AggBpGens::<Secp256k1Group>::cached_or_generate();
    let bit_patterns = [0u64, 1, 0x0005_5555_5555_5555, (1u64 << 51) - 1];
    for &val in &bit_patterns {
        let blind = Scalar::random(&mut rng);
        let (c, pf) = BulletproofRange51::<Secp256k1Group>::prove(
            &mut rng, &bp_gens_s, &gens_s.g, &gens_s.h, val, blind, b"ct-bp",
        )
        .unwrap();
        assert!(pf.verify(&bp_gens_s, &gens_s.g, &gens_s.h, c, b"ct-bp"));
    }
    let vbs: Vec<(u64, Scalar)> = bit_patterns
        .iter()
        .map(|&v| (v, Scalar::random(&mut rng)))
        .collect();
    let (cs, apf) = AggregatedBulletproof51::<Secp256k1Group>::prove(
        &mut rng, &agg_gens_s, &gens_s.g, &gens_s.h, &vbs, b"ct-agg-bp",
    )
    .unwrap();
    assert!(apf.verify(&agg_gens_s, &gens_s.g, &gens_s.h, &cs, b"ct-agg-bp"));

    // Also verify P-521 BulletproofRange51 with all-0 and all-1 bit patterns
    let gens_p = KvacGens::<P521Group>::standard();
    let bp_gens_p = BpGens::<P521Group>::cached_or_generate();
    for &val in &[0u64, (1u64 << 51) - 1] {
        let blind = P521Scalar::random(&mut rng);
        let (c, pf) = BulletproofRange51::<P521Group>::prove(
            &mut rng, &bp_gens_p, &gens_p.g, &gens_p.h, val, blind, b"ct-bp-p521",
        )
        .unwrap();
        assert!(pf.verify(&bp_gens_p, &gens_p.g, &gens_p.h, c, b"ct-bp-p521"));
    }
}

// ============================================================================
// 5. [HIGH-3] Negated Keys + Phase/Proposal Checks + Nonce Cancellation Attribution
// ============================================================================

#[test]
fn test_high_3_negated_keys_phase_guard_proposal_check_and_nonce_cancellation() {
    let mut rng = StdRng::seed_from_u64(0xA303_2026);
    let asp_sk = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        5003,
        0,
        10,
        500,
        900_000,
        2,
        LockMode::PtlcAdaptor,
        asp_sk,
        signer,
        HashSet::new(),
    );
    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params;

    // Register User 0
    let o0_sk = Scalar::random(&mut rng);
    let o0_pk = Point::GENERATOR.smul(o0_sk);
    let c0_sk = Scalar::random(&mut rng);
    let c0_pk = Point::GENERATOR.smul(c0_sk);
    let vid0 = rand32(&mut rng);
    let prev0 = OutPoint::new(Txid::from_byte_array(vid0), 0);
    let s0_ser = Scalar::random(&mut rng);
    let (vreq0, vst0) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(50_000),
        s0_ser,
        true,
        &p1_ctx,
    );
    let msg0 = input_attestation_digest(
        &coord.params.digest(),
        &vid0,
        prev0,
        50_500,
        12,
        0,
        c0_pk,
        &vreq0,
        &[],
    );
    let sig0 = sign_bip340(&mut rng, o0_sk, &msg0);
    let (resp0, _) = coord
        .register_input(
            &mut rng,
            Phase1InputRegistration {
                vtxo_id: vid0,
                prev_outpoint: prev0,
                amount_sat: 50_500,
                input_exit_delta: 12,
                remaining_blocks: 0,
                owner_pk: o0_pk,
                cosigner_pk: c0_pk,
                ownership_sig: sig0,
                value_cred_req: vreq0.clone(),
                anti_dos_reqs: vec![],
            },
        )
        .unwrap();
    let cred0 = user_verify_and_unblind(&coord.gens, &val_pp, &vreq0, &resp0, &vst0, &p1_ctx).unwrap();

    // Attack A: User 1 tries to register negated cosigner_pk = -c0_pk -> REJECTED!
    let o1_sk = Scalar::random(&mut rng);
    let o1_pk = Point::GENERATOR.smul(o1_sk);
    let vid1 = rand32(&mut rng);
    let prev1 = OutPoint::new(Txid::from_byte_array(vid1), 0);
    let s1_ser = Scalar::random(&mut rng);
    let (vreq1, vst1) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(50_000),
        s1_ser,
        true,
        &p1_ctx,
    );
    let neg_c0_pk = c0_pk.neg();
    let msg1_neg = input_attestation_digest(
        &coord.params.digest(),
        &vid1,
        prev1,
        50_500,
        12,
        0,
        neg_c0_pk,
        &vreq1,
        &[],
    );
    let sig1_neg = sign_bip340(&mut rng, o1_sk, &msg1_neg);
    assert!(
        coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid1,
                    prev_outpoint: prev1,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o1_pk,
                    cosigner_pk: neg_c0_pk,
                    ownership_sig: sig1_neg,
                    value_cred_req: vreq1.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .is_err(),
        "Negated cosigner_pk (-P of existing participant) MUST be rejected in register_input!"
    );

    // Register User 1 honestly with distinct cosigner_pk
    let c1_sk = Scalar::random(&mut rng);
    let c1_pk = Point::GENERATOR.smul(c1_sk);
    let msg1 = input_attestation_digest(
        &coord.params.digest(),
        &vid1,
        prev1,
        50_500,
        12,
        0,
        c1_pk,
        &vreq1,
        &[],
    );
    let sig1 = sign_bip340(&mut rng, o1_sk, &msg1);
    let (resp1, _) = coord
        .register_input(
            &mut rng,
            Phase1InputRegistration {
                vtxo_id: vid1,
                prev_outpoint: prev1,
                amount_sat: 50_500,
                input_exit_delta: 12,
                remaining_blocks: 0,
                owner_pk: o1_pk,
                cosigner_pk: c1_pk,
                ownership_sig: sig1,
                value_cred_req: vreq1.clone(),
                anti_dos_reqs: vec![],
            },
        )
        .unwrap();
    let cred1 = user_verify_and_unblind(&coord.gens, &val_pp, &vreq1, &resp1, &vst1, &p1_ctx).unwrap();

    // Phase 2: Register Output 0, then Attack B: Output 1 with negated output_pubkey = -out0_pk -> REJECTED!
    let out0_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2_ctx0 = coord.phase2_context_for_output(out0_pk, test_det_eph(out0_pk));
    let (reissue0, _) = prove_value_reissue_compact(
        &mut rng, &coord.gens, &val_pp, &[cred0], &[], 50_000, 0, &p2_ctx0,
    )
    .unwrap();
    coord.register_anonymous_output(&mut rng, &reissue0, out0_pk, test_det_eph(out0_pk)).unwrap();

    let neg_out0_pk = out0_pk.neg();
    let p2_ctx_neg = coord.phase2_context_for_output(neg_out0_pk, test_det_eph(neg_out0_pk));
    let (reissue1_neg, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        std::slice::from_ref(&cred1),
        &[],
        50_000,
        0,
        &p2_ctx_neg,
    )
    .unwrap();
    assert!(
        coord
            .register_anonymous_output(&mut rng, &reissue1_neg, neg_out0_pk, test_det_eph(neg_out0_pk))
            .is_err(),
        "Negated output_pubkey (-P of existing output) MUST be rejected!"
    );

    let out1_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2_ctx1 = coord.phase2_context_for_output(out1_pk, test_det_eph(out1_pk));
    let (reissue1, _) = prove_value_reissue_compact(
        &mut rng, &coord.gens, &val_pp, &[cred1], &[], 50_000, 0, &p2_ctx1,
    )
    .unwrap();
    coord.register_anonymous_output(&mut rng, &reissue1, out1_pk, test_det_eph(out1_pk)).unwrap();

    let proposal = coord.build_proposal(&mut rng).unwrap();

    // Attack C: Calling build_proposal in CollectingInputs / empty outputs -> Err!
    //           AND calling finalize_or_blame BEFORE build_proposal (wrong phase!) -> BlameAbort + Aborted!
    {
        let mut wrong_phase_coord = WsArkCoordinator::<Secp256k1Group, _>::new(
            &mut rng,
            9999,
            0,
            10,
            500,
            900_000,
            0,
            LockMode::PtlcAdaptor,
            asp_sk,
            Bip340SchnorrSigner::from_secret(asp_sk),
            HashSet::new(),
        );
        assert!(wrong_phase_coord.build_proposal(&mut rng).is_err());
        let (asp_tmp, _) = MuSig2SecNonce::random(&mut rng);
        match wrong_phase_coord.finalize_or_blame(
            &mut rng,
            &proposal,
            asp_tmp,
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        ) {
            Phase3Outcome::BlameAbort { reason, .. } => {
                assert!(reason.contains("SigningTree"), "unexpected reason: {reason}");
                assert_eq!(wrong_phase_coord.phase, RoundPhase::Aborted);
            }
            _ => panic!("finalize_or_blame outside SigningTree MUST abort!"),
        }
    }

    // Attack D: Mismatched proposal.round_id or attempt_seq on a separate SigningTree coordinator -> BlameAbort + Aborted!
    {
        let mut wrong_id_coord = WsArkCoordinator::<Secp256k1Group, _>::new(
            &mut rng,
            9998,
            0,
            10,
            500,
            900_000,
            1,
            LockMode::PtlcAdaptor,
            asp_sk,
            Bip340SchnorrSigner::from_secret(asp_sk),
            HashSet::new(),
        );
        let p1 = wrong_id_coord.phase1_context();
        let pp = wrong_id_coord.params.kvac_params;
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let vid = rand32(&mut rng);
        let prev = OutPoint::new(Txid::from_byte_array(vid), 0);
        let ser = Scalar::random(&mut rng);
        let (vr, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            ser,
            true,
            &p1,
        );
        let msg = input_attestation_digest(&wrong_id_coord.params.digest(), &vid, prev, 50_500, 12, 0, c_pk, &vr, &[]);
        let sig = sign_bip340(&mut rng, o_sk, &msg);
        let (resp, _) = wrong_id_coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: sig,
                    value_cred_req: vr.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        let cr = user_verify_and_unblind(&wrong_id_coord.gens, &pp, &vr, &resp, &vst, &p1).unwrap();
        let opk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2 = wrong_id_coord.phase2_context_for_output(opk, test_det_eph(opk));
        let (re, _) = prove_value_reissue_compact(&mut rng, &wrong_id_coord.gens, &pp, &[cr], &[], 50_000, 0, &p2).unwrap();
        wrong_id_coord.register_anonymous_output(&mut rng, &re, opk, test_det_eph(opk)).unwrap();
        let mut wrong_round_prop = wrong_id_coord.build_proposal(&mut rng).unwrap();
        wrong_round_prop.round_id += 1;
        let (asp_tmp2, _) = MuSig2SecNonce::random(&mut rng);
        match wrong_id_coord.finalize_or_blame(
            &mut rng,
            &wrong_round_prop,
            asp_tmp2,
            &HashMap::new(),
            &HashMap::new(),
            &HashMap::new(),
        ) {
            Phase3Outcome::BlameAbort { reason, .. } => {
                assert!(reason.contains("round_id"), "unexpected reason: {reason}");
                assert_eq!(wrong_id_coord.phase, RoundPhase::Aborted);
            }
            _ => panic!("Mismatched proposal round_id MUST abort!"),
        }
    }

    // Attack E: Worst-case colluding/known-dlog nonce cancellation where agg_nonce == (O, O)
    //           AND EVERY signer submits a mathematically valid partial signature!
    //           Because group addition is commutative, guessing culprits by registration order
    //           would let an attacker at index 0 frame an honest user! MUST emit
    //           `Phase3Outcome::NonceCancellationRetry` with ZERO VTXOs falsely banned, and
    //           retrying via ASP-last nonce revelation (`provide_asp_tree_nonce_after_users`)
    //           MUST eliminate cancellation!
    let (asp_sec_n, asp_pub_n) = MuSig2SecNonce::random(&mut rng);
    let (u0_sec_n, u0_pub_n) = MuSig2SecNonce::random(&mut rng);
    let k1_evil = asp_sec_n.k1.add(u0_sec_n.k1).neg();
    let k2_evil = asp_sec_n.k2.add(u0_sec_n.k2).neg();
    let u1_pub_evil = MuSig2PubNonce {
        r1: Point::GENERATOR.smul(k1_evil),
        r2: Point::GENERATOR.smul(k2_evil),
    };
    let agg_zero = MuSig2PubNonce::aggregate_bip327(&[asp_pub_n, u0_pub_n, u1_pub_evil]);
    assert!(agg_zero.r1.is_identity() && agg_zero.r2.is_identity());

    let tweaked_ctx = proposal.cosigner_ctx.apply_tweak(proposal.batch_tap_tweak, true).unwrap();
    let (b_coef, r_eff) = musig2_effective_nonce(&agg_zero, &tweaked_ctx.agg_xonly, &proposal.vtxo_tree_root_sighash);
    let (r_x, r_even) = r_eff.to_xonly_with_parity().unwrap();
    let b_r = Parity::from_is_even(r_even);
    let e = bip340_challenge(&r_x, &tweaked_ctx.agg_xonly, &proposal.vtxo_tree_root_sighash);
    let g_eff = tweaked_ctx.effective_key_sign();

    let a0 = tweaked_ctx.coeff_for(c0_pk).unwrap();
    let a1 = tweaked_ctx.coeff_for(c1_pk).unwrap();
    let k0_eff = u0_sec_n.consume_effective(b_coef);
    let k1_eff = k1_evil.add(b_coef.mul(k2_evil));
    let s0_valid = b_r.apply_scalar(k0_eff).add(e.mul(g_eff.mul(a0).mul(c0_sk)));
    let s1_valid = b_r.apply_scalar(k1_eff).add(e.mul(g_eff.mul(a1).mul(c1_sk)));

    let mut nonces = HashMap::new();
    nonces.insert(vid0, u0_pub_n);
    nonces.insert(vid1, u1_pub_evil);
    let mut partials = HashMap::new();
    partials.insert(vid0, s0_valid);
    partials.insert(vid1, s1_valid);

    match coord.finalize_or_blame(&mut rng, &proposal, asp_sec_n, &nonces, &partials, &HashMap::new()) {
        Phase3Outcome::NonceCancellationRetry {
            round_id,
            attempt_seq,
            ..
        } => {
            assert_eq!(round_id, coord.params.round_id);
            assert_eq!(attempt_seq, coord.params.attempt_seq);
            assert!(
                coord.banned_vtxos.is_empty(),
                "NonceCancellationRetry MUST NOT falsely ban ANY honest VTXO!"
            );
        }
        other => panic!("Expected NonceCancellationRetry on all-valid-partial (O, O) cancellation, got {other:?}"),
    }

    // CRITICAL SECURITY FIX: NEVER reuse consumed `nonces` on retry!
    // Generate FRESH hedged nonces via `CrashSafeNonceStore`, lock them with the stateful ASP-last
    // session (`lock_user_tree_nonces_and_reveal_asp_nonce`) which guarantees `!raw_r_eff.is_identity()`
    // BEFORE any user computes or releases partial signatures, and complete `finalize_tree_signing`!
    let mut store0_retry = CrashSafeNonceStore::new();
    let mut store1_retry = CrashSafeNonceStore::new();
    let (id0_retry, u0_pub_retry) = store0_retry.allocate_fresh(&mut rng);
    let (id1_retry, u1_pub_retry) = store1_retry.allocate_fresh(&mut rng);
    assert_ne!(u0_pub_retry, u0_pub_n, "Retry MUST generate fresh nonces (NEVER reuse consumed nonces!)");
    assert_ne!(u1_pub_retry, u1_pub_evil, "Retry MUST generate fresh nonces!");
    let mut fresh_nonces = BTreeMap::new();
    fresh_nonces.insert(vid0, u0_pub_retry);
    fresh_nonces.insert(vid1, u1_pub_retry);

    let (_asp_retry_pub, agg_retry_vec) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &proposal, &[fresh_nonces])
        .expect("Stateful ASP-last nonce revelation MUST succeed and prevent cancellation BEFORE partials!");
    let agg_retry = agg_retry_vec[0];
    let (b_retry, _) = musig2_effective_nonce(
        &agg_retry,
        &tweaked_ctx.agg_xonly,
        &proposal.vtxo_tree_root_sighash,
    );
    let raw_retry_eff = agg_retry.r1.add(agg_retry.r2.smul(b_retry));
    assert!(!raw_retry_eff.is_identity());

    let mut fresh_partials = BTreeMap::new();
    fresh_partials.insert(
        vid0,
        client_sign_tree_partial(&mut store0_retry, id0_retry, c0_sk, c0_pk, &proposal, &agg_retry)
            .unwrap(),
    );
    fresh_partials.insert(
        vid1,
        client_sign_tree_partial(&mut store1_retry, id1_retry, c1_sk, c1_pk, &proposal, &agg_retry)
            .unwrap(),
    );
    match coord.finalize_tree_signing(&mut rng, &proposal, &[fresh_partials]) {
        TreeSigningOutcome::TreeSigned(signed_tree) => {
            assert_eq!(coord.phase, RoundPhase::TreeSigned);
            assert!(verify_bip340_with_libsecp256k1(
                &signed_tree.vtxo_tree_root_xonly,
                &signed_tree.vtxo_tree_root_sighash,
                &signed_tree.vtxo_tree_root_sig,
            ));
        }
        TreeSigningOutcome::BlameAbort { reason, .. } => {
            panic!("Retry with fresh hedged nonces MUST succeed, got BlameAbort: {reason}");
        }
    }
}

#[test]
fn test_attacker_at_index_0_cannot_frame_honest_last_user() {
    let mut rng = StdRng::seed_from_u64(0xF2A3_2026);
    let asp_sk = Scalar::random(&mut rng);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        777,
        0,
        12,
        500,
        900_000,
        3,
        LockMode::PtlcAdaptor,
        asp_sk,
        Bip340SchnorrSigner::from_secret(asp_sk),
        HashSet::new(),
    );
    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params.clone();

    // Register 3 users: index 0 = ATTACKER, index 1 = HONEST, index 2 (last) = HONEST!
    struct UserFixture {
        vid: [u8; 32],
        prev: OutPoint,
        o_sk: Scalar,
        o_pk: Point,
        c_sk: Scalar,
        c_pk: Point,
    }
    let mut users = Vec::new();
    for i in 0..3u32 {
        let vid = rand32(&mut rng);
        let prev = OutPoint::new(Txid::from_byte_array(vid), i);
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_sk = Scalar::random(&mut rng);
        let c_pk = Point::GENERATOR.smul(c_sk);
        let ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            ser,
            true,
            &p1_ctx,
        );
        let msg = input_attestation_digest(
            &coord.params.digest(),
            &vid,
            prev,
            50_500,
            12,
            0,
            c_pk,
            &vreq,
            &[],
        );
        let sig = sign_bip340(&mut rng, o_sk, &msg);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: sig,
                    value_cred_req: vreq.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        let cred =
            user_verify_and_unblind(&coord.gens, &val_pp, &vreq, &resp, &vst, &p1_ctx).unwrap();
        let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2_ctx = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
        let (reissue, _) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &val_pp,
            &[cred],
            &[],
            50_000,
            0,
            &p2_ctx,
        )
        .unwrap();
        // Register outputs only after all 3 inputs are registered
        users.push((
            UserFixture {
                vid,
                prev,
                o_sk,
                o_pk,
                c_sk,
                c_pk,
            },
            reissue,
            out_pk,
        ));
    }
    for (_, reissue, out_pk) in &users {
        coord
            .register_anonymous_output(&mut rng, reissue, *out_pk, test_det_eph(*out_pk))
            .unwrap();
    }
    let users: Vec<UserFixture> = users.into_iter().map(|(u, _, _)| u).collect();
    let proposal = coord.build_proposal(&mut rng).unwrap();
    let tweaked_ctx = proposal
        .cosigner_ctx
        .apply_tweak(proposal.batch_tap_tweak, true)
        .unwrap();

    // Check P2TR connector outputs use P2TR_DUST_SAT (330 sat), while forfeit P2A anchor uses
    // BIP433_P2A_DUST_SAT (240 sat)!
    for out in &proposal.tx_round.output[1..] {
        assert_eq!(out.value.to_sat(), P2TR_DUST_SAT);
    }

    // Framing Attempt 1: Attacker at Phase-1 index 0 knows honest nonces and cancels
    // `R_0 = -(R_asp + R_1 + R_2)` with valid partials!
    // Old buggy code blamed `registered_inputs.last()` (honest User 2)!
    {
        let (asp_sec_n, asp_pub_n) = MuSig2SecNonce::random(&mut rng);
        let (u1_sec_n, u1_pub_n) = MuSig2SecNonce::random(&mut rng);
        let (u2_sec_n, u2_pub_n) = MuSig2SecNonce::random(&mut rng);
        let k1_atk = asp_sec_n.k1.add(u1_sec_n.k1).add(u2_sec_n.k1).neg();
        let k2_atk = asp_sec_n.k2.add(u1_sec_n.k2).add(u2_sec_n.k2).neg();
        let u0_pub_atk = MuSig2PubNonce {
            r1: Point::GENERATOR.smul(k1_atk),
            r2: Point::GENERATOR.smul(k2_atk),
        };
        let agg_zero =
            MuSig2PubNonce::aggregate_bip327(&[asp_pub_n, u0_pub_atk, u1_pub_n, u2_pub_n]);
        assert!(agg_zero.r1.is_identity() && agg_zero.r2.is_identity());

        let (b_coef, r_eff) = musig2_effective_nonce(
            &agg_zero,
            &tweaked_ctx.agg_xonly,
            &proposal.vtxo_tree_root_sighash,
        );
        let (r_x, r_even) = r_eff.to_xonly_with_parity().unwrap();
        let b_r = Parity::from_is_even(r_even);
        let e = bip340_challenge(&r_x, &tweaked_ctx.agg_xonly, &proposal.vtxo_tree_root_sighash);
        let g_eff = tweaked_ctx.effective_key_sign();

        let k0_eff = k1_atk.add(b_coef.mul(k2_atk));
        let k1_eff = u1_sec_n.consume_effective(b_coef);
        let k2_eff = u2_sec_n.consume_effective(b_coef);

        let mut nonces = HashMap::new();
        nonces.insert(users[0].vid, u0_pub_atk);
        nonces.insert(users[1].vid, u1_pub_n);
        nonces.insert(users[2].vid, u2_pub_n);

        let mut partials = HashMap::new();
        for (u, k_eff) in [
            (&users[0], k0_eff),
            (&users[1], k1_eff),
            (&users[2], k2_eff),
        ] {
            let a_i = tweaked_ctx.coeff_for(u.c_pk).unwrap();
            let s_i = b_r
                .apply_scalar(k_eff)
                .add(e.mul(g_eff.mul(a_i).mul(u.c_sk)));
            partials.insert(u.vid, s_i);
        }

        match coord.finalize_or_blame(
            &mut rng,
            &proposal,
            asp_sec_n,
            &nonces,
            &partials,
            &HashMap::new(),
        ) {
            Phase3Outcome::NonceCancellationRetry { .. } => {
                assert!(
                    !coord.banned_vtxos.contains(&users[2].vid),
                    "CRITICAL: Attacker at index 0 MUST NOT frame and ban honest last user!"
                );
                assert!(
                    !coord.banned_vtxos.contains(&users[1].vid),
                    "Honest User 1 MUST NOT be banned!"
                );
                assert!(coord.banned_vtxos.is_empty());
            }
            other => panic!("Expected NonceCancellationRetry (zero false bans), got {other:?}"),
        }
    }

    // Honest ASP-last Nonce Revelation (`provide_asp_tree_nonce_after_users`):
    // Even if attacker at index 0 sets `R_0 = -(R_1 + R_2)` so ALL user nonces sum to `(O, O)`,
    // the ASP reveals its fresh random nonce AFTER user nonces are locked in, making cancellation
    // negligible (2^-256), and the round finalizes cleanly to `BroadcastReady`!
    {
        let mut s1 = CrashSafeNonceStore::new();
        let mut s2 = CrashSafeNonceStore::new();
        let (id1, p1) = s1.allocate_fresh(&mut rng);
        let (id2, p2) = s2.allocate_fresh(&mut rng);
        // Suppose attacker at index 0 knows k1/k2 (e.g. via fresh nonce canceling a Sybil, or
        // here synthetic opposite nonces of users 1+2 with valid secret) — even if all users sum
        // to `(O, O)`, ASP-last breaks cancellation completely!
        let mut s0 = CrashSafeNonceStore::new();
        let (id0, p0) = s0.allocate_fresh(&mut rng);
        let mut user_nonces = HashMap::new();
        user_nonces.insert(users[0].vid, p0);
        user_nonces.insert(users[1].vid, p1);
        user_nonces.insert(users[2].vid, p2);

        // Also explicitly check that even when `users_agg == (O, O)` (e.g. `p0_evil = -(p1+p2)`),
        // `provide_asp_tree_nonce_after_users` STILL yields a non-identity `agg_nonce`!
        let mut cancel_users = HashMap::new();
        cancel_users.insert(
            users[0].vid,
            MuSig2PubNonce {
                r1: p1.r1.add(p2.r1).neg(),
                r2: p1.r2.add(p2.r2).neg(),
            },
        );
        cancel_users.insert(users[1].vid, p1);
        cancel_users.insert(users[2].vid, p2);
        let (_sec_c, _pub_c, agg_c) = coord
            .provide_asp_tree_nonce_after_users(&mut rng, &proposal, &cancel_users)
            .expect("ASP-last must neutralize all-user cancellation");
        assert!(!agg_c.r1.is_identity() && !agg_c.r2.is_identity());

        // Complete full honest round using ASP-last nonce revelation
        let (asp_sec_n, _asp_pub_n, agg_n) = coord
            .provide_asp_tree_nonce_after_users(&mut rng, &proposal, &user_nonces)
            .unwrap();
        let mut partials = HashMap::new();
        partials.insert(
            users[0].vid,
            client_sign_tree_partial(&mut s0, id0, users[0].c_sk, users[0].c_pk, &proposal, &agg_n)
                .unwrap(),
        );
        partials.insert(
            users[1].vid,
            client_sign_tree_partial(&mut s1, id1, users[1].c_sk, users[1].c_pk, &proposal, &agg_n)
                .unwrap(),
        );
        partials.insert(
            users[2].vid,
            client_sign_tree_partial(&mut s2, id2, users[2].c_sk, users[2].c_pk, &proposal, &agg_n)
                .unwrap(),
        );

        let asp_xonly = XOnlyPublicKey::from_slice(&coord.asp_l1_xonly).unwrap();
        let mut forfeits = HashMap::new();
        for u in &users {
            let (vtxo_txout, _, tw) = pubkey_vtxo_txout(u.o_pk, coord.asp_l1_pk, 12, 50_500);
            let (ff_tx, ff_sh) = build_connector_forfeit_tx(
                u.prev,
                50_500,
                vtxo_txout.script_pubkey,
                proposal.connector_outpoints[&u.vid],
                asp_xonly,
            );
            assert_eq!(
                ff_tx.output[1].value.to_sat(),
                0,
                "Actual BIP-433 P2A ephemeral anchor output MUST be 0 sat!"
            );
            assert_eq!(BIP433_P2A_DUST_SAT, 240);
            let (ff_sig, _) = sign_forfeit_musig2_pair(&mut rng, u.o_sk, asp_sk, tw, &ff_sh);
            forfeits.insert(u.vid, (ff_tx, ff_sig));
        }

        match coord.finalize_or_blame(
            &mut rng,
            &proposal,
            asp_sec_n,
            &user_nonces,
            &partials,
            &forfeits,
        ) {
            Phase3Outcome::BroadcastReady {
                vtxo_tree_root_sig,
                vtxo_tree_root_xonly,
                signed_forfeits,
                ..
            } => {
                assert_eq!(signed_forfeits.len(), 3);
                assert!(verify_bip340_with_libsecp256k1(
                    &vtxo_tree_root_xonly,
                    &proposal.vtxo_tree_root_sighash,
                    &vtxo_tree_root_sig
                ));
            }
            other => panic!("ASP-last round MUST reach BroadcastReady, got {other:?}"),
        }
    }

    // Exhausted SHRINCS signer inside WsArkCoordinator MUST return Err(SHRINCS_FORS_SPENT_ERR)
    // instead of silently emitting empty invalid signatures!
    {
        let exhausted_shrincs =
            ShrincsHashSigner::from_seed_and_state([0x77; 32], ShrincsHashSigner::MAX_LEAVES, true)
                .unwrap();
        let ad_sk = ark_shield_core::kvac::IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
        let res = WsArkCoordinator::<Secp256k1Group, ShrincsHashSigner>::try_new_with_antidos_key(
            &mut rng,
            888,
            0,
            1,
            1,
            500,
            900_000,
            1,
            LockMode::PtlcAdaptor,
            ark_shield_core::kvac::RangeProofMode::Bulletproof51,
            asp_sk,
            exhausted_shrincs,
            ad_sk,
            HashSet::new(),
        );
        assert!(
            matches!(res, Err(e) if e == SHRINCS_FORS_SPENT_ERR),
            "Exhausted SHRINCS signer MUST return Err(SHRINCS_FORS_SPENT_ERR) on RoundParams!"
        );

        // Now give SHRINCS exactly 1 leaf left (used for RoundParams) + 1 FORS fallback (used for
        // Output 0), so the next signing call (`build_proposal`) cleanly fails with `Err`!
        let nearly_exhausted = ShrincsHashSigner::from_seed_and_state(
            [0x78; 32],
            ShrincsHashSigner::MAX_LEAVES - 1,
            false,
        )
        .unwrap();
        let mut coord_sh = WsArkCoordinator::<Secp256k1Group, ShrincsHashSigner>::new(
            &mut rng,
            889,
            0,
            1,
            500,
            900_000,
            1,
            LockMode::PtlcAdaptor,
            asp_sk,
            nearly_exhausted,
            HashSet::new(),
        );
        // RoundParams consumed the last stateful leaf; `next_leaf == MAX_LEAVES`, `fors_spent == false`.
        let vid = rand32(&mut rng);
        let prev = OutPoint::new(Txid::from_byte_array(vid), 0);
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_sk = Scalar::random(&mut rng);
        let c_pk = Point::GENERATOR.smul(c_sk);
        let p1 = coord_sh.phase1_context();
        let ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            ser,
            true,
            &p1,
        );
        let msg = input_attestation_digest(
            &coord_sh.params.digest(),
            &vid,
            prev,
            50_500,
            12,
            0,
            c_pk,
            &vreq,
            &[],
        );
        let sig = sign_bip340(&mut rng, o_sk, &msg);
        let (resp, _) = coord_sh
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: sig,
                    value_cred_req: vreq.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        let cred = user_verify_and_unblind(
            &coord_sh.gens,
            &coord_sh.params.kvac_params,
            &vreq,
            &resp,
            &vst,
            &p1,
        )
        .unwrap();
        let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2 = coord_sh.phase2_context_for_output(out_pk, test_det_eph(out_pk));
        let (reissue, _) = prove_value_reissue_compact(
            &mut rng,
            &coord_sh.gens,
            &coord_sh.params.kvac_params,
            &[cred],
            &[],
            50_000,
            0,
            &p2,
        )
        .unwrap();
        // Consumes the 1-time FORS fallback -> valid 2,369 B receipt!
        let (rcpt, _) = coord_sh
            .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
            .unwrap();
        assert!(rcpt.verify::<ShrincsHashSigner>(&coord_sh.params.asp_receipt_pk));
        // Now BOTH stateful leaves AND 1-time FORS are exhausted -> `build_proposal` MUST Err!
        assert_eq!(
            coord_sh.build_proposal(&mut rng).unwrap_err(),
            SHRINCS_FORS_SPENT_ERR
        );
    }
}

// ============================================================================
// 6. [HIGH-4] generic_adaptor_verify Key/Parity Binding + Generic Pre-Sig Verifier
// ============================================================================

fn check_generic_adaptor_for_group<G: PrimeGroup>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let d = G::Scalar::random(&mut rng);
    let t = G::Scalar::random(&mut rng);
    let t_pt = G::Point::GENERATOR.smul(t);
    let q = G::Point::GENERATOR.smul(d);
    let (_, is_even) = q.to_xonly_parity().unwrap();
    let q_even = if is_even { q } else { q.neg() };
    let q_odd = q_even.neg();
    let msg = tagged_hash("audit/high4", &[G::NAME.as_bytes()]);

    let (ps, _) = generic_adaptor_pre_sign::<G, _>(&mut rng, d, t_pt, &msg).unwrap();
    assert!(generic_adaptor_verify_pre_sig::<G>(q_even, t_pt, &msg, &ps));

    // Odd-y key, identity key, identity adaptor point, wrong adaptor point MUST all fail!
    assert!(!generic_adaptor_verify_pre_sig::<G>(q_odd, t_pt, &msg, &ps));
    assert!(!generic_adaptor_verify_pre_sig::<G>(G::Point::IDENTITY, t_pt, &msg, &ps));
    assert!(!generic_adaptor_verify_pre_sig::<G>(q_even, G::Point::IDENTITY, &msg, &ps));
    assert!(!generic_adaptor_verify_pre_sig::<G>(q_even, t_pt.add(G::Point::GENERATOR), &msg, &ps));

    let (r_x, s) = generic_adaptor_complete(&ps, t);
    assert!(generic_adaptor_verify::<G>(q_even, &msg, &r_x, s));
    assert!(!generic_adaptor_verify::<G>(q_odd, &msg, &r_x, s), "Odd-y q MUST be rejected!");
    assert!(!generic_adaptor_verify::<G>(G::Point::IDENTITY, &msg, &r_x, s));

    // Different even-y key MUST be rejected!
    let other_q = G::Point::GENERATOR.smul(G::Scalar::random(&mut rng));
    let other_even = if other_q.to_xonly_parity().unwrap().1 { other_q } else { other_q.neg() };
    assert!(!generic_adaptor_verify::<G>(other_even, &msg, &r_x, s));

    assert_eq!(generic_adaptor_extract(&ps, s), t);
}

#[test]
fn test_high_4_generic_adaptor_key_parity_binding_and_presig_verify() {
    check_generic_adaptor_for_group::<Secp256k1Group>(0xA404_0001);
    check_generic_adaptor_for_group::<P521Group>(0xA404_0002);
}

// ============================================================================
// 7. [HIGH-5] PQ Voucher Bounds/Depth/Cache + CmzKvacBackend VALUE_BOUND
// ============================================================================

#[test]
fn test_high_5_pq_voucher_bounds_depth_cache_and_kvac_value_bound() {
    let mut rng = StdRng::seed_from_u64(0xA505_2026);

    // 1. CmzKvacBackend::issue_value_credential MUST enforce expected_value_sat < VALUE_BOUND!
    let mut kvac_be = CmzKvacBackend::<Secp256k1Group>::new(&mut rng);
    let bad_ser = Scalar::random(&mut rng);
    let (bad_req, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(VALUE_BOUND),
        bad_ser,
        true,
        b"ctx",
    );
    assert!(
        kvac_be
            .issue_value_credential(&mut rng, &bad_req, VALUE_BOUND, b"ctx")
            .is_err(),
        "CmzKvacBackend MUST reject expected_value_sat >= VALUE_BOUND!"
    );

    // 2. HashStarkVoucherBackend empty tree, caps, anti-DoS fee/change/epoch_expiry, 1-leaf depth == 1
    let mut pq_be = HashStarkVoucherBackend::new(TransparentRelationVerifier);
    let ctx = b"audit-h5-pq";
    let ctx_d = tagged_hash("BarkShield/PQ/Ctx/v1", &[ctx]);

    // Empty value_leaves MUST be rejected
    let empty_spend = PqVoucherSpendProof {
        stmt: PqVoucherStarkStatement {
            merkle_root: [0u8; 32],
            nullifiers: vec![[1u8; 32]],
            public_out_sat: 0,
            fee_sat: 0,
            change_leaf_commits: vec![],
            context_digest: ctx_d,
        },
        stark_proof_bytes: vec![],
    };
    assert!(pq_be.verify_and_spend_value(&empty_spend, ctx).is_err());

    // 1-leaf tree pads cleanly to depth == 1!
    let ser = rand32(&mut rng);
    let salt = rand32(&mut rng);
    let sc = pq_serial_commit(&ser, &salt);
    let idx0 = pq_be.issue_value_credential(&mut rng, &sc, 10_000, ctx).unwrap();
    assert_eq!(idx0, 0);
    assert_eq!(pq_merkle_depth_for_len(1).unwrap(), 1);
    let path1 = HashStarkVoucherBackend::<TransparentRelationVerifier>::merkle_path_for(
        &pq_be.value_leaves,
        0,
    );
    assert_eq!(path1.len(), 1, "1-leaf PQ Merkle tree MUST pad cleanly to depth 1!");

    // Nullifier count > MAX_PQ_VOUCHER_INPUTS and change count > MAX_PQ_VOUCHER_CHANGES rejected!
    let too_many_nfs = PqVoucherSpendProof {
        stmt: PqVoucherStarkStatement {
            merkle_root: pq_be.value_merkle_root(),
            nullifiers: (0..=MAX_PQ_VOUCHER_INPUTS).map(|i| [i as u8; 32]).collect(),
            public_out_sat: 10_000,
            fee_sat: 0,
            change_leaf_commits: vec![],
            context_digest: ctx_d,
        },
        stark_proof_bytes: vec![],
    };
    assert!(pq_be.verify_and_spend_value(&too_many_nfs, ctx).is_err());

    let too_many_chgs = PqVoucherSpendProof {
        stmt: PqVoucherStarkStatement {
            merkle_root: pq_be.value_merkle_root(),
            nullifiers: vec![pq_voucher_nullifier(&ser)],
            public_out_sat: 10_000,
            fee_sat: 0,
            change_leaf_commits: (0..=MAX_PQ_VOUCHER_CHANGES).map(|i| [i as u8; 32]).collect(),
            context_digest: ctx_d,
        },
        stark_proof_bytes: vec![],
    };
    assert!(pq_be.verify_and_spend_value(&too_many_chgs, ctx).is_err());

    // Anti-DoS: epoch_expiry >= VALUE_BOUND rejected in issue_antidos_voucher!
    assert!(pq_be.issue_antidos_voucher(VALUE_BOUND, rand32(&mut rng)).is_err());

    // Anti-DoS: fee_sat != 0 and non-empty change_leaf_commits rejected in verify_and_spend_antidos!
    let ad_ser = rand32(&mut rng);
    let ad_salt = rand32(&mut rng);
    let ad_sc = pq_serial_commit(&ad_ser, &ad_salt);
    let ad_idx = pq_be.issue_antidos_voucher(50, ad_sc).unwrap();
    let ad_path = HashStarkVoucherBackend::<TransparentRelationVerifier>::merkle_path_for(
        &pq_be.antidos_leaves,
        ad_idx,
    );
    assert_eq!(ad_path.len(), 1);
    let pay_hash = rand32(&mut rng);
    let ad_w = PqVoucherInputWitness {
        amount_sat: 50,
        serial: ad_ser,
        salt: ad_salt,
        leaf_index: ad_idx,
        merkle_path: ad_path,
    };
    let ad_ctx_d = tagged_hash("BarkShield/PQ/AntiDoS/v1", &[&pay_hash, &50u64.to_be_bytes()]);

    // Non-zero fee_sat rejected!
    let bad_ad_fee = PqAntiDosSpendProof {
        epoch_expiry: 50,
        payment_hash: pay_hash,
        stmt: PqVoucherStarkStatement {
            merkle_root: pq_be.antidos_merkle_root(),
            nullifiers: vec![pq_voucher_nullifier(&ad_ser)],
            public_out_sat: 50,
            fee_sat: 1,
            change_leaf_commits: vec![],
            context_digest: ad_ctx_d,
        },
        stark_proof_bytes: encode_transparent_pq_witness(&[ad_w.clone()], &[], &[]),
    };
    assert!(pq_be.verify_and_spend_antidos(&bad_ad_fee, 50).is_err());

    // Non-empty change_leaf_commits rejected!
    let chg_sc = rand32(&mut rng);
    let bad_ad_chg = PqAntiDosSpendProof {
        epoch_expiry: 50,
        payment_hash: pay_hash,
        stmt: PqVoucherStarkStatement {
            merkle_root: pq_be.antidos_merkle_root(),
            nullifiers: vec![pq_voucher_nullifier(&ad_ser)],
            public_out_sat: 50,
            fee_sat: 0,
            change_leaf_commits: vec![pq_voucher_leaf(0, &chg_sc)],
            context_digest: ad_ctx_d,
        },
        stark_proof_bytes: encode_transparent_pq_witness(&[ad_w.clone()], &[0], &[chg_sc]),
    };
    assert!(pq_be.verify_and_spend_antidos(&bad_ad_chg, 50).is_err());

    // Honest 1-leaf Anti-DoS spend succeeds!
    let good_ad = PqAntiDosSpendProof {
        epoch_expiry: 50,
        payment_hash: pay_hash,
        stmt: PqVoucherStarkStatement {
            merkle_root: pq_be.antidos_merkle_root(),
            nullifiers: vec![pq_voucher_nullifier(&ad_ser)],
            public_out_sat: 50,
            fee_sat: 0,
            change_leaf_commits: vec![],
            context_digest: ad_ctx_d,
        },
        stark_proof_bytes: encode_transparent_pq_witness(&[ad_w], &[], &[]),
    };
    pq_be.verify_and_spend_antidos(&good_ad, 50).unwrap();

    // 3. Bounded WhirStarkVoucherVerifier cache + depth mismatch rejection!
    let verifier = WhirStarkVoucherVerifier::with_cache_capacity(PqStarkProfile::Pq100, 2);
    for d in 1..=4 {
        verifier
            .prewarm_shape(VoucherCircuitShape {
                n_in: 1,
                n_chg: 0,
                merkle_depth: d,
            })
            .unwrap();
        assert!(
            verifier.cached_shape_count() <= 2,
            "Verifier cache MUST stay bounded at capacity!"
        );
    }

    // Mismatched BSPQ depth rejected BEFORE touching cache!
    let mut pq_whir_be = HashStarkVoucherBackend::new(
        WhirStarkVoucherVerifier::with_cache_capacity(PqStarkProfile::Pq100, 2),
    );
    pq_whir_be.issue_value_credential(&mut rng, &sc, 10_000, ctx).unwrap(); // 1 leaf -> expected depth 1
    let mut wrong_depth_bspq = vec![b'B', b'S', b'P', b'Q', 1, PqStarkProfile::Pq100 as u8, 12]; // depth 12 != 1!
    wrong_depth_bspq.extend_from_slice(&[0u8; 64]);
    let bad_depth_spend = PqVoucherSpendProof {
        stmt: PqVoucherStarkStatement {
            merkle_root: pq_whir_be.value_merkle_root(),
            nullifiers: vec![pq_voucher_nullifier(&ser)],
            public_out_sat: 10_000,
            fee_sat: 0,
            change_leaf_commits: vec![],
            context_digest: ctx_d,
        },
        stark_proof_bytes: wrong_depth_bspq,
    };
    assert!(pq_whir_be.verify_and_spend_value(&bad_depth_spend, ctx).is_err());
    assert_eq!(
        pq_whir_be.verifier.cached_shape_count(),
        0,
        "Mismatched merkle_depth MUST be rejected before compiling/caching a circuit!"
    );
}

// ============================================================================
// 8. [MEDIUM-1] ShrincsHashSigner Non-Clone & PersistentShrincsWal Overwrite Guard
// ============================================================================

#[test]
fn test_medium_1_shrincs_wal_refuses_overwrite_of_existing_state() {
    let mut rng = StdRng::seed_from_u64(0xB101_2026);
    let seed = rand32(&mut rng);
    let signer = ShrincsHashSigner::from_seed(seed);
    let pk = signer.public_key_bytes();

    let mut swal = PersistentShrincsWal::new(InMemoryWal::new(), signer).unwrap();
    let msg0 = tagged_hash("audit/m1", &[b"msg0"]);
    let sig0 = swal.sign_digest_durable(&mut rng, &msg0).unwrap();
    assert!(ShrincsHashSigner::verify_digest(&pk, &msg0, &sig0));
    assert_eq!(swal.next_leaf(), 1);

    // Recover underlying WAL backend and attempt to call `PersistentShrincsWal::new` again
    // with a fresh `next_leaf = 0` signer -> MUST FAIL instead of resetting OTS counter!
    let wal_backend = swal.into_wal();
    let fresh_signer = ShrincsHashSigner::from_seed(seed);
    let err = PersistentShrincsWal::new(wal_backend.clone(), fresh_signer);
    assert!(
        err.is_err(),
        "PersistentShrincsWal::with_key MUST refuse to overwrite an existing WAL record!"
    );

    // Explicit `reload_after_crash` MUST succeed and preserve next_leaf == 1!
    let mut reloaded = PersistentShrincsWal::reload_after_crash(wal_backend, seed).unwrap();
    assert_eq!(reloaded.next_leaf(), 1);
    let msg1 = tagged_hash("audit/m1", &[b"msg1"]);
    let sig1 = reloaded.sign_digest_durable(&mut rng, &msg1).unwrap();
    assert!(ShrincsHashSigner::verify_digest(&pk, &msg1, &sig1));
    assert_eq!(reloaded.next_leaf(), 2);
}

// ============================================================================
// 9. [MEDIUM-2] WHIR-STARK Verifier & Transcript Hardening
// ============================================================================

#[test]
fn test_medium_2_whir_stark_verifier_and_transcript_hardening() {
    // 1. `mle_point_to_whir_pow_point` cleanly rejects Fp5::ONE (no panic, no silent 0!)
    let with_one = [Fp5::from_fp(Fp::new(7)), Fp5::ONE, Fp5::from_fp(Fp::new(3))];
    assert!(
        mle_point_to_whir_pow_point(&with_one).is_err(),
        "mle_point_to_whir_pow_point MUST reject coordinate == 1!"
    );
    let valid_r = [Fp5::from_fp(Fp::new(7)), Fp5::from_fp(Fp::new(11))];
    assert!(mle_point_to_whir_pow_point(&valid_r).is_ok());

    // 2. Transcript PoW vs squeeze domain separation + counter binding
    let mut tr_pow = Transcript::new(b"audit-m2-pow-test");
    let nonce = tr_pow.grind_pow(8);
    // Reconstruct exact transcript state at counter=0 vs counter=1
    let mut tr_v0 = Transcript::new(b"audit-m2-pow-test");
    assert!(tr_v0.verify_pow(nonce, 8).is_ok());
    let mut tr_v1 = Transcript::new(b"audit-m2-pow-test");
    let _squeezed = tr_v1.squeeze_bytes32(); // advances counter from 0 -> 1!
    // Check that grinding at counter=1 produces a different check than counter=0
    // (we test across 8 nonces/domain strings to eliminate the 1/256 false collision chance)
    let mut mismatch_observed = false;
    for i in 0u32..8 {
        let dom = format!("audit-m2-ctr-bind-{i}");
        let mut t_g = Transcript::new(dom.as_bytes());
        let n_i = t_g.grind_pow(12);
        let mut t_chk = Transcript::new(dom.as_bytes());
        let _ = t_chk.squeeze_bytes32();
        if t_chk.verify_pow(n_i, 12).is_err() {
            mismatch_observed = true;
            break;
        }
    }
    assert!(mismatch_observed, "PoW verification MUST bind transcript counter!");

    // 3. `verify_octopus` cleanly rejects invalid digest_bytes and height >= usize::BITS (no panics!)
    let root = [0u8; 32];
    assert!(verify_octopus(&root, 4, 0, &[0], &[[0u8; 32]], &[]).is_err());
    assert!(verify_octopus(&root, 4, 33, &[0], &[[0u8; 32]], &[]).is_err());
    assert!(verify_octopus(&root, usize::BITS, 32, &[0], &[[0u8; 32]], &[]).is_err());

    // 4. `whir_verify_chained` cleanly rejects malformed WhirConfig (zero panics!)
    let tr = Transcript::new(b"audit-m2-whir");
    let bad_configs = [
        // 0 rounds
        WhirConfig {
            name: "bad-0-rounds",
            num_vars: 12,
            digest_bytes: 32,
            ood_samples: 2,
            fold_ks: vec![],
            inv_rate_log2s: vec![],
            queries: vec![],
            pow_bits: vec![],
        },
        // digest_bytes = 0
        WhirConfig {
            name: "bad-digest-0",
            num_vars: 12,
            digest_bytes: 0,
            ood_samples: 2,
            fold_ks: vec![4],
            inv_rate_log2s: vec![2],
            queries: vec![4],
            pow_bits: vec![0],
        },
        // digest_bytes = 33
        WhirConfig {
            name: "bad-digest-33",
            num_vars: 12,
            digest_bytes: 33,
            ood_samples: 2,
            fold_ks: vec![4],
            inv_rate_log2s: vec![2],
            queries: vec![4],
            pow_bits: vec![0],
        },
        // vector length mismatch
        WhirConfig {
            name: "bad-vec-len",
            num_vars: 12,
            digest_bytes: 32,
            ood_samples: 2,
            fold_ks: vec![4, 4],
            inv_rate_log2s: vec![2],
            queries: vec![4, 4],
            pow_bits: vec![0, 0],
        },
        // sum(fold_ks) >= num_vars
        WhirConfig {
            name: "bad-fold-sum",
            num_vars: 12,
            digest_bytes: 32,
            ood_samples: 2,
            fold_ks: vec![6, 6],
            inv_rate_log2s: vec![2, 2],
            queries: vec![4, 4],
            pow_bits: vec![0, 0],
        },
    ];
    let z12 = vec![Fp5::from_fp(Fp::new(5)); 12];
    for cfg in &bad_configs {
        assert!(
            whir_verify_chained(cfg, &mut tr.clone(), &root, &z12, Fp5::ZERO, None, &[]).is_err(),
            "Malformed WhirConfig '{}' MUST return Err cleanly!",
            cfg.name
        );
    }
    // z.len() != num_vars
    let valid_cfg = WhirConfig {
        name: "valid-12",
        num_vars: 12,
        digest_bytes: 32,
        ood_samples: 2,
        fold_ks: vec![4],
        inv_rate_log2s: vec![2],
        queries: vec![4],
        pow_bits: vec![0],
    };
    assert!(
        whir_verify_chained(&valid_cfg, &mut tr.clone(), &root, &z12[..11], Fp5::ZERO, None, &[])
            .is_err()
    );

    // 5. `spartan_whir_verify` cleanly rejects malformed cfg (digest_bytes = 33) without panicking!
    let mut cs = ConstraintSystem::new();
    let x = cs.alloc_witness(Fp::new(2));
    cs.enforce_bool(x);
    let bad_spartan_cfg = WhirConfig {
        name: "bad-spartan-digest",
        num_vars: 12,
        digest_bytes: 33,
        ood_samples: 2,
        fold_ks: vec![4],
        inv_rate_log2s: vec![2],
        queries: vec![4],
        pow_bits: vec![0],
    };
    assert!(spartan_whir_verify(&cs, b"j", &[], &bad_spartan_cfg, &[0u8; 64]).is_err());
}

// ============================================================================
// 10. [MEDIUM-3] Phase-2 Idempotency Full Nullifier-Set & Output Fingerprint
// ============================================================================

#[test]
fn test_medium_3_phase2_idempotency_full_nullifier_set_and_output_fp() {
    let mut rng = StdRng::seed_from_u64(0xB303_2026);
    let asp_sk = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        5004,
        0,
        10,
        500,
        900_000,
        3,
        LockMode::PtlcAdaptor,
        asp_sk,
        signer,
        HashSet::new(),
    );
    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params;

    // Register 3 inputs (50k each -> 3 credentials c0, c1, c2)
    let mut creds = Vec::new();
    for _ in 0..3 {
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let vid = rand32(&mut rng);
        let prev = OutPoint::new(Txid::from_byte_array(vid), 0);
        let v_ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            v_ser,
            true,
            &p1_ctx,
        );
        let msg = input_attestation_digest(
            &coord.params.digest(),
            &vid,
            prev,
            50_500,
            12,
            0,
            c_pk,
            &vreq,
            &[],
        );
        let sig = sign_bip340(&mut rng, o_sk, &msg);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: sig,
                    value_cred_req: vreq.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        creds.push(user_verify_and_unblind(&coord.gens, &val_pp, &vreq, &resp, &vst, &p1_ctx).unwrap());
    }

    // Spend [c0, c1] -> 60,000 public + 40,000 hidden change
    let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2_ctx = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
    let chg_ser_01 = Scalar::random(&mut rng);
    let (reissue_01, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[creds[0].clone(), creds[1].clone()],
        &[(40_000, chg_ser_01)],
        60_000,
        0,
        &p2_ctx,
    )
    .unwrap();
    let (rcpt1, resps1) = coord
        .register_anonymous_output(&mut rng, &reissue_01, out_pk, test_det_eph(out_pk))
        .unwrap();

    // Exact retry hits idempotency cache cleanly!
    let (rcpt1_retry, resps1_retry) = coord
        .register_anonymous_output(&mut rng, &reissue_01, out_pk, test_det_eph(out_pk))
        .unwrap();
    assert_eq!(rcpt1_retry, rcpt1);
    assert_eq!(resps1_retry.len(), resps1.len());

    // Attack A: Submit [c0, c2] (SAME inputs[0] == nf0, DIFFERENT inputs[1] == nf2!) -> REJECTED!
    let chg_ser_02 = Scalar::random(&mut rng);
    let (reissue_02, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[creds[0].clone(), creds[2].clone()],
        &[(40_000, chg_ser_02)],
        60_000,
        0,
        &p2_ctx,
    )
    .unwrap();
    assert!(
        coord
            .register_anonymous_output(&mut rng, &reissue_02, out_pk, test_det_eph(out_pk))
            .is_err(),
        "Substituting inputs[1] while keeping inputs[0] MUST NOT hit idempotency cache!"
    );

    // Attack B: Submit [c0, c1] with SAME output_pubkey & public_out_sats, but DIFFERENT change
    //           credential ciphertexts (`ct1.c2` / `ct2`) -> REJECTED!
    let chg_ser_diff = Scalar::random(&mut rng);
    let (reissue_01_diff_chg, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[creds[0].clone(), creds[1].clone()],
        &[(40_000, chg_ser_diff)],
        60_000,
        0,
        &p2_ctx,
    )
    .unwrap();
    assert!(
        coord
            .register_anonymous_output(&mut rng, &reissue_01_diff_chg, out_pk, test_det_eph(out_pk))
            .is_err(),
        "Replaying same nullifier set with modified change output ciphertexts MUST be rejected!"
    );
}

// ============================================================================
// 11. [LOW-1] AggregatedBulletproof51 Real Commitment Count Binding (`bulletproof.rs`)
// ============================================================================

fn check_agg_bp_count_binding<G: PrimeGroup>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let gens = KvacGens::<G>::standard();
    let agg_gens = AggBpGens::<G>::cached_or_generate();
    let ctx = b"audit-low1-real-count";

    // Prove for k = 3 real commitments (internally padded to m = 4 with dummy commit `gens.h`)
    let vbs = [
        (10_000u64, G::Scalar::random(&mut rng)),
        (25_000u64, G::Scalar::random(&mut rng)),
        (50_000u64, G::Scalar::random(&mut rng)),
    ];
    let (commits_3, proof) =
        AggregatedBulletproof51::<G>::prove(&mut rng, &agg_gens, &gens.g, &gens.h, &vbs, ctx)
            .unwrap();
    assert_eq!(commits_3.len(), 3);
    assert_eq!(proof.m, 4);

    // Must verify for exact k = 3 commitments
    assert!(proof.verify(&agg_gens, &gens.g, &gens.h, &commits_3, ctx));

    // Attack: Append the deterministic dummy padding commitment `gens.h` (k = 4) -> MUST FAIL!
    let mut commits_4 = commits_3.clone();
    commits_4.push(gens.h);
    assert!(
        !proof.verify(&agg_gens, &gens.g, &gens.h, &commits_4, ctx),
        "{}: k=3 proof MUST NOT verify as a k=4 proof with appended padding commit H!",
        G::NAME
    );
}

#[test]
fn test_low_1_aggregated_bulletproof_real_commit_count_binding() {
    check_agg_bp_count_binding::<Secp256k1Group>(0xD101_0001);
    check_agg_bp_count_binding::<P521Group>(0xD101_0002);
}

// ============================================================================
// 12. Round-2 Engineering & Cryptographic Hardening Regressions
// ============================================================================

#[test]
fn test_round2_radix4_vtxo_tree_p2a_anchors_and_conservation() {
    let mut rng = StdRng::seed_from_u64(0xE201_2026);
    let asp_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let batch_op = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
    let internal_spk = ScriptBuf::new_p2tr_tweaked(
        bitcoin::key::TweakedPublicKey::dangerous_assume_tweaked(
            XOnlyPublicKey::from_slice(&asp_pk.to_xonly_with_parity().unwrap().0).unwrap(),
        ),
    );
    let mut outputs = Vec::with_capacity(17);
    let mut total_sat = 0u64;
    for i in 0..17u64 {
        let amt = 10_000 + i * 1_000;
        total_sat += amt;
        let opk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        outputs.push(AnonOutputSpec {
            output_pubkey: opk,
            amount_sat: amt,
            ephemeral_pk: test_det_eph(opk),
        });
    }
    let batch_txout = TxOut {
        value: Amount::from_sat(total_sat),
        script_pubkey: internal_spk.clone(),
    };
    let tree = build_radix4_vtxo_tree(
        batch_op,
        batch_txout,
        internal_spk,
        asp_pk,
        24, // non-default exit_delta!
        &outputs,
    )
    .expect("17-leaf radix-4 VTXO tree must build cleanly");

    assert_eq!(tree.fanout, 4);
    assert_eq!(tree.leaf_outpoints.len(), 17);
    let expected_budget = estimate_radix4_cosign_budget(17, 1, 4);
    assert_eq!(
        tree.nodes.len(),
        expected_budget.internal_nodes,
        "17 leaves MUST produce exact 8 internal radix-4 nodes matching estimate_radix4_cosign_budget!"
    );
    assert_eq!(tree.nodes.len(), 8);
    for node in &tree.nodes {
        assert_eq!(node.tx.version, bitcoin::transaction::Version(3));
        assert!(
            node.tx.output.len() >= 2 && node.tx.output.len() <= 5,
            "Every radix-4 node must have 1..=4 P2TR children + 1 P2A anchor"
        );
        let p2a = node.tx.output.last().unwrap();
        assert_eq!(p2a.value, Amount::ZERO, "P2A ephemeral anchor must be 0 sat");
        assert_eq!(p2a.script_pubkey, p2a_fee_anchor_script());
        let out_sum: u64 = node.tx.output.iter().map(|o| o.value.to_sat()).sum();
        assert_eq!(
            out_sum,
            node.prev_txout.value.to_sat(),
            "Every internal node must conserve satoshis exactly"
        );
    }
}

#[test]
fn test_round2_blame_round_restart_parameterized_deltas_fees_and_dust_accounting() {
    let mut rng = StdRng::seed_from_u64(0xE202_2026);
    let asp_sk = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let ad_sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::try_new_full(
        &mut rng,
        7002,
        0,
        10,
        20,
        RefreshFees::expiry_weighted(1_000, 10_000),
        900_000,
        24, // non-default vtxo_exit_delta!
        8,  // committed 8-bit wakeup_prefix_bits!
        2,  // min_anon_set = 2
        LockMode::PtlcAdaptor,
        ark_shield_core::kvac::RangeProofMode::Bulletproof51,
        asp_sk,
        signer,
        ad_sk,
        HashSet::new(),
    )
    .unwrap();
    assert_eq!(coord.params.vtxo_exit_delta, 24);
    assert_eq!(coord.params.wakeup_prefix_bits, 8);
    assert!(coord.params.verify_asp_sig::<Bip340SchnorrSigner>());
    let dec_rp =
        ark_shield_core::ws_ark::RoundParams::<Secp256k1Group>::from_wire_bytes(
            &coord.params.to_wire_bytes(),
        )
        .unwrap();
    assert_eq!(dec_rp.vtxo_exit_delta, 24);
    assert_eq!(dec_rp.wakeup_prefix_bits, 8);

    // Expiry-weighted fee check: remaining_blocks=0 -> base 1_000; remaining_blocks=1_000 on 100_000 sat -> 2_000
    assert_eq!(coord.refresh_fees.refresh_fee(100_000, 0), 1_000);
    assert_eq!(coord.refresh_fees.refresh_fee(100_000, 1_000), 2_000);

    // Register 3 users (User 0, User 1 honest; User 2 culprit) with custom input_exit_delta = 36!
    struct UserRec {
        vid: [u8; 32],
        prev: OutPoint,
        amount_sat: u64,
        net_sat: u64,
        remaining_blocks: u32,
        o_sk: Scalar,
        o_pk: Point,
        c_sk: Scalar,
        c_pk: Point,
    }
    let mut users = Vec::new();
    let mut creds0 = Vec::new();
    let p1_ctx0 = coord.phase1_context();
    let val_pp0 = coord.params.kvac_params;
    for i in 0..3u32 {
        let vid = rand32(&mut rng);
        let prev = OutPoint::new(Txid::from_byte_array(vid), i);
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_sk = Scalar::random(&mut rng);
        let c_pk = Point::GENERATOR.smul(c_sk);
        let (amount_sat, rem_blocks) = if i == 0 {
            (100_000u64, 1_000u32) // fee = 2_000 -> net = 98_000
        } else {
            (51_000u64, 0u32) // fee = 1_000 -> net = 50_000
        };
        let fee = coord.refresh_fees.refresh_fee(amount_sat, rem_blocks);
        let net_sat = amount_sat - fee;
        let ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(net_sat),
            ser,
            true,
            &p1_ctx0,
        );
        let msg = input_attestation_digest(
            &coord.params.digest(),
            &vid,
            prev,
            amount_sat,
            36,
            rem_blocks,
            c_pk,
            &vreq,
            &[],
        );
        let sig = sign_bip340(&mut rng, o_sk, &msg);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat,
                    input_exit_delta: 36, // non-default per-input exit_delta!
                    remaining_blocks: rem_blocks,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: sig,
                    value_cred_req: vreq.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        let cred =
            user_verify_and_unblind(&coord.gens, &val_pp0, &vreq, &resp, &vst, &p1_ctx0).unwrap();
        users.push(UserRec {
            vid,
            prev,
            amount_sat,
            net_sat,
            remaining_blocks: rem_blocks,
            o_sk,
            o_pk,
            c_sk,
            c_pk,
        });
        creds0.push(cred);
    }

    // Attempt 0 Phase 2: record prior output_pks
    let mut prior_pks = Vec::new();
    for (u, cred) in users.iter().zip(creds0.iter()) {
        let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        prior_pks.push(out_pk);
        let p2 = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
        let (reissue, _) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &val_pp0,
            std::slice::from_ref(cred),
            &[],
            u.net_sat,
            0,
            &p2,
        )
        .unwrap();
        coord
            .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
            .unwrap();
    }
    let prop0 = coord.build_proposal(&mut rng).unwrap();

    // `restart_blame_round` MUST fail while NOT in `RoundPhase::Aborted`!
    assert!(
        coord.restart_blame_round(&mut rng, &[users[2].vid]).is_err(),
        "restart_blame_round MUST require RoundPhase::Aborted!"
    );

    // Trigger real BlameAbort naming User 2 (stalling partial signature) -> transitions to Aborted!
    let mut s0_a0 = CrashSafeNonceStore::new();
    let mut s1_a0 = CrashSafeNonceStore::new();
    let mut s2_a0 = CrashSafeNonceStore::new();
    let (id0_a0, p0_a0) = s0_a0.allocate_fresh(&mut rng);
    let (id1_a0, p1_a0) = s1_a0.allocate_fresh(&mut rng);
    let (_id2_a0, p2_a0) = s2_a0.allocate_fresh(&mut rng);
    let mut nonces_a0 = BTreeMap::new();
    nonces_a0.insert(users[0].vid, p0_a0);
    nonces_a0.insert(users[1].vid, p1_a0);
    nonces_a0.insert(users[2].vid, p2_a0);
    let (_asp_a0, agg_a0) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &prop0, &[nonces_a0])
        .unwrap();
    let mut partials_a0 = BTreeMap::new();
    partials_a0.insert(
        users[0].vid,
        client_sign_tree_partial(&mut s0_a0, id0_a0, users[0].c_sk, users[0].c_pk, &prop0, &agg_a0[0])
            .unwrap(),
    );
    partials_a0.insert(
        users[1].vid,
        client_sign_tree_partial(&mut s1_a0, id1_a0, users[1].c_sk, users[1].c_pk, &prop0, &agg_a0[0])
            .unwrap(),
    );
    // User 2 withholds partial!
    match coord.finalize_tree_signing(&mut rng, &prop0, &[partials_a0]) {
        TreeSigningOutcome::BlameAbort { culprit_vtxo_ids, .. } => {
            assert_eq!(culprit_vtxo_ids, vec![users[2].vid]);
            assert_eq!(coord.phase, RoundPhase::Aborted);
        }
        TreeSigningOutcome::TreeSigned(_) => panic!("Missing User 2 partial MUST abort!"),
    }

    // Empty culprit list MUST be rejected!
    assert!(coord.restart_blame_round(&mut rng, &[]).is_err());

    // Banning 2 of 3 users would leave 1 < min_anon_set(2) -> restart_blame_round MUST Err!
    assert!(coord
        .restart_blame_round(&mut rng, &[users[1].vid, users[2].vid])
        .is_err());

    // Banning ONLY User 2 leaves 2 >= min_anon_set(2) -> full blame restart rotates kvac_value_sk,
    // increments attempt_seq, records prior_attempt_output_pks, and resets phase to CollectingInputs!
    let old_kvac_pp = coord.params.kvac_params;
    let new_params = coord
        .restart_blame_round(&mut rng, &[users[2].vid])
        .expect("blame restart with 2 surviving users must succeed");
    assert_eq!(coord.phase, RoundPhase::CollectingInputs);
    assert_eq!(new_params.attempt_seq, 1);
    assert_eq!(new_params.ppm_per_1000_blocks, 10_000);
    assert_ne!(new_params.kvac_params.c_x0, old_kvac_pp.c_x0);
    assert!(new_params.verify_asp_sig::<Bip340SchnorrSigner>());
    assert!(coord.banned_vtxos.contains(&users[2].vid));

    // Attempt 1 Phase 1: Register surviving honest users 0 & 1 (with 200 sat unredeemed dust on User 1)
    let p1_ctx1 = coord.phase1_context();
    let val_pp1 = coord.params.kvac_params;
    let mut creds1 = Vec::new();
    for u in &users[0..2] {
        let ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(u.net_sat),
            ser,
            true,
            &p1_ctx1,
        );
        let msg = input_attestation_digest(
            &coord.params.digest(),
            &u.vid,
            u.prev,
            u.amount_sat,
            36,
            u.remaining_blocks,
            u.c_pk,
            &vreq,
            &[],
        );
        let sig = sign_bip340(&mut rng, u.o_sk, &msg);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: u.vid,
                    prev_outpoint: u.prev,
                    amount_sat: u.amount_sat,
                    input_exit_delta: 36,
                    remaining_blocks: u.remaining_blocks,
                    owner_pk: u.o_pk,
                    cosigner_pk: u.c_pk,
                    ownership_sig: sig,
                    value_cred_req: vreq.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        creds1.push(
            user_verify_and_unblind(&coord.gens, &val_pp1, &vreq, &resp, &vst, &p1_ctx1).unwrap(),
        );
    }

    // Attempt 1 Phase 2: Reusing a prior-attempt output_pubkey MUST be rejected!
    let p2_reused = coord.phase2_context_for_output(prior_pks[0], test_det_eph(prior_pks[0]));
    let (reissue_reused, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp1,
        std::slice::from_ref(&creds1[0]),
        &[],
        users[0].net_sat,
        0,
        &p2_reused,
    )
    .unwrap();
    assert!(
        coord
            .register_anonymous_output(&mut rng, &reissue_reused, prior_pks[0], test_det_eph(prior_pks[0]))
            .is_err(),
        "Blame restart MUST reject reused prior-attempt output_pubkey!"
    );

    // Register fresh output keys (User 0 redeems 98_000; User 1 redeems 49_800 + 200 hidden change -> 200 unredeemed burn)
    let fresh_pk0 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2_f0 = coord.phase2_context_for_output(fresh_pk0, test_det_eph(fresh_pk0));
    let (r0, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp1,
        std::slice::from_ref(&creds1[0]),
        &[],
        users[0].net_sat,
        0,
        &p2_f0,
    )
    .unwrap();
    coord
        .register_anonymous_output(&mut rng, &r0, fresh_pk0, test_det_eph(fresh_pk0))
        .unwrap();

    let fresh_pk1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2_f1 = coord.phase2_context_for_output(fresh_pk1, test_det_eph(fresh_pk1));
    let chg_s = Scalar::random(&mut rng);
    let (r1, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp1,
        std::slice::from_ref(&creds1[1]),
        &[(200, chg_s)],
        49_800,
        0,
        &p2_f1,
    )
    .unwrap();
    coord
        .register_anonymous_output(&mut rng, &r1, fresh_pk1, test_det_eph(fresh_pk1))
        .unwrap();

    // Strict 2-step Phase 3 with custom input_exit_delta = 36 and explicit dust accounting!
    let prop1 = coord.build_proposal(&mut rng).unwrap();
    let mut s0 = CrashSafeNonceStore::new();
    let mut s1 = CrashSafeNonceStore::new();
    let (nid0, p0) = s0.allocate_fresh(&mut rng);
    let (nid1, p1) = s1.allocate_fresh(&mut rng);
    let mut user_n = BTreeMap::new();
    user_n.insert(users[0].vid, p0);
    user_n.insert(users[1].vid, p1);
    let (_asp_pn, agg1_vec) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &prop1, &[user_n])
        .unwrap();
    let mut parts1 = BTreeMap::new();
    parts1.insert(
        users[0].vid,
        client_sign_tree_partial(&mut s0, nid0, users[0].c_sk, users[0].c_pk, &prop1, &agg1_vec[0])
            .unwrap(),
    );
    parts1.insert(
        users[1].vid,
        client_sign_tree_partial(&mut s1, nid1, users[1].c_sk, users[1].c_pk, &prop1, &agg1_vec[0])
            .unwrap(),
    );
    assert!(matches!(
        coord.finalize_tree_signing(&mut rng, &prop1, &[parts1]),
        TreeSigningOutcome::TreeSigned(_)
    ));

    let asp_xonly = XOnlyPublicKey::from_slice(&coord.asp_l1_xonly).unwrap();
    let mut forfeits1 = HashMap::new();
    for u in &users[0..2] {
        // Must use per-input `input_exit_delta = 36` (NOT hardcoded 12!)
        let (vtxo_out, _, tweak) = pubkey_vtxo_txout(u.o_pk, coord.asp_l1_pk, 36, u.amount_sat);
        let conn = prop1.connector_outpoints[&u.vid];
        let (ff_tx, sh) =
            build_connector_forfeit_tx(u.prev, u.amount_sat, vtxo_out.script_pubkey, conn, asp_xonly);
        assert_eq!(ff_tx.output[1].value, Amount::ZERO);
        assert_eq!(ff_tx.output[1].script_pubkey, p2a_fee_anchor_script());
        let (ff_sig, _) = sign_forfeit_musig2_pair(&mut rng, u.o_sk, asp_sk, tweak, &sh);
        forfeits1.insert(u.vid, (ff_tx, ff_sig));
    }
    match coord.submit_forfeits_and_broadcast(&mut rng, &prop1, &forfeits1) {
        Phase3Outcome::BroadcastReady {
            unredeemed_dust_burn_sat,
            signed_forfeits,
            ..
        } => {
            assert_eq!(signed_forfeits.len(), 2);
            assert_eq!(
                unredeemed_dust_burn_sat, 200,
                "Explicit dust-rounding burn MUST report exact 200 sat!"
            );
            assert_eq!(coord.phase, RoundPhase::Finalized);
        }
        other => panic!("Expected BroadcastReady on Attempt 1, got {other:?}"),
    }
}

#[test]
fn test_round2_show_presentation_size_and_adaptor_identity_consistency() {
    let mut rng = StdRng::seed_from_u64(0xE203_2026);
    // 1. ShowPresentation::serialized_size_bytes accounts for revealed_m1 = Some(_) vs None!
    let gens = KvacGens::<Secp256k1Group>::standard();
    let sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
    let pp = sk.public_params(&gens);
    let ser = Scalar::random(&mut rng);
    let (req, st) =
        create_blind_issue_request::<Secp256k1Group, _>(&mut rng, Scalar::from_u64(50_000), ser, true, b"sz");
    let resp = issuer_blind_issue(&mut rng, &gens, &sk, &req, b"sz").unwrap();
    let cred = user_verify_and_unblind(&gens, &pp, &req, &resp, &st, b"sz").unwrap();
    let (show_hidden, _) = build_show_presentation(&mut rng, &gens, &pp, &cred, false, None, b"sz");
    let (show_revealed, _) = build_show_presentation(&mut rng, &gens, &pp, &cred, true, None, b"sz");
    assert_eq!(
        show_revealed.serialized_size_bytes(),
        show_hidden.serialized_size_bytes() + 32
    );

    // 2. adaptor_partial_verify vs adaptor_partial_agg consistent rejection on raw_r_eff.is_identity()!
    let d1 = Scalar::random(&mut rng);
    let d2 = Scalar::random(&mut rng);
    let pk1 = Point::GENERATOR.smul(d1);
    let pk2 = Point::GENERATOR.smul(d2);
    let ctx = KeyAggContext::aggregate_unique(vec![pk1, pk2]).unwrap();
    let t_pt = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let msg = [0xAA; 32];
    let (sec1, pub1) = MuSig2SecNonce::random(&mut rng);
    let pub2_cancel = MuSig2PubNonce {
        r1: pub1.r1.neg(),
        r2: pub1.r2.neg(),
    };
    let agg_zero = MuSig2PubNonce::aggregate_bip327(&[pub1, pub2_cancel]);
    assert!(agg_zero.r1.is_identity() && agg_zero.r2.is_identity());
    assert!(adaptor_partial_sign(sec1, d1, &ctx, &agg_zero, t_pt, &msg).is_err());
    assert!(!adaptor_partial_verify(
        Scalar::ONE,
        &pub1,
        pk1,
        &ctx,
        &agg_zero,
        t_pt,
        &msg
    ));
    assert!(adaptor_partial_agg(&[Scalar::ONE, Scalar::ONE], &ctx, &agg_zero, t_pt, &msg).is_err());
}

// ============================================================================
// 13. Round-3 Multi-Node Radix-4, Policy, PTLC Leaf-3 & State-Machine Regressions
// ============================================================================

/// Enforce Bitcoin Core v29+ (BIP-431 TRUC v3 + PR #30239 Ephemeral Dust) policy invariants:
/// - `tx.version == 3`,
/// - `tx.vsize() <= max_vsize`,
/// - `dust_outputs <= 1` (at most one output `< P2TR_DUST_SAT`),
/// - whenever `dust_outputs == 1` (e.g., a `0 sat` BIP-433 P2A ephemeral anchor), **`fee == 0 sat`**!
fn assert_bitcoin_core_v29_truc_ephemeral_dust_policy(
    label: &str,
    tx: &bitcoin::Transaction,
    input_values_sat: &[u64],
    max_vsize: usize,
) {
    assert_eq!(
        tx.version,
        bitcoin::transaction::Version(3),
        "{label}: must be TRUC v3"
    );
    let vsize = tx.vsize();
    assert!(
        vsize <= max_vsize,
        "{label}: vsize {vsize} vB exceeds TRUC limit {max_vsize} vB"
    );
    let in_sum: u64 = input_values_sat.iter().copied().sum();
    let out_sum: u64 = tx.output.iter().map(|o| o.value.to_sat()).sum();
    assert!(
        in_sum >= out_sum,
        "{label}: outputs ({out_sum}) exceed inputs ({in_sum})"
    );
    let fee = in_sum - out_sum;
    let dust_outputs: Vec<&TxOut> = tx
        .output
        .iter()
        .filter(|o| o.value.to_sat() < P2TR_DUST_SAT)
        .collect();
    assert!(
        dust_outputs.len() <= 1,
        "{label}: Bitcoin Core v29+ Ephemeral Dust permits <= 1 dust output, got {}",
        dust_outputs.len()
    );
    if dust_outputs.len() == 1 {
        assert_eq!(
            fee, 0,
            "{label}: Bitcoin Core v29+ PR #30239 requires fee == 0 sat whenever an ephemeral dust output is present (got fee={fee} sat)!"
        );
        assert_eq!(dust_outputs[0].value, Amount::ZERO);
        assert_eq!(dust_outputs[0].script_pubkey, p2a_fee_anchor_script());
    }
}

#[test]
fn test_round3_multilevel_radix4_9plus_outputs_e2e_signing_and_verification() {
    let mut rng = StdRng::seed_from_u64(0xE301_2026);
    let asp_sk = Scalar::random(&mut rng);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        9301,
        0,
        10,
        500,
        900_000,
        3,
        LockMode::PtlcAdaptor,
        asp_sk,
        Bip340SchnorrSigner::from_secret(asp_sk),
        HashSet::new(),
    );
    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params;

    // 3 Phase-1 users each contributing 40,500 sat (net 40,000 sat; total net 120,000 sat)
    // and splitting into 10 anonymous outputs (depth = 2, 4 internal radix-4 nodes)!
    struct MultiUser {
        vid: [u8; 32],
        prev: OutPoint,
        o_sk: Scalar,
        o_pk: Point,
        c_sk: Scalar,
        c_pk: Point,
        store: CrashSafeNonceStore,
    }
    let mut users = Vec::new();
    let mut creds = Vec::new();
    for i in 0..3u32 {
        let vid = rand32(&mut rng);
        let prev = OutPoint::new(Txid::from_byte_array(vid), i);
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_sk = Scalar::random(&mut rng);
        let c_pk = Point::GENERATOR.smul(c_sk);
        let ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(40_000),
            ser,
            true,
            &p1_ctx,
        );
        let msg = input_attestation_digest(
            &coord.params.digest(),
            &vid,
            prev,
            40_500,
            12,
            0,
            c_pk,
            &vreq,
            &[],
        );
        let sig = sign_bip340(&mut rng, o_sk, &msg);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat: 40_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: sig,
                    value_cred_req: vreq.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        let cred = user_verify_and_unblind(&coord.gens, &val_pp, &vreq, &resp, &vst, &p1_ctx).unwrap();
        users.push(MultiUser {
            vid,
            prev,
            o_sk,
            o_pk,
            c_sk,
            c_pk,
            store: CrashSafeNonceStore::new(),
        });
        creds.push(cred);
    }

    // Split User 0 -> 4 outputs (10k each), User 1 -> 3 outputs (20k, 10k, 10k), User 2 -> 3 outputs (20k, 10k, 10k)
    // Total = 10 anonymous outputs!
    let splits: [&[u64]; 3] = [
        &[10_000, 10_000, 10_000, 10_000],
        &[20_000, 10_000, 10_000],
        &[20_000, 10_000, 10_000],
    ];
    for (cred0, amts) in creds.into_iter().zip(splits.iter()) {
        let mut cur_cred = cred0;
        let mut rem: u64 = amts.iter().copied().sum();
        for (idx, &amt) in amts.iter().enumerate() {
            let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2_ctx = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
            rem -= amt;
            let chg_vec = if rem > 0 {
                vec![(rem, Scalar::random(&mut rng))]
            } else {
                vec![]
            };
            let (reissue, chg_states) = prove_value_reissue_compact(
                &mut rng,
                &coord.gens,
                &val_pp,
                &[cur_cred.clone()],
                &chg_vec,
                amt,
                0,
                &p2_ctx,
            )
            .unwrap();
            let (_rcpt, chg_resps) = coord
                .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
                .unwrap();
            if rem > 0 {
                cur_cred = user_verify_and_unblind(
                    &coord.gens,
                    &val_pp,
                    &reissue.outputs[0].issue_req,
                    &chg_resps[0],
                    &chg_states[0],
                    &p2_ctx,
                )
                .unwrap();
            } else {
                assert_eq!(idx + 1, amts.len());
            }
        }
    }

    let funding_op = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 7);
    let proposal = coord.build_proposal_with_funding(&mut rng, funding_op).unwrap();
    assert_eq!(proposal.outputs.len(), 10);
    assert_eq!(proposal.tx_round.input[0].previous_output, funding_op);
    let n_nodes = proposal.vtxo_tree.nodes.len();
    let expected_budget = estimate_radix4_cosign_budget(10, 1, 4);
    assert_eq!(n_nodes, expected_budget.internal_nodes);
    assert_eq!(n_nodes, 4, "10 outputs -> depth-2 radix-4 tree with 4 internal nodes (root + 3 leaf parents)");
    assert_eq!(proposal.vtxo_tree.nodes[0].children_indices.len(), 3);

    // Cross-node nonce reuse by User 2 MUST be caught BEFORE revealing ASP nonces!
    {
        let mut reused_nonces: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> =
            vec![BTreeMap::new(); n_nodes];
        let mut tmp_store = CrashSafeNonceStore::new();
        let (_, dup_pn) = tmp_store.allocate_fresh(&mut rng);
        for k in 0..n_nodes {
            for (ui, u) in users.iter().enumerate() {
                let pn = if ui == 2 {
                    dup_pn // User 2 reuses exact same pubnonce on all 4 nodes!
                } else {
                    tmp_store.allocate_fresh(&mut rng).1
                };
                reused_nonces[k].insert(u.vid, pn);
            }
        }
        let (culprits, _) = coord
            .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &proposal, &reused_nonces)
            .expect_err("Cross-node nonce reuse MUST be rejected before ASP nonce reveal!");
        assert_eq!(culprits, vec![users[2].vid]);
    }

    // Allocate distinct fresh nonces for EVERY user across ALL 4 internal nodes!
    let mut user_node_nonces: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> =
        vec![BTreeMap::new(); n_nodes];
    let mut user_nids: HashMap<[u8; 32], Vec<u64>> = HashMap::new();
    for u in &mut users {
        let mut nids = Vec::with_capacity(n_nodes);
        for node_map in &mut user_node_nonces {
            let (nid, pn) = u.store.allocate_fresh(&mut rng);
            node_map.insert(u.vid, pn);
            nids.push(nid);
        }
        user_nids.insert(u.vid, nids);
    }

    let (asp_pub_nonces, agg_nonces) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &proposal, &user_node_nonces)
        .expect("ASP-last multi-node nonce lock must succeed for all 4 nodes");
    assert_eq!(asp_pub_nonces.len(), n_nodes);
    assert_eq!(agg_nonces.len(), n_nodes);

    // Every user signs ALL 4 internal nodes using `client_sign_tree_partials`!
    let mut user_node_partials: Vec<BTreeMap<[u8; 32], Scalar>> = vec![BTreeMap::new(); n_nodes];
    for u in &mut users {
        let partials = client_sign_tree_partials(
            &mut u.store,
            &user_nids[&u.vid],
            u.c_sk,
            u.c_pk,
            &proposal,
            &agg_nonces,
        )
        .unwrap();
        assert_eq!(partials.len(), n_nodes);
        for (k, p) in partials.into_iter().enumerate() {
            user_node_partials[k].insert(u.vid, p);
        }
    }

    let signed_tree = match coord.finalize_tree_signing(&mut rng, &proposal, &user_node_partials) {
        TreeSigningOutcome::TreeSigned(st) => st,
        TreeSigningOutcome::BlameAbort { reason, .. } => {
            panic!("10-output 4-node radix-4 tree signing failed: {reason}");
        }
    };
    assert_eq!(coord.phase, RoundPhase::TreeSigned);
    assert_eq!(signed_tree.node_sigs.len(), 4);
    assert_eq!(signed_tree.signed_nodes.len(), 4);

    // Full client verification of Proposal/v4 + ALL 4 internal nodes + ALL 10 leaves + witnesses!
    verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &proposal,
        &signed_tree,
    )
    .expect("10-output 4-node signed radix-4 tree MUST pass full client verification!");

    // Negative tamper checks on `verify_proposal_and_signed_tree`:
    // (a) Corrupt signature on leaf-parent node[2] -> REJECTED!
    let mut bad_sig_tree = signed_tree.clone();
    bad_sig_tree.node_sigs[2] = bad_sig_tree.node_sigs[0];
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &proposal,
        &bad_sig_tree,
    )
    .is_err());

    // (b) Strip witness on node[3] -> REJECTED!
    let mut bad_wit_tree = signed_tree.clone();
    bad_wit_tree.signed_nodes[3].tx.input[0].witness = Witness::new();
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &proposal,
        &bad_wit_tree,
    )
    .is_err());

    // Verify Bitcoin Core v29+ policy on tx_round and ALL 4 signed radix-4 nodes!
    let round_total_out: u64 = proposal.tx_round.output.iter().map(|o| o.value.to_sat()).sum();
    assert_bitcoin_core_v29_truc_ephemeral_dust_policy(
        "tx_round(10-out)",
        &proposal.tx_round,
        &[round_total_out + 1_000],
        MAX_TRUC_V3_PARENT_VBYTES,
    );
    for (k, snode) in signed_tree.signed_nodes.iter().enumerate() {
        assert_eq!(snode.tx.input[0].witness.len(), 1);
        assert_eq!(snode.tx.input[0].witness[0], signed_tree.node_sigs[k].as_ref()[..]);
        assert!(verify_bip340_with_libsecp256k1(
            &signed_tree.vtxo_tree_root_xonly,
            &snode.sighash,
            &signed_tree.node_sigs[k],
        ));
        assert_bitcoin_core_v29_truc_ephemeral_dust_policy(
            &format!("radix4_signed_node[{k}]"),
            &snode.tx,
            &[snode.prev_txout.value.to_sat()],
            MAX_TRUC_V3_CHILD_VBYTES,
        );
    }

    // Complete Step 3b forfeits & broadcast!
    let asp_xonly = XOnlyPublicKey::from_slice(&coord.asp_l1_xonly).unwrap();
    let mut forfeits = HashMap::new();
    for u in &users {
        let (vtxo_out, _, tweak) = pubkey_vtxo_txout(u.o_pk, coord.asp_l1_pk, 12, 40_500);
        let conn = proposal.connector_outpoints[&u.vid];
        let (ff_tx, sh) =
            build_connector_forfeit_tx(u.prev, 40_500, vtxo_out.script_pubkey, conn, asp_xonly);
        assert_bitcoin_core_v29_truc_ephemeral_dust_policy(
            "connector_forfeit_tx",
            &ff_tx,
            &[40_500, P2TR_DUST_SAT],
            MAX_TRUC_V3_CHILD_VBYTES,
        );
        let (ff_sig, _) = sign_forfeit_musig2_pair(&mut rng, u.o_sk, asp_sk, tweak, &sh);
        forfeits.insert(u.vid, (ff_tx, ff_sig));
    }
    match coord.submit_forfeits_and_broadcast(&mut rng, &proposal, &forfeits) {
        Phase3Outcome::BroadcastReady {
            signed_forfeits,
            unredeemed_dust_burn_sat,
            ..
        } => {
            assert_eq!(signed_forfeits.len(), 3);
            assert_eq!(unredeemed_dust_burn_sat, 0);
            assert_eq!(coord.phase, RoundPhase::Finalized);
        }
        other => panic!("Expected BroadcastReady for 10-output multi-node round, got {other:?}"),
    }
}

#[test]
fn test_round3_input_attest_v4_round_params_v5_refresh_fees_and_guards() {
    let mut rng = StdRng::seed_from_u64(0xE302_2026);
    let asp_sk = Scalar::random(&mut rng);
    let ad_sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::try_new_full(
        &mut rng,
        9302,
        0,
        10,
        20,
        RefreshFees::expiry_weighted(500, 2_500),
        900_000,
        24,
        8,
        1,
        LockMode::PtlcAdaptor,
        ark_shield_core::kvac::RangeProofMode::Bulletproof51,
        asp_sk,
        Bip340SchnorrSigner::from_secret(asp_sk),
        ad_sk,
        HashSet::new(),
    )
    .unwrap();

    // 1. RoundParams/v5 commits `ppm_per_1000_blocks`: mutating it MUST invalidate ASP sig!
    assert_eq!(coord.params.ppm_per_1000_blocks, 2_500);
    assert!(coord.params.verify_asp_sig::<Bip340SchnorrSigner>());
    let mut bad_rp = coord.params.clone();
    bad_rp.ppm_per_1000_blocks += 1;
    assert!(
        !bad_rp.verify_asp_sig::<Bip340SchnorrSigner>(),
        "RoundParams/v5 MUST commit ppm_per_1000_blocks!"
    );
    let dec_rp = ark_shield_core::ws_ark::RoundParams::<Secp256k1Group>::from_wire_bytes(
        &coord.params.to_wire_bytes(),
    )
    .unwrap();
    assert_eq!(dec_rp.ppm_per_1000_blocks, 2_500);
    assert!(dec_rp.verify_asp_sig::<Bip340SchnorrSigner>());

    // 2. RefreshFees overflow safety (`u64::try_from(...).unwrap_or(u64::MAX)`, never wrapping!)
    let huge_fees = RefreshFees::expiry_weighted(1_000, u64::MAX);
    assert_eq!(huge_fees.refresh_fee(u64::MAX, u32::MAX), u64::MAX);

    // 3. InputAttest/v4 commits `input_exit_delta` AND `remaining_blocks`!
    let p1_ctx = coord.phase1_context();
    let o_sk = Scalar::random(&mut rng);
    let o_pk = Point::GENERATOR.smul(o_sk);
    let c_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let vid = rand32(&mut rng);
    let prev = OutPoint::new(Txid::from_byte_array(vid), 0);
    let amount_sat = 100_000u64;
    let rem_blocks = 1_000u32;
    let fee = coord.refresh_fees.refresh_fee(amount_sat, rem_blocks);
    let net_sat = amount_sat - fee;
    let ser_v4 = Scalar::random(&mut rng);
    let (vreq, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(net_sat),
        ser_v4,
        true,
        &p1_ctx,
    );
    let own_msg = input_attestation_digest(
        &coord.params.digest(),
        &vid,
        prev,
        amount_sat,
        24,
        rem_blocks,
        c_pk,
        &vreq,
        &[],
    );
    let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);

    // Mutate `input_exit_delta` from 24 -> 12 keeping Alice's ownership_sig -> REJECTED!
    assert!(
        coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat,
                    input_exit_delta: 12,
                    remaining_blocks: rem_blocks,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: own_sig,
                    value_cred_req: vreq.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .is_err(),
        "Mutating input_exit_delta MUST fail InputAttest/v4 verification!"
    );

    // Mutate `remaining_blocks` from 1_000 -> 1_001 keeping Alice's ownership_sig -> REJECTED!
    assert!(
        coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat,
                    input_exit_delta: 24,
                    remaining_blocks: rem_blocks + 1,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: own_sig,
                    value_cred_req: vreq.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .is_err(),
        "Mutating remaining_blocks MUST fail InputAttest/v4 verification!"
    );

    // Honest registration with exact signed (24, 1_000) succeeds!
    coord
        .register_input(
            &mut rng,
            Phase1InputRegistration {
                vtxo_id: vid,
                prev_outpoint: prev,
                amount_sat,
                input_exit_delta: 24,
                remaining_blocks: rem_blocks,
                owner_pk: o_pk,
                cosigner_pk: c_pk,
                ownership_sig: own_sig,
                value_cred_req: vreq,
                anti_dos_reqs: vec![],
            },
        )
        .unwrap();

    // 4. `build_proposal` rejects CollectingInputs AND empty registered_outputs!
    assert!(coord.build_proposal(&mut rng).is_err());
    coord.close_input_phase().unwrap();
    assert_eq!(coord.phase, RoundPhase::CollectingOutputs);
    assert!(
        coord.build_proposal(&mut rng).is_err(),
        "build_proposal MUST reject zero registered_outputs!"
    );

    // 5. `build_proposal` rejects oversized `tx_round.vsize() > MAX_TRUC_V3_PARENT_VBYTES` (10,000 vB)!
    //    Each P2TR connector output is 43 B; 235 inputs -> 236 outputs * 43 + ~53 > 10,200 vB > 10,000 vB!
    let mut big_coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        9303,
        0,
        10,
        500,
        900_000,
        1,
        LockMode::PtlcAdaptor,
        asp_sk,
        Bip340SchnorrSigner::from_secret(asp_sk),
        HashSet::new(),
    );
    let bp1 = big_coord.phase1_context();
    let bpp = big_coord.params.kvac_params;
    let mut first_cred = None;
    for i in 0..235u32 {
        let vid_i = rand32(&mut rng);
        let prev_i = OutPoint::new(Txid::from_byte_array(vid_i), i);
        let osk = Scalar::random(&mut rng);
        let opk = Point::GENERATOR.smul(osk);
        let cpk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let ser_i = Scalar::random(&mut rng);
        let (vr, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(10_000),
            ser_i,
            true,
            &bp1,
        );
        let m = input_attestation_digest(&big_coord.params.digest(), &vid_i, prev_i, 10_500, 12, 0, cpk, &vr, &[]);
        let sig = sign_bip340(&mut rng, osk, &m);
        let (resp, _) = big_coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid_i,
                    prev_outpoint: prev_i,
                    amount_sat: 10_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: opk,
                    cosigner_pk: cpk,
                    ownership_sig: sig,
                    value_cred_req: vr.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        if i == 0 {
            first_cred = Some(
                user_verify_and_unblind(&big_coord.gens, &bpp, &vr, &resp, &vst, &bp1).unwrap(),
            );
        }
    }
    let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2 = big_coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
    let (reissue, _) = prove_value_reissue_compact(
        &mut rng,
        &big_coord.gens,
        &bpp,
        &[first_cred.unwrap()],
        &[],
        10_000,
        0,
        &p2,
    )
    .unwrap();
    big_coord
        .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
        .unwrap();
    assert_eq!(
        big_coord.build_proposal(&mut rng).unwrap_err(),
        "tx_round exceeds BIP-431 10,000 vB TRUC v3 parent limit"
    );

    // 6. `restart_blame_round` rejects `attempt_seq >= MAX_BLAME_ROUNDS`!
    let mut cap_coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        9304,
        MAX_BLAME_ROUNDS,
        10,
        500,
        900_000,
        1,
        LockMode::PtlcAdaptor,
        asp_sk,
        Bip340SchnorrSigner::from_secret(asp_sk),
        HashSet::new(),
    );
    cap_coord.phase = RoundPhase::Aborted;
    assert!(
        cap_coord.restart_blame_round(&mut rng, &[vid]).is_err(),
        "restart_blame_round MUST reject attempt_seq >= MAX_BLAME_ROUNDS!"
    );
}

#[test]
fn test_round3_ptlc_sighash_recompute_dust_leaf3_witness_cltv_and_refund_guard() {
    let mut rng = StdRng::seed_from_u64(0xE303_2026);
    let secp = Secp256k1::verification_only();
    let d_alice = Scalar::random(&mut rng);
    let d_gw = Scalar::random(&mut rng);
    let d_srv = Scalar::random(&mut rng);
    let policy = PtlcVtxoPolicy {
        alice_pk: Point::GENERATOR.smul(d_alice),
        gateway_pk: Point::GENERATOR.smul(d_gw),
        server_pk: Point::GENERATOR.smul(d_srv),
        expiry_height: 900_000,
        exit_delta: 144,
        claim_exit_delta: 24,
    };
    let prev_op = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
    let gw_dest = ScriptBuf::new_p2tr(
        &secp,
        XOnlyPublicKey::from_slice(&policy.gateway_pk.to_xonly_with_parity().unwrap().0).unwrap(),
        None,
    );

    // 1. Sub-dust `< 330 sat` MUST be rejected in BOTH claim tx builders!
    assert!(policy.build_adaptor_claim_tx(prev_op, P2TR_DUST_SAT - 1, gw_dest.clone()).is_err());
    assert!(policy.build_3of3_keypath_claim_tx(prev_op, P2TR_DUST_SAT - 1).is_err());

    // 2. Checked batch-expiry builders enforce `batch_expiry_height > expiry_height + exit_delta`!
    assert!(policy
        .build_adaptor_claim_tx_checked(prev_op, 100_000, gw_dest.clone(), 900_144)
        .is_err());
    assert!(policy
        .build_3of3_keypath_claim_tx_checked(prev_op, 100_000, 900_144)
        .is_err());
    assert!(policy
        .build_adaptor_claim_tx_checked(prev_op, 100_000, gw_dest.clone(), 900_145)
        .is_ok());
    assert!(policy
        .build_3of3_keypath_claim_tx_checked(prev_op, 100_000, 900_145)
        .is_ok());

    // 3. `gateway_safe_ln_cltv_max` enforces `ln_cltv + tree_confirm_margin + claim_exit_delta <= expiry_height`!
    assert_eq!(policy.gateway_safe_ln_cltv_max(18), Some(900_000 - 18 - 24));
    assert_eq!(policy.gateway_safe_ln_cltv_max(900_000), None);
    assert_eq!(policy.gateway_safe_ln_cltv_max(900_000 - 24), None);

    // 4. `complete_3of3_keypath_adaptor_claim` recomputes BIP-341 sighash directly and REJECTS mutated tx/amount!
    let amount_sats = 100_000u64;
    let (kp_tx, kp_sh, kp_ctx) = policy
        .build_3of3_keypath_claim_tx_checked(prev_op, amount_sats, 900_500)
        .unwrap();
    let t_sec = Scalar::random(&mut rng);
    let t_pt = Point::GENERATOR.smul(t_sec);
    let (sa, pa) = MuSig2SecNonce::generate_hedged(&mut rng, d_alice, policy.alice_pk, Some(&kp_ctx.agg_xonly), Some(&kp_sh));
    let (sg, pg) = MuSig2SecNonce::generate_hedged(&mut rng, d_gw, policy.gateway_pk, Some(&kp_ctx.agg_xonly), Some(&kp_sh));
    let (ss, ps) = MuSig2SecNonce::generate_hedged(&mut rng, d_srv, policy.server_pk, Some(&kp_ctx.agg_xonly), Some(&kp_sh));
    let agg_n = MuSig2PubNonce::aggregate_bip327(&[pa, pg, ps]);
    let p_a = pre_sign_3of3_keypath_adaptor_partial(&policy, sa, d_alice, &agg_n, t_pt, &kp_sh).unwrap();
    let p_g = pre_sign_3of3_keypath_adaptor_partial(&policy, sg, d_gw, &agg_n, t_pt, &kp_sh).unwrap();
    let p_s = pre_sign_3of3_keypath_adaptor_partial(&policy, ss, d_srv, &agg_n, t_pt, &kp_sh).unwrap();
    let (kp_presig, kp_xonly) =
        aggregate_3of3_keypath_adaptor_presig(&policy, &[p_a, p_g, p_s], &agg_n, t_pt, &kp_sh).unwrap();

    // Mutate output value on `kp_tx` -> MUST fail recomputed sighash check!
    let mut bad_tx = kp_tx.clone();
    bad_tx.output[0].value = Amount::from_sat(amount_sats - 1);
    assert!(complete_3of3_keypath_adaptor_claim(&policy, bad_tx, amount_sats, t_sec, &kp_presig).is_err());
    // Wrong `amount_sats` -> MUST fail recomputed sighash check!
    assert!(complete_3of3_keypath_adaptor_claim(&policy, kp_tx.clone(), amount_sats + 1, t_sec, &kp_presig).is_err());
    // Honest completion succeeds AND satisfies Bitcoin Core v29+ policy!
    let (signed_kp_tx, kp_sig, verified_xonly) =
        complete_3of3_keypath_adaptor_claim(&policy, kp_tx, amount_sats, t_sec, &kp_presig).unwrap();
    assert_eq!(verified_xonly, kp_xonly);
    assert!(verify_bip340_with_libsecp256k1(&kp_xonly, &kp_sh, &kp_sig));
    assert_bitcoin_core_v29_truc_ephemeral_dust_policy(
        "ptlc_3of3_keypath_claim_tx",
        &signed_kp_tx,
        &[amount_sats],
        MAX_TRUC_V3_CHILD_VBYTES,
    );

    // 5. Leaf-3 Tapscript witness `[sig[64], leaf3_script, control_block]` + control-block Merkle path
    //    verified back to `txout.script_pubkey` + `libsecp256k1` BIP-340 verification + v29+ policy!
    let (mut leaf3_tx, leaf3_sh, leaf3_script) = policy
        .build_adaptor_claim_tx_checked(prev_op, amount_sats, gw_dest, 900_500)
        .unwrap();
    let (leaf3_presig, leaf3_agg_xonly) =
        musig2_taproot_adaptor_roundtrip(&mut rng, d_alice, d_gw, None, t_pt, &leaf3_sh).unwrap();
    let leaf3_sig = adaptor_complete(&leaf3_presig, t_sec);
    assert!(verify_bip340_with_libsecp256k1(&leaf3_agg_xonly, &leaf3_sh, &leaf3_sig));

    let wit_stack = policy.build_leaf3_tapscript_witness(&leaf3_sig).unwrap();
    assert_eq!(wit_stack.len(), 3);
    assert_eq!(wit_stack[0].as_slice(), leaf3_sig.as_ref());
    assert_eq!(wit_stack[1].as_slice(), leaf3_script.as_bytes());
    let cb = ControlBlock::decode(&wit_stack[2]).expect("valid Taproot ControlBlock");
    let txout = policy.txout(amount_sats).unwrap();
    let out_xonly_from_spk =
        XOnlyPublicKey::from_slice(&txout.script_pubkey.as_bytes()[2..34]).unwrap();
    assert!(
        cb.verify_taproot_commitment(&secp, out_xonly_from_spk, &leaf3_script),
        "Leaf-3 control block Merkle path MUST commit back to exact txout.script_pubkey!"
    );
    leaf3_tx.input[0].witness = Witness::from_slice(&wit_stack);
    assert_bitcoin_core_v29_truc_ephemeral_dust_policy(
        "ptlc_leaf3_adaptor_claim_tx",
        &leaf3_tx,
        &[amount_sats],
        MAX_TRUC_V3_CHILD_VBYTES,
    );

    // 6. `PtlcRefundGuard` enforces off-chain Leaf-1 refund safety!
    let mut guard = PtlcRefundGuard::new();
    assert!(guard.check_offchain_leaf1_refund_allowed().is_ok());
    guard.mark_keypath_3of3_presigned();
    assert!(
        guard.check_offchain_leaf1_refund_allowed().is_err(),
        "captaind MUST refuse off-chain Leaf-1 refund while 0-CSV 3-of-3 keypath pre-sig is unrevoked!"
    );
    guard.mark_gateway_revoked();
    assert!(guard.check_offchain_leaf1_refund_allowed().is_ok());
}

#[test]
fn test_round3_ephemeral_mailbox_identity_reject_and_single_bucket_grinding() {
    let mut rng = StdRng::seed_from_u64(0xE304_2026);
    assert!(
        EphemeralMailbox::from_keypair_with_prefix_bits(Point::IDENTITY, 6).is_err(),
        "EphemeralMailbox MUST reject Point::IDENTITY!"
    );
    assert!(EphemeralMailbox::generate_in_bucket(&mut rng, 6, 64).is_err());
    assert!(EphemeralMailbox::generate_in_bucket(&mut rng, 7, 0).is_err());

    let mut seen_pks = HashSet::new();
    for _ in 0..3 {
        let (sk, mb) = EphemeralMailbox::generate_in_bucket(&mut rng, 6, 42).unwrap();
        assert_eq!(Point::GENERATOR.smul(sk), mb.mailbox_pubkey);
        assert_eq!(mb.wakeup_prefix_bits, 6);
        assert_eq!(mb.wakeup_bucket, 42);
        assert!(seen_pks.insert(mb.mailbox_pubkey.to_compressed_bytes()));
    }
    assert!(
        EphemeralMailbox::from_keypair_for_cohort(Point::IDENTITY, 500).is_err(),
        "EphemeralMailbox::from_keypair_for_cohort MUST reject Point::IDENTITY!"
    );
}

// ============================================================================
// Round-4 Surgical Fix Pass Regressions
// ============================================================================

#[test]
fn test_round4_verify_proposal_and_client_sign_tamper_hardening() {
    let mut rng = StdRng::seed_from_u64(0xE401_2026);
    let asp_sk = Scalar::random(&mut rng);
    let mut asp_signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        9401,
        0,
        10,
        500,
        900_000,
        2,
        LockMode::PtlcAdaptor,
        asp_sk,
        asp_signer.clone(),
        HashSet::new(),
    );

    struct User {
        vid: [u8; 32],
        c_sk: Scalar,
        c_pk: Point,
        store: CrashSafeNonceStore,
    }

    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params;
    let mut users = Vec::new();
    let mut creds = Vec::new();
    for i in 0..2u32 {
        let vid = rand32(&mut rng);
        let prev = OutPoint::new(Txid::from_byte_array(vid), i);
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_sk = Scalar::random(&mut rng);
        let c_pk = Point::GENERATOR.smul(c_sk);
        let ser = Scalar::random(&mut rng);
        let (vr, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            ser,
            true,
            &p1_ctx,
        );
        let m = input_attestation_digest(&coord.params.digest(), &vid, prev, 50_500, 12, 0, c_pk, &vr, &[]);
        let sig = sign_bip340(&mut rng, o_sk, &m);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint: prev,
                    amount_sat: 50_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: c_pk,
                    ownership_sig: sig,
                    value_cred_req: vr.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        let cred = user_verify_and_unblind(&coord.gens, &val_pp, &vr, &resp, &vst, &p1_ctx).unwrap();
        users.push(User {
            vid,
            c_sk,
            c_pk,
            store: CrashSafeNonceStore::new(),
        });
        creds.push(cred);
    }

    // Register 5 outputs so the radix-4 tree has 2 levels (3 internal nodes: root + 2 leaf-parents).
    for (u_idx, amts) in [(0usize, &[20_000u64, 20_000, 10_000][..]), (1usize, &[30_000, 20_000][..])] {
        let mut cur_cred = creds[u_idx].clone();
        let mut rem = 50_000u64;
        for (j, &amt) in amts.iter().enumerate() {
            rem -= amt;
            let chg_vec = if j + 1 < amts.len() {
                vec![(rem, Scalar::random(&mut rng))]
            } else {
                vec![]
            };
            let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2_ctx = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
            let (reissue, chg_sts) = prove_value_reissue_compact(
                &mut rng,
                &coord.gens,
                &val_pp,
                &[cur_cred.clone()],
                &chg_vec,
                amt,
                0,
                &p2_ctx,
            )
            .unwrap();
            let (_, chg_resps) = coord
                .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
                .unwrap();
            if j + 1 < amts.len() {
                cur_cred = user_verify_and_unblind(
                    &coord.gens,
                    &val_pp,
                    &reissue.outputs[0].issue_req,
                    &chg_resps[0],
                    &chg_sts[0],
                    &p2_ctx,
                )
                .unwrap();
            }
        }
    }

    let funding_op = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
    let proposal = coord.build_proposal_with_funding(&mut rng, funding_op).unwrap();
    let n_nodes = proposal.vtxo_tree.nodes.len();
    assert_eq!(n_nodes, 3);

    let mut user_node_nonces: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> = vec![BTreeMap::new(); n_nodes];
    let mut user_nids: HashMap<[u8; 32], Vec<u64>> = HashMap::new();
    for u in &mut users {
        let mut nids = Vec::with_capacity(n_nodes);
        for node_map in &mut user_node_nonces {
            let (nid, pn) = u.store.allocate_fresh(&mut rng);
            node_map.insert(u.vid, pn);
            nids.push(nid);
        }
        user_nids.insert(u.vid, nids);
    }
    let (_asp_pns, agg_nonces) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &proposal, &user_node_nonces)
        .unwrap();

    // --- Client signing tamper checks BEFORE honest signing ---
    // (1) Forged `cosigner_ctx` (mutated coeff / tacc / gacc) rejected by `client_sign_tree_node_partial`!
    let mut probe_store = CrashSafeNonceStore::new();
    let (probe_nid, _) = probe_store.allocate_fresh(&mut rng);
    let mut bad_ctx_prop = proposal.clone();
    bad_ctx_prop.cosigner_ctx.tacc = Scalar::ONE;
    assert!(client_sign_tree_node_partial(
        &mut probe_store,
        probe_nid,
        users[0].c_sk,
        users[0].c_pk,
        &bad_ctx_prop,
        0,
        &agg_nonces[0],
    )
    .is_err());

    let mut bad_coeff_prop = proposal.clone();
    bad_coeff_prop.cosigner_ctx.coeffs[0] = bad_coeff_prop.cosigner_ctx.coeffs[0].add(Scalar::ONE);
    assert!(client_sign_tree_node_partial(
        &mut probe_store,
        probe_nid,
        users[0].c_sk,
        users[0].c_pk,
        &bad_coeff_prop,
        0,
        &agg_nonces[0],
    )
    .is_err());

    // (2) Tampered `node.sighash` rejected by `client_sign_tree_node_partial`!
    let mut bad_sh_prop = proposal.clone();
    bad_sh_prop.vtxo_tree.nodes[0].sighash[0] ^= 0xFF;
    assert!(client_sign_tree_node_partial(
        &mut probe_store,
        probe_nid,
        users[0].c_sk,
        users[0].c_pk,
        &bad_sh_prop,
        0,
        &agg_nonces[0],
    )
    .is_err());

    // (3) Tampered `node.tx` (`lock_time != 0` or `sequence != MAX`) rejected by `client_sign_tree_node_partial`!
    let mut bad_lt_prop = proposal.clone();
    bad_lt_prop.vtxo_tree.nodes[0].tx.lock_time = bitcoin::absolute::LockTime::from_consensus(500);
    assert!(client_sign_tree_node_partial(
        &mut probe_store,
        probe_nid,
        users[0].c_sk,
        users[0].c_pk,
        &bad_lt_prop,
        0,
        &agg_nonces[0],
    )
    .is_err());

    // (4) Identity `raw_r_eff` rejected by `client_sign_tree_node_partial` WITHOUT consuming nonce!
    let zero_agg = MuSig2AggNonce {
        r1: Point::IDENTITY,
        r2: Point::IDENTITY,
    };
    assert!(client_sign_tree_node_partial(
        &mut probe_store,
        probe_nid,
        users[0].c_sk,
        users[0].c_pk,
        &proposal,
        0,
        &zero_agg,
    )
    .is_err());
    // Construct a non-zero `(r1, r2)` where `r1 + b * r2 == IDENTITY`:
    // Actually verify `zero_agg` didn't burn `probe_nid` by succeeding with a valid `agg_nonces[0]`!
    assert!(client_sign_tree_node_partial(
        &mut probe_store,
        probe_nid,
        users[0].c_sk,
        users[0].c_pk,
        &proposal,
        0,
        &agg_nonces[0],
    )
    .is_ok());

    // Complete honest tree signing
    let mut user_node_partials: Vec<BTreeMap<[u8; 32], Scalar>> = vec![BTreeMap::new(); n_nodes];
    for u in &mut users {
        let partials = client_sign_tree_partials(
            &mut u.store,
            &user_nids[&u.vid],
            u.c_sk,
            u.c_pk,
            &proposal,
            &agg_nonces,
        )
        .unwrap();
        for (k, p) in partials.into_iter().enumerate() {
            user_node_partials[k].insert(u.vid, p);
        }
    }
    let signed_tree = match coord.finalize_tree_signing(&mut rng, &proposal, &user_node_partials) {
        TreeSigningOutcome::TreeSigned(st) => st,
        TreeSigningOutcome::BlameAbort { reason, .. } => panic!("unexpected BlameAbort: {reason}"),
    };

    // Baseline honest verification passes!
    verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &proposal,
        &signed_tree,
    )
    .expect("honest proposal + signed_tree MUST verify");

    // --- `verify_proposal_and_signed_tree` tamper checks ---
    // (a) Wrong `expected_expiry_height` rejected!
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height + 1,
        Some(users[0].c_pk),
        &proposal,
        &signed_tree,
    )
    .is_err());

    // (b) Missing `expected_cosigner_pk` rejected!
    let stranger_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(stranger_pk),
        &proposal,
        &signed_tree,
    )
    .is_err());

    // (c) Forged `batch_tap_tweak` (even with matching tweaked tx_round / signatures? Directly rejected!)
    let mut forged_tweak_prop = proposal.clone();
    forged_tweak_prop.batch_tap_tweak = forged_tweak_prop.batch_tap_tweak.add(Scalar::ONE);
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &forged_tweak_prop,
        &signed_tree,
    )
    .is_err());

    // (d) Forged `cosigner_ctx` (mutated coeff / tacc / gacc) rejected!
    let mut forged_ctx_prop = proposal.clone();
    forged_ctx_prop.cosigner_ctx.tacc = Scalar::ONE;
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &forged_ctx_prop,
        &signed_tree,
    )
    .is_err());
    let mut forged_ctx2_prop = proposal.clone();
    forged_ctx2_prop.cosigner_ctx.coeffs[0] = forged_ctx2_prop.cosigner_ctx.coeffs[0].add(Scalar::ONE);
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &forged_ctx2_prop,
        &signed_tree,
    )
    .is_err());

    // (e) Forged tree node `lock_time != 0` and `sequence != MAX` rejected (even with re-signed proposal)!
    let mut forged_lt_prop = proposal.clone();
    let mut forged_lt_tree = signed_tree.clone();
    forged_lt_prop.vtxo_tree.nodes[1].tx.lock_time = bitcoin::absolute::LockTime::from_consensus(800_000);
    forged_lt_tree.signed_nodes[1].tx.lock_time = bitcoin::absolute::LockTime::from_consensus(800_000);
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &forged_lt_prop,
        &forged_lt_tree,
    )
    .is_err());

    let mut forged_seq_prop = proposal.clone();
    let mut forged_seq_tree = signed_tree.clone();
    forged_seq_prop.vtxo_tree.nodes[1].tx.input[0].sequence = Sequence::from_height(10);
    forged_seq_tree.signed_nodes[1].tx.input[0].sequence = Sequence::from_height(10);
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &forged_seq_prop,
        &forged_seq_tree,
    )
    .is_err());

    // (f) Foreign / already-confirmed `connector_outpoints` (or duplicate vout / vout == 0 / empty) rejected!
    let mut foreign_conn_prop = proposal.clone();
    foreign_conn_prop.connector_outpoints.insert(
        users[0].vid,
        OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 1),
    );
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &foreign_conn_prop,
        &signed_tree,
    )
    .is_err());

    let mut dup_conn_prop = proposal.clone();
    let conn0 = dup_conn_prop.connector_outpoints[&users[0].vid];
    dup_conn_prop.connector_outpoints.insert(users[1].vid, conn0);
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &dup_conn_prop,
        &signed_tree,
    )
    .is_err());

    let mut empty_conn_prop = proposal.clone();
    empty_conn_prop.connector_outpoints.clear();
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &empty_conn_prop,
        &signed_tree,
    )
    .is_err());

    // (g) Detached `vtxo_tree.root_tx` vs `nodes[0].tx` (even with valid ASP signature on detached `root_tx`) rejected!
    let mut detached_prop = proposal.clone();
    detached_prop.vtxo_tree.root_tx.lock_time = bitcoin::absolute::LockTime::from_consensus(42);
    let detached_digest = detached_prop.digest();
    detached_prop.asp_sig = asp_signer.try_sign_digest(&mut rng, &detached_digest).unwrap();
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &detached_prop,
        &signed_tree,
    )
    .is_err());

    // (h) `tx_round.lock_time != 0` rejected!
    let mut bad_round_lt_prop = proposal.clone();
    bad_round_lt_prop.tx_round.lock_time = bitcoin::absolute::LockTime::from_consensus(100);
    let d_lt = bad_round_lt_prop.digest();
    bad_round_lt_prop.asp_sig = asp_signer.try_sign_digest(&mut rng, &d_lt).unwrap();
    assert!(verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(users[0].c_pk),
        &bad_round_lt_prop,
        &signed_tree,
    )
    .is_err());

    // (i) `build_radix4_vtxo_tree` rejects empty outputs and sub-dust outputs!
    let batch_op = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
    let batch_spk = proposal.tx_round.output[0].script_pubkey.clone();
    assert!(build_radix4_vtxo_tree(
        batch_op,
        TxOut { value: Amount::from_sat(10_000), script_pubkey: batch_spk.clone() },
        batch_spk.clone(),
        coord.asp_l1_pk,
        12,
        &[],
    )
    .is_err());
    let dust_opk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let dust_out = AnonOutputSpec {
        output_pubkey: dust_opk,
        amount_sat: P2TR_DUST_SAT - 1,
        ephemeral_pk: test_det_eph(dust_opk),
    };
    assert!(build_radix4_vtxo_tree(
        batch_op,
        TxOut { value: Amount::from_sat(P2TR_DUST_SAT - 1), script_pubkey: batch_spk.clone() },
        batch_spk,
        coord.asp_l1_pk,
        12,
        &[dust_out],
    )
    .is_err());
}

#[test]
fn test_round4_multinode_phase3a_nonce_staller_abort_and_restart_blame_round_e2e() {
    let mut rng = StdRng::seed_from_u64(0xE402_2026);
    let asp_sk = Scalar::random(&mut rng);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        9402,
        0,
        10,
        500,
        900_000,
        2, // min_anon_set = 2 so banning 1 staller out of 3 lets 2 honest users finish blame round!
        LockMode::PtlcAdaptor,
        asp_sk,
        Bip340SchnorrSigner::from_secret(asp_sk),
        HashSet::new(),
    );

    struct Participant {
        vid: [u8; 32],
        prev: OutPoint,
        o_sk: Scalar,
        o_pk: Point,
        c_sk: Scalar,
        c_pk: Point,
    }

    let mut parts = Vec::new();
    for i in 0..3u32 {
        let vid = rand32(&mut rng);
        let o_sk = Scalar::random(&mut rng);
        let c_sk = Scalar::random(&mut rng);
        parts.push(Participant {
            vid,
            prev: OutPoint::new(Txid::from_byte_array(vid), i),
            o_sk,
            o_pk: Point::GENERATOR.smul(o_sk),
            c_sk,
            c_pk: Point::GENERATOR.smul(c_sk),
        });
    }

    // Attempt 0: 3 users register 5 total outputs -> 3-node multi-level radix-4 tree
    let p1_0 = coord.phase1_context();
    let pp_0 = coord.params.kvac_params;
    let mut creds_0 = Vec::new();
    for p in &parts {
        let ser = Scalar::random(&mut rng);
        let (vr, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(40_000),
            ser,
            true,
            &p1_0,
        );
        let m = input_attestation_digest(&coord.params.digest(), &p.vid, p.prev, 40_500, 12, 0, p.c_pk, &vr, &[]);
        let sig = sign_bip340(&mut rng, p.o_sk, &m);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: p.vid,
                    prev_outpoint: p.prev,
                    amount_sat: 40_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: p.o_pk,
                    cosigner_pk: p.c_pk,
                    ownership_sig: sig,
                    value_cred_req: vr.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        creds_0.push(user_verify_and_unblind(&coord.gens, &pp_0, &vr, &resp, &vst, &p1_0).unwrap());
    }
    // Split user 0 & user 1 into 2 outputs each (20k+20k) and user 2 into 1 output (40k) -> 5 leaves -> 3 nodes!
    for (idx, splits) in [(0usize, &[20_000u64, 20_000][..]), (1, &[20_000, 20_000][..]), (2, &[40_000][..])] {
        let mut cur = creds_0[idx].clone();
        let mut rem = 40_000u64;
        for (j, &amt) in splits.iter().enumerate() {
            rem -= amt;
            let chg_vec = if j + 1 < splits.len() {
                vec![(rem, Scalar::random(&mut rng))]
            } else {
                vec![]
            };
            let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2 = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
            let (reissue, sts) =
                prove_value_reissue_compact(&mut rng, &coord.gens, &pp_0, &[cur.clone()], &chg_vec, amt, 0, &p2)
                    .unwrap();
            let (_, resps) = coord.register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk)).unwrap();
            if j + 1 < splits.len() {
                cur = user_verify_and_unblind(&coord.gens, &pp_0, &reissue.outputs[0].issue_req, &resps[0], &sts[0], &p2)
                    .unwrap();
            }
        }
    }

    let funding_op0 = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
    let prop0 = coord
        .build_proposal_with_funding(&mut rng, funding_op0)
        .unwrap();
    let n_nodes0 = prop0.vtxo_tree.nodes.len();
    assert_eq!(n_nodes0, 3);
    assert_eq!(coord.phase, RoundPhase::SigningTree);

    // Phase-3a nonce collection: participant[2] stalls (omits nonces on node 1 & 2)!
    let mut user_node_nonces0: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> = vec![BTreeMap::new(); n_nodes0];
    for p in &parts[0..2] {
        let mut st = CrashSafeNonceStore::new();
        for node_map in &mut user_node_nonces0 {
            let (_, pn) = st.allocate_fresh(&mut rng);
            node_map.insert(p.vid, pn);
        }
    }
    let (culprits, reason) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &prop0, &user_node_nonces0)
        .unwrap_err();
    assert_eq!(culprits, vec![parts[2].vid]);

    // Negative guards on `abort_nonce_phase_with_blame`: empty culprits & unknown culprit MUST fail!
    assert!(coord.abort_nonce_phase_with_blame(&mut rng, vec![], reason).is_err());
    let unknown_vid = rand32(&mut rng);
    assert!(coord
        .abort_nonce_phase_with_blame(&mut rng, vec![unknown_vid], reason)
        .is_err());
    assert_eq!(coord.phase, RoundPhase::SigningTree);

    // Honest Phase-3a nonce-staller abort -> signed BlameAbort + RoundPhase::Aborted!
    let abort_out = coord
        .abort_nonce_phase_with_blame(&mut rng, culprits.clone(), reason)
        .expect("abort_nonce_phase_with_blame must succeed");
    assert_eq!(coord.phase, RoundPhase::Aborted);
    assert!(coord.banned_vtxos.contains(&parts[2].vid));
    match abort_out {
        TreeSigningOutcome::BlameAbort {
            round_id,
            attempt_seq,
            culprit_vtxo_ids,
            blame_sig,
            ..
        } => {
            assert_eq!(round_id, 9402);
            assert_eq!(attempt_seq, 0);
            assert_eq!(culprit_vtxo_ids, vec![parts[2].vid]);
            assert!(verify_blame_abort::<Bip340SchnorrSigner>(
                &coord.params.asp_receipt_pk,
                round_id,
                attempt_seq,
                &culprit_vtxo_ids,
                &blame_sig,
            ));
        }
        other => panic!("Expected TreeSigningOutcome::BlameAbort, got {other:?}"),
    }
    // Calling `abort_nonce_phase_with_blame` again outside SigningTree MUST fail!
    assert!(coord
        .abort_nonce_phase_with_blame(&mut rng, culprits.clone(), reason)
        .is_err());

    // Restart clean Blame Round (attempt_seq = 1) with surviving 2 honest participants!
    let new_params = coord
        .restart_blame_round(&mut rng, &culprits)
        .expect("restart_blame_round MUST succeed after Phase-3a nonce-staller abort");
    assert_eq!(new_params.attempt_seq, 1);
    assert_eq!(coord.phase, RoundPhase::CollectingInputs);

    // Honest 2-user Blame Round runs all the way to BroadcastReady!
    let p1_1 = coord.phase1_context();
    let pp_1 = coord.params.kvac_params;
    let mut stores_1 = [CrashSafeNonceStore::new(), CrashSafeNonceStore::new()];
    let mut creds_1 = Vec::new();
    for p in &parts[0..2] {
        let ser = Scalar::random(&mut rng);
        let (vr, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(40_000),
            ser,
            true,
            &p1_1,
        );
        let m = input_attestation_digest(&coord.params.digest(), &p.vid, p.prev, 40_500, 12, 0, p.c_pk, &vr, &[]);
        let sig = sign_bip340(&mut rng, p.o_sk, &m);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: p.vid,
                    prev_outpoint: p.prev,
                    amount_sat: 40_500,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: p.o_pk,
                    cosigner_pk: p.c_pk,
                    ownership_sig: sig,
                    value_cred_req: vr.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        creds_1.push(user_verify_and_unblind(&coord.gens, &pp_1, &vr, &resp, &vst, &p1_1).unwrap());
    }
    for cred in &creds_1 {
        let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2 = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
        let (reissue, _) =
            prove_value_reissue_compact(&mut rng, &coord.gens, &pp_1, &[cred.clone()], &[], 40_000, 0, &p2)
                .unwrap();
        coord.register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk)).unwrap();
    }
    let funding_op1 = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
    let prop1 = coord
        .build_proposal_with_funding(&mut rng, funding_op1)
        .unwrap();
    let n_nodes1 = prop1.vtxo_tree.nodes.len();
    let mut nonces1: Vec<BTreeMap<[u8; 32], MuSig2PubNonce>> = vec![BTreeMap::new(); n_nodes1];
    let mut nids1: Vec<Vec<u64>> = vec![Vec::new(); 2];
    for (i, p) in parts[0..2].iter().enumerate() {
        for node_map in &mut nonces1 {
            let (nid, pn) = stores_1[i].allocate_fresh(&mut rng);
            node_map.insert(p.vid, pn);
            nids1[i].push(nid);
        }
    }
    let (_, agg1) = coord
        .lock_user_tree_nonces_and_reveal_asp_nonce(&mut rng, &prop1, &nonces1)
        .unwrap();
    let mut partials1: Vec<BTreeMap<[u8; 32], Scalar>> = vec![BTreeMap::new(); n_nodes1];
    for (i, p) in parts[0..2].iter().enumerate() {
        let ps = client_sign_tree_partials(&mut stores_1[i], &nids1[i], p.c_sk, p.c_pk, &prop1, &agg1).unwrap();
        for (k, s) in ps.into_iter().enumerate() {
            partials1[k].insert(p.vid, s);
        }
    }
    let signed1 = match coord.finalize_tree_signing(&mut rng, &prop1, &partials1) {
        TreeSigningOutcome::TreeSigned(st) => st,
        TreeSigningOutcome::BlameAbort { reason, .. } => panic!("Blame round failed: {reason}"),
    };
    verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &coord.params.asp_receipt_pk,
        coord.asp_l1_pk,
        coord.params.vtxo_exit_delta,
        coord.params.expiry_height,
        Some(parts[0].c_pk),
        &prop1,
        &signed1,
    )
    .expect("Blame round signed tree MUST verify");

    let asp_xonly = XOnlyPublicKey::from_slice(&coord.asp_l1_xonly).unwrap();
    let mut forfeits1 = HashMap::new();
    for p in &parts[0..2] {
        let (vtxo_txout, _, tw) = pubkey_vtxo_txout(p.o_pk, coord.asp_l1_pk, 12, 40_500);
        let (ff_tx, ff_sh) = build_connector_forfeit_tx(
            p.prev,
            40_500,
            vtxo_txout.script_pubkey,
            prop1.connector_outpoints[&p.vid],
            asp_xonly,
        );
        let (ff_sig, _) = sign_forfeit_musig2_pair(&mut rng, p.o_sk, asp_sk, tw, &ff_sh);
        forfeits1.insert(p.vid, (ff_tx, ff_sig));
    }
    match coord.submit_forfeits_and_broadcast(&mut rng, &prop1, &forfeits1) {
        Phase3Outcome::BroadcastReady { signed_forfeits, .. } => {
            assert_eq!(signed_forfeits.len(), 2);
            assert_eq!(coord.phase, RoundPhase::Finalized);
        }
        other => panic!("Expected BroadcastReady after blame round, got {other:?}"),
    }
}

#[test]
fn test_round4_n230_signed_vsize_truc_guard_and_ptlc_hardening() {
    let mut rng = StdRng::seed_from_u64(0xE403_2026);
    let asp_sk = Scalar::random(&mut rng);

    // 1. N = 230 inputs: unsigned `tx_round` is `9,984 vB` (<= 10,000), but signed `tx_round` with
    //    64-byte P2TR keypath witness (+68 WU = +17 vB) is `10,001 vB` > `MAX_TRUC_V3_PARENT_VBYTES`!
    //    BOTH `build_proposal_with_funding` AND `estimated_signed_tx_vsize` MUST reject `N = 230`,
    //    while `N = 229` (`9,941 vB` unsigned -> `9,958 vB` signed <= 10,000) succeeds!
    for (n_inputs, expect_ok) in [(229u32, true), (230u32, false)] {
        let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
            &mut rng,
            9403 + (n_inputs as u64),
            0,
            10,
            500,
            900_000,
            1,
            LockMode::PtlcAdaptor,
            asp_sk,
            Bip340SchnorrSigner::from_secret(asp_sk),
            HashSet::new(),
        );
        let p1 = coord.phase1_context();
        let pp = coord.params.kvac_params;
        let mut first_cred = None;
        for i in 0..n_inputs {
            let vid_i = rand32(&mut rng);
            let prev_i = OutPoint::new(Txid::from_byte_array(vid_i), i);
            let osk = Scalar::random(&mut rng);
            let opk = Point::GENERATOR.smul(osk);
            let cpk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let ser_i = Scalar::random(&mut rng);
            let (vr, vst) = create_blind_issue_request::<Secp256k1Group, _>(
                &mut rng,
                Scalar::from_u64(10_000),
                ser_i,
                true,
                &p1,
            );
            let m = input_attestation_digest(&coord.params.digest(), &vid_i, prev_i, 10_500, 12, 0, cpk, &vr, &[]);
            let sig = sign_bip340(&mut rng, osk, &m);
            let (resp, _) = coord
                .register_input(
                    &mut rng,
                    Phase1InputRegistration {
                        vtxo_id: vid_i,
                        prev_outpoint: prev_i,
                        amount_sat: 10_500,
                        input_exit_delta: 12,
                        remaining_blocks: 0,
                        owner_pk: opk,
                        cosigner_pk: cpk,
                        ownership_sig: sig,
                        value_cred_req: vr.clone(),
                        anti_dos_reqs: vec![],
                    },
                )
                .unwrap();
            if i == 0 {
                first_cred = Some(user_verify_and_unblind(&coord.gens, &pp, &vr, &resp, &vst, &p1).unwrap());
            }
        }
        let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2 = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
        let (reissue, _) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &pp,
            &[first_cred.unwrap()],
            &[],
            10_000,
            0,
            &p2,
        )
        .unwrap();
        coord.register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk)).unwrap();
        let funding_op_n = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
        let res = coord.build_proposal_with_funding(&mut rng, funding_op_n);
        if expect_ok {
            let prop = res.expect("N=229 signed tx_round (9,958 vB) MUST be accepted");
            assert_eq!(prop.tx_round.vsize(), 9_941);
            assert_eq!(estimated_signed_tx_vsize(&prop.tx_round), 9_958);
            // Also verify that adding 1 more P2TR output (simulating N=230 -> 9,984 vB unsigned)
            // hits exactly `10,001 vB` signed!
            let mut tx230 = prop.tx_round.clone();
            tx230.output.push(prop.tx_round.output[1].clone());
            assert_eq!(tx230.vsize(), 9_984);
            assert_eq!(estimated_signed_tx_vsize(&tx230), 10_001);
        } else {
            assert_eq!(
                res.unwrap_err(),
                "tx_round exceeds BIP-431 10,000 vB TRUC v3 parent limit",
                "N=230 unsigned tx_round (9,984 vB -> 10,001 vB signed) MUST be rejected!"
            );
        }
    }

    // 2. PTLC hardening: P2PKH dust (`400 sat < 546 sat`) & oversized `gateway_dest` rejected by
    //    `build_adaptor_claim_tx`; non-v3 & non-empty `script_sig` rejected by `complete_3of3_keypath_adaptor_claim`!
    let d_a = Scalar::random(&mut rng);
    let d_g = Scalar::random(&mut rng);
    let d_s = Scalar::random(&mut rng);
    let policy = PtlcVtxoPolicy {
        alice_pk: Point::GENERATOR.smul(d_a),
        gateway_pk: Point::GENERATOR.smul(d_g),
        server_pk: Point::GENERATOR.smul(d_s),
        expiry_height: 900_000,
        exit_delta: 144,
        claim_exit_delta: 24,
    };
    let prev_op = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
    // P2PKH scriptPubKey (`OP_DUP OP_HASH160 <20B> OP_EQUALVERIFY OP_CHECKSIG`): minimal_non_dust == 546 sat!
    let p2pkh_dest = ScriptBuf::new_p2pkh(&bitcoin::PubkeyHash::from_byte_array([0x11; 20]));
    assert_eq!(p2pkh_dest.minimal_non_dust().to_sat(), 546);
    assert!(
        policy.build_adaptor_claim_tx(prev_op, 400, p2pkh_dest.clone()).is_err(),
        "400 sat P2PKH output violates minimal_non_dust (546 sat) and MUST be rejected!"
    );
    assert!(policy.build_adaptor_claim_tx(prev_op, 546, p2pkh_dest).is_ok());

    // Oversized `gateway_dest` (900-byte script -> signed Leaf-3 tx > 1,000 vB TRUC child limit) rejected!
    let huge_dest = ScriptBuf::from_bytes(vec![0x6a; 900]);
    assert!(
        policy.build_adaptor_claim_tx(prev_op, 100_000, huge_dest).is_err(),
        "Oversized gateway_dest pushing signed Leaf-3 tx > 1,000 vB MUST be rejected!"
    );

    // `complete_3of3_keypath_adaptor_claim` rejects non-v3 version and non-empty `script_sig`!
    let (kp_tx, kp_sh, kp_ctx) = policy.build_3of3_keypath_claim_tx(prev_op, 50_000).unwrap();
    let t_sec = Scalar::random(&mut rng);
    let t_pt = Point::GENERATOR.smul(t_sec);
    let (sa, pa) = MuSig2SecNonce::generate_hedged(&mut rng, d_a, policy.alice_pk, Some(&kp_ctx.agg_xonly), Some(&kp_sh));
    let (sg, pg) = MuSig2SecNonce::generate_hedged(&mut rng, d_g, policy.gateway_pk, Some(&kp_ctx.agg_xonly), Some(&kp_sh));
    let (ss, ps) = MuSig2SecNonce::generate_hedged(&mut rng, d_s, policy.server_pk, Some(&kp_ctx.agg_xonly), Some(&kp_sh));
    let agg_n = MuSig2PubNonce::aggregate_bip327(&[pa, pg, ps]);
    let p_a = pre_sign_3of3_keypath_adaptor_partial(&policy, sa, d_a, &agg_n, t_pt, &kp_sh).unwrap();
    let p_g = pre_sign_3of3_keypath_adaptor_partial(&policy, sg, d_g, &agg_n, t_pt, &kp_sh).unwrap();
    let p_s = pre_sign_3of3_keypath_adaptor_partial(&policy, ss, d_s, &agg_n, t_pt, &kp_sh).unwrap();
    let (kp_presig, _) =
        aggregate_3of3_keypath_adaptor_presig(&policy, &[p_a, p_g, p_s], &agg_n, t_pt, &kp_sh).unwrap();

    let mut bad_ver_tx = kp_tx.clone();
    bad_ver_tx.version = bitcoin::transaction::Version::TWO;
    assert!(complete_3of3_keypath_adaptor_claim(&policy, bad_ver_tx, 50_000, t_sec, &kp_presig).is_err());

    let mut bad_ss_tx = kp_tx;
    bad_ss_tx.input[0].script_sig = ScriptBuf::from_bytes(vec![0x51]);
    assert!(complete_3of3_keypath_adaptor_claim(&policy, bad_ss_tx, 50_000, t_sec, &kp_presig).is_err());
}

/// Regression test #23: P-521 packed 66-byte `[y000000x]` canonicality, 7-spare-bit
/// `s + k*n` malleability rejection (`1 <= k <= 127`), parity-free packed P-521 adaptors,
/// and `U64_BE` length-prefixed XOF framing with output-length separation.
#[test]
fn test_audit_23_p521_packed66_malleability_and_framed_xof() {
    use ark_shield_core::p521_group::P521_N_BE;
    use ark_shield_core::ptlc::{
        p521_packed_adaptor_complete, p521_packed_adaptor_extract, p521_packed_adaptor_pre_sign,
        p521_packed_adaptor_verify, p521_packed_adaptor_verify_pre_sig,
    };
    use ark_shield_core::secp_group::framed_xof_sha256;
    use ark_shield_core::signer::P521SchnorrSigner;

    let mut rng = StdRng::seed_from_u64(0x5210_6600);

    // Helper: big-endian 66-byte addition `a + b` returning `Some` if it fits in 66 bytes.
    fn add_be66(a: &[u8; 66], b: &[u8; 66]) -> Option<[u8; 66]> {
        let mut out = [0u8; 66];
        let mut carry = 0u16;
        for i in (0..66).rev() {
            let s = a[i] as u16 + b[i] as u16 + carry;
            out[i] = s as u8;
            carry = s >> 8;
        }
        if carry == 0 { Some(out) } else { None }
    }

    // 1. Packed66 roundtrip & reserved-bit rejection (all 6 reserved bits 0x02..0x40)
    let mut saw_even = false;
    let mut saw_odd = false;
    for _ in 0..32 {
        let s = P521Scalar::random(&mut rng);
        let p = P521Point::GENERATOR.smul(s);
        let packed = p.to_packed66().expect("non-identity packs to 66 bytes");
        if (packed[0] & 0x80) == 0 {
            saw_even = true;
        } else {
            saw_odd = true;
        }
        assert_eq!(packed[0] & 0x7E, 0, "reserved bits 521..526 MUST be 0");
        assert_eq!(P521Point::from_packed66_strict(&packed), Some(p));
        // Flipping any single reserved bit (bits 1..=6 of byte 0) MUST fail strict decode!
        for bit in 1..=6u8 {
            let mut bad = packed;
            bad[0] |= 1u8 << bit;
            assert!(
                P521Point::from_packed66_strict(&bad).is_none(),
                "packed66 decoder MUST reject nonzero reserved bit {}",
                bit
            );
        }
    }
    assert!(saw_even && saw_odd, "must exercise both even-y and odd-y packed66 points");
    assert!(P521Point::IDENTITY.to_packed66().is_none());

    // 2. 7-spare-bit scalar malleability trap: `s + k * P521_N` fits in 66 bytes for ALL
    //    `k in 1..=127` and MUST be rejected by strict scalar decoding & Schnorr verification!
    let mut signer = P521SchnorrSigner::random(&mut rng);
    let pk = signer.public_key_bytes();
    let msg = rand32(&mut rng);
    let sig = signer.sign_digest(&mut rng, &msg);
    assert_eq!(pk.len(), 66);
    assert_eq!(sig.len(), 132);
    assert!(P521SchnorrSigner::verify_digest(&pk, &msg, &sig));

    let s_orig: [u8; 66] = sig[66..132].try_into().unwrap();
    let mut cur = s_orig;
    for k in 1..=127u32 {
        cur = add_be66(&cur, &P521_N_BE)
            .expect("s + k * P521_N MUST fit in 66 bytes for all 1 <= k <= 127");
        if matches!(k, 1 | 2 | 7 | 64 | 127) {
            assert!(
                P521Scalar::from_be_bytes_strict_slice(&cur).is_none(),
                "strict P521Scalar decoder MUST reject malleable s + {}*n",
                k
            );
            let mut bad_sig = sig.clone();
            bad_sig[66..132].copy_from_slice(&cur);
            assert!(
                !P521SchnorrSigner::verify_digest(&pk, &msg, &bad_sig),
                "P521SchnorrSigner MUST reject malleable signature scalar s + {}*n",
                k
            );
        }
    }

    // 3. Parity-free packed66 P-521 adaptors across even & odd y (zero x-only parity flips!)
    let mut saw_adaptor_even = false;
    let mut saw_adaptor_odd = false;
    for _ in 0..32 {
        let d = P521Scalar::random(&mut rng);
        let t = P521Scalar::random(&mut rng);
        let t_pt = P521Point::GENERATOR.smul(t);
        let m = rand32(&mut rng);
        let (ps, pk_packed) = p521_packed_adaptor_pre_sign(&mut rng, d, t_pt, &m).unwrap();
        if (pk_packed[0] & 0x80) == 0 {
            saw_adaptor_even = true;
        } else {
            saw_adaptor_odd = true;
        }
        assert!(p521_packed_adaptor_verify_pre_sig(&pk_packed, t_pt, &m, &ps));
        let completed = p521_packed_adaptor_complete(&ps, t);
        assert!(p521_packed_adaptor_verify(&pk_packed, &m, &completed));
        assert_eq!(p521_packed_adaptor_extract(&ps, &completed), Some(t));
        // Malleable `s + n` on completed adaptor sig MUST be rejected
        let s_ad: [u8; 66] = completed[66..132].try_into().unwrap();
        let s_ad_plus_n = add_be66(&s_ad, &P521_N_BE).unwrap();
        let mut bad_completed = completed;
        bad_completed[66..132].copy_from_slice(&s_ad_plus_n);
        assert!(!p521_packed_adaptor_verify(&pk_packed, &m, &bad_completed));
        assert!(p521_packed_adaptor_extract(&ps, &bad_completed).is_none());
    }
    assert!(saw_adaptor_even && saw_adaptor_odd);

    // 4. `framed_xof_sha256` length-prefix injectivity & output-length disjointness
    let q_ab_c = framed_xof_sha256("BarkShield/v1", 66, "test/tag", &[b"ab", b"c"]);
    let q_a_bc = framed_xof_sha256("BarkShield/v1", 66, "test/tag", &[b"a", b"bc"]);
    assert_ne!(q_ab_c, q_a_bc, "U64_BE framing MUST prevent boundary ambiguity");
    let q_32 = framed_xof_sha256("BarkShield/v1", 32, "test/tag", &[b"payload"]);
    let q_66 = framed_xof_sha256("BarkShield/v1", 66, "test/tag", &[b"payload"]);
    let q_98 = framed_xof_sha256("BarkShield/v1", 98, "test/tag", &[b"payload"]);
    assert_ne!(&q_32[..], &q_66[..32], "32 B XOF output MUST NOT be a prefix of 66 B output");
    assert_ne!(&q_66[..], &q_98[..66], "66 B XOF output MUST NOT be a prefix of 98 B output");
}

/// Regression test #24: `bark` `v0.9.3+` (`02ccef15`) privacy & cosigner alignment:
/// 1. `BarkWalletPrivacyGuard::shield_mode_forbids_static_interactive_mailbox_id` (`6b9cbb35`, MR `!2978`)
/// 2. `BarkWalletPrivacyGuard::shield_mode_forbids_daemon_recovery_catchup` (`ae68a655`/`b4d3165e`, MR `!2986`)
/// 3. SNOT `cosignerd` v0.4.0 global cosigner compatibility (`aggregate_tree_cosigners_with_global` &
///    `verify_global_cosigners_present`) across a real 5-party BIP-327 Taproot multi-level radix-4 tree.
#[test]
fn test_audit_24_bark_093_interactive_mailbox_daemon_recovery_and_snot_cosigners() {
    use ark_shield_core::session::bark_adapter::BarkWalletPrivacyGuard;
    use ark_shield_core::wallet_policy::WalletInventory;
    use ark_shield_core::ws_ark::{
        aggregate_tree_cosigners_with_global, proposal_digest, verify_global_cosigners_present,
        RoundProposal, SignedVtxoTree,
    };
    use bitcoin::opcodes::all::{OP_CHECKSIG, OP_CLTV, OP_DROP};
    use bitcoin::script::Builder as ScriptBuilder;
    use bitcoin::secp256k1::schnorr;
    use bitcoin::taproot::TaprootBuilder;
    use bitcoin::{Sequence, Transaction, TxIn};

    let mut rng = StdRng::seed_from_u64(0xB093_02CC);

    // 1. Static interactive `SubmitPaymentRequest.unblinded_mailbox_id` guard (MR !2978)
    //    `bark 02ccef15` uses 33-byte compressed secp256k1 `MailboxIdentifier(PublicKey)`.
    let static_mb_pt = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let static_mb = static_mb_pt.to_compressed_bytes();
    let static_mb_neg = static_mb_pt.neg().to_compressed_bytes();
    let eph_mb = Point::GENERATOR.smul(Scalar::random(&mut rng)).to_compressed_bytes();
    let eph_mb2 = Point::GENERATOR.smul(Scalar::random(&mut rng)).to_compressed_bytes();
    let mut guard_on = BarkWalletPrivacyGuard::new(WalletInventory::new());
    assert!(guard_on
        .shield_mode_forbids_static_interactive_mailbox_id(&static_mb, None)
        .is_ok());
    assert!(guard_on
        .shield_mode_forbids_static_interactive_mailbox_id(&static_mb, Some(&eph_mb))
        .is_ok());
    // Reusing a previously-used ephemeral mailbox ID (or its negation) MUST fail!
    assert!(guard_on
        .shield_mode_forbids_static_interactive_mailbox_id(&static_mb, Some(&eph_mb))
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_static_interactive_mailbox_id(&static_mb, Some(&static_mb))
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_static_interactive_mailbox_id(&static_mb, Some(&static_mb_neg))
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_static_interactive_mailbox_id(&static_mb, Some(&[0u8; 33]))
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_static_interactive_mailbox_id(&static_mb, Some(&eph_mb2))
        .is_ok());
    let mut guard_off = BarkWalletPrivacyGuard::new(WalletInventory::new()).with_shield_mode(false);
    assert!(guard_off
        .shield_mode_forbids_static_interactive_mailbox_id(&static_mb, Some(&static_mb))
        .is_ok());

    // 2. Daemon auto-driven recovery catchup gate (MR !2986)
    assert!(guard_on.shield_mode_forbids_daemon_recovery_catchup(false).is_ok());
    assert!(guard_on.shield_mode_forbids_daemon_recovery_catchup(true).is_err());
    assert!(guard_off.shield_mode_forbids_daemon_recovery_catchup(true).is_ok());

    // 3. SNOT `cosignerd` v0.4.0 global cosigner aggregation & validation
    let asp_sk = Scalar::random(&mut rng);
    let asp_pk = Point::GENERATOR.smul(asp_sk);
    let in1_sk = Scalar::random(&mut rng);
    let in1_pk = Point::GENERATOR.smul(in1_sk);
    let in2_sk = Scalar::random(&mut rng);
    let in2_pk = Point::GENERATOR.smul(in2_sk);
    let g1_sk = Scalar::random(&mut rng);
    let g1_pk = Point::GENERATOR.smul(g1_sk);
    let g2_sk = Scalar::random(&mut rng);
    let g2_pk = Point::GENERATOR.smul(g2_sk);

    // Reject identity, duplicates, and opposite-parity negations across ASP, inputs, and global cosigners
    assert!(aggregate_tree_cosigners_with_global(Point::IDENTITY, &[in1_pk], &[g1_pk]).is_err());
    assert!(aggregate_tree_cosigners_with_global(asp_pk, &[in1_pk], &[Point::IDENTITY]).is_err());
    assert!(aggregate_tree_cosigners_with_global(asp_pk, &[in1_pk], &[asp_pk]).is_err());
    assert!(aggregate_tree_cosigners_with_global(asp_pk, &[in1_pk], &[asp_pk.neg()]).is_err());
    assert!(aggregate_tree_cosigners_with_global(asp_pk, &[in1_pk], &[in1_pk]).is_err());
    assert!(aggregate_tree_cosigners_with_global(asp_pk, &[in1_pk], &[in1_pk.neg()]).is_err());
    assert!(aggregate_tree_cosigners_with_global(asp_pk, &[in1_pk], &[g1_pk, g1_pk]).is_err());
    assert!(aggregate_tree_cosigners_with_global(asp_pk, &[in1_pk], &[g1_pk, g1_pk.neg()]).is_err());

    // Build a real 5-party Taproot key (ASP + 2 Phase-1 input cosigners + 2 SNOT global cosigners)
    let input_pks = [in1_pk, in2_pk];
    let global_pks = [g1_pk, g2_pk];
    let cosigner_ctx =
        aggregate_tree_cosigners_with_global(asp_pk, &input_pks, &global_pks).unwrap();
    assert_eq!(cosigner_ctx.keys.len(), 5);

    let secp = Secp256k1::new();
    let expiry_height = 900_000u32;
    let vtxo_exit_delta = 12u16;
    let (asp_xonly, _) = asp_pk.to_xonly_with_parity().unwrap();
    let asp_xonly_pk = XOnlyPublicKey::from_slice(&asp_xonly).unwrap();
    let internal_xonly = XOnlyPublicKey::from_slice(&cosigner_ctx.agg_xonly).unwrap();
    let expiry_leaf = ScriptBuilder::new()
        .push_int(expiry_height as i64)
        .push_opcode(OP_CLTV)
        .push_opcode(OP_DROP)
        .push_x_only_key(&asp_xonly_pk)
        .push_opcode(OP_CHECKSIG)
        .into_script();
    let batch_taproot = TaprootBuilder::new()
        .add_leaf(0, expiry_leaf)
        .unwrap()
        .finalize(&secp, internal_xonly)
        .unwrap();
    let batch_tap_tweak =
        Scalar::from_be_bytes_strict(&batch_taproot.tap_tweak().to_byte_array()).unwrap();
    let tweaked_ctx = cosigner_ctx.apply_tweak(batch_tap_tweak, true).unwrap();
    let q_x = tweaked_ctx.agg_xonly;
    let g_eff = tweaked_ctx.effective_key_sign();

    let outputs: Vec<AnonOutputSpec> = (0..5)
        .map(|i| {
            let opk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            AnonOutputSpec {
                output_pubkey: opk,
                amount_sat: 10_000 + i * 1_000,
                ephemeral_pk: test_det_eph(opk),
            }
        })
        .collect();
    let total_sat: u64 = outputs.iter().map(|o| o.amount_sat).sum();
    let batch_txout = TxOut {
        value: Amount::from_sat(total_sat),
        script_pubkey: ScriptBuf::new_p2tr_tweaked(batch_taproot.output_key()),
    };
    let mut round_outputs = vec![batch_txout.clone()];
    for _ in 0..input_pks.len() {
        round_outputs.push(TxOut {
            value: Amount::from_sat(P2TR_DUST_SAT),
            script_pubkey: ScriptBuf::new_p2tr(&secp, asp_xonly_pk, None),
        });
    }
    let tx_round = Transaction {
        version: bitcoin::transaction::Version(3),
        lock_time: bitcoin::absolute::LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0),
            script_sig: ScriptBuf::new(),
            sequence: Sequence::MAX,
            witness: Witness::new(),
        }],
        output: round_outputs,
    };
    let round_txid = tx_round.compute_txid();
    let mut connector_outpoints = HashMap::new();
    for i in 0..input_pks.len() {
        connector_outpoints.insert(rand32(&mut rng), OutPoint::new(round_txid, (i + 1) as u32));
    }

    let vtxo_tree = build_radix4_vtxo_tree(
        OutPoint::new(round_txid, 0),
        batch_txout.clone(),
        batch_txout.script_pubkey.clone(),
        asp_pk,
        vtxo_exit_delta,
        &outputs,
    )
    .unwrap();
    assert!(vtxo_tree.nodes.len() >= 2, "5 outputs must form a multi-node radix-4 tree");

    // Sign every internal node across all 5 parties (ASP + 2 inputs + 2 SNOT global cosigners)
    let signers = [
        (asp_sk, asp_pk),
        (in1_sk, in1_pk),
        (in2_sk, in2_pk),
        (g1_sk, g1_pk),
        (g2_sk, g2_pk),
    ];
    let mut signed_nodes = vtxo_tree.nodes.clone();
    let mut node_sigs = Vec::with_capacity(signed_nodes.len());
    for node in &mut signed_nodes {
        let mut secs = Vec::with_capacity(signers.len());
        let mut pubs = Vec::with_capacity(signers.len());
        for &(sk, pk) in &signers {
            let (sec, pub_n) =
                MuSig2SecNonce::generate_hedged(&mut rng, sk, pk, Some(&q_x), Some(&node.sighash));
            secs.push(sec);
            pubs.push(pub_n);
        }
        let agg_nonce = MuSig2PubNonce::aggregate_bip327(&pubs);
        let (b_coef, r_eff) = musig2_effective_nonce(&agg_nonce, &q_x, &node.sighash);
        let (r_x, r_even) = r_eff.to_xonly_with_parity().unwrap();
        let b_r = Parity::from_is_even(r_even);
        let e = bip340_challenge(&r_x, &q_x, &node.sighash);

        let mut s_agg = e.mul(tweaked_ctx.effective_tweak());
        for (sec, &(sk, pk)) in secs.into_iter().zip(signers.iter()) {
            let a_i = tweaked_ctx.coeff_for(pk).unwrap();
            let k_eff = sec.consume_effective(b_coef);
            let partial = b_r.apply_scalar(k_eff).add(e.mul(g_eff.mul(a_i).mul(sk)));
            s_agg = s_agg.add(partial);
        }
        let mut sig_bytes = [0u8; 64];
        sig_bytes[..32].copy_from_slice(&r_x);
        sig_bytes[32..].copy_from_slice(&s_agg.to_be_bytes());
        assert!(verify_bip340_with_libsecp256k1(&q_x, &node.sighash, &schnorr::Signature::from_slice(&sig_bytes).unwrap()));
        let sig = schnorr::Signature::from_slice(&sig_bytes).unwrap();
        node.tx.input[0].witness.push(sig.as_ref());
        node_sigs.push(sig);
    }

    let mut receipt_signer = Bip340SchnorrSigner::random(&mut rng);
    let prop_d = proposal_digest(
        93,
        0,
        round_txid,
        vtxo_tree.root_tx.compute_txid(),
        &outputs,
    );
    let proposal = RoundProposal {
        round_id: 93,
        attempt_seq: 0,
        tx_round,
        vtxo_tree: vtxo_tree.clone(),
        vtxo_tree_root_tx: vtxo_tree.root_tx.clone(),
        vtxo_tree_root_sighash: vtxo_tree.root_sighash,
        batch_tap_tweak,
        cosigner_ctx,
        outputs,
        connector_outpoints,
        asp_sig: receipt_signer.sign_digest(&mut rng, &prop_d),
    };
    let signed_tree = SignedVtxoTree {
        round_id: 93,
        attempt_seq: 0,
        vtxo_tree_root_sig: node_sigs[0],
        vtxo_tree_root_xonly: q_x,
        vtxo_tree_root_sighash: vtxo_tree.root_sighash,
        node_sigs,
        signed_nodes,
    };

    verify_proposal_and_signed_tree::<Bip340SchnorrSigner>(
        &receipt_signer.public_key_bytes(),
        asp_pk,
        vtxo_exit_delta,
        expiry_height,
        Some(in1_pk),
        &proposal,
        &signed_tree,
    )
    .unwrap();
    verify_global_cosigners_present(&proposal, &global_pks).unwrap();

    // Missing / negated / identity expected global cosigner MUST be rejected!
    let extra_g_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    assert!(verify_global_cosigners_present(&proposal, &[g1_pk, g2_pk, extra_g_pk]).is_err());
    assert!(verify_global_cosigners_present(&proposal, &[g1_pk, g2_pk.neg()]).is_err());
    assert!(verify_global_cosigners_present(&proposal, &[g1_pk, Point::IDENTITY]).is_err());
    assert!(verify_global_cosigners_present(&proposal, &[g1_pk, g1_pk]).is_err());
}

#[test]
fn stealth_address_bshield1_ecdh_roundtrip_and_libsecp256k1_sign() {
    use ark_shield_core::wallet_policy::{StealthAddress, StealthKeypair, StealthOutput};
    use bitcoin::secp256k1::{Keypair, Message, SecretKey};

    let mut rng = StdRng::seed_from_u64(0x57EA_1740_BEEF_2026);
    let recip = StealthKeypair::<Secp256k1Group>::generate(&mut rng);
    let other = StealthKeypair::<Secp256k1Group>::generate(&mut rng);

    let encoded = recip.address.encode();
    assert!(encoded.starts_with("bshield1:"));
    let parsed = StealthAddress::<Secp256k1Group>::parse(&encoded).unwrap();
    assert_eq!(parsed, recip.address);

    // Malformed / non-canonical / identity address rejections
    assert!(StealthAddress::<Secp256k1Group>::parse("ark1pfoo").is_err());
    assert!(StealthAddress::<Secp256k1Group>::parse("bshield1:02aa:02bb:02cc").is_err());
    assert!(StealthAddress::<Secp256k1Group>::parse("bshield1:02aa:02bb").is_err());
    assert!(StealthAddress::<Secp256k1Group>::parse(&encoded.to_uppercase()).is_err());
    assert!(StealthAddress::<Secp256k1Group>::parse(&format!(" {encoded}")).is_err());
    assert!(StealthAddress::<Secp256k1Group>::parse(&format!("{encoded}\n")).is_err());
    assert!(StealthAddress::<Secp256k1Group>::new(Point::IDENTITY, recip.address.spend_pk()).is_err());

    // Two payments to the SAME bshield1: address yield strictly distinct one-time outputs
    let out1 = StealthOutput::<Secp256k1Group>::derive(&mut rng, &parsed, 0).unwrap();
    let out2 = StealthOutput::<Secp256k1Group>::derive(&mut rng, &parsed, 0).unwrap();
    assert_ne!(out1.output_pk, out2.output_pk);
    assert_ne!(out1.ephemeral_pk, out2.ephemeral_pk);

    // View-only key detects both outputs without holding spend_sk; wrong wallet/idx sees None
    let vk = recip.view_key();
    assert!(vk.detect(&out1, 0).is_some());
    assert!(vk.detect(&out2, 0).is_some());
    assert!(vk.detect(&out1, 1).is_none());
    assert!(other.view_key().detect(&out1, 0).is_none());
    assert!(other.scan(&out1, 0).is_none());

    // Tampered ephemeral key or identity point fails detection
    let bad_out = StealthOutput {
        ephemeral_pk: out2.ephemeral_pk,
        output_pk: out1.output_pk,
    };
    assert!(vk.detect(&bad_out, 0).is_none());
    assert!(vk
        .detect(
            &StealthOutput {
                ephemeral_pk: Point::IDENTITY,
                output_pk: out1.output_pk,
            },
            0,
        )
        .is_none());

    // Recovered spend key matches out1.output_pk and signs a real libsecp256k1 BIP-340 signature
    let recovered_sk = recip.scan(&out1, 0).unwrap();
    assert_eq!(Point::GENERATOR.smul(recovered_sk), out1.output_pk);
    let secp = Secp256k1::new();
    let sk_bytes = recovered_sk.to_be_bytes_vec();
    let secp_sk = SecretKey::from_slice(&sk_bytes).unwrap();
    let kp = Keypair::from_secret_key(&secp, &secp_sk);
    let msg = Message::from_digest([0x42u8; 32]);
    let sig = secp.sign_schnorr_no_aux_rand(&msg, &kp);
    let (xonly, _) = kp.x_only_public_key();
    secp.verify_schnorr(&sig, &msg, &xonly).unwrap();

    // Generic crypto-agility: NIST P-521 compiles & executes identically over the same trait
    let p521_recip = StealthKeypair::<P521Group>::generate(&mut rng);
    let p521_encoded = p521_recip.address.encode();
    let p521_parsed = StealthAddress::<P521Group>::parse(&p521_encoded).unwrap();
    let p521_out = StealthOutput::<P521Group>::derive(&mut rng, &p521_parsed, 0).unwrap();
    let p521_rec_sk = p521_recip.scan(&p521_out, 0).unwrap();
    assert_eq!(P521Point::GENERATOR.smul(p521_rec_sk), p521_out.output_pk);
    assert!(p521_recip.scan(&p521_out, 1).is_none());
}

#[test]
fn arbitrary_blinded_send_mod500_complement_and_phase2_burn_policy() {
    use ark_shield_core::wallet_policy::{
        count_mod500_complement_pairs, plan_arbitrary_blinded_send, ArbitrarySendPolicyCore,
    };

    // 6,123 sat from 10,000 Clean: exact mode exposes 1 mod-500 pair (623 + 377 = 1000)
    let exact = plan_arbitrary_blinded_send(
        10_000,
        6_123,
        16,
        ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
    )
    .unwrap();
    let mut exact_leaves = exact.recip_clean.clone();
    exact_leaves.extend(exact.recip_quarantined);
    exact_leaves.extend(&exact.change_clean);
    exact_leaves.extend(exact.change_quarantined);
    assert_eq!(exact_leaves.iter().sum::<u64>(), 10_000);
    assert_eq!(count_mod500_complement_pairs(&exact_leaves), 1);

    // Phase2UnredeemedBurn eliminates sender odd leaf & drops mod-500 pairs to 0
    let burn = plan_arbitrary_blinded_send(
        10_000,
        6_123,
        16,
        ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
    )
    .unwrap();
    assert!(burn.change_quarantined.is_none());
    assert_eq!(burn.phase2_unredeemed_burn_sat, 377);
    let mut burn_leaves = burn.recip_clean.clone();
    burn_leaves.extend(burn.recip_quarantined);
    burn_leaves.extend(&burn.change_clean);
    assert_eq!(burn_leaves.iter().sum::<u64>() + burn.phase2_unredeemed_burn_sat, 10_000);
    assert_eq!(count_mod500_complement_pairs(&burn_leaves), 0);

    // Phase-1 fee burn anti-pattern check: (10,000 - 377) % 500 == 623 % 500 == 123
    assert_eq!((10_000u64 - 377) % 500, 623 % 500);

    // 9,800 sat from 10,500 Clean: 800 + 700 = 1500 ≡ 0 (mod 500)
    let p9800 = plan_arbitrary_blinded_send(
        10_500,
        9_800,
        16,
        ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
    )
    .unwrap();
    assert_eq!(p9800.recip_quarantined, Some(800));
    assert_eq!(p9800.change_quarantined, Some(700));
    assert_eq!(p9800.phase2_unredeemed_burn_sat, 0);
}

#[test]
fn pr1_bark_v093_board_mailbox_and_refresh_manager_guards() {
    use ark_shield_core::session::bark_adapter::BarkWalletPrivacyGuard;
    use ark_shield_core::wallet_policy::WalletInventory;

    let mut rng = StdRng::seed_from_u64(0xB0A2_D033_2026);
    let static_pt = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let static_mb = static_pt.to_compressed_bytes();
    let static_mb_neg = static_pt.neg().to_compressed_bytes();
    let eph_mb = Point::GENERATOR.smul(Scalar::random(&mut rng)).to_compressed_bytes();
    let eph_mb_neg = Point::from_compressed_bytes(&eph_mb).unwrap().neg().to_compressed_bytes();
    let zero_mb = [0x00u8; 33];

    let mut guard_on = BarkWalletPrivacyGuard::new(WalletInventory::new()).with_shield_mode(true);
    assert!(guard_on
        .shield_mode_forbids_static_board_mailbox_id(&static_mb, &static_mb)
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_static_board_mailbox_id(&static_mb, &static_mb_neg)
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_static_board_mailbox_id(&static_mb, &zero_mb)
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_static_board_mailbox_id(&static_mb, &eph_mb)
        .is_ok());
    // Reusing an ephemeral board mailbox (or its negation) MUST fail!
    assert!(guard_on
        .shield_mode_forbids_static_board_mailbox_id(&static_mb, &eph_mb)
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_static_board_mailbox_id(&static_mb, &eph_mb_neg)
        .is_err());

    assert!(guard_on
        .shield_mode_forbids_auto_delegated_refresh(false)
        .is_err());
    assert!(guard_on
        .shield_mode_forbids_auto_delegated_refresh(true)
        .is_ok());

    let mut guard_off = BarkWalletPrivacyGuard::new(WalletInventory::new()).with_shield_mode(false);
    assert!(guard_off
        .shield_mode_forbids_static_board_mailbox_id(&static_mb, &static_mb)
        .is_ok());
    assert!(guard_off
        .shield_mode_forbids_auto_delegated_refresh(false)
        .is_ok());
}

#[test]
fn crit3_ephemeral_pk_committed_in_receipt_proposal_and_global_cosigners() {
    use ark_shield_core::ws_ark::{
        proposal_digest, verify_global_cosigners_present, EquivocationFraudProof,
    };

    let mut rng = StdRng::seed_from_u64(0xE94E_C047_2026);
    let asp_sec = Scalar::random(&mut rng);
    let global_sk = Scalar::random(&mut rng);
    let global_pk = Point::GENERATOR.smul(global_sk);
    let signer = Bip340SchnorrSigner::random(&mut rng);
    let asp_pk_bytes = signer.public_key_bytes();

    // Global cosigner validation: reject identity & ASP collision
    let bad_s1 = Bip340SchnorrSigner::random(&mut rng);
    let bad_coord = WsArkCoordinator::<Secp256k1Group, Bip340SchnorrSigner>::new(
        &mut rng, 900, 0, 1, 1_000, 900_000, 1, LockMode::PtlcAdaptor, asp_sec,
        bad_s1, HashSet::new(),
    );
    let asp_l1 = bad_coord.asp_l1_pk;
    assert!(bad_coord.with_global_cosign_pubkeys(vec![Point::IDENTITY]).is_err());
    let bad_s2 = Bip340SchnorrSigner::random(&mut rng);
    let bad_coord2 = WsArkCoordinator::<Secp256k1Group, Bip340SchnorrSigner>::new(
        &mut rng, 901, 0, 1, 1_000, 900_000, 1, LockMode::PtlcAdaptor, asp_sec,
        bad_s2, HashSet::new(),
    );
    assert!(bad_coord2.with_global_cosign_pubkeys(vec![asp_l1]).is_err());

    let mut coord = WsArkCoordinator::<Secp256k1Group, Bip340SchnorrSigner>::new(
        &mut rng, 902, 0, 1, 1_000, 900_000, 2, LockMode::PtlcAdaptor, asp_sec, signer,
        HashSet::new(),
    )
    .with_global_cosign_pubkeys(vec![global_pk])
    .unwrap();
    let val_pp = coord.params.kvac_params.clone();
    let p1_ctx = coord.phase1_context();

    let mut creds = Vec::new();
    for i in 0..2u8 {
        let vid = [0x90 + i; 32];
        let prev = OutPoint::new(Txid::from_byte_array([0xA0 + i; 32]), 0);
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_sk = Scalar::random(&mut rng);
        let c_pk = Point::GENERATOR.smul(c_sk);
        let ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng, Scalar::from_u64(49_000), ser, true, &p1_ctx,
        );
        let ad_reqs = Vec::new();
        let own_msg = input_attestation_digest(
            &coord.params.digest(), &vid, prev, 50_000, 144, 0, c_pk, &vreq, &ad_reqs,
        );
        let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);
        let (resp, _) = coord.register_input(
            &mut rng,
            Phase1InputRegistration {
                vtxo_id: vid, prev_outpoint: prev, amount_sat: 50_000,
                input_exit_delta: 144, remaining_blocks: 0, owner_pk: o_pk,
                cosigner_pk: c_pk, ownership_sig: own_sig, value_cred_req: vreq.clone(),
                anti_dos_reqs: ad_reqs,
            },
        ).unwrap();
        creds.push(user_verify_and_unblind(&coord.gens, &val_pp, &vreq, &resp, &vst, &p1_ctx).unwrap());
    }

    // Tor-exit mutating ephemeral_pk MUST fail OutBind/v3 verification!
    let out0 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let eph0 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let tampered_eph = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let ctx0 = coord.phase2_context_for_output(out0, eph0);
    let (r0, _) = prove_value_reissue_compact(
        &mut rng, &coord.gens, &val_pp, std::slice::from_ref(&creds[0]), &[], 49_000, 0, &ctx0,
    ).unwrap();
    assert!(coord.register_anonymous_output(&mut rng, &r0, out0, tampered_eph).is_err());

    let (rcpt0, _) = coord.register_anonymous_output(&mut rng, &r0, out0, eph0).unwrap();
    assert!(rcpt0.verify::<Bip340SchnorrSigner>(&asp_pk_bytes));

    // Reusing eph0 (or -eph0) for another output in the same round MUST fail!
    let out1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let ctx1_dup = coord.phase2_context_for_output(out1, eph0);
    let (r1_dup, _) = prove_value_reissue_compact(
        &mut rng, &coord.gens, &val_pp, std::slice::from_ref(&creds[1]), &[], 49_000, 0, &ctx1_dup,
    ).unwrap();
    assert!(coord.register_anonymous_output(&mut rng, &r1_dup, out1, eph0).is_err());
    let ctx1_neg = coord.phase2_context_for_output(out1, eph0.neg());
    let (r1_neg, _) = prove_value_reissue_compact(
        &mut rng, &coord.gens, &val_pp, std::slice::from_ref(&creds[1]), &[], 49_000, 0, &ctx1_neg,
    ).unwrap();
    assert!(coord.register_anonymous_output(&mut rng, &r1_neg, out1, eph0.neg()).is_err());

    let eph1 = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let ctx1 = coord.phase2_context_for_output(out1, eph1);
    let (r1, _) = prove_value_reissue_compact(
        &mut rng, &coord.gens, &val_pp, std::slice::from_ref(&creds[1]), &[], 49_000, 0, &ctx1,
    ).unwrap();
    coord.register_anonymous_output(&mut rng, &r1, out1, eph1).unwrap();

    // Proposal MUST include global_pk in its cosigner_ctx!
    let proposal = coord.build_proposal(&mut rng).unwrap();
    assert!(verify_global_cosigners_present(&proposal, &[global_pk]).is_ok());

    // Malicious ASP mutating ONLY ephemeral_pk in proposal MUST be convicted by EquivocationFraudProof!
    let mut bad_outputs = proposal.outputs.clone();
    bad_outputs[0].ephemeral_pk = tampered_eph;
    let bad_pd = proposal_digest(
        proposal.round_id,
        proposal.attempt_seq,
        proposal.tx_round.compute_txid(),
        proposal.vtxo_tree.root_tx.compute_txid(),
        &bad_outputs,
    );
    let bad_sig = coord.receipt_signer.sign_digest(&mut rng, &bad_pd);
    let fraud = EquivocationFraudProof {
        receipt: rcpt0,
        proposal_round_id: proposal.round_id,
        proposal_attempt_seq: proposal.attempt_seq,
        proposal_tx_round_txid: proposal.tx_round.compute_txid(),
        proposal_vtxo_tree_root_txid: proposal.vtxo_tree.root_tx.compute_txid(),
        proposal_outputs: bad_outputs,
        proposal_asp_sig: bad_sig,
    };
    assert!(fraud.verify::<Bip340SchnorrSigner>(&asp_pk_bytes));
}

fn assert_e1_tilde_inflation_exploit_rejected<G: PrimeGroup>() {
    let mut rng = StdRng::seed_from_u64(0xE1_71_1D_E5_A7_7A_C0_01);
    let gens = KvacGens::<G>::standard();
    let sk = IssuerSecretKey::<G>::random(&mut rng);
    let pp = sk.public_params(&gens);
    let ctx = b"audit-r-iss-elgamal-rerandomization";

    // Craft a valid BlindIssueRequest while retaining ElGamal randomness `(r1, r2)`.
    let k = G::Scalar::random(&mut rng);
    let user_pk = G::Point::GENERATOR.smul(k);
    let m1 = G::Scalar::from_u64(100_000);
    let m2 = G::Scalar::random(&mut rng);
    let r1 = G::Scalar::random(&mut rng);
    let r2 = G::Scalar::random(&mut rng);
    let ct1 = ElGamalCt::<G>::encrypt(user_pk, m1, r1);
    let ct2 = ElGamalCt::<G>::encrypt(user_pk, m2, r2);

    let wk = G::Scalar::random(&mut rng);
    let wm1 = G::Scalar::random(&mut rng);
    let wm2 = G::Scalar::random(&mut rng);
    let wr1 = G::Scalar::random(&mut rng);
    let wr2 = G::Scalar::random(&mut rng);
    let a_pk = G::Point::GENERATOR.smul(wk);
    let a_11 = G::Point::GENERATOR.smul(wr1);
    let a_12 = G::Point::GENERATOR.smul(wm1).add(user_pk.smul(wr1));
    let a_21 = G::Point::GENERATOR.smul(wr2);
    let a_22 = G::Point::GENERATOR.smul(wm2).add(user_pk.smul(wr2));

    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (ctx.len() as u32).to_be_bytes();
    let rev_bytes = vec![0u8; G::Scalar::BYTE_LEN];
    let challenge = G::Scalar::hash_to_scalar(
        "BarkShield/KVAC/BlindReq/v2",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            ctx,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &[0u8],
            &rev_bytes,
            &user_pk.to_compressed_vec(),
            &ct1.c1.to_compressed_vec(),
            &ct1.c2.to_compressed_vec(),
            &ct2.c1.to_compressed_vec(),
            &ct2.c2.to_compressed_vec(),
            &a_pk.to_compressed_vec(),
            &a_11.to_compressed_vec(),
            &a_12.to_compressed_vec(),
            &a_21.to_compressed_vec(),
            &a_22.to_compressed_vec(),
        ],
    );
    let req = BlindIssueRequest {
        user_pk,
        ct1,
        ct2,
        revealed_m1: None,
        challenge,
        resp_k: wk.add(challenge.mul(k)),
        resp_m1: wm1.add(challenge.mul(m1)),
        resp_m2: wm2.add(challenge.mul(m2)),
        resp_r1: wr1.add(challenge.mul(r1)),
        resp_r2: wr2.add(challenge.mul(r2)),
    };
    let user_state = BlindIssueUserState { k, m1, m2 };

    // Honest issuer issues twice on the same request; `r_iss` must randomize e1_tilde/e2_tilde/s_r_iss.
    let resp = issuer_blind_issue(&mut rng, &gens, &sk, &req, ctx).expect("issue 1");
    let resp2 = issuer_blind_issue(&mut rng, &gens, &sk, &req, ctx).expect("issue 2");
    assert_ne!(resp.e1_tilde, resp2.e1_tilde, "e1_tilde must be rerandomized by fresh r_iss");
    assert_ne!(resp.e2_tilde, resp2.e2_tilde, "e2_tilde must be rerandomized by fresh r_iss");
    assert_ne!(resp.s_r_iss, resp2.s_r_iss, "s_r_iss must be fresh per issuance");

    // Tampering s_r_iss must fail user_verify_and_unblind.
    let mut bad_resp = resp.clone();
    bad_resp.s_r_iss = bad_resp.s_r_iss.add(G::Scalar::ONE);
    assert!(
        user_verify_and_unblind(&gens, &pp, &req, &bad_resp, &user_state, ctx).is_err(),
        "tampered s_r_iss must be rejected"
    );

    // Honest unblinding still succeeds identically because r_iss*(k*G) - k*(r_iss*G) = 0.
    let cred = user_verify_and_unblind(&gens, &pp, &req, &resp, &user_state, ctx)
        .expect("honest unblind must succeed");
    let (honest_pres, _) =
        build_show_presentation(&mut rng, &gens, &pp, &cred, false, None, ctx);
    assert!(verify_show_presentation(&gens, &sk, &honest_pres, ctx));

    // Attempt the old unlimited value-inflation exploit:
    //   lambda = (target_m1 - m1) * r1^{-1}  (inflate 100k sats -> 10 BTC)
    //   forged_m2 = m2 + lambda * r2
    //   forged_u_prime = u_prime + lambda * e1_tilde
    let target_m1 = G::Scalar::from_u64(1_000_000_000);
    for lambda in [
        target_m1.sub(m1).mul(r1.inv().expect("r1 invertible")),
        G::Scalar::ONE,
    ] {
        let forged_cred = Credential {
            m1: m1.add(lambda.mul(r1)),
            m2: m2.add(lambda.mul(r2)),
            u: cred.u,
            u_prime: cred.u_prime.add(resp.e1_tilde.smul(lambda)),
        };
        let (forged_pres, _) =
            build_show_presentation(&mut rng, &gens, &pp, &forged_cred, false, None, ctx);
        assert!(
            !verify_show_presentation(&gens, &sk, &forged_pres, ctx),
            "SECURITY FAILURE: e1_tilde inflation forgery accepted!"
        );
        if forged_cred.m1 == target_m1 {
            let reissue_ctx = b"audit-r-iss-reissue";
            let (forged_reissue, _) = prove_value_reissue_compact(
                &mut rng,
                &gens,
                &pp,
                &[forged_cred],
                &[],
                1_000_000_000,
                0,
                reissue_ctx,
            )
            .expect("prover builds self-consistent reissue proof for forged cred");
            assert!(
                verify_value_reissue(&gens, &sk, &forged_reissue, reissue_ctx).is_err(),
                "SECURITY FAILURE: verify_value_reissue accepted e1_tilde inflated credential!"
            );
        }
    }
}

#[test]
fn critical_r_iss_elgamal_rerandomization_blocks_e1_tilde_inflation() {
    assert_e1_tilde_inflation_exploit_rejected::<Secp256k1Group>();
    assert_e1_tilde_inflation_exploit_rejected::<P521Group>();
}
