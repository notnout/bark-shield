//! Dedicated Red-Team Exploit-Regression Suite verifying ALL Pass-1 and Pass-2
//! cryptographic & protocol hardening mitigations in `ark-shield-core`!

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use bitcoin::hashes::Hash;
use bitcoin::opcodes::all::{OP_CLTV, OP_CSV, OP_HASH160, OP_HASH256, OP_SHA256};
use bitcoin::script::Instruction;
use bitcoin::secp256k1::{Secp256k1, XOnlyPublicKey};
use bitcoin::{Amount, OutPoint, ScriptBuf, Txid};
use rand::rngs::StdRng;
use rand::{RngCore, SeedableRng};

use ark_shield_core::bulletproof::{AggBpGens, AggregatedBulletproof51};
use ark_shield_core::cred_backend::{
    encode_transparent_pq_witness, pq_serial_commit, pq_voucher_leaf, pq_voucher_nullifier,
    AnonCredentialBackend, HashStarkVoucherBackend, PqVoucherInputWitness, PqVoucherSpendProof,
    PqVoucherStarkStatement, TransparentRelationVerifier,
};
use ark_shield_core::kvac::{
    build_show_presentation, create_blind_issue_request, issuer_blind_issue, prove_value_reissue,
    prove_value_reissue_aggregated, prove_value_reissue_compact, user_verify_and_unblind,
    verify_value_reissue, IssuerSecretKey, KvacGens, RangeProofMode, ValueReissueProof,
    MAX_KVAC_REISSUE_ITEMS,
};
use ark_shield_core::ptlc::{
    adaptor_extract, adaptor_pre_sign, adaptor_verify_pre_sig,
    aggregate_3of3_keypath_adaptor_presig, bip340_challenge, complete_3of3_keypath_adaptor_claim,
    musig2_effective_nonce, musig2_taproot_adaptor_roundtrip,
    pre_sign_3of3_keypath_adaptor_partial, sign_bip340, verify_3of3_keypath_adaptor_claim,
    verify_3of3_keypath_adaptor_partial, verify_bip340_with_libsecp256k1, KeyAggContext, LockMode,
    MuSig2PubNonce, MuSig2SecNonce, Parity, PtlcVtxoPolicy, MIN_CLAIM_WINDOW,
};
use ark_shield_core::secp_group::{tagged_hash, Point, Scalar, Secp256k1Group, VALUE_BOUND};
use ark_shield_core::session::bark_adapter::{
    estimate_radix4_cosign_budget, BarkWalletPrivacyGuard, ConnectorGateOutcome,
    InteractiveConnectorForfeitGate, DEFAULT_MAX_ROUND_PARTICIPATION_OUTPUTS,
};
use ark_shield_core::session::{FileWal, PersistentShrincsWal};
use ark_shield_core::signer::{
    Bip340SchnorrSigner, ReceiptSigner, ShrincsHashSigner, SHRINCS_FORS_SPENT_ERR,
};
use ark_shield_core::wallet_policy::{
    adaptive_wakeup_bucket, SpendPolicy, VtxoTaint, WalletInventory, WalletVtxo,
};
use ark_shield_core::whir_stark::octopus_merkle::verify_merkle_node_iv;
use ark_shield_core::ws_ark::{
    build_connector_forfeit_tx, client_sign_tree_partial, input_attestation_digest,
    p2a_fee_anchor_script, pubkey_vtxo_txout, pubkey_vtxo_txout_checked,
    should_client_join_blame_round, sign_forfeit_musig2_pair, verify_blame_abort, AnonOutputSpec,
    CrashSafeNonceStore, OutputInclusionReceipt, Phase1InputRegistration, Phase3Outcome,
    RoundPhase, WsArkCoordinator, MAX_BLAME_ROUNDS, P2A_DUST_SAT,
};

fn rand32(rng: &mut StdRng) -> [u8; 32] {
    let mut b = [0u8; 32];
    rng.fill_bytes(&mut b);
    b
}

static RT_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let seq = RT_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("ark_shield_rt_{label}_{pid}_{seq}"));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}


fn test_det_eph(pk: Point) -> Point {
    let mut b = pk.to_compressed_bytes();
    b[0] ^= 0x01;
    let s = Scalar::hash_to_scalar("BarkShield/TestEph", &[&b]);
    Point::GENERATOR.smul(if s.is_zero() { Scalar::ONE } else { s })
}

#[test]
fn test_redteam_kvac_duplicate_nullifier_item_cap_and_revealed_bypass() {
    let mut rng = StdRng::seed_from_u64(0xE101_2026);
    let gens = KvacGens::<Secp256k1Group>::standard();
    let sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
    let pp = sk.public_params(&gens);
    let ctx = b"redteam-kvac";

    // Mint ONE 50,000 sat credential
    let ser = Scalar::random(&mut rng);
    let (req, st) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(50_000),
        ser,
        true,
        ctx,
    );
    let resp = issuer_blind_issue(&mut rng, &gens, &sk, &req, ctx).unwrap();
    let cred = user_verify_and_unblind(&gens, &pp, &req, &resp, &st, ctx).unwrap();

    // EXPLOIT 3: Single-proof duplicate-nullifier double-count attack (spend ONE 50k cred twice -> 100k!)
    let (dup_reissue, _) = prove_value_reissue(
        &mut rng,
        &gens,
        &pp,
        &[cred.clone(), cred.clone()],
        &[],
        100_000,
        0,
        ctx,
    )
    .unwrap();
    assert!(
        verify_value_reissue(&gens, &sk, &dup_reissue, ctx).is_err(),
        "verify_value_reissue MUST reject duplicate nullifiers inside a single proof!"
    );

    // EXPLOIT 4: Unbounded input/output item count (> MAX_KVAC_REISSUE_ITEMS = 16) -> REJECTED!
    let too_many: Vec<_> = (0..=MAX_KVAC_REISSUE_ITEMS)
        .map(|_| cred.clone())
        .collect();
    assert!(prove_value_reissue(&mut rng, &gens, &pp, &too_many, &[], 50_000, 0, ctx).is_err());
    let mut forged_many = dup_reissue.clone();
    while forged_many.inputs.len() <= MAX_KVAC_REISSUE_ITEMS {
        forged_many.inputs.push(dup_reissue.inputs[0].clone());
    }
    assert!(verify_value_reissue(&gens, &sk, &forged_many, ctx).is_err());

    // EXPLOIT 5: Passing a revealed_m1 input show into hidden ValueReissueProof -> REJECTED!
    let (rev_show, _) = build_show_presentation(&mut rng, &gens, &pp, &cred, true, None, ctx);
    let bad_rev_proof = ValueReissueProof {
        inputs: vec![rev_show],
        outputs: vec![],
        agg_bulletproof: None,
        public_out_sats: 50_000,
        fee_sats: 0,
        bal_chal: Scalar::ONE,
        bal_s_rho: Scalar::ONE,
    };
    assert!(verify_value_reissue(&gens, &sk, &bad_rev_proof, ctx).is_err());
}

#[test]
fn test_redteam_ws_ark_hijack_forfeit_forgery_dust_rogue_keys_and_nonce_cancel() {
    let mut rng = StdRng::seed_from_u64(0xE102_2026);
    let asp_l1_secret = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_l1_secret);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        909,
        0,
        10,
        500,
        900_000,
        2,
        LockMode::PtlcAdaptor,
        asp_l1_secret,
        signer,
        HashSet::new(),
    );
    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params;

    // Register 2 honest users in Phase 1
    let mut users = Vec::new();
    for _ in 0..2 {
        let owner_secret = Scalar::random(&mut rng);
        let owner_pk = Point::GENERATOR.smul(owner_secret);
        let cosigner_secret = Scalar::random(&mut rng);
        let cosigner_pk = Point::GENERATOR.smul(cosigner_secret);
        let vid = rand32(&mut rng);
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
        users.push((vid, owner_secret, owner_pk, cosigner_secret, cosigner_pk, cred));
    }

    // EXPLOIT 6A: Rogue Phase-1 cosigner_pk == -asp_l1_pk or asp_l1_pk -> REJECTED!
    for rogue_cosigner in [Point::IDENTITY, coord.asp_l1_pk, coord.asp_l1_pk.neg()] {
        let o_sec = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sec);
        let vid = rand32(&mut rng);
        let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
        let amount_sat = 50_500u64;
        let ser = Scalar::random(&mut rng);
        let (vr, _) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            ser,
            true,
            &p1_ctx,
        );
        let msg = input_attestation_digest(
            &coord.params.digest(),
            &vid,
            prev_outpoint,
            amount_sat,
            12,
            0,
            rogue_cosigner,
            &vr,
            &[],
        );
        let sig = sign_bip340(&mut rng, o_sec, &msg);
        assert!(coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint,
                    amount_sat,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: o_pk,
                    cosigner_pk: rogue_cosigner,
                    ownership_sig: sig,
                    value_cred_req: vr,
                    anti_dos_reqs: vec![],
                },
            )
            .is_err());
    }

    // EXPLOIT 1: Tor-Exit Phase-2 Output-Pubkey Hijacking!
    let alice_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let attacker_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let alice_ctx = coord.phase2_context_for_output(alice_pk, test_det_eph(alice_pk));
    let chg_ser = Scalar::random(&mut rng);
    let (alice_reissue, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[users[0].5.clone()],
        &[(20_000, chg_ser)],
        30_000,
        0,
        &alice_ctx,
    )
    .unwrap();
    assert!(
        coord
            .register_anonymous_output(&mut rng, &alice_reissue, attacker_pk, test_det_eph(attacker_pk))
            .is_err(),
        "Phase-2 output-pubkey context binding MUST defeat Tor-exit output hijacking!"
    );

    // EXPLOIT 6B: Dust output (< P2A_DUST_SAT) & rogue output pubkeys (±asp_l1_pk) -> REJECTED!
    let dust_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let dust_ctx = coord.phase2_context_for_output(dust_pk, test_det_eph(dust_pk));
    let dust_ser = Scalar::random(&mut rng);
    let (dust_reissue, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[users[0].5.clone()],
        &[(50_000 - (P2A_DUST_SAT - 1), dust_ser)],
        P2A_DUST_SAT - 1,
        0,
        &dust_ctx,
    )
    .unwrap();
    assert!(coord
        .register_anonymous_output(&mut rng, &dust_reissue, dust_pk, test_det_eph(dust_pk))
        .is_err());
    for rogue_out in [Point::IDENTITY, coord.asp_l1_pk, coord.asp_l1_pk.neg()] {
        let rctx = coord.phase2_context_for_output(rogue_out, test_det_eph(rogue_out));
        let (rr, _) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &val_pp,
            &[users[0].5.clone()],
            &[],
            50_000,
            0,
            &rctx,
        )
        .unwrap();
        assert!(coord
            .register_anonymous_output(&mut rng, &rr, rogue_out, test_det_eph(rogue_out))
            .is_err());
    }

    // Honest Alice registers cleanly + EXPLOIT 8 (idempotency returns cached change_resps & blocks forged retry!)
    let (rcpt0, resps0) = coord
        .register_anonymous_output(&mut rng, &alice_reissue, alice_pk, test_det_eph(alice_pk))
        .unwrap();
    assert_eq!(resps0.len(), 1);
    let (rcpt0_retry, resps0_retry) = coord
        .register_anonymous_output(&mut rng, &alice_reissue, alice_pk, test_det_eph(alice_pk))
        .unwrap();
    assert_eq!(rcpt0, rcpt0_retry);
    assert_eq!(
        resps0_retry.len(),
        1,
        "Idempotent retry MUST preserve hidden change responses!"
    );
    let mut forged_retry = alice_reissue.clone();
    forged_retry.bal_s_rho = forged_retry.bal_s_rho.add(Scalar::ONE);
    assert!(
        coord
            .register_anonymous_output(&mut rng, &forged_retry, alice_pk, test_det_eph(alice_pk))
            .is_err(),
        "Corrupted proof retry MUST NOT scrape cached receipt!"
    );

    // Duplicate `alice_pk` from User 1 MUST be rejected!
    let (dup_pk_reissue, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[users[1].5.clone()],
        &[],
        50_000,
        0,
        &alice_ctx,
    )
    .unwrap();
    assert!(coord
        .register_anonymous_output(&mut rng, &dup_pk_reissue, alice_pk, test_det_eph(alice_pk))
        .is_err());

    // User 1 registers cleanly under a distinct key
    let bob_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let bob_ctx = coord.phase2_context_for_output(bob_pk, test_det_eph(bob_pk));
    let (bob_reissue, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[users[1].5.clone()],
        &[],
        50_000,
        0,
        &bob_ctx,
    )
    .unwrap();
    coord
        .register_anonymous_output(&mut rng, &bob_reissue, bob_pk, test_det_eph(bob_pk))
        .unwrap();

    let proposal = coord.build_proposal(&mut rng).unwrap();

    // EXPLOIT 7: Phase-3 MuSig2 Identity Nonce -> Clean Signed BlameAbort blaming exact culprit!
    let (asp_sec_bad, _asp_pub_bad) = MuSig2SecNonce::random(&mut rng);
    let mut bad_nonces = HashMap::new();
    let mut store0 = CrashSafeNonceStore::new();
    let (_, pub0) = store0.allocate_fresh(&mut rng);
    bad_nonces.insert(users[0].0, pub0);
    bad_nonces.insert(
        users[1].0,
        MuSig2PubNonce {
            r1: Point::IDENTITY,
            r2: pub0.r2,
        },
    );
    let mut dummy_partials = HashMap::new();
    dummy_partials.insert(users[0].0, Scalar::ONE);
    dummy_partials.insert(users[1].0, Scalar::ONE);
    match coord.finalize_or_blame(
        &mut rng,
        &proposal,
        asp_sec_bad,
        &bad_nonces,
        &dummy_partials,
        &HashMap::new(),
    ) {
        Phase3Outcome::BlameAbort {
            round_id,
            attempt_seq,
            culprit_vtxo_ids,
            blame_sig,
            ..
        } => {
            assert_eq!(culprit_vtxo_ids, vec![users[1].0]);
            assert_eq!(coord.phase, RoundPhase::Aborted);
            assert!(verify_blame_abort::<Bip340SchnorrSigner>(
                &coord.params.asp_receipt_pk,
                round_id,
                attempt_seq,
                &culprit_vtxo_ids,
                &blame_sig,
            ));
        }
        _ => panic!("Identity MuSig2 PubNonce MUST trigger attributable BlameAbort!"),
    }

    // Continuing on the SAME aborted coordinator MUST be rejected (`RoundPhase::Aborted`)!
    {
        let (asp_sec_retry, _) = MuSig2SecNonce::random(&mut rng);
        match coord.finalize_or_blame(
            &mut rng,
            &proposal,
            asp_sec_retry,
            &bad_nonces,
            &dummy_partials,
            &HashMap::new(),
        ) {
            Phase3Outcome::BlameAbort {
                culprit_vtxo_ids, ..
            } => {
                assert!(culprit_vtxo_ids.is_empty());
                assert_eq!(coord.phase, RoundPhase::Aborted);
            }
            _ => panic!("Aborted round attempt MUST refuse subsequent finalize_or_blame!"),
        }
    }

    // EXPLOIT 2: Untrusted Throwaway-Key Forfeit Forgery Attack on a fresh coordinator -> REJECTED & BLAMED!
    let mut coord2 = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        9002,
        0,
        1,
        500,
        900_000,
        2,
        LockMode::PtlcAdaptor,
        asp_l1_secret,
        Bip340SchnorrSigner::from_secret(asp_l1_secret),
        HashSet::new(),
    );
    let p1_ctx2 = coord2.phase1_context();
    let val_pp2 = coord2.params.kvac_params;
    let mut users2 = Vec::new();
    for u in &users {
        let vid = u.0;
        let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
        let amount_sat = 50_500u64;
        let ser = Scalar::random(&mut rng);
        let (val_req, val_st) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            ser,
            true,
            &p1_ctx2,
        );
        let own_msg = input_attestation_digest(
            &coord2.params.digest(),
            &vid,
            prev_outpoint,
            amount_sat,
            12,
            0,
            u.4,
            &val_req,
            &[],
        );
        let ownership_sig = sign_bip340(&mut rng, u.1, &own_msg);
        let (resp, _) = coord2
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint,
                    amount_sat,
                    input_exit_delta: 12,
                    remaining_blocks: 0,
                    owner_pk: u.2,
                    cosigner_pk: u.4,
                    ownership_sig,
                    value_cred_req: val_req.clone(),
                    anti_dos_reqs: vec![],
                },
            )
            .unwrap();
        let cred =
            user_verify_and_unblind(&coord2.gens, &val_pp2, &val_req, &resp, &val_st, &p1_ctx2)
                .unwrap();
        users2.push((vid, u.1, u.2, u.3, u.4, cred));
    }
    for u in &users2 {
        let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2_ctx = coord2.phase2_context_for_output(out_pk, test_det_eph(out_pk));
        let (reissue, _) = prove_value_reissue_compact(
            &mut rng,
            &coord2.gens,
            &val_pp2,
            &[u.5.clone()],
            &[],
            50_000,
            0,
            &p2_ctx,
        )
        .unwrap();
        coord2
            .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
            .unwrap();
    }
    let proposal2 = coord2.build_proposal(&mut rng).unwrap();

    let (asp_sec_ok, asp_pub_ok) = MuSig2SecNonce::random(&mut rng);
    let mut s0 = CrashSafeNonceStore::new();
    let mut s1 = CrashSafeNonceStore::new();
    let (id0, p0) = s0.allocate_fresh(&mut rng);
    let (id1, p1) = s1.allocate_fresh(&mut rng);
    let agg_ok = MuSig2PubNonce::aggregate_bip327(&[asp_pub_ok, p0, p1]);
    let mut good_nonces = HashMap::new();
    good_nonces.insert(users2[0].0, p0);
    good_nonces.insert(users2[1].0, p1);
    let mut good_partials = HashMap::new();
    good_partials.insert(
        users2[0].0,
        client_sign_tree_partial(&mut s0, id0, users2[0].3, users2[0].4, &proposal2, &agg_ok)
            .unwrap(),
    );
    good_partials.insert(
        users2[1].0,
        client_sign_tree_partial(&mut s1, id1, users2[1].3, users2[1].4, &proposal2, &agg_ok)
            .unwrap(),
    );

    let asp_xonly = XOnlyPublicKey::from_slice(&coord2.asp_l1_xonly).unwrap();
    let mut forfeits = HashMap::new();
    let (txout0, _, tw0) = pubkey_vtxo_txout(users2[0].2, coord2.asp_l1_pk, 12, 50_500);
    let (ff_tx0, ff_sh0) = build_connector_forfeit_tx(
        OutPoint::new(Txid::from_byte_array(users2[0].0), 0),
        50_500,
        txout0.script_pubkey,
        proposal2.connector_outpoints[&users2[0].0],
        asp_xonly,
    );
    let (ff_sig0, _) =
        sign_forfeit_musig2_pair(&mut rng, users2[0].1, asp_l1_secret, tw0, &ff_sh0);
    forfeits.insert(users2[0].0, (ff_tx0, ff_sig0));

    // User 1 signs forfeit with a FAKE THROWAWAY SECRET KEY!
    let (txout1, _, _) = pubkey_vtxo_txout(users2[1].2, coord2.asp_l1_pk, 12, 50_500);
    let (ff_tx1, ff_sh1) = build_connector_forfeit_tx(
        OutPoint::new(Txid::from_byte_array(users2[1].0), 0),
        50_500,
        txout1.script_pubkey,
        proposal2.connector_outpoints[&users2[1].0],
        asp_xonly,
    );
    let fake_secret = Scalar::random(&mut rng);
    let fake_sig = sign_bip340(&mut rng, fake_secret, &ff_sh1);
    forfeits.insert(users2[1].0, (ff_tx1, fake_sig));

    match coord2.finalize_or_blame(
        &mut rng,
        &proposal2,
        asp_sec_ok,
        &good_nonces,
        &good_partials,
        &forfeits,
    ) {
        Phase3Outcome::BlameAbort {
            culprit_vtxo_ids, ..
        } => {
            assert_eq!(
                culprit_vtxo_ids,
                vec![users2[1].0],
                "ASP-derived forfeit key verification MUST reject & blame throwaway-key forfeit!"
            );
            assert_eq!(coord2.phase, RoundPhase::Aborted);
        }
        _ => panic!("Throwaway-key forfeit forgery MUST be rejected!"),
    }
}

#[test]
fn test_redteam_ptlc_identity_adaptor_shrincs_128bit_fors_and_frozen_pq_tree() {
    let mut rng = StdRng::seed_from_u64(0xE103_2026);

    // EXPLOIT 9: Identity adaptor point `T = IDENTITY` & rogue `PtlcVtxoPolicy` keys -> REJECTED!
    let d1 = Scalar::random(&mut rng);
    let d2 = Scalar::random(&mut rng);
    let msg = rand32(&mut rng);
    assert!(adaptor_pre_sign(&mut rng, d1, Point::IDENTITY, &msg).is_err());
    assert!(
        musig2_taproot_adaptor_roundtrip(&mut rng, d1, d2, None, Point::IDENTITY, &msg).is_err()
    );
    let valid_t = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let ps = adaptor_pre_sign(&mut rng, d1, valid_t, &msg).unwrap();
    let (qx, _) = Point::GENERATOR.smul(d1).to_xonly_with_parity().unwrap();
    assert!(!adaptor_verify_pre_sig(&qx, Point::IDENTITY, &msg, &ps));
    assert!(KeyAggContext::aggregate_unique(vec![valid_t, valid_t]).is_err());

    let bad_policy = PtlcVtxoPolicy {
        alice_pk: valid_t,
        gateway_pk: valid_t, // duplicate key!
        server_pk: Point::GENERATOR.smul(d2),
        expiry_height: 900_000,
        exit_delta: 12,
        claim_exit_delta: 6,
    };
    assert!(bad_policy.validate().is_err());

    // EXPLOIT 10: SHRINCS 2,048-leaf stateful (1,461 B) + strictly ONE-TIME FORS Fallback (2,369 B)!
    let mut shrincs = ShrincsHashSigner::random(&mut rng);
    let pk = shrincs.public_key_bytes();
    assert_eq!(pk.len(), 16 + 32, "SHRINCS pk must bind 16-byte pk_seed + 32-byte root!");
    assert_eq!(shrincs.stateful_capacity(), 2048);
    for i in 0..shrincs.stateful_capacity() {
        let d = tagged_hash("test", &[&(i as u32).to_be_bytes()]);
        let sig = shrincs.try_sign_digest(&mut rng, &d).unwrap();
        assert_eq!(sig[0], 0x00);
        assert_eq!(sig.len(), 1461);
        assert!(ShrincsHashSigner::verify_digest(&pk, &d, &sig));
    }
    let fb_digest = tagged_hash("test", &[b"emergency-fallback"]);
    let fb_sig = shrincs.try_sign_digest(&mut rng, &fb_digest).unwrap();
    assert_eq!(fb_sig[0], 0x01);
    assert_eq!(fb_sig.len(), 2369);
    assert!(ShrincsHashSigner::verify_digest(&pk, &fb_digest, &fb_sig));
    let mut bad_pk = pk.clone();
    bad_pk[0] ^= 1;
    assert!(!ShrincsHashSigner::verify_digest(&bad_pk, &fb_digest, &fb_sig));
    let mut bad_fb = fb_sig.clone();
    bad_fb[40] ^= 1;
    assert!(!ShrincsHashSigner::verify_digest(&pk, &fb_digest, &bad_fb));

    // EXPLOIT 11: Frozen Round-Root Concurrency in `HashStarkVoucherBackend`!
    let mut pq_be = HashStarkVoucherBackend::new(TransparentRelationVerifier);
    let r0_ctx = b"Round-0-Frozen";
    let (s_a, r_a) = (rand32(&mut rng), rand32(&mut rng));
    let (s_b, r_b) = (rand32(&mut rng), rand32(&mut rng));
    let idx_a = pq_be
        .issue_value_credential(&mut rng, &pq_serial_commit(&s_a, &r_a), 100_000, r0_ctx)
        .unwrap();
    let idx_b = pq_be
        .issue_value_credential(&mut rng, &pq_serial_commit(&s_b, &r_b), 100_000, r0_ctx)
        .unwrap();
    let frozen_r0_root = pq_be.value_merkle_root();

    for (idx, s, r) in [(idx_a, s_a, r_a), (idx_b, s_b, r_b)] {
        let (cs, cr) = (rand32(&mut rng), rand32(&mut rng));
        let csc = pq_serial_commit(&cs, &cr);
        let stmt = PqVoucherStarkStatement {
            merkle_root: frozen_r0_root,
            nullifiers: vec![pq_voucher_nullifier(&s)],
            public_out_sat: 50_000,
            fee_sat: 500,
            change_leaf_commits: vec![pq_voucher_leaf(49_500, &csc)],
            context_digest: tagged_hash("BarkShield/PQ/Ctx/v1", &[r0_ctx]),
        };
        let wit = encode_transparent_pq_witness(
            &[PqVoucherInputWitness {
                amount_sat: 100_000,
                serial: s,
                salt: r,
                leaf_index: idx,
                merkle_path: HashStarkVoucherBackend::<TransparentRelationVerifier>::merkle_path_for(
                    &pq_be.value_leaves,
                    idx,
                ),
            }],
            &[49_500],
            &[csc],
        );
        pq_be
            .verify_and_spend_value(
                &PqVoucherSpendProof {
                    stmt,
                    stark_proof_bytes: wit,
                },
                r0_ctx,
            )
            .unwrap();
        assert_eq!(pq_be.value_merkle_root(), frozen_r0_root);
    }

    let start_idx = pq_be.advance_round_tree();
    assert_eq!(start_idx, 2);
    assert_eq!(pq_be.value_leaves.len(), 4);
    assert_ne!(pq_be.value_merkle_root(), frozen_r0_root);
}

// ============================================================================
// PASS-2 AUDIT REGRESSION SUITE (All 7 Critical Findings Proven Fixed!)
// ============================================================================

/// Audit Regression #1:
/// - Registering `amount_sat == 0` in `register_anonymous_output` is REJECTED (cannot obtain
///   an `OutputInclusionReceipt` for 0 sat and frame an honest ASP with `EquivocationFraudProof`!).
/// - `reissue_credentials_only` succeeds for `public_out_sats == 0` and returns ONLY
///   `Vec<BlindIssueResponse>` (ZERO `OutputInclusionReceipt`).
/// - Enforces `fee_sats == 0` in Phase 2 (no plaintext fee fingerprinting), homogeneous
///   `params.range_proof_mode`, and strict Phase-1 -> Phase-2 barrier!
#[test]
fn test_redteam_pass2_zero_amount_framing_phase_barrier_fee_leak_and_mode_homogeneity() {
    let mut rng = StdRng::seed_from_u64(0xA001_2026);
    let asp_sk = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        4001,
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
    assert_eq!(coord.phase, RoundPhase::CollectingInputs);

    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params;

    // Register 2 users in Phase 1
    let mut creds = Vec::new();
    for _ in 0..2 {
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let vid = rand32(&mut rng);
        let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
        let amount_sat = 100_500u64;
        let v_ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(100_000),
            v_ser,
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
            c_pk,
            &vreq,
            &[],
        );
        let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint,
                    amount_sat,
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
        creds.push(
            user_verify_and_unblind(&coord.gens, &val_pp, &vreq, &resp, &vst, &p1_ctx).unwrap(),
        );
    }

    // Explicitly close Phase 1 -> Phase 2 barrier
    coord.close_input_phase().unwrap();
    assert_eq!(coord.phase, RoundPhase::CollectingOutputs);

    // Late Phase-1 registration AFTER Phase-2 begins MUST be REJECTED!
    {
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let vid = rand32(&mut rng);
        let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
        let amount_sat = 100_500u64;
        let v_ser = Scalar::random(&mut rng);
        let (vreq, _) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(100_000),
            v_ser,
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
            c_pk,
            &vreq,
            &[],
        );
        let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);
        assert!(
            coord
                .register_input(
                    &mut rng,
                    Phase1InputRegistration {
                        vtxo_id: vid,
                        prev_outpoint,
                        amount_sat,
                        input_exit_delta: 12,
                        remaining_blocks: 0,
                        owner_pk: o_pk,
                        cosigner_pk: c_pk,
                        ownership_sig: own_sig,
                        value_cred_req: vreq,
                        anti_dos_reqs: vec![],
                    },
                )
                .is_err(),
            "Strict Phase-1 -> Phase-2 barrier MUST reject late Phase-1 input registrations!"
        );
    }

    // 1. Attempting to register `public_out_sats == 0` in `register_anonymous_output` MUST FAIL!
    let dummy_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let dummy_ctx = coord.phase2_context_for_output(dummy_pk, test_det_eph(dummy_pk));
    let zero_s1 = Scalar::random(&mut rng);
    let zero_s2 = Scalar::random(&mut rng);
    let (zero_out_reissue, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[creds[0].clone()],
        &[(50_000, zero_s1), (50_000, zero_s2)],
        0,
        0,
        &dummy_ctx,
    )
    .unwrap();
    assert!(
        coord
            .register_anonymous_output(&mut rng, &zero_out_reissue, dummy_pk, test_det_eph(dummy_pk))
            .is_err(),
        "register_anonymous_output MUST reject amount_sat == 0 (blocks EquivocationFraudProof framing)!"
    );

    // Crafted 0-sat OutputInclusionReceipt MUST ALSO fail `OutputInclusionReceipt::verify`!
    let mut forged_zero_rcpt = OutputInclusionReceipt {
        round_id: coord.params.round_id,
        attempt_seq: coord.params.attempt_seq,
        output: AnonOutputSpec {
            output_pubkey: dummy_pk,
            amount_sat: 0,
            ephemeral_pk: test_det_eph(dummy_pk),
        },
        idempotency_nf: vec![0xAA; 33],
        asp_sig: Vec::new(),
    };
    forged_zero_rcpt.asp_sig = coord
        .receipt_signer
        .sign_digest(&mut rng, &forged_zero_rcpt.digest());
    assert!(
        !forged_zero_rcpt.verify::<Bip340SchnorrSigner>(&coord.params.asp_receipt_pk),
        "OutputInclusionReceipt::verify MUST reject amount_sat < P2A_DUST_SAT!"
    );

    // 2. Non-zero Phase-2 `fee_sats` leak MUST be REJECTED!
    let pk_fee = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let ctx_fee = coord.phase2_context_for_output(pk_fee, test_det_eph(pk_fee));
    let (fee_reissue, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[creds[0].clone()],
        &[],
        99_500,
        500, // forbidden non-zero Phase-2 fee!
        &ctx_fee,
    )
    .unwrap();
    assert!(
        coord
            .register_anonymous_output(&mut rng, &fee_reissue, pk_fee, test_det_eph(pk_fee))
            .is_err(),
        "Phase-2 coordinator MUST reject fee_sats != 0 to prevent residual fee fingerprinting!"
    );

    // 3. Range-proof mode mismatch (Aos51 in Bulletproof51 round) MUST be REJECTED!
    let pk_aos = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let ctx_aos = coord.phase2_context_for_output(pk_aos, test_det_eph(pk_aos));
    let aos_ser = Scalar::random(&mut rng);
    let (aos_reissue, _) = prove_value_reissue(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[creds[0].clone()],
        &[(50_000, aos_ser)],
        50_000,
        0,
        &ctx_aos,
    )
    .unwrap();
    assert!(
        coord
            .register_anonymous_output(&mut rng, &aos_reissue, pk_aos, test_det_eph(pk_aos))
            .is_err(),
        "Phase-2 coordinator MUST enforce homogeneous params.range_proof_mode!"
    );

    // 4. `reissue_credentials_only` succeeds for `public_out_sats == 0` with ZERO receipt!
    let cred_only_ctx = coord.phase2_context();
    let co_s1 = Scalar::random(&mut rng);
    let co_s2 = Scalar::random(&mut rng);
    let (cred_only_reissue, cred_only_states) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[creds[0].clone()],
        &[(60_000, co_s1), (40_000, co_s2)],
        0,
        0,
        &cred_only_ctx,
    )
    .unwrap();
    let resps = coord
        .reissue_credentials_only(&mut rng, &cred_only_reissue)
        .expect("reissue_credentials_only MUST succeed for public_out_sats == 0");
    assert_eq!(resps.len(), 2);
    // Idempotent retry returns the same cached responses
    let resps_retry = coord
        .reissue_credentials_only(&mut rng, &cred_only_reissue)
        .expect("idempotent retry of reissue_credentials_only");
    assert_eq!(resps_retry.len(), 2);
    assert!(
        coord.registered_outputs.is_empty(),
        "reissue_credentials_only MUST NOT add any 0-sat output or issue an OutputInclusionReceipt!"
    );

    // Unblind one of the split credentials (60,000 sat) and register a real anonymous output!
    let split_cred = user_verify_and_unblind(
        &coord.gens,
        &val_pp,
        &cred_only_reissue.outputs[0].issue_req,
        &resps[0],
        &cred_only_states[0],
        &cred_only_ctx,
    )
    .unwrap();
    let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let out_ctx = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
    let (spend_split, _) = prove_value_reissue_compact(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[split_cred],
        &[],
        60_000,
        0,
        &out_ctx,
    )
    .unwrap();
    let (rcpt, _) = coord
        .register_anonymous_output(&mut rng, &spend_split, out_pk, test_det_eph(out_pk))
        .unwrap();
    assert!(rcpt.verify::<Bip340SchnorrSigner>(&coord.params.asp_receipt_pk));
    assert_eq!(rcpt.output.amount_sat, 60_000);
}

/// Audit Regression #2:
/// `RoundParams` commits epoch-scoped `antidos_kvac_params`, `antidos_epoch`, and
/// `range_proof_mode` under ASP signature; clients verify Anti-DoS responses strictly
/// against `params.antidos_kvac_params` and reject rogue Anti-DoS issuer keys!
#[test]
fn test_redteam_pass2_round_params_commits_antidos_key_and_rejects_rogue() {
    let mut rng = StdRng::seed_from_u64(0xA002_2026);
    let gens = KvacGens::<Secp256k1Group>::standard();
    let asp_sk = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let antidos_sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
    let expected_ad_pp = antidos_sk.public_params(&gens);

    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new_with_antidos_key(
        &mut rng,
        4002,
        0,
        10,
        42, // antidos_epoch
        500,
        900_000,
        2,
        LockMode::PtlcAdaptor,
        RangeProofMode::Bulletproof51,
        asp_sk,
        signer,
        antidos_sk,
        HashSet::new(),
    );
    assert!(coord.params.verify_asp_sig::<Bip340SchnorrSigner>());
    assert_eq!(coord.params.antidos_kvac_params.c_x0, expected_ad_pp.c_x0);
    assert_eq!(coord.params.antidos_kvac_params.x1_pub, expected_ad_pp.x1_pub);
    assert_eq!(coord.params.antidos_kvac_params.x2_pub, expected_ad_pp.x2_pub);
    assert_eq!(coord.params.antidos_epoch, 42);
    assert_eq!(coord.params.range_proof_mode, RangeProofMode::Bulletproof51);

    // Tampering with `antidos_kvac_params`, `antidos_epoch`, or `range_proof_mode` breaks ASP sig!
    let mut bad_ad_pp = coord.params.clone();
    bad_ad_pp.antidos_kvac_params.x1_pub = bad_ad_pp.antidos_kvac_params.x1_pub.add(Point::GENERATOR);
    assert!(!bad_ad_pp.verify_asp_sig::<Bip340SchnorrSigner>());

    let mut bad_ad_epoch = coord.params.clone();
    bad_ad_epoch.antidos_epoch += 1;
    assert!(!bad_ad_epoch.verify_asp_sig::<Bip340SchnorrSigner>());

    let mut bad_mode = coord.params.clone();
    bad_mode.range_proof_mode = RangeProofMode::Aos51;
    assert!(!bad_mode.verify_asp_sig::<Bip340SchnorrSigner>());

    // Register a Phase-1 input requesting an Anti-DoS ticket; honest key succeeds, rogue key fails!
    let p1_ctx = coord.phase1_context();
    let ad_ctx = coord.antidos_context();
    let o_sk = Scalar::random(&mut rng);
    let o_pk = Point::GENERATOR.smul(o_sk);
    let c_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let vid = rand32(&mut rng);
    let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
    let amount_sat = 50_500u64;
    let v_ser = Scalar::random(&mut rng);
    let (vreq, _) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(50_000),
        v_ser,
        true,
        &p1_ctx,
    );
    let ad_ser = Scalar::random(&mut rng);
    let (ad_req, ad_st) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(coord.params.antidos_epoch),
        ad_ser,
        true,
        &ad_ctx,
    );
    let anti_dos_reqs = vec![ad_req.clone()];
    let own_msg = input_attestation_digest(
        &coord.params.digest(),
        &vid,
        prev_outpoint,
        amount_sat,
        12,
        0,
        c_pk,
        &vreq,
        &anti_dos_reqs,
    );
    let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);
    let (_, ad_resps) = coord
        .register_input(
            &mut rng,
            Phase1InputRegistration {
                vtxo_id: vid,
                prev_outpoint,
                amount_sat,
                input_exit_delta: 12,
                remaining_blocks: 0,
                owner_pk: o_pk,
                cosigner_pk: c_pk,
                ownership_sig: own_sig,
                value_cred_req: vreq,
                anti_dos_reqs,
            },
        )
        .unwrap();

    // Client verifies strictly against committed `coord.params.antidos_kvac_params` -> PASS!
    user_verify_and_unblind(
        &coord.gens,
        &coord.params.antidos_kvac_params,
        &ad_req,
        &ad_resps[0],
        &ad_st,
        &ad_ctx,
    )
    .expect("honest Anti-DoS ticket MUST verify against signed RoundParams.antidos_kvac_params");

    // Rogue ASP secretly tries to tag this user with a per-user `rogue_ad_sk` -> REJECTED!
    let rogue_ad_sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
    let rogue_ad_resp =
        issuer_blind_issue(&mut rng, &coord.gens, &rogue_ad_sk, &ad_req, &ad_ctx).unwrap();
    assert!(
        user_verify_and_unblind(
            &coord.gens,
            &coord.params.antidos_kvac_params,
            &ad_req,
            &rogue_ad_resp,
            &ad_st,
            &ad_ctx,
        )
        .is_err(),
        "Client MUST reject Anti-DoS ticket signed by rogue key not matching RoundParams.antidos_kvac_params!"
    );
}

/// Audit Regression #3:
/// Malicious last signer sending `R1_evil = -(R1_server + sum R1_honest)` (or cancelling BOTH
/// `R1` and `R2` to `IDENTITY`!) in Phase 3 does NOT cause unattributable `culprit_vtxo_ids: []`!
/// BIP-327 `NonceAgg` handles infinity cleanly (`R_eff = G` if `R1 + b*R2 == IDENTITY`) and
/// blames the EXACT stalling/cheating culprit with an ASP-signed `BlameAbort`!
#[test]
fn test_redteam_pass2_bip327_nonce_cancellation_dos_and_signed_blame_abort() {
    let mut rng = StdRng::seed_from_u64(0xA003_2026);
    assert_eq!(MAX_BLAME_ROUNDS, 2);
    assert!(should_client_join_blame_round(0));
    assert!(should_client_join_blame_round(1));
    assert!(should_client_join_blame_round(2));
    assert!(!should_client_join_blame_round(3));

    let asp_sk = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new(
        &mut rng,
        4003,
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

    // Register 3 users: User 0 & User 1 are honest; User 2 is the last-signer cancellation attacker!
    let mut users = Vec::new();
    for _ in 0..3 {
        let o_sk = Scalar::random(&mut rng);
        let o_pk = Point::GENERATOR.smul(o_sk);
        let c_sk = Scalar::random(&mut rng);
        let c_pk = Point::GENERATOR.smul(c_sk);
        let vid = rand32(&mut rng);
        let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
        let amount_sat = 50_500u64;
        let v_ser = Scalar::random(&mut rng);
        let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            v_ser,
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
            c_pk,
            &vreq,
            &[],
        );
        let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);
        let (resp, _) = coord
            .register_input(
                &mut rng,
                Phase1InputRegistration {
                    vtxo_id: vid,
                    prev_outpoint,
                    amount_sat,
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
            user_verify_and_unblind(&coord.gens, &val_pp, &vreq, &resp, &vst, &p1_ctx).unwrap();
        users.push((vid, c_sk, c_pk, cred));
    }

    for u in &users {
        let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2_ctx = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
        let (reissue, _) = prove_value_reissue_compact(
            &mut rng,
            &coord.gens,
            &val_pp,
            &[u.3.clone()],
            &[],
            50_000,
            0,
            &p2_ctx,
        )
        .unwrap();
        coord
            .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
            .unwrap();
    }

    let proposal = coord.build_proposal(&mut rng).unwrap();

    // Case A: User 2 sends `R1_evil = -(R1_asp + R1_u0 + R1_u1)` (cancelling R1 to IDENTITY!)
    //         and submits a bogus partial signature -> MUST blame ONLY User 2, NEVER `[]`!
    {
        let (asp_sec_n, asp_pub_n) = MuSig2SecNonce::random(&mut rng);
        let mut s0 = CrashSafeNonceStore::new();
        let mut s1 = CrashSafeNonceStore::new();
        let (id0, p0) = s0.allocate_fresh(&mut rng);
        let (id1, p1) = s1.allocate_fresh(&mut rng);
        let r1_evil = asp_pub_n.r1.add(p0.r1).add(p1.r1).neg();
        let r2_evil = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let p2_evil = MuSig2PubNonce {
            r1: r1_evil,
            r2: r2_evil,
        };
        let agg = MuSig2PubNonce::aggregate_bip327(&[asp_pub_n, p0, p1, p2_evil]);
        assert!(agg.r1.is_identity(), "R1_agg must cancel to IDENTITY");
        assert!(!agg.r2.is_identity());

        let mut nonces = HashMap::new();
        nonces.insert(users[0].0, p0);
        nonces.insert(users[1].0, p1);
        nonces.insert(users[2].0, p2_evil);

        let mut partials = HashMap::new();
        partials.insert(
            users[0].0,
            client_sign_tree_partial(&mut s0, id0, users[0].1, users[0].2, &proposal, &agg)
                .unwrap(),
        );
        partials.insert(
            users[1].0,
            client_sign_tree_partial(&mut s1, id1, users[1].1, users[1].2, &proposal, &agg)
                .unwrap(),
        );
        partials.insert(users[2].0, Scalar::from_u64(1337)); // bogus partial from attacker!

        match coord.finalize_or_blame(
            &mut rng,
            &proposal,
            asp_sec_n,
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
                    vec![users[2].0],
                    "BIP-327 NonceAgg MUST attribute exact attacker on R1 cancellation (NEVER empty [])!"
                );
                assert!(verify_blame_abort::<Bip340SchnorrSigner>(
                    &coord.params.asp_receipt_pk,
                    round_id,
                    attempt_seq,
                    &culprit_vtxo_ids,
                    &blame_sig,
                ));
            }
            _ => panic!("Expected signed BlameAbort naming User 2!"),
        }
    }

    // Case B: Fresh round attempt where User 2 cancels BOTH R1 and R2 to IDENTITY
    //         (`R1_agg = O, R2_agg = O -> R_eff = G`)!
    {
        assert_eq!(coord.phase, RoundPhase::Aborted);
        let mut coord_b = WsArkCoordinator::<Secp256k1Group, _>::new(
            &mut rng,
            4004,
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
        let p1_ctx_b = coord_b.phase1_context();
        let val_pp_b = coord_b.params.kvac_params;
        let mut creds_b = Vec::new();
        for u in &users {
            let o_sk = Scalar::random(&mut rng);
            let o_pk = Point::GENERATOR.smul(o_sk);
            let prev_outpoint = OutPoint::new(Txid::from_byte_array(u.0), 0);
            let amount_sat = 50_500u64;
            let v_ser = Scalar::random(&mut rng);
            let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
                &mut rng,
                Scalar::from_u64(50_000),
                v_ser,
                true,
                &p1_ctx_b,
            );
            let own_msg = input_attestation_digest(
                &coord_b.params.digest(),
                &u.0,
                prev_outpoint,
                amount_sat,
                12,
                0,
                u.2,
                &vreq,
                &[],
            );
            let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);
            let (resp, _) = coord_b
                .register_input(
                    &mut rng,
                    Phase1InputRegistration {
                        vtxo_id: u.0,
                        prev_outpoint,
                        amount_sat,
                        input_exit_delta: 12,
                        remaining_blocks: 0,
                        owner_pk: o_pk,
                        cosigner_pk: u.2,
                        ownership_sig: own_sig,
                        value_cred_req: vreq.clone(),
                        anti_dos_reqs: vec![],
                    },
                )
                .unwrap();
            creds_b.push(
                user_verify_and_unblind(&coord_b.gens, &val_pp_b, &vreq, &resp, &vst, &p1_ctx_b)
                    .unwrap(),
            );
        }
        for cred in &creds_b {
            let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
            let p2_ctx = coord_b.phase2_context_for_output(out_pk, test_det_eph(out_pk));
            let (reissue, _) = prove_value_reissue_compact(
                &mut rng,
                &coord_b.gens,
                &val_pp_b,
                std::slice::from_ref(cred),
                &[],
                50_000,
                0,
                &p2_ctx,
            )
            .unwrap();
            coord_b
                .register_anonymous_output(&mut rng, &reissue, out_pk, test_det_eph(out_pk))
                .unwrap();
        }
        let proposal_b = coord_b.build_proposal(&mut rng).unwrap();

        let (asp_sec_n, asp_pub_n) = MuSig2SecNonce::random(&mut rng);
        let mut s0 = CrashSafeNonceStore::new();
        let mut s1 = CrashSafeNonceStore::new();
        let (id0, p0) = s0.allocate_fresh(&mut rng);
        let (id1, p1) = s1.allocate_fresh(&mut rng);
        let p2_double_cancel = MuSig2PubNonce {
            r1: asp_pub_n.r1.add(p0.r1).add(p1.r1).neg(),
            r2: asp_pub_n.r2.add(p0.r2).add(p1.r2).neg(),
        };
        let agg = MuSig2PubNonce::aggregate_bip327(&[asp_pub_n, p0, p1, p2_double_cancel]);
        assert!(agg.r1.is_identity() && agg.r2.is_identity());
        assert_eq!(
            agg.effective_nonce(Scalar::from_u64(7)),
            Point::GENERATOR,
            "BIP-327 GetSessionValues MUST map R1 + b*R2 == O to Point::GENERATOR!"
        );

        let mut nonces = HashMap::new();
        nonces.insert(users[0].0, p0);
        nonces.insert(users[1].0, p1);
        nonces.insert(users[2].0, p2_double_cancel);

        // Round-4 client hardening: `client_sign_tree_partial` MUST refuse cancelled `(O, O)` `agg`!
        assert!(
            client_sign_tree_partial(&mut s0, id0, users[0].1, users[0].2, &proposal_b, &agg)
                .is_err()
        );
        assert!(
            client_sign_tree_partial(&mut s1, id1, users[1].1, users[1].2, &proposal_b, &agg)
                .is_err()
        );

        // Even if raw BIP-327 fallback partials are supplied to `finalize_or_blame`, coordinator
        // handles `(O, O)` cleanly without panicking and blames ONLY User 2!
        let tw_b = proposal_b
            .cosigner_ctx
            .apply_tweak(proposal_b.batch_tap_tweak, true)
            .unwrap();
        let (b_coef, r_eff) =
            musig2_effective_nonce(&agg, &tw_b.agg_xonly, &proposal_b.vtxo_tree_root_sighash);
        let (r_x, r_even) = r_eff.to_xonly_with_parity().unwrap();
        let b_r = Parity::from_is_even(r_even);
        let e = bip340_challenge(&r_x, &tw_b.agg_xonly, &proposal_b.vtxo_tree_root_sighash);
        let g_eff = tw_b.effective_key_sign();
        let k0_eff = s0
            .consume_once(id0, proposal_b.vtxo_tree_root_sighash, b_coef)
            .unwrap();
        let k1_eff = s1
            .consume_once(id1, proposal_b.vtxo_tree_root_sighash, b_coef)
            .unwrap();
        let a0 = tw_b.coeff_for(users[0].2).unwrap();
        let a1 = tw_b.coeff_for(users[1].2).unwrap();

        let mut partials = HashMap::new();
        partials.insert(
            users[0].0,
            b_r.apply_scalar(k0_eff)
                .add(e.mul(g_eff.mul(a0).mul(users[0].1))),
        );
        partials.insert(
            users[1].0,
            b_r.apply_scalar(k1_eff)
                .add(e.mul(g_eff.mul(a1).mul(users[1].1))),
        );
        // User 2 withholds partial after sending cancelling nonces -> MUST blame ONLY User 2!
        match coord_b.finalize_or_blame(
            &mut rng,
            &proposal_b,
            asp_sec_n,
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
                assert_eq!(culprit_vtxo_ids, vec![users[2].0]);
                assert_eq!(coord_b.phase, RoundPhase::Aborted);
                assert!(verify_blame_abort::<Bip340SchnorrSigner>(
                    &coord_b.params.asp_receipt_pk,
                    round_id,
                    attempt_seq,
                    &culprit_vtxo_ids,
                    &blame_sig,
                ));
            }
            _ => panic!("Expected signed BlameAbort naming User 2 on double cancellation!"),
        }
    }
}

/// Audit Regression #4:
/// `PtlcVtxoPolicy` has exactly 3 leaves, 0 hash opcodes, 3-of-3 internal key
/// `MuSig2(payer, gateway, server)`, and ZERO unguarded `MuSig2(gateway, server)` theft leaf!
#[test]
fn test_redteam_pass2_ptlc_3leaf_no_theft_backdoor_and_zero_hash_opcodes() {
    let mut rng = StdRng::seed_from_u64(0xA004_2026);
    let d_alice = Scalar::random(&mut rng);
    let d_gw = Scalar::random(&mut rng);
    let d_srv = Scalar::random(&mut rng);
    let alice_pk = Point::GENERATOR.smul(d_alice);
    let gateway_pk = Point::GENERATOR.smul(d_gw);
    let server_pk = Point::GENERATOR.smul(d_srv);

    let policy = PtlcVtxoPolicy {
        alice_pk,
        gateway_pk,
        server_pk,
        expiry_height: 900_000,
        exit_delta: 144,
        claim_exit_delta: 24,
    };
    policy.validate().unwrap();

    // Timelock ordering & MIN_CLAIM_WINDOW=12 enforcement + batch_expiry validation:
    assert_eq!(MIN_CLAIM_WINDOW, 12);
    for bad in [
        PtlcVtxoPolicy { claim_exit_delta: 11, exit_delta: 144, ..policy.clone() },
        PtlcVtxoPolicy { exit_delta: 35, claim_exit_delta: 24, ..policy.clone() },
        PtlcVtxoPolicy { exit_delta: 24, claim_exit_delta: 24, ..policy.clone() },
        PtlcVtxoPolicy { exit_delta: 12, claim_exit_delta: 24, ..policy.clone() },
        PtlcVtxoPolicy { expiry_height: 36, exit_delta: 144, claim_exit_delta: 24, ..policy.clone() },
        PtlcVtxoPolicy { expiry_height: 500_000_000, ..policy.clone() },
    ] {
        assert!(bad.validate().is_err(), "Invalid PTLC timelock ordering MUST be rejected!");
    }
    assert!(policy.validate_with_batch_expiry(900_000 + 144).is_err());
    assert!(policy.validate_with_batch_expiry(900_000 + 145).is_ok());

    let leaves = policy.all_leaf_scripts().unwrap();
    assert_eq!(leaves.len(), 3, "PtlcVtxoPolicy MUST have exactly 3 leaves!");
    assert_eq!(PtlcVtxoPolicy::NUM_LEAVES, 3);

    // Leaf 1 MUST have OP_CLTV(expiry_height) and ZERO OP_CSV (40 B, 5 instructions) so after
    // `expiry_height` `captaind` can sweep immediately on L1 (`confHeight + 0`) to safely honor
    // off-chain expired PTLC refunds without Gateway stealing via Leaf 3!
    assert_eq!(leaves[0].len(), 40, "Leaf 1 must be exact 40-byte CLTV + MuSig2(payer, server)");
    let l1_ins_count = leaves[0].instructions().count();
    assert_eq!(l1_ins_count, 5, "Leaf 1 must have exactly 5 Tapscript instructions");
    let l1_ops: Vec<_> = leaves[0]
        .instructions()
        .filter_map(|ins| match ins.unwrap() {
            Instruction::Op(op) => Some(op),
            _ => None,
        })
        .collect();
    assert!(l1_ops.contains(&OP_CLTV), "Leaf 1 must enforce OP_CLTV");
    assert!(
        !l1_ops.contains(&OP_CSV),
        "Leaf 1 MUST NOT contain OP_CSV (reverted fund-theft regression!)"
    );

    // Internal key MUST equal x-only 3-of-3 MuSig2(alice, gateway, server)
    let expected_internal =
        KeyAggContext::aggregate_unique(vec![alice_pk, gateway_pk, server_pk]).unwrap();
    let spend_info = policy.taproot_spend_info().unwrap();
    assert_eq!(
        spend_info.internal_key().serialize(),
        expected_internal.agg_xonly
    );

    // Compute the FORBIDDEN 2-of-2 `MuSig2(gateway, server)` unilateral theft key!
    let forbidden_gw_srv = KeyAggContext::aggregate_unique(vec![gateway_pk, server_pk]).unwrap();
    for (idx, leaf) in leaves.iter().enumerate() {
        // Must NOT contain the `MuSig2(gateway, server)` x-only key!
        assert!(
            !leaf
                .as_bytes()
                .windows(32)
                .any(|w| w == forbidden_gw_srv.agg_xonly),
            "Leaf {} MUST NOT contain unguarded MuSig2(gateway, server) theft key!",
            idx + 1
        );
        // Must contain ZERO hash opcodes!
        for ins in leaf.instructions() {
            if let Instruction::Op(op) = ins.unwrap() {
                assert_ne!(op, OP_SHA256);
                assert_ne!(op, OP_HASH160);
                assert_ne!(op, OP_HASH256);
            }
        }
    }

    // Verify Leaf-3 adaptor claim tx carries `0 sat` BIP-433 P2A ephemeral anchor at output [1]!
    let secp = Secp256k1::verification_only();
    let gw_dest = ScriptBuf::new_p2tr(
        &secp,
        XOnlyPublicKey::from_slice(&gateway_pk.to_xonly_with_parity().unwrap().0).unwrap(),
        None,
    );
    let prev_op = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 0);
    let (leaf3_tx, _leaf3_sh, _) = policy
        .build_adaptor_claim_tx(prev_op, 250_000, gw_dest)
        .expect("build_adaptor_claim_tx");
    assert_eq!(leaf3_tx.output.len(), 2);
    assert_eq!(leaf3_tx.output[1].value, Amount::ZERO);
    assert_eq!(leaf3_tx.output[1].script_pubkey, p2a_fee_anchor_script());

    // Genuine interactive 3-party split 3-of-3 keypath adaptor claim targeting an explicit Ark
    // `PubkeyVtxoPolicy(gateway, server, exit_delta)` output [0] + `0 sat` BIP-433 P2A anchor [1]!
    let t_ark_sec = Scalar::random(&mut rng);
    let t_ark_pt = Point::GENERATOR.smul(t_ark_sec);
    let (unsigned_tx, sh, kp_ctx) = policy
        .build_3of3_keypath_claim_tx(prev_op, 250_000)
        .expect("build_3of3_keypath_claim_tx");
    let (expected_gw_vtxo, _, _, _) =
        pubkey_vtxo_txout_checked(gateway_pk, server_pk, policy.exit_delta, 250_000).unwrap();
    assert_eq!(unsigned_tx.output.len(), 2);
    assert_eq!(unsigned_tx.output[0], expected_gw_vtxo);
    assert_eq!(unsigned_tx.output[1].value, Amount::ZERO);
    assert_eq!(unsigned_tx.output[1].script_pubkey, p2a_fee_anchor_script());

    let (sec_a, pub_a) = MuSig2SecNonce::generate_hedged(
        &mut rng,
        d_alice,
        alice_pk,
        Some(&kp_ctx.agg_xonly),
        Some(&sh),
    );
    let (sec_g, pub_g) = MuSig2SecNonce::generate_hedged(
        &mut rng,
        d_gw,
        gateway_pk,
        Some(&kp_ctx.agg_xonly),
        Some(&sh),
    );
    let (sec_s, pub_s) = MuSig2SecNonce::generate_hedged(
        &mut rng,
        d_srv,
        server_pk,
        Some(&kp_ctx.agg_xonly),
        Some(&sh),
    );
    let agg_n = MuSig2PubNonce::aggregate_bip327(&[pub_a, pub_g, pub_s]);
    let p_a = pre_sign_3of3_keypath_adaptor_partial(&policy, sec_a, d_alice, &agg_n, t_ark_pt, &sh)
        .unwrap();
    let p_g =
        pre_sign_3of3_keypath_adaptor_partial(&policy, sec_g, d_gw, &agg_n, t_ark_pt, &sh).unwrap();
    let p_s = pre_sign_3of3_keypath_adaptor_partial(&policy, sec_s, d_srv, &agg_n, t_ark_pt, &sh)
        .unwrap();
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy, p_a, &pub_a, alice_pk, &agg_n, t_ark_pt, &sh
    ));
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy, p_g, &pub_g, gateway_pk, &agg_n, t_ark_pt, &sh
    ));
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy, p_s, &pub_s, server_pk, &agg_n, t_ark_pt, &sh
    ));
    let (pre_sig, out_xonly) =
        aggregate_3of3_keypath_adaptor_presig(&policy, &[p_a, p_g, p_s], &agg_n, t_ark_pt, &sh)
            .expect("3-of-3 keypath adaptor aggregation must succeed");
    assert!(verify_3of3_keypath_adaptor_claim(&policy, &sh, t_ark_pt, &pre_sig));
    assert!(!verify_3of3_keypath_adaptor_claim(&policy, &sh, Point::IDENTITY, &pre_sig));
    // Complete 3-of-3 keypath sig ALONE once t_ark is learned!
    let (signed_tx, sig, verified_xonly) =
        complete_3of3_keypath_adaptor_claim(&policy, unsigned_tx, 250_000, t_ark_sec, &pre_sig)
            .expect("gateway alone must complete 3-of-3 keypath sig");
    assert_eq!(verified_xonly, out_xonly);
    assert_eq!(signed_tx.input[0].witness.len(), 1);
    assert_eq!(signed_tx.input[0].witness[0].len(), 64);
    assert!(verify_bip340_with_libsecp256k1(&out_xonly, &sh, &sig));
    assert_eq!(adaptor_extract(&pre_sig, &sig).unwrap(), t_ark_sec);
}

/// Audit Regression #5:
/// `AggregatedBulletproof51` (`m ∈ {1, 2, 4}`, including `k = 3` padded) passes honest values,
/// rejects inflation/tampering, and integrates cleanly into `ValueReissueProof` & `WsArkCoordinator`!
#[test]
fn test_redteam_pass2_aggregated_bulletproof51_m1_m2_m4_and_ws_ark_mode() {
    let mut rng = StdRng::seed_from_u64(0xA005_2026);
    let gens = KvacGens::<Secp256k1Group>::standard();
    let agg_gens = AggBpGens::<Secp256k1Group>::cached_or_generate();
    let ctx = b"redteam-agg-bp51";

    for (values, expected_m, expected_bytes) in [
        (vec![42_000u64], 1usize, 688usize),
        (vec![10_000, 90_000], 2, 754),
        (vec![5_000, 25_000, 70_000], 4, 820),
        (vec![10_000, 50_000, 100_000, VALUE_BOUND - 1], 4, 820),
    ] {
        let inputs: Vec<(u64, Scalar)> = values
            .iter()
            .map(|&v| (v, Scalar::random(&mut rng)))
            .collect();
        let (commits, proof) = AggregatedBulletproof51::<Secp256k1Group>::prove(
            &mut rng,
            &agg_gens,
            &gens.g,
            &gens.h,
            &inputs,
            ctx,
        )
        .unwrap();
        assert_eq!(proof.m, expected_m);
        let raw = proof.to_bytes();
        assert_eq!(raw.len(), expected_bytes);
        assert!(proof.verify(&agg_gens, &gens.g, &gens.h, &commits, ctx));

        // Tampered commit -> REJECTED!
        let mut bad_commits = commits.clone();
        bad_commits[0] = bad_commits[0].add(gens.g);
        assert!(!proof.verify(&agg_gens, &gens.g, &gens.h, &bad_commits, ctx));

        // Wrong context -> REJECTED!
        assert!(!proof.verify(&agg_gens, &gens.g, &gens.h, &commits, b"wrong-ctx"));

        // Bit-flipped proof -> REJECTED!
        let mut bad_proof = proof.clone();
        bad_proof.tau_x = bad_proof.tau_x.add(Scalar::ONE);
        assert!(!bad_proof.verify(&agg_gens, &gens.g, &gens.h, &commits, ctx));
    }

    // Out-of-range inflation (`value == VALUE_BOUND = 2^51`) MUST fail prover!
    let ovf_blind = Scalar::random(&mut rng);
    assert!(AggregatedBulletproof51::<Secp256k1Group>::prove(
        &mut rng,
        &agg_gens,
        &gens.g,
        &gens.h,
        &[(VALUE_BOUND, ovf_blind)],
        ctx,
    )
    .is_err());

    // Full `WsArkCoordinator` configured with `RangeProofMode::AggregatedBulletproof51`!
    let asp_sk = Scalar::random(&mut rng);
    let signer = Bip340SchnorrSigner::from_secret(asp_sk);
    let ad_sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
    let mut coord = WsArkCoordinator::<Secp256k1Group, _>::new_with_antidos_key(
        &mut rng,
        4005,
        0,
        10,
        10,
        500,
        900_000,
        1,
        LockMode::PtlcAdaptor,
        RangeProofMode::AggregatedBulletproof51,
        asp_sk,
        signer,
        ad_sk,
        HashSet::new(),
    );
    let p1_ctx = coord.phase1_context();
    let val_pp = coord.params.kvac_params;
    let o_sk = Scalar::random(&mut rng);
    let o_pk = Point::GENERATOR.smul(o_sk);
    let c_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let vid = rand32(&mut rng);
    let prev_outpoint = OutPoint::new(Txid::from_byte_array(vid), 0);
    let amount_sat = 200_500u64;
    let v_ser = Scalar::random(&mut rng);
    let (vreq, vst) = create_blind_issue_request::<Secp256k1Group, _>(
        &mut rng,
        Scalar::from_u64(200_000),
        v_ser,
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
        c_pk,
        &vreq,
        &[],
    );
    let own_sig = sign_bip340(&mut rng, o_sk, &own_msg);
    let (resp, _) = coord
        .register_input(
            &mut rng,
            Phase1InputRegistration {
                vtxo_id: vid,
                prev_outpoint,
                amount_sat,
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
        user_verify_and_unblind(&coord.gens, &val_pp, &vreq, &resp, &vst, &p1_ctx).unwrap();

    // Split 200,000 sat into 4 hidden change creds (m=4 -> 820 B aggregated proof!) + 50,000 public!
    let out_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
    let p2_ctx = coord.phase2_context_for_output(out_pk, test_det_eph(out_pk));
    let s_a = Scalar::random(&mut rng);
    let s_b = Scalar::random(&mut rng);
    let s_c = Scalar::random(&mut rng);
    let s_d = Scalar::random(&mut rng);
    let (agg_reissue, _) = prove_value_reissue_aggregated(
        &mut rng,
        &coord.gens,
        &val_pp,
        &[cred],
        &[(20_000, s_a), (30_000, s_b), (40_000, s_c), (60_000, s_d)],
        50_000,
        0,
        &p2_ctx,
    )
    .unwrap();
    assert_eq!(agg_reissue.agg_bulletproof.as_ref().unwrap().to_bytes().len(), 820);
    let (rcpt, chg_resps) = coord
        .register_anonymous_output(&mut rng, &agg_reissue, out_pk, test_det_eph(out_pk))
        .unwrap();
    assert!(rcpt.verify::<Bip340SchnorrSigner>(&coord.params.asp_receipt_pk));
    assert_eq!(chg_resps.len(), 4);
}

/// Audit Regression #6:
/// `ShrincsHashSigner` refuses a 2nd FORS fallback signature after 1 emergency FORS spend —
/// BOTH in RAM (`try_sign_digest`) AND across a `FileWal` crash-reload (`PersistentShrincsWal`)!
#[test]
fn test_redteam_pass2_shrincs_256_leaves_one_time_fors_ram_and_wal() {
    let mut rng = StdRng::seed_from_u64(0xA006_2026);
    let seed = rand32(&mut rng);
    let msg1 = tagged_hash("shrincs-rt", &[b"emergency-1"]);
    let msg2 = tagged_hash("shrincs-rt", &[b"emergency-2"]);

    // 1. In-RAM check
    let mut ram_signer =
        ShrincsHashSigner::from_seed_and_leaf(seed, ShrincsHashSigner::MAX_LEAVES).unwrap();
    let pk = ram_signer.public_key_bytes();
    assert!(!ram_signer.fors_spent());
    let fors1 = ram_signer.try_sign_digest(&mut rng, &msg1).unwrap();
    assert_eq!(fors1.len(), 2369);
    assert_eq!(fors1[0], 0x01);
    assert!(ShrincsHashSigner::verify_digest(&pk, &msg1, &fors1));
    assert!(ram_signer.fors_spent());
    assert_eq!(
        ram_signer.try_sign_digest(&mut rng, &msg2),
        Err(SHRINCS_FORS_SPENT_ERR),
        "2nd SHRINCS FORS signature in RAM MUST be refused!"
    );

    // 2. Durable FileWal crash-reload check!
    let dir = TempDirGuard::new("shrincs_fors_once");
    let init_signer =
        ShrincsHashSigner::from_seed_and_leaf(seed, ShrincsHashSigner::MAX_LEAVES).unwrap();
    let mut wal = PersistentShrincsWal::new(FileWal::new(&dir.path).unwrap(), init_signer).unwrap();
    let wal_fors1 = wal.sign_digest_durable(&mut rng, &msg1).unwrap();
    assert_eq!(wal_fors1[0], 0x01);
    assert!(ShrincsHashSigner::verify_digest(&pk, &msg1, &wal_fors1));
    assert!(wal.fors_spent());
    assert_eq!(
        wal.sign_digest_durable(&mut rng, &msg2),
        Err(SHRINCS_FORS_SPENT_ERR),
        "2nd SHRINCS FORS signature in WAL MUST be refused before crash!"
    );

    // Hard crash + reload strictly from disk -> `fors_spent` MUST persist and block 2nd FORS!
    drop(wal);
    let mut reloaded =
        PersistentShrincsWal::reload_after_crash(FileWal::new(&dir.path).unwrap(), seed).unwrap();
    assert_eq!(reloaded.next_leaf(), ShrincsHashSigner::MAX_LEAVES);
    assert!(reloaded.fors_spent(), "fors_spent MUST survive FileWal crash-reload!");
    assert_eq!(
        reloaded.sign_digest_durable(&mut rng, &msg2),
        Err(SHRINCS_FORS_SPENT_ERR),
        "Reloaded SHRINCS WAL MUST refuse a 2nd FORS signature after crash-reload!"
    );
}

/// Audit Regression #7:
/// `InteractiveConnectorForfeitGate` aborts pre-broadcast with exact culprit blame on 1 holdout
/// (zero hostage deadlock, zero server theft), plus checks `Radix4TreeCosignBudget`,
/// `BarkWalletPrivacyGuard` (recovery mailbox block + 4-output cap), `adaptive_wakeup_bucket`,
/// `SpendPolicy`, and WHIR `MERKLE_NODE_IV` domain verification!
#[test]
fn test_redteam_pass2_interactive_connector_forfeit_gate_and_wallet_guards() {
    let mut rng = StdRng::seed_from_u64(0xA007_2026);

    // 1. Pre-broadcast InteractiveConnectorForfeitGate
    let conn_root = OutPoint::new(Txid::from_byte_array(rand32(&mut rng)), 1);
    let inputs = vec![rand32(&mut rng), rand32(&mut rng), rand32(&mut rng), rand32(&mut rng)];
    let mut gate = InteractiveConnectorForfeitGate::new(777, conn_root, inputs.clone()).unwrap();
    assert_eq!(gate.connector_chain_root(), conn_root);
    assert_eq!(gate.connector_chain_length(), 4);

    // 3 honest users submit valid forfeits; User #2 stalls!
    gate.submit_forfeit(inputs[0], rand32(&mut rng), true).unwrap();
    gate.submit_forfeit(inputs[1], rand32(&mut rng), true).unwrap();
    gate.submit_forfeit(inputs[3], rand32(&mut rng), true).unwrap();

    // Duplicate & invalid forfeit checks
    assert!(gate.submit_forfeit(inputs[0], rand32(&mut rng), true).is_err());
    assert!(gate.submit_forfeit(inputs[2], rand32(&mut rng), false).is_err());

    match gate.finalize_pre_broadcast() {
        ConnectorGateOutcome::PreBroadcastBlameAbort {
            round_id,
            culprit_vtxo_ids,
            ..
        } => {
            assert_eq!(round_id, 777);
            assert_eq!(
                culprit_vtxo_ids,
                vec![inputs[2]],
                "1 holdout MUST trigger PreBroadcastBlameAbort blaming the exact culprit!"
            );
        }
        ConnectorGateOutcome::BroadcastAuthorized { .. } => {
            panic!("Holdout MUST NOT authorize tx_round broadcast!")
        }
    }

    // Once User #2 submits a valid forfeit in a fresh gate, 4/4 authorizes broadcast!
    let mut gate_ok = InteractiveConnectorForfeitGate::new(778, conn_root, inputs.clone()).unwrap();
    for &id in &inputs {
        gate_ok.submit_forfeit(id, rand32(&mut rng), true).unwrap();
    }
    assert_eq!(
        gate_ok.finalize_pre_broadcast(),
        ConnectorGateOutcome::BroadcastAuthorized {
            round_id: 778,
            connector_chain_root: conn_root,
            forfeited_count: 4,
        }
    );

    // 2. Radix-4 Tree Cosign Budget
    let budget = estimate_radix4_cosign_budget(100, 4, 4);
    assert_eq!(budget.total_leaves, 400);
    assert_eq!(budget.internal_nodes, 135); // 100 + 25 + 7 + 2 + 1
    assert_eq!(budget.tree_depth, 5);
    assert!(budget.total_coordinator_bytes > 0);

    // 3. BarkWalletPrivacyGuard: forbids recovery mailbox upload in Shield mode + 4-output cap
    let mut inv = WalletInventory::new();
    let v1 = WalletVtxo {
        id: rand32(&mut rng),
        amount_sat: 50_000,
        pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        taint: VtxoTaint::Clean,
    };
    let v2 = WalletVtxo {
        id: rand32(&mut rng),
        amount_sat: 50_000,
        pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        taint: VtxoTaint::Clean,
    };
    inv.add_vtxo(v1.clone());
    inv.add_vtxo(v2.clone());

    // SpendPolicy: StrictSingleClean blocks 80k across two 50k clean VTXOs, AllowMultiClean succeeds!
    let pay_hash = rand32(&mut rng);
    assert!(inv
        .select_for_ln_send_with_policy(80_000, "gw-1", pay_hash, false, SpendPolicy::StrictSingleClean)
        .is_err());
    let multi = inv
        .select_for_ln_send_with_policy(80_000, "gw-1", pay_hash, false, SpendPolicy::AllowMultiClean)
        .unwrap();
    assert_eq!(multi.len(), 2);

    let guard = BarkWalletPrivacyGuard::new(inv);
    assert_eq!(
        guard.max_round_participation_outputs,
        DEFAULT_MAX_ROUND_PARTICIPATION_OUTPUTS
    );
    assert!(
        guard.shield_mode_forbids_recovery_mailbox_upload().is_err(),
        "Shield mode MUST block m/350'/2' recovery mailbox upload!"
    );
    let big_vtxo = WalletVtxo {
        id: rand32(&mut rng),
        amount_sat: 12_345_678,
        pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        taint: VtxoTaint::PreMix,
    };
    let (denoms, residual) = guard
        .plan_refresh_participation_denoms(&[big_vtxo], 500)
        .unwrap();
    assert!(denoms.len() <= 4, "PR-1 planner MUST respect stock captaind 4-output cap!");
    assert_eq!(denoms.iter().sum::<u64>() + residual, 12_345_178);

    // 4. Adaptive wakeup bucket bit-widths
    let sample_id = [0xABu8; 33];
    assert_eq!(adaptive_wakeup_bucket(&sample_id, 500).0, 6);
    assert_eq!(adaptive_wakeup_bucket(&sample_id, 2_500).0, 8);
    assert_eq!(adaptive_wakeup_bucket(&sample_id, 10_000).0, 10);
    assert_eq!(adaptive_wakeup_bucket(&sample_id, 50_000).0, 12);

    // 5. WHIR-STARK MERKLE_NODE_IV matches SHA256("BarkShield/WHIR/MerkleNode/IV/v1")
    verify_merkle_node_iv();
}
