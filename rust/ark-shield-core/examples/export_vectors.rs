//! Deterministic Canonical Test-Vector Exporter for Bark-Shield (`spec/test_vectors.json`).
//!
//! Generates strictly valid RFC-8259 JSON with zero external serialization crates, containing:
//! 1. `tagged_hash_vectors` (BIP-340 tagged hashes + `PQ_SER_IV`, `PQ_NODE_IV`, and WHIR `MERKLE_NODE_IV`)
//! 2. `canonical_denom_vectors`
//! 3. `ptlc_policy_vector` (non-custodial 3-leaf zero-hash Taproot tree, 3-of-3 internal key, 0 hash opcodes,
//!    Leaf-1 CLTV(expiry_height) 40 B with zero CSV, `0 sat` BIP-433 P2A ephemeral anchors on both
//!    `adaptor_claim_tx` and `keypath_3of3_adaptor`, and genuine split 3-party 3-of-3 keypath adaptor)
//! 4. `shrincs_vectors` (48B pk, height-11 2,048-leaf 1,461B stateful WOTS+C sig using `Node/v3` height+index
//!    domain separation, strictly one-time 2,369B FORS fallback using `FORS/Node/v3` — 128-bit classical / 64-bit Grover PQ)
//! 5. `bulletproof_vectors` (`secp256k1` 688B, `P-521` 1,402B, `AggregatedBulletproof51` `m=4` 820B,
//!    plus `BSHW` v1 `RoundParams/v6`, `OutputInclusionReceipt`, unified unlocked `HaReissueRequest`,
//!    unified unlocked `HonestIssue/v2`, and `314 B` `AntiDosPresentation`)
//! 6. `interactive_connector_gate_vector` (honest pre-broadcast connector forfeit gate)
//! 7. `whir_stark_pq_vector` (real `log_w = 18` `Pq100` `1-in/1-chg/depth-10` `BSPQ` WHIR-STARK proof
//!    with updated `MERKLE_NODE_IV = SHA256("BarkShield/WHIR/MerkleNode/IV/v1")`)
//! 8. `stealth_and_mod500_vector` (context-bound `BarkShield/Stealth/v2` dual-key ECDH stealth
//!    addresses on both `secp256k1` and `NIST P-521`, plus mod-500 arbitrary-send plans).

use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;

use bitcoin::consensus::encode::serialize as btc_serialize;
use bitcoin::hashes::{sha256, Hash};
use bitcoin::opcodes::all::{OP_HASH160, OP_HASH256, OP_SHA256};
use bitcoin::script::Instruction;
use bitcoin::secp256k1::{Secp256k1, XOnlyPublicKey};
use bitcoin::{OutPoint, ScriptBuf, Txid};
use rand::rngs::StdRng;
use rand::{RngCore, SeedableRng};

use ark_shield_core::bulletproof::{
    AggBpGens, AggregatedBulletproof51, BpGens, BulletproofRange51,
};
use ark_shield_core::cred_backend::{
    pq_merkle_node, pq_serial_commit, pq_voucher_leaf, pq_voucher_nullifier,
    AnonCredentialBackend, HashStarkVoucherBackend, PqVoucherInputWitness, PqVoucherSpendProof,
    PqVoucherStarkStatement, StarkVoucherVerifier, TransparentRelationVerifier, PQ_NODE_IV,
    PQ_SER_IV,
};
use ark_shield_core::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use ark_shield_core::kvac::{
    ha_build_reissue_request, ha_build_reissue_request_unlocked, ha_build_show_direct,
    ha_create_blind_issue_request, ha_issuer_blind_issue, ha_issuer_blind_issue_unlocked,
    ha_user_verify_and_unblind, ha_user_verify_and_unblind_unlocked, ha_verify_reissue_unlocked,
    AntiDosPresentation, HaIssuerSecretKey, HaReissueRequest, KvacGens,
};
use ark_shield_core::oafe::{
    build_oafe_round_tx, complete_and_verify_leaf_claim, run_user_phase1_and_2b,
    run_user_phase4_forfeit, verify_all_leaf_adaptors, HarkAdaptorLeafPolicy, OafeCoordinator,
    OldVtxo,
};
use ark_shield_core::p521_group::{P521Group, P521Point, P521Scalar};
use ark_shield_core::ptlc::{
    adaptor_complete, adaptor_pre_sign, adaptor_verify_pre_sig,
    aggregate_3of3_keypath_adaptor_presig, complete_3of3_keypath_adaptor_claim,
    musig2_taproot_adaptor_roundtrip, normalize_even_y, pre_sign_3of3_keypath_adaptor_partial,
    verify_3of3_keypath_adaptor_claim, verify_3of3_keypath_adaptor_partial,
    verify_bip340_with_libsecp256k1, AdaptorPreSig, KeyAggContext, LockMode, MuSig2PubNonce,
    MuSig2SecNonce, PtlcVtxoPolicy,
};
use ark_shield_core::secp_group::{tagged_hash, Point, Scalar, Secp256k1Group};
use ark_shield_core::session::bark_adapter::{
    ConnectorGateOutcome, InteractiveConnectorForfeitGate,
};
use ark_shield_core::signer::{Bip340SchnorrSigner, ReceiptSigner, ShrincsHashSigner};
use ark_shield_core::wallet_policy::{
    count_mod500_complement_pairs, decompose_canonical_denoms, decompose_strict_canonical,
    plan_arbitrary_blinded_send, ArbitrarySendPolicyCore, StealthKeypair, StealthOutput,
    CANONICAL_DENOMS_SAT, STEALTH_TWEAK_TAG,
};
use ark_shield_core::whir_stark::octopus_merkle::{verify_merkle_node_iv, MERKLE_NODE_IV};
use ark_shield_core::whir_stark::spartan_whir::{logup_gkr_m_top, logup_gkr_n_bot, ZkPolyLayout};
use ark_shield_core::whir_stark::voucher_circuit::{
    build_pq_voucher_cs, encode_pq_voucher_publics, PqStarkProfile, PqVoucherPrivateWitness,
    VoucherCircuitShape, WhirStarkVoucherProver, WhirStarkVoucherVerifier,
};
use ark_shield_core::wire::{CanonicalWire, WIRE_VERSION};
use ark_shield_core::ws_ark::{
    blame_abort_digest, build_connector_forfeit_tx, proposal_digest, pubkey_vtxo_txout,
    AnonOutputSpec, EquivocationFraudProof, OutputInclusionReceipt, RoundParams, WsArkCoordinator,
    P2TR_DUST_SAT,
};

fn hex_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0F) as usize] as char);
    }
    out
}

fn json_u64_arr(vals: &[u64]) -> String {
    let inner: Vec<String> = vals.iter().map(|v| v.to_string()).collect();
    format!("[{}]", inner.join(", "))
}

fn json_u32_arr(vals: &[u32]) -> String {
    let inner: Vec<String> = vals.iter().map(|v| v.to_string()).collect();
    format!("[{}]", inner.join(", "))
}

fn json_usize_arr(vals: &[usize]) -> String {
    let inner: Vec<String> = vals.iter().map(|v| v.to_string()).collect();
    format!("[{}]", inner.join(", "))
}

fn json_str_arr(vals: &[String]) -> String {
    let inner: Vec<String> = vals.iter().map(|s| format!("\"{s}\"")).collect();
    format!("[{}]", inner.join(", "))
}

fn count_hash_opcodes(script: &bitcoin::Script) -> usize {
    let mut count = 0usize;
    for instr in script.instructions() {
        if let Ok(Instruction::Op(op)) = instr {
            if op == OP_SHA256 || op == OP_HASH160 || op == OP_HASH256 {
                count += 1;
            }
        }
    }
    count
}

fn rand32(rng: &mut StdRng) -> [u8; 32] {
    let mut b = [0u8; 32];
    rng.fill_bytes(&mut b);
    b
}

fn main() {
    let out_path: PathBuf = match std::env::args().nth(1) {
        Some(p) => PathBuf::from(p),
        None => {
            let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            manifest_dir
                .parent()
                .and_then(|p| p.parent())
                .expect("workspace root two levels above crate manifest")
                .join("spec")
                .join("test_vectors.json")
        }
    };

    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("create spec output directory");
    }

    // ========================================================================
    // 1. Tagged Hash Vectors + PQ Single-Block SHA-256 & WHIR Domain IVs
    // ========================================================================
    verify_merkle_node_iv();

    let blame_sample_culprits = [[0x33u8; 32]];
    let blame_sample_digest = blame_abort_digest(42, 0, &blame_sample_culprits);
    let mut blame_payload = Vec::with_capacity(48);
    blame_payload.extend_from_slice(&42u64.to_be_bytes());
    blame_payload.extend_from_slice(&0u32.to_be_bytes());
    blame_payload.extend_from_slice(&1u32.to_be_bytes());
    blame_payload.extend_from_slice(&blame_sample_culprits[0]);
    assert_eq!(
        blame_sample_digest,
        tagged_hash("BarkShield/WS-Ark/BlameAbort/v1", &[&blame_payload])
    );

    let th_cases: [(&str, Vec<u8>); 6] = [
        ("BIP0340/challenge", b"bark-shield-bip340-vector".to_vec()),
        ("BarkShield/WS-Ark/RoundParams/v6", b"round-params-vector".to_vec()),
        ("BarkShield/PQ/Leaf/v1", {
            let mut m = 100_000u64.to_be_bytes().to_vec();
            m.extend_from_slice(&[0x11u8; 32]);
            m
        }),
        ("BarkShield/PQ/NF/v1", [0x22u8; 32].to_vec()),
        ("BarkShield/WS-Ark/BlameAbort/v1", blame_payload),
        ("BarkShield/WakeupBucket/v1", Point::GENERATOR.to_compressed_bytes().to_vec()),
    ];
    let mut th_entries = Vec::new();
    for (tag, msg) in &th_cases {
        let digest = tagged_hash(tag, &[msg]);
        th_entries.push(format!(
            "      {{\"tag\": \"{tag}\", \"msg_hex\": \"{}\", \"digest_hex\": \"{}\"}}",
            hex_encode(msg),
            hex_encode(&digest)
        ));
    }

    // Verify NUMS domain IV derivations match `PQ_SER_IV`, `PQ_NODE_IV`, and `MERKLE_NODE_IV`
    let ser_iv_hash = sha256::Hash::hash(b"BarkShield/PQ/Ser/IV/v2").to_byte_array();
    let node_iv_hash = sha256::Hash::hash(b"BarkShield/PQ/Node/IV/v2").to_byte_array();
    let whir_iv_hash = sha256::Hash::hash(b"BarkShield/WHIR/MerkleNode/IV/v1").to_byte_array();
    for i in 0..8 {
        assert_eq!(
            u32::from_be_bytes(ser_iv_hash[4 * i..4 * i + 4].try_into().unwrap()),
            PQ_SER_IV[i]
        );
        assert_eq!(
            u32::from_be_bytes(node_iv_hash[4 * i..4 * i + 4].try_into().unwrap()),
            PQ_NODE_IV[i]
        );
        assert_eq!(
            u32::from_be_bytes(whir_iv_hash[4 * i..4 * i + 4].try_into().unwrap()),
            MERKLE_NODE_IV[i]
        );
    }
    let pq_left = [0x12u8; 32];
    let pq_right = [0x34u8; 32];
    let pq_ser_out = pq_serial_commit(&pq_left, &pq_right);
    let pq_node_out = pq_merkle_node(&pq_left, &pq_right);

    // ========================================================================
    // 2. Canonical Denomination Vectors
    // ========================================================================
    let denom_inputs = [
        0u64,
        499,
        500,
        1_234,
        137_450,
        12_345_678,
        300_000_000,
        1_234_567_890,
    ];
    let mut denom_entries = Vec::new();
    for amt in denom_inputs {
        let (strict_outs, residual) = decompose_strict_canonical(amt);
        let flex_outs = decompose_canonical_denoms(amt);
        assert_eq!(strict_outs.iter().sum::<u64>() + residual, amt);
        denom_entries.push(format!(
            "      {{\"amount_sat\": {amt}, \"strict_outputs_sat\": {}, \"private_residual_sat\": {residual}, \"canonical_outputs_sat\": {}}}",
            json_u64_arr(&strict_outs),
            json_u64_arr(&flex_outs),
        ));
    }

    let pr1_cases: [(u64, usize); 5] = [
        (1_000_200, 4),
        (500_000_200, 4),
        (700, 4),
        (1_200, 4),
        (150_200, 4),
    ];
    let mut pr1_entries = Vec::new();
    for (amt, max_out) in pr1_cases {
        let (clean, quar) =
            ark_shield_core::verified_core::quarantine::plan_pr1_stock_refresh_outputs(amt, max_out);
        let q_json = match quar {
            Some(q) => q.to_string(),
            None => "null".to_string(),
        };
        assert_eq!(clean.iter().sum::<u64>() + quar.unwrap_or(0), amt);
        pr1_entries.push(format!(
            "      {{\"amount_sat\": {amt}, \"max_outputs\": {max_out}, \"clean_outputs_sat\": {}, \"quarantined_sat\": {q_json}}}",
            json_u64_arr(&clean),
        ));
    }

    // ========================================================================
    // 3. Non-Custodial 3-Leaf Zero-Hash PTLC Policy Vector
    // ========================================================================
    let mut ptlc_rng = StdRng::seed_from_u64(0xB501_0003);
    let alice_sk = Scalar::random(&mut ptlc_rng);
    let gw_sk = Scalar::random(&mut ptlc_rng);
    let srv_sk = Scalar::random(&mut ptlc_rng);
    let policy = PtlcVtxoPolicy {
        alice_pk: Point::GENERATOR.smul(alice_sk),
        gateway_pk: Point::GENERATOR.smul(gw_sk),
        server_pk: Point::GENERATOR.smul(srv_sk),
        expiry_height: 900_000,
        exit_delta: 144,
        claim_exit_delta: 24,
    };
    policy.validate().expect("valid 3-leaf PTLC policy");
    let internal_3of3_ctx =
        KeyAggContext::aggregate_unique(vec![policy.alice_pk, policy.gateway_pk, policy.server_pk])
            .expect("3-of-3 internal key");
    let leaf1 = policy.leaf1_cosign_refund_script().expect("leaf1");
    let leaf2 = policy.leaf2_emergency_refund_script().expect("leaf2");
    let (leaf3, _) = policy.leaf3_adaptor_emergency_claim_script().expect("leaf3");
    let all_leaves = policy.all_leaf_scripts().expect("all_leaf_scripts");
    assert_eq!(all_leaves.len(), PtlcVtxoPolicy::NUM_LEAVES);
    assert_eq!(all_leaves.len(), 3);

    // Explicitly assert NO unguarded `MuSig2(gateway, server)` unilateral theft leaf exists!
    let gw_srv_ctx =
        KeyAggContext::aggregate_unique(vec![policy.gateway_pk, policy.server_pk]).unwrap();
    for leaf in &all_leaves {
        assert!(
            !leaf
                .as_bytes()
                .windows(32)
                .any(|w| w == gw_srv_ctx.agg_xonly),
            "3-leaf PtlcVtxoPolicy MUST NOT contain any MuSig2(gateway, server) theft key!"
        );
    }

    let hash_opcodes_total =
        count_hash_opcodes(&leaf1) + count_hash_opcodes(&leaf2) + count_hash_opcodes(&leaf3);
    assert_eq!(hash_opcodes_total, 0, "PTLC scripts MUST contain ZERO hash opcodes");

    let ptlc_amount_sat = 250_000u64;
    let ptlc_txout = policy.txout(ptlc_amount_sat).expect("ptlc txout");
    let policy_wire = policy.to_wire_bytes();
    assert!(PtlcVtxoPolicy::from_wire_bytes(&policy_wire).is_ok());

    let adaptor_secret = Scalar::random(&mut ptlc_rng);
    let adaptor_point = Point::GENERATOR.smul(adaptor_secret);
    let adaptor_msg = tagged_hash("BarkShield/Vector/PTLC/v1", &[b"adaptor-sighash"]);
    let (_, _, alice_xonly, _) = normalize_even_y(alice_sk).unwrap();
    let pre_sig = adaptor_pre_sign(&mut ptlc_rng, alice_sk, adaptor_point, &adaptor_msg).unwrap();
    assert!(adaptor_verify_pre_sig(&alice_xonly, adaptor_point, &adaptor_msg, &pre_sig));
    let completed_sig = adaptor_complete(&pre_sig, adaptor_secret);
    assert!(verify_bip340_with_libsecp256k1(&alice_xonly, &adaptor_msg, &completed_sig));
    let pre_sig_wire = pre_sig.to_wire_bytes();
    assert_eq!(AdaptorPreSig::from_wire_bytes(&pre_sig_wire).unwrap(), pre_sig);

    // Leaf-3 adaptor emergency claim tx (TRUC v3 + 0 sat BIP-433 P2A ephemeral anchor!)
    let ptlc_prev_op = OutPoint::new(Txid::from_byte_array([0x55u8; 32]), 0);
    let secp_verify = Secp256k1::verification_only();
    let gw_dest_spk = ScriptBuf::new_p2tr(
        &secp_verify,
        XOnlyPublicKey::from_slice(&policy.gateway_pk.to_xonly_with_parity().unwrap().0).unwrap(),
        None,
    );
    let (adaptor_claim_tx, adaptor_claim_sh, _leaf3_script_check) = policy
        .build_adaptor_claim_tx(ptlc_prev_op, ptlc_amount_sat, gw_dest_spk)
        .expect("build_adaptor_claim_tx");
    let adaptor_claim_tx_bytes = btc_serialize(&adaptor_claim_tx);
    let (leaf3_presig, leaf3_agg_xonly) = musig2_taproot_adaptor_roundtrip(
        &mut ptlc_rng,
        alice_sk,
        gw_sk,
        None,
        adaptor_point,
        &adaptor_claim_sh,
    )
    .expect("leaf3 adaptor roundtrip");
    let leaf3_completed_sig = adaptor_complete(&leaf3_presig, adaptor_secret);
    assert!(verify_bip340_with_libsecp256k1(
        &leaf3_agg_xonly,
        &adaptor_claim_sh,
        &leaf3_completed_sig
    ));
    let leaf3_wit_stack = policy
        .build_leaf3_tapscript_witness(&leaf3_completed_sig)
        .expect("leaf3 tapscript witness");
    assert_eq!(leaf3_wit_stack.len(), 3);
    let leaf3_cb_bytes = leaf3_wit_stack[2].clone();
    let leaf3_wit_hex: Vec<String> = leaf3_wit_stack.iter().map(|w| hex_encode(w)).collect();

    // Genuine split 3-party interactive 3-of-3 keypath adaptor claim targeting Ark
    // `PubkeyVtxoPolicy(gateway, server, exit_delta)` output [0] + `0 sat` P2A anchor [1]!
    let (kp3_tx, kp3_sh, kp3_ctx) = policy
        .build_3of3_keypath_claim_tx(ptlc_prev_op, ptlc_amount_sat)
        .expect("build_3of3_keypath_claim_tx");
    let kp3_tx_bytes = btc_serialize(&kp3_tx);
    let kp3_target_vtxo_spk = kp3_tx.output[0].script_pubkey.as_bytes().to_vec();
    let (kp3_sec_a, kp3_pub_a) = MuSig2SecNonce::generate_hedged(
        &mut ptlc_rng,
        alice_sk,
        policy.alice_pk,
        Some(&kp3_ctx.agg_xonly),
        Some(&kp3_sh),
    );
    let (kp3_sec_g, kp3_pub_g) = MuSig2SecNonce::generate_hedged(
        &mut ptlc_rng,
        gw_sk,
        policy.gateway_pk,
        Some(&kp3_ctx.agg_xonly),
        Some(&kp3_sh),
    );
    let (kp3_sec_s, kp3_pub_s) = MuSig2SecNonce::generate_hedged(
        &mut ptlc_rng,
        srv_sk,
        policy.server_pk,
        Some(&kp3_ctx.agg_xonly),
        Some(&kp3_sh),
    );
    let kp3_agg_n = MuSig2PubNonce::aggregate_bip327(&[kp3_pub_a, kp3_pub_g, kp3_pub_s]);
    let kp3_part_a = pre_sign_3of3_keypath_adaptor_partial(
        &policy,
        kp3_sec_a,
        alice_sk,
        &kp3_agg_n,
        adaptor_point,
        &kp3_sh,
    )
    .expect("alice 3of3 partial");
    let kp3_part_g = pre_sign_3of3_keypath_adaptor_partial(
        &policy,
        kp3_sec_g,
        gw_sk,
        &kp3_agg_n,
        adaptor_point,
        &kp3_sh,
    )
    .expect("gateway 3of3 partial");
    let kp3_part_s = pre_sign_3of3_keypath_adaptor_partial(
        &policy,
        kp3_sec_s,
        srv_sk,
        &kp3_agg_n,
        adaptor_point,
        &kp3_sh,
    )
    .expect("server 3of3 partial");
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy,
        kp3_part_a,
        &kp3_pub_a,
        policy.alice_pk,
        &kp3_agg_n,
        adaptor_point,
        &kp3_sh
    ));
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy,
        kp3_part_g,
        &kp3_pub_g,
        policy.gateway_pk,
        &kp3_agg_n,
        adaptor_point,
        &kp3_sh
    ));
    assert!(verify_3of3_keypath_adaptor_partial(
        &policy,
        kp3_part_s,
        &kp3_pub_s,
        policy.server_pk,
        &kp3_agg_n,
        adaptor_point,
        &kp3_sh
    ));
    let (kp3_presig, kp3_out_xonly) = aggregate_3of3_keypath_adaptor_presig(
        &policy,
        &[kp3_part_a, kp3_part_g, kp3_part_s],
        &kp3_agg_n,
        adaptor_point,
        &kp3_sh,
    )
    .expect("aggregate 3of3 keypath presig");
    assert!(verify_3of3_keypath_adaptor_claim(
        &policy,
        &kp3_sh,
        adaptor_point,
        &kp3_presig
    ));
    let (_kp3_signed_tx, kp3_completed_sig, kp3_verified_xonly) =
        complete_3of3_keypath_adaptor_claim(
            &policy,
            kp3_tx,
            ptlc_amount_sat,
            adaptor_secret,
            &kp3_presig,
        )
        .expect("complete 3of3 keypath adaptor");
    assert_eq!(kp3_verified_xonly, kp3_out_xonly);
    assert!(verify_bip340_with_libsecp256k1(
        &kp3_out_xonly,
        &kp3_sh,
        &kp3_completed_sig
    ));
    let kp3_presig_wire = kp3_presig.to_wire_bytes();
    let kp3_pub_a_bytes = [
        kp3_pub_a.r1.to_compressed_bytes(),
        kp3_pub_a.r2.to_compressed_bytes(),
    ]
    .concat();
    let kp3_pub_g_bytes = [
        kp3_pub_g.r1.to_compressed_bytes(),
        kp3_pub_g.r2.to_compressed_bytes(),
    ]
    .concat();
    let kp3_pub_s_bytes = [
        kp3_pub_s.r1.to_compressed_bytes(),
        kp3_pub_s.r2.to_compressed_bytes(),
    ]
    .concat();
    let (kp3_agg_r1, kp3_agg_r2) = kp3_agg_n.to_compressed_pair();
    let kp3_agg_bytes = [kp3_agg_r1, kp3_agg_r2].concat();

    // ========================================================================
    // 4. SHRINCS Vectors (Height-11 2,048-Leaf Stateful 1,461 B + One-Time-Only FORS 2,369 B)
    // ========================================================================
    let mut shrincs_rng = StdRng::seed_from_u64(0xB501_0004);
    let shrincs_seed = [0x5A; 32];
    let mut shrincs = ShrincsHashSigner::from_seed(shrincs_seed);
    let shrincs_pk = shrincs.public_key_bytes();
    assert_eq!(shrincs_pk.len(), 48);
    assert_eq!(ShrincsHashSigner::TREE_HEIGHT, 11);
    assert_eq!(ShrincsHashSigner::MAX_LEAVES, 2048);
    assert_eq!(ShrincsHashSigner::STATEFUL_SIG_BYTES, 1461);
    assert_eq!(ShrincsHashSigner::FORS_SIG_BYTES, 2369);
    let shrincs_msg = tagged_hash("BarkShield/Vector/SHRINCS/v1", &[b"receipt-digest"]);

    let stateful_sig = shrincs
        .try_sign_digest(&mut shrincs_rng, &shrincs_msg)
        .expect("stateful leaf 0");
    assert_eq!(stateful_sig.len(), 1461);
    assert_eq!(stateful_sig[0], 0x00);
    assert!(ShrincsHashSigner::verify_digest(&shrincs_pk, &shrincs_msg, &stateful_sig));
    let next_leaf_after_stateful = shrincs.next_leaf();
    assert_eq!(next_leaf_after_stateful, 1);

    // Advance cleanly to leaf 2,048 -> 1st FORS emergency signature succeeds; 2nd FORS is REJECTED!
    let mut shrincs_exhausted =
        ShrincsHashSigner::from_seed_and_leaf(shrincs_seed, ShrincsHashSigner::MAX_LEAVES)
            .expect("exhausted signer");
    let stateless_fors_sig = shrincs_exhausted
        .try_sign_digest(&mut shrincs_rng, &shrincs_msg)
        .expect("1st emergency FORS signature");
    assert_eq!(stateless_fors_sig.len(), 2369);
    assert_eq!(stateless_fors_sig[0], 0x01);
    assert!(ShrincsHashSigner::verify_digest(
        &shrincs_pk,
        &shrincs_msg,
        &stateless_fors_sig
    ));
    assert!(shrincs_exhausted.fors_spent());
    assert!(
        shrincs_exhausted
            .try_sign_digest(&mut shrincs_rng, &shrincs_msg)
            .is_err(),
        "2nd SHRINCS FORS fallback signature MUST be refused!"
    );
    let next_leaf_after_fallback = shrincs_exhausted.next_leaf();

    // ========================================================================
    // 5. Bulletproof & AggregatedBulletproof51 (m=4, 820 B) & KVAC Wire Vectors
    // ========================================================================
    let mut bp_rng = StdRng::seed_from_u64(0xB501_0005);
    let bp_value_sat = 123_456_789u64;
    let bp_ctx = b"BarkShield/Vector/BP51/v1";

    let secp_gens = KvacGens::<Secp256k1Group>::standard();
    let secp_bp_gens = BpGens::<Secp256k1Group>::cached_or_generate();
    let secp_blind = Scalar::random(&mut bp_rng);
    let (secp_commit, secp_bp) = BulletproofRange51::<Secp256k1Group>::prove(
        &mut bp_rng,
        &secp_bp_gens,
        &secp_gens.g,
        &secp_gens.h,
        bp_value_sat,
        secp_blind,
        bp_ctx,
    )
    .unwrap();
    let secp_bp_raw = secp_bp.to_bytes();
    assert_eq!(secp_bp_raw.len(), 688);
    assert!(secp_bp.verify(&secp_bp_gens, &secp_gens.g, &secp_gens.h, secp_commit, bp_ctx));
    let secp_bp_wire = secp_bp.to_wire_bytes();
    assert_eq!(
        BulletproofRange51::<Secp256k1Group>::from_wire_bytes(&secp_bp_wire).unwrap(),
        secp_bp
    );

    let p521_gens = KvacGens::<P521Group>::standard();
    let p521_bp_gens = BpGens::<P521Group>::cached_or_generate();
    let p521_blind = <P521Group as PrimeGroup>::Scalar::random(&mut bp_rng);
    let (p521_commit, p521_bp) = BulletproofRange51::<P521Group>::prove(
        &mut bp_rng,
        &p521_bp_gens,
        &p521_gens.g,
        &p521_gens.h,
        bp_value_sat,
        p521_blind,
        bp_ctx,
    )
    .unwrap();
    let p521_bp_raw = p521_bp.to_bytes();
    assert_eq!(p521_bp_raw.len(), 1402);
    assert!(p521_bp.verify(&p521_bp_gens, &p521_gens.g, &p521_gens.h, p521_commit, bp_ctx));
    let p521_bp_wire = p521_bp.to_wire_bytes();
    assert_eq!(
        BulletproofRange51::<P521Group>::from_wire_bytes(&p521_bp_wire).unwrap(),
        p521_bp
    );

    // 5B-2. Packed66 P-521 Schnorr & Parity-Free Packed66 Adaptor vectors
    let mut p521_pk66_rng = StdRng::seed_from_u64(0x5210_6601);
    let mut p521_schnorr = ark_shield_core::signer::P521SchnorrSigner::random(&mut p521_pk66_rng);
    let p521_schnorr_pk = p521_schnorr.public_key_bytes();
    assert_eq!(p521_schnorr_pk.len(), 66);
    let p521_schnorr_msg = tagged_hash("BarkShield/Vector/P521Packed66/v1", &[b"schnorr"]);
    let p521_schnorr_sig = p521_schnorr.sign_digest(&mut p521_pk66_rng, &p521_schnorr_msg);
    assert_eq!(p521_schnorr_sig.len(), 132);
    assert!(ark_shield_core::signer::P521SchnorrSigner::verify_digest(
        &p521_schnorr_pk,
        &p521_schnorr_msg,
        &p521_schnorr_sig
    ));
    let p521_ad_d = <P521Group as PrimeGroup>::Scalar::random(&mut p521_pk66_rng);
    let p521_ad_t = <P521Group as PrimeGroup>::Scalar::random(&mut p521_pk66_rng);
    let p521_ad_t_pt = <P521Group as PrimeGroup>::Point::GENERATOR.smul(p521_ad_t);
    let p521_ad_t_packed = p521_ad_t_pt.to_packed66().unwrap();
    let p521_ad_msg = tagged_hash("BarkShield/Vector/P521Packed66/v1", &[b"adaptor"]);
    let (p521_ad_ps, p521_ad_pk) =
        ark_shield_core::ptlc::p521_packed_adaptor_pre_sign(&mut p521_pk66_rng, p521_ad_d, p521_ad_t_pt, &p521_ad_msg)
            .unwrap();
    assert!(ark_shield_core::ptlc::p521_packed_adaptor_verify_pre_sig(
        &p521_ad_pk,
        p521_ad_t_pt,
        &p521_ad_msg,
        &p521_ad_ps
    ));
    let p521_ad_sig = ark_shield_core::ptlc::p521_packed_adaptor_complete(&p521_ad_ps, p521_ad_t);
    assert!(ark_shield_core::ptlc::p521_packed_adaptor_verify(&p521_ad_pk, &p521_ad_msg, &p521_ad_sig));
    assert_eq!(
        ark_shield_core::ptlc::p521_packed_adaptor_extract(&p521_ad_ps, &p521_ad_sig),
        Some(p521_ad_t)
    );

    // AggregatedBulletproof51 (m = 4, 820 B on secp256k1 — 3.36x smaller than 4 × 688 B!)
    let agg_bp_gens = AggBpGens::<Secp256k1Group>::cached_or_generate();
    let agg_ctx = b"BarkShield/Vector/AggBP51-m4/v1";
    let agg_values_sat: [u64; 4] = [10_000, 50_000, 100_000, 250_000];
    let agg_blinds: Vec<Scalar> = (0..4).map(|_| Scalar::random(&mut bp_rng)).collect();
    let agg_inputs: Vec<(u64, Scalar)> = agg_values_sat
        .iter()
        .copied()
        .zip(agg_blinds.iter().copied())
        .collect();
    let (agg_commits, agg_bp) = AggregatedBulletproof51::<Secp256k1Group>::prove(
        &mut bp_rng,
        &agg_bp_gens,
        &secp_gens.g,
        &secp_gens.h,
        &agg_inputs,
        agg_ctx,
    )
    .unwrap();
    assert_eq!(agg_bp.m, 4);
    let agg_bp_raw = agg_bp.to_bytes();
    assert_eq!(agg_bp_raw.len(), 820);
    assert!(agg_bp.verify(&agg_bp_gens, &secp_gens.g, &secp_gens.h, &agg_commits, agg_ctx));
    let agg_bp_wire = agg_bp.to_wire_bytes();
    assert_eq!(
        AggregatedBulletproof51::<Secp256k1Group>::from_wire_bytes(&agg_bp_wire).unwrap(),
        agg_bp
    );
    let agg_blinds_hex: Vec<String> = agg_blinds
        .iter()
        .map(|b| hex_encode(&b.to_be_bytes()))
        .collect();
    let agg_commits_hex: Vec<String> = agg_commits
        .iter()
        .map(|c| hex_encode(&c.to_compressed_bytes()))
        .collect();

    // Wire vectors: RoundParams, OutputInclusionReceipt, compact Bulletproof51 ValueReissueProof
    let asp_l1_sk = Scalar::random(&mut bp_rng);
    let round_signer = ShrincsHashSigner::from_seed([0x66; 32]);
    let mut coord = WsArkCoordinator::<Secp256k1Group, ShrincsHashSigner>::new(
        &mut bp_rng,
        1001,
        0,
        77,
        1_000,
        910_000,
        2,
        LockMode::PtlcAdaptor,
        asp_l1_sk,
        round_signer,
        HashSet::new(),
    );
    let wire_round_params = coord.params.to_wire_bytes();
    let dec_params = RoundParams::<Secp256k1Group>::from_wire_bytes(&wire_round_params).unwrap();
    assert_eq!(dec_params.to_wire_bytes(), wire_round_params);
    assert_eq!(dec_params.signer_scheme, coord.params.signer_scheme);
    assert!(dec_params.verify_asp_sig::<ShrincsHashSigner>());

    let out_spec = AnonOutputSpec {
        output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut bp_rng)),
        amount_sat: 50_000,
        ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut bp_rng)),
    };
    let mut receipt = OutputInclusionReceipt {
        round_id: coord.params.round_id,
        attempt_seq: coord.params.attempt_seq,
        output: out_spec,
        idempotency_nf: Point::GENERATOR
            .smul(Scalar::random(&mut bp_rng))
            .to_compressed_bytes()
            .to_vec(),
        asp_sig: Vec::new(),
    };
    receipt.asp_sig = coord
        .receipt_signer
        .sign_digest(&mut bp_rng, &receipt.digest());
    let wire_receipt = receipt.to_wire_bytes();
    let dec_receipt = OutputInclusionReceipt::from_wire_bytes(&wire_receipt).unwrap();
    assert_eq!(dec_receipt, receipt);
    assert!(dec_receipt.verify::<ShrincsHashSigner>(&coord.params.asp_receipt_pk));

    let kvac_sk = HaIssuerSecretKey::<Secp256k1Group>::random(&mut bp_rng);
    let kvac_pp = kvac_sk.public_params(&secp_gens);
    let kvac_pp_wire = kvac_pp.to_wire_bytes();
    let reissue_ctx = b"vec-p2";
    let honest_issue_ctx = b"vec-p1";
    let (v_req, v_st, _) = ha_create_blind_issue_request::<Secp256k1Group, _>(
        &mut bp_rng,
        100_000,
        true,
        honest_issue_ctx,
    )
    .unwrap();
    let v_resp =
        ha_issuer_blind_issue_unlocked(&mut bp_rng, &kvac_sk, &v_req, honest_issue_ctx).unwrap();
    let v_cred = ha_user_verify_and_unblind_unlocked(
        &kvac_pp,
        &v_req,
        &v_resp,
        &v_st,
        100_000,
        honest_issue_ctx,
    )
    .unwrap();
    let honest_issue_req_wire = v_req.to_wire_bytes();
    let honest_issue_resp_wire = v_resp.to_wire_bytes();
    let (reissue_compact, _) = ha_build_reissue_request_unlocked(
        &mut bp_rng,
        &kvac_pp,
        &[&v_cred],
        &[50_000],
        50_000,
        reissue_ctx,
    )
    .unwrap();
    let wire_reissue_compact = reissue_compact.to_wire_bytes();
    let dec_reissue = HaReissueRequest::<Secp256k1Group>::from_wire_bytes(&wire_reissue_compact)
        .expect("decode unified reissue");
    ha_verify_reissue_unlocked(&kvac_sk, &dec_reissue, reissue_ctx)
        .expect("verify unified reissue");

    // Unlocked epoch-scoped AntiDosPresentation vector (314 B BSHW v1)
    let ad_epoch = 77u64;
    let ad_issue_ctx = b"vec-ad-issue";
    let ad_pay_hash = [0x9Au8; 32];
    let (ad_req, ad_st, _) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(&mut bp_rng, ad_epoch, true, ad_issue_ctx)
            .unwrap();
    let ad_resp =
        ha_issuer_blind_issue_unlocked(&mut bp_rng, &kvac_sk, &ad_req, ad_issue_ctx).unwrap();
    let ad_cred = ha_user_verify_and_unblind_unlocked(
        &kvac_pp,
        &ad_req,
        &ad_resp,
        &ad_st,
        ad_epoch,
        ad_issue_ctx,
    )
    .unwrap();
    let ad_pres =
        AntiDosPresentation::build(&mut bp_rng, &kvac_pp, &ad_cred, ad_epoch, ad_pay_hash)
            .unwrap();
    let ad_pres_wire = ad_pres.to_wire_bytes();
    assert_eq!(ad_pres_wire.len(), 314);
    let ad_pres_wire_hex = hex_encode(&ad_pres_wire);

    // ========================================================================
    // 6. InteractiveConnectorForfeitGate Pre-Broadcast Vector (pre-broadcast connector forfeit gate)
    // ========================================================================
    let gate_round_id = 42u64;
    let conn_root_txid_bytes = [0xC0u8; 32];
    let conn_root = OutPoint::new(Txid::from_byte_array(conn_root_txid_bytes), 1);
    let gate_inputs = [[0xA1u8; 32], [0xA2u8; 32], [0xA3u8; 32]];
    let mut gate =
        InteractiveConnectorForfeitGate::new(gate_round_id, conn_root, gate_inputs.to_vec())
            .expect("create InteractiveConnectorForfeitGate");
    gate.submit_forfeit(gate_inputs[0], [0xF1u8; 32], true)
        .unwrap();
    gate.submit_forfeit(gate_inputs[1], [0xF2u8; 32], true)
        .unwrap();
    // Holdout input #2 -> MUST abort PRE-BROADCAST blaming exact culprit gate_inputs[2]
    let holdout_outcome = gate.finalize_pre_broadcast();
    let holdout_culprit = match holdout_outcome {
        ConnectorGateOutcome::PreBroadcastBlameAbort {
            culprit_vtxo_ids, ..
        } => {
            assert_eq!(culprit_vtxo_ids, vec![gate_inputs[2]]);
            culprit_vtxo_ids[0]
        }
        ConnectorGateOutcome::BroadcastAuthorized { .. } => {
            panic!("2/3 forfeits MUST NOT authorize broadcast!")
        }
    };
    // 3rd/final forfeit -> authorizes L1 broadcast of tx_round!
    gate.submit_forfeit(gate_inputs[2], [0xF3u8; 32], true)
        .unwrap();
    match gate.finalize_pre_broadcast() {
        ConnectorGateOutcome::BroadcastAuthorized {
            round_id,
            connector_chain_root,
            forfeited_count,
        } => {
            assert_eq!(round_id, gate_round_id);
            assert_eq!(connector_chain_root, conn_root);
            assert_eq!(forfeited_count, 3);
        }
        ConnectorGateOutcome::PreBroadcastBlameAbort { reason, .. } => {
            panic!("3/3 valid forfeits MUST authorize broadcast: {reason}")
        }
    }
    let gate_inputs_hex: Vec<String> = gate_inputs.iter().map(|id| hex_encode(id)).collect();

    // ========================================================================
    // 7. Real `log_w = 18` `Pq100` WHIR-STARK Voucher Proof (new MERKLE_NODE_IV!)
    // ========================================================================
    let mut pq_rng = StdRng::seed_from_u64(0xB501_0006);
    let mut pq_backend = HashStarkVoucherBackend::new(TransparentRelationVerifier);
    let pq_ctx = b"BarkShield/Vector/PQ-WHIR-STARK/Depth10/v1";

    let target_idx = 42usize;
    let mut chosen = None;
    for i in 0..550usize {
        let ser = rand32(&mut pq_rng);
        let salt = rand32(&mut pq_rng);
        let sc = pq_serial_commit(&ser, &salt);
        let amt = 100_000u64;
        let idx = pq_backend
            .issue_value_credential(&mut pq_rng, &sc, amt, pq_ctx)
            .unwrap();
        if i == target_idx {
            chosen = Some((idx, amt, ser, salt));
        }
    }
    let (idx, in_amt, in_ser, in_salt) = chosen.expect("target voucher issued");
    let merkle_root = pq_backend.value_merkle_root();
    let merkle_path =
        HashStarkVoucherBackend::<TransparentRelationVerifier>::merkle_path_for(
            &pq_backend.value_leaves,
            idx,
        );
    let merkle_depth = merkle_path.len();
    assert_eq!(merkle_depth, 10, "550 leaves pads to 2^10 = 1024 (depth 10)");

    let public_out_sat = 50_000u64;
    let fee_sat = 1_000u64;
    let chg_amt = in_amt - public_out_sat - fee_sat;
    let chg_ser = rand32(&mut pq_rng);
    let chg_salt = rand32(&mut pq_rng);
    let chg_sc = pq_serial_commit(&chg_ser, &chg_salt);

    let stmt = PqVoucherStarkStatement {
        merkle_root,
        nullifiers: vec![pq_voucher_nullifier(&in_ser)],
        public_out_sat,
        fee_sat,
        change_leaf_commits: vec![pq_voucher_leaf(chg_amt, &chg_sc)],
        context_digest: tagged_hash("BarkShield/PQ/Ctx/v1", &[pq_ctx]),
    };
    let wit = PqVoucherPrivateWitness {
        inputs: vec![PqVoucherInputWitness {
            amount_sat: in_amt,
            serial: in_ser,
            salt: in_salt,
            leaf_index: idx,
            merkle_path,
        }],
        change_amounts: vec![chg_amt],
        change_serial_commits: vec![chg_sc],
    };

    let shape = VoucherCircuitShape {
        n_in: 1,
        n_chg: 1,
        merkle_depth,
    };
    let (cs_tmpl, journal, pub_inputs) = build_pq_voucher_cs(shape, None).unwrap();
    let (stmt_journal, stmt_pub_inputs) = encode_pq_voucher_publics(&stmt, merkle_depth);
    assert_eq!(journal.len(), stmt_journal.len());
    assert_eq!(pub_inputs.len(), stmt_pub_inputs.len());
    let layout = ZkPolyLayout::compute(&cs_tmpl);
    assert_eq!(layout.log_w, 18, "1-in/1-chg/depth-10 MUST have log_w = 18");
    let l_len = cs_tmpl.lookups.len();
    let t_len = layout.t_len;
    let n_bot = logup_gkr_n_bot(l_len, t_len);
    let m_bot = n_bot.trailing_zeros() as usize;
    let m_top = logup_gkr_m_top(m_bot);
    let cfg = PqStarkProfile::Pq100.build_whir_config(layout.log_w);
    assert_eq!(cfg.num_vars, 18);

    let prover = WhirStarkVoucherProver::new(PqStarkProfile::Pq100);
    let (pq_proof, pq_stats) = prover.prove_voucher_spend(&stmt, &wit).expect("prove PQ100");
    assert_eq!(pq_stats.log_w, 18);

    // Independently verify via `WhirStarkVoucherVerifier` AND canonical wire roundtrip!
    let verifier = WhirStarkVoucherVerifier::new(PqStarkProfile::Pq100);
    verifier
        .verify_voucher_stark(&stmt, &pq_proof)
        .expect("PQ WHIR-STARK proof must verify");
    let pq_spend = PqVoucherSpendProof {
        stmt: stmt.clone(),
        stark_proof_bytes: pq_proof.clone(),
    };
    let pq_spend_wire = pq_spend.to_wire_bytes();
    assert_eq!(
        PqVoucherSpendProof::from_wire_bytes(&pq_spend_wire)
            .unwrap()
            .stark_proof_bytes,
        pq_proof
    );

    let nullifiers_hex: Vec<String> = stmt.nullifiers.iter().map(|n| hex_encode(n)).collect();
    let changes_hex: Vec<String> = stmt
        .change_leaf_commits
        .iter()
        .map(|c| hex_encode(c))
        .collect();
    let gkr_starts_json: Vec<String> = layout
        .gkr_mask_starts
        .iter()
        .map(|&(s, m, d)| format!("[{s}, {m}, {d}]"))
        .collect();

    let (forfeit_vtxo_txout, _, _) =
        pubkey_vtxo_txout(policy.alice_pk, policy.server_pk, 12, 100_000);
    let forfeit_asp_xonly =
        XOnlyPublicKey::from_slice(&policy.server_pk.to_xonly_with_parity().unwrap().0).unwrap();
    let (forfeit_tx, forfeit_sh) = build_connector_forfeit_tx(
        OutPoint::new(Txid::from_byte_array([0x66u8; 32]), 0),
        100_000,
        forfeit_vtxo_txout.script_pubkey.clone(),
        OutPoint::new(Txid::from_byte_array([0x77u8; 32]), 1),
        forfeit_asp_xonly,
    );
    assert_eq!(forfeit_tx.output[0].value.to_sat(), 100_000 + P2TR_DUST_SAT);
    assert_eq!(forfeit_tx.output[1].value.to_sat(), 0);
    let forfeit_tx_bytes = btc_serialize(&forfeit_tx);

    // ========================================================================
    // ========================================================================
    // 7. ECDH Stealth Addresses (`bshield1:...`) & Mod-500 Arbitrary Sends
    // ========================================================================
    let st_scan_sk = Scalar::from_be_bytes_strict(&[
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
        0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x01,
        0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80,
        0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x12,
    ]).unwrap();
    let st_spend_sk = Scalar::from_be_bytes_strict(&[
        0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87, 0x98,
        0xa9, 0xba, 0xcb, 0xdc, 0xed, 0xfe, 0x0f, 0x11,
        0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99,
        0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x00, 0x23,
    ]).unwrap();
    let st_eph_sk = Scalar::from_be_bytes_strict(&[
        0x31, 0x41, 0x59, 0x26, 0x53, 0x58, 0x97, 0x93,
        0x23, 0x84, 0x62, 0x64, 0x33, 0x83, 0x27, 0x95,
        0x02, 0x88, 0x41, 0x97, 0x16, 0x93, 0x99, 0x37,
        0x51, 0x05, 0x82, 0x09, 0x74, 0x94, 0x45, 0x92,
    ]).unwrap();
    let st_kp = StealthKeypair::<Secp256k1Group>::from_secrets(st_scan_sk, st_spend_sk).unwrap();
    let st_addr_str = st_kp.address.encode();
    let st_output_idx: u32 = 0;
    let st_out = StealthOutput::<Secp256k1Group>::derive_deterministic(
        st_eph_sk,
        &st_kp.address,
        st_output_idx,
    )
    .unwrap();
    let st_shared = st_kp.address.scan_pk().smul(st_eph_sk);
    let st_tweak = Scalar::hash_to_scalar(
        STEALTH_TWEAK_TAG,
        &[
            b"secp256k1",
            &st_shared.to_compressed_bytes(),
            &st_out.ephemeral_pk.to_compressed_bytes(),
            &st_kp.address.spend_pk().to_compressed_bytes(),
            &st_output_idx.to_be_bytes(),
        ],
    );
    let st_recovered_sk = st_kp.scan(&st_out, st_output_idx).unwrap();
    assert_eq!(Point::GENERATOR.smul(st_recovered_sk), st_out.output_pk);
    let st_msg = [0x7au8; 32];
    let st_secp = Secp256k1::new();
    let st_lib_sk = bitcoin::secp256k1::SecretKey::from_slice(&st_recovered_sk.to_be_bytes()).unwrap();
    let st_lib_kp = bitcoin::secp256k1::Keypair::from_secret_key(&st_secp, &st_lib_sk);
    let st_sig = st_secp.sign_schnorr_no_aux_rand(&bitcoin::secp256k1::Message::from_digest(st_msg), &st_lib_kp);
    let (st_xonly, _) = st_lib_kp.x_only_public_key();
    st_secp.verify_schnorr(&st_sig, &bitcoin::secp256k1::Message::from_digest(st_msg), &st_xonly).unwrap();

    // Deterministic NIST P-521 stealth vector (66-byte framed XOF "BarkShield/v1", "BarkShield/Stealth/v2")
    let p521_scan_sk = P521Scalar::from_u64(0x1357_9bdf_2468_ace0);
    let p521_spend_sk = P521Scalar::from_u64(0x2468_ace0_1357_9bdf);
    let p521_eph_sk = P521Scalar::from_u64(0x3141_5926_5358_9793);
    let p521_kp = StealthKeypair::<P521Group>::from_secrets(p521_scan_sk, p521_spend_sk).unwrap();
    let p521_out = StealthOutput::<P521Group>::derive_deterministic(
        p521_eph_sk,
        &p521_kp.address,
        st_output_idx,
    )
    .unwrap();
    let p521_shared = p521_kp.address.scan_pk().smul(p521_eph_sk);
    let p521_shared_vec = p521_shared.to_compressed_vec();
    let p521_eph_vec = p521_out.ephemeral_pk.to_compressed_vec();
    let p521_spend_vec = p521_kp.address.spend_pk().to_compressed_vec();
    let p521_idx_be = st_output_idx.to_be_bytes();
    let p521_tweak = P521Scalar::hash_to_scalar_framed(
        STEALTH_TWEAK_TAG,
        &[
            b"NIST-P521",
            &p521_shared_vec,
            &p521_eph_vec,
            &p521_spend_vec,
            &p521_idx_be,
        ],
    );
    let p521_rec_sk = p521_kp.scan(&p521_out, st_output_idx).unwrap();
    assert_eq!(P521Point::GENERATOR.smul(p521_rec_sk), p521_out.output_pk);
    let p521_addr_str = p521_kp.address.encode();

    let arb_exact_6123 = plan_arbitrary_blinded_send(
        10_000, 6_123, 16, ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
    ).unwrap();
    let mut arb_exact_6123_all = arb_exact_6123.recip_clean.clone();
    arb_exact_6123_all.extend(arb_exact_6123.recip_quarantined);
    arb_exact_6123_all.extend(&arb_exact_6123.change_clean);
    arb_exact_6123_all.extend(arb_exact_6123.change_quarantined);
    let arb_exact_6123_pairs = count_mod500_complement_pairs(&arb_exact_6123_all);

    let arb_burn_6123 = plan_arbitrary_blinded_send(
        10_000, 6_123, 16, ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
    ).unwrap();
    let mut arb_burn_6123_all = arb_burn_6123.recip_clean.clone();
    arb_burn_6123_all.extend(arb_burn_6123.recip_quarantined);
    arb_burn_6123_all.extend(&arb_burn_6123.change_clean);
    let arb_burn_6123_pairs = count_mod500_complement_pairs(&arb_burn_6123_all);

    let arb_exact_9800 = plan_arbitrary_blinded_send(
        10_500, 9_800, 16, ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
    ).unwrap();
    let mut arb_exact_9800_all = arb_exact_9800.recip_clean.clone();
    arb_exact_9800_all.extend(arb_exact_9800.recip_quarantined);
    arb_exact_9800_all.extend(&arb_exact_9800.change_clean);
    arb_exact_9800_all.extend(arb_exact_9800.change_quarantined);
    let arb_exact_9800_pairs = count_mod500_complement_pairs(&arb_exact_9800_all);

    // ------------------------------------------------------------------------
    // 9. `[H1]` `HA-KVAC` OAFE (`secp256k1` Phase 1–4 + `1->2` Reissue + `NIST P-521`)
    // ------------------------------------------------------------------------
    let mut oafe_rng = StdRng::seed_from_u64(0x0AFE_0E08);
    let oafe_round_ctx = b"BarkShield-OAFE-Vec-v1";
    let mut oafe_coord = OafeCoordinator::new(&mut oafe_rng, oafe_round_ctx);
    let oafe_u_sk = Scalar::random(&mut oafe_rng);
    let oafe_u_pk = Point::GENERATOR.smul(oafe_u_sk);
    let oafe_secp = Secp256k1::verification_only();
    let oafe_asp_sweep_spk =
        ScriptBuf::new_p2tr(&oafe_secp, oafe_coord.asp_pk.to_xonly_pk().unwrap(), None);
    let oafe_dest_spk = ScriptBuf::new_p2tr(&oafe_secp, oafe_u_pk.to_xonly_pk().unwrap(), None);
    let oafe_old_op = OutPoint {
        txid: Txid::from_byte_array([0x41; 32]),
        vout: 0,
    };
    let oafe_old = OldVtxo::new(
        oafe_old_op,
        50_000,
        oafe_u_pk,
        oafe_coord.asp_pk,
        1_000,
        12,
    )
    .unwrap();
    let oafe_p1_ctx = oafe_coord.phase1_context();
    let (oafe_req1, oafe_st1, _) = ha_create_blind_issue_request::<Secp256k1Group, _>(
        &mut oafe_rng,
        50_000,
        true,
        &oafe_p1_ctx,
    )
    .unwrap();
    let oafe_ow_sigs = ark_shield_core::oafe::round::sign_oafe_input_attestations(
        &oafe_coord.params.digest(),
        std::slice::from_ref(&oafe_old),
        oafe_u_sk,
        &oafe_req1.user_pk,
    );
    let (oafe_batch_id, oafe_resp1) = oafe_coord
        .phase1_register_batch(
            &mut oafe_rng,
            vec![oafe_old.clone()],
            &oafe_ow_sigs,
            &oafe_req1,
        )
        .unwrap();
    let oafe_y_pt = oafe_coord.batches[&oafe_batch_id].y_pt;
    let oafe_cred1 = ha_user_verify_and_unblind(
        &oafe_coord.issuer_pp,
        &oafe_req1,
        &oafe_resp1,
        &oafe_st1,
        50_000,
        true,
        Some(oafe_y_pt),
        Scalar::ONE,
        Scalar::ZERO,
        Some(oafe_batch_id),
        &oafe_p1_ctx,
    )
    .unwrap();
    let oafe_out_pk = oafe_u_pk;
    let oafe_eph_pk = Point::GENERATOR.smul(Scalar::random(&mut oafe_rng));
    let oafe_p2b_ctx = oafe_coord.phase2b_context_for_output(oafe_out_pk, oafe_eph_pk);
    let (oafe_show, oafe_alpha_out, oafe_beta_out) =
        ha_build_show_direct(&mut oafe_rng, &oafe_coord.issuer_pp, &oafe_cred1, &oafe_p2b_ctx)
            .unwrap();
    let oafe_rcpt = oafe_coord
        .phase2b_register_output(&mut oafe_rng, &oafe_show, oafe_out_pk, oafe_eph_pk)
        .unwrap();
    let oafe_other_out = AnonOutputSpec {
        output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut oafe_rng)),
        amount_sat: 15_000,
        ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut oafe_rng)),
    };
    let oafe_prop_digest = proposal_digest(
        oafe_coord.params.round_id,
        oafe_coord.params.attempt_seq,
        Txid::from_byte_array([0x40; 32]),
        Txid::from_byte_array([0x49; 32]),
        std::slice::from_ref(&oafe_other_out),
    );
    let oafe_fraud = EquivocationFraudProof {
        receipt: oafe_rcpt.clone(),
        proposal_round_id: oafe_coord.params.round_id,
        proposal_attempt_seq: oafe_coord.params.attempt_seq,
        proposal_tx_round_txid: Txid::from_byte_array([0x40; 32]),
        proposal_vtxo_tree_root_txid: Txid::from_byte_array([0x49; 32]),
        proposal_outputs: vec![oafe_other_out],
        proposal_asp_sig: oafe_coord
            .receipt_signer
            .sign_digest(&mut oafe_rng, &oafe_prop_digest),
    };
    assert!(oafe_fraud.verify::<Bip340SchnorrSigner>(&oafe_coord.params.asp_receipt_pk));
    let oafe_round_params_wire_hex = hex_encode(&oafe_coord.params.to_wire_bytes());
    let oafe_receipt_wire_hex = hex_encode(&oafe_rcpt.to_wire_bytes());
    let oafe_fraud_wire_hex = hex_encode(&oafe_fraud.to_wire_bytes());

    // Phase 2a: 1->2 OafeReissue vector (verified against fresh coordinator nonce without mutating Phase-2b nullifier).
    let oafe_re_nonce = oafe_coord.phase2a_issue_reissue_nonce(&mut oafe_rng).unwrap();
    let oafe_re_ctx_vec = oafe_coord.phase2a_context();
    let oafe_re_ctx = oafe_re_ctx_vec.as_slice();
    let (oafe_re_req1, oafe_re_st1, _) = ha_create_blind_issue_request::<Secp256k1Group, _>(
        &mut oafe_rng,
        50_000,
        true,
        oafe_re_ctx,
    )
    .unwrap();
    let oafe_re_y = Scalar::random(&mut oafe_rng);
    let oafe_re_y_pt = Point::GENERATOR.smul(oafe_re_y);
    let oafe_re_resp1 = ha_issuer_blind_issue(
        &mut oafe_rng,
        &oafe_coord.issuer_sk,
        &oafe_re_req1,
        Some(oafe_re_y_pt),
        Some(oafe_re_y),
        oafe_re_ctx,
    )
    .unwrap();
    let oafe_re_cred = ha_user_verify_and_unblind(
        &oafe_coord.issuer_pp,
        &oafe_re_req1,
        &oafe_re_resp1,
        &oafe_re_st1,
        50_000,
        true,
        Some(oafe_re_y_pt),
        Scalar::ONE,
        Scalar::ZERO,
        Some([0x51; 32]),
        oafe_re_ctx,
    )
    .unwrap();
    let (oafe_reissue_req, oafe_reissue_st) = ha_build_reissue_request(
        &mut oafe_rng,
        &oafe_coord.issuer_pp,
        oafe_re_nonce,
        &[&oafe_re_cred],
        &[20_000, 30_000],
        oafe_re_ctx,
    )
    .unwrap();
    let oafe_reissue_resps = oafe_coord
        .phase2a_process_reissue(&mut oafe_rng, &oafe_reissue_req)
        .unwrap();

    // Phase 3: Publish proposal (freezes Phase 2), then zero-connector TRUC v3 tx_round + HarkAdaptorLeafPolicy + AdaptorPreSig.
    let _oafe_honest_prop_sig = oafe_coord
        .phase3_publish_proposal(
            &mut oafe_rng,
            Txid::from_byte_array([0x40; 32]),
            Txid::from_byte_array([0x49; 32]),
        )
        .unwrap();
    let oafe_round_tx = build_oafe_round_tx(
        OutPoint {
            txid: Txid::from_byte_array([0x40; 32]),
            vout: 0,
        },
        oafe_asp_sweep_spk.clone(),
        50_000,
        oafe_dest_spk.clone(),
        10_000,
    )
    .unwrap();
    let oafe_leaf_op = OutPoint {
        txid: Txid::from_byte_array([0x42; 32]),
        vout: 0,
    };
    let oafe_leaf = HarkAdaptorLeafPolicy::new(
        oafe_u_pk,
        oafe_coord.asp_pk,
        2_000,
        50_000,
        oafe_show.t_pt.unwrap(),
    )
    .unwrap();
    let oafe_pre_sigs = oafe_coord
        .phase3_sign_all_leaves(
            &mut oafe_rng,
            std::slice::from_ref(&oafe_leaf),
            &[oafe_leaf_op],
            std::slice::from_ref(&oafe_dest_spk),
        )
        .unwrap();
    assert!(verify_all_leaf_adaptors(
        std::slice::from_ref(&oafe_leaf),
        &[oafe_leaf_op],
        std::slice::from_ref(&oafe_dest_spk),
        &oafe_pre_sigs
    ));

    // Phase 4: ASP-first T-bound MuSig2 forfeit + ForfeitWalEntry + y_batch extraction + leaf claim completion.
    let (oafe_wal, oafe_ff_sigs, oafe_y_opt) = run_user_phase4_forfeit(
        &mut oafe_rng,
        &mut oafe_coord,
        oafe_batch_id,
        std::slice::from_ref(&oafe_old),
        oafe_u_sk,
        &oafe_asp_sweep_spk,
        900,
        12,
        10,
        2_000,
        true,
    )
    .unwrap();
    let oafe_y_batch = oafe_y_opt.unwrap();
    assert_eq!(
        oafe_wal[0].extract_y_batch(&oafe_ff_sigs[0]).unwrap(),
        oafe_y_batch
    );
    let oafe_ff_tx = oafe_old.build_forfeit_tx(oafe_asp_sweep_spk.clone()).unwrap();
    let oafe_ff_sh = oafe_old.forfeit_sighash(&oafe_ff_tx).unwrap();
    let oafe_t_secret = oafe_alpha_out.mul(oafe_y_batch).add(oafe_beta_out);
    let oafe_claim_unsigned = oafe_leaf
        .build_claim_tx(oafe_leaf_op, oafe_dest_spk.clone())
        .unwrap();
    let oafe_claim_sh = oafe_leaf.unlock_sighash(&oafe_claim_unsigned).unwrap();
    let oafe_user_claim_sig =
        ark_shield_core::ptlc::sign_bip340(&mut oafe_rng, oafe_u_sk, &oafe_claim_sh);
    let (_, oafe_asp_claim_sig) = complete_and_verify_leaf_claim(
        &oafe_leaf,
        oafe_leaf_op,
        oafe_dest_spk.clone(),
        &oafe_pre_sigs[0],
        oafe_t_secret,
        &oafe_user_claim_sig,
    )
    .unwrap();

    // Suppress unused helper import warning when run_user_phase1_and_2b isn't needed directly here.
    let _ = run_user_phase1_and_2b::<Bip340SchnorrSigner, StdRng>;

    // Deterministic NIST P-521 HA-KVAC Phase 1 + Phase 2b ShowDirect vector.
    let oafe_p521_ctx = b"BarkShield-OAFE-P521-Vec-v1";
    let oafe_p521_gens = KvacGens::<P521Group>::standard();
    let oafe_p521_sk = HaIssuerSecretKey::<P521Group>::random_locked(&mut oafe_rng);
    let oafe_p521_pp = oafe_p521_sk.public_params(&oafe_p521_gens);
    let oafe_p521_y = P521Scalar::random(&mut oafe_rng);
    let oafe_p521_y_pt = P521Point::GENERATOR.smul(oafe_p521_y);
    let (oafe_p521_req, oafe_p521_st, _) = ha_create_blind_issue_request::<P521Group, _>(
        &mut oafe_rng,
        75_000,
        true,
        oafe_p521_ctx,
    )
    .unwrap();
    let oafe_p521_resp = ha_issuer_blind_issue(
        &mut oafe_rng,
        &oafe_p521_sk,
        &oafe_p521_req,
        Some(oafe_p521_y_pt),
        Some(oafe_p521_y),
        oafe_p521_ctx,
    )
    .unwrap();
    let oafe_p521_cred = ha_user_verify_and_unblind(
        &oafe_p521_pp,
        &oafe_p521_req,
        &oafe_p521_resp,
        &oafe_p521_st,
        75_000,
        true,
        Some(oafe_p521_y_pt),
        P521Scalar::ONE,
        P521Scalar::ZERO,
        Some([0x52; 32]),
        oafe_p521_ctx,
    )
    .unwrap();
    let (oafe_p521_show, _, _) =
        ha_build_show_direct(&mut oafe_rng, &oafe_p521_pp, &oafe_p521_cred, oafe_p521_ctx)
            .unwrap();

    // ========================================================================
    // Assemble Strict RFC-8259 JSON Output
    // ========================================================================
    let json = format!(
        r#"{{
  "format_version": {WIRE_VERSION},
  "wire_magic": "BSHW",
  "tagged_hash_vectors": {{
    "bip340_tagged_hashes": [
{th_entries}
    ],
    "pq_single_block_sha256": {{
      "pq_ser_iv_u32": {pq_ser_iv},
      "pq_node_iv_u32": {pq_node_iv},
      "whir_merkle_node_iv_domain": "BarkShield/WHIR/MerkleNode/IV/v1",
      "whir_merkle_node_iv_u32": {whir_merkle_node_iv},
      "left_hex": "{pq_left_hex}",
      "right_hex": "{pq_right_hex}",
      "pq_serial_commit_hex": "{pq_ser_hex}",
      "pq_merkle_node_hex": "{pq_node_hex}"
    }}
  }},
  "canonical_denom_vectors": {{
    "palette_sat": {palette_sat},
    "decompositions": [
{denom_entries}
    ],
    "pr1_stock_refresh_plans": [
{pr1_entries}
    ]
  }},
  "ptlc_policy_vector": {{
    "leaf_count": 3,
    "alice_pk_hex": "{alice_pk_hex}",
    "alice_xonly_hex": "{alice_xonly_hex}",
    "gateway_pk_hex": "{gw_pk_hex}",
    "server_pk_hex": "{srv_pk_hex}",
    "internal_key_3of3_xonly_hex": "{internal_3of3_xonly_hex}",
    "expiry_height": {expiry_height},
    "exit_delta": {exit_delta},
    "claim_exit_delta": {claim_exit_delta},
    "hash_opcode_count": {hash_opcodes_total},
    "leaf1_cosign_refund_hex": "{leaf1_hex}",
    "leaf2_emergency_refund_hex": "{leaf2_hex}",
    "leaf3_adaptor_emergency_claim_hex": "{leaf3_hex}",
    "txout_amount_sat": {ptlc_amount_sat},
    "txout_script_pubkey_hex": "{ptlc_spk_hex}",
    "policy_wire_hex": "{policy_wire_hex}",
    "adaptor_point_hex": "{adaptor_point_hex}",
    "adaptor_msg_hex": "{adaptor_msg_hex}",
    "adaptor_presig_wire_hex": "{pre_sig_wire_hex}",
    "completed_bip340_sig_hex": "{completed_sig_hex}",
    "adaptor_claim_tx_hex": "{adaptor_claim_tx_hex}",
    "leaf3_tapscript_claim": {{
      "tx_hex": "{adaptor_claim_tx_hex}",
      "sighash_hex": "{leaf3_sh_hex}",
      "agg_xonly_hex": "{leaf3_agg_xonly_hex}",
      "sig_hex": "{leaf3_sig_hex}",
      "leaf_script_hex": "{leaf3_hex}",
      "control_block_hex": "{leaf3_cb_hex}",
      "witness_stack_hex": {leaf3_wit_json}
    }},
    "keypath_3of3_adaptor": {{
      "tx_hex": "{kp3_tx_hex}",
      "sighash_hex": "{kp3_sh_hex}",
      "target_vtxo_spk_hex": "{kp3_target_vtxo_spk_hex}",
      "output_xonly_hex": "{kp3_out_xonly_hex}",
      "pub_nonce_alice_hex": "{kp3_pub_a_hex}",
      "pub_nonce_gateway_hex": "{kp3_pub_g_hex}",
      "pub_nonce_server_hex": "{kp3_pub_s_hex}",
      "agg_nonce_hex": "{kp3_agg_hex}",
      "partial_alice_hex": "{kp3_part_a_hex}",
      "partial_gateway_hex": "{kp3_part_g_hex}",
      "partial_server_hex": "{kp3_part_s_hex}",
      "presig_wire_hex": "{kp3_presig_wire_hex}",
      "completed_bip340_sig_hex": "{kp3_completed_sig_hex}"
    }}
  }},
  "shrincs_vectors": {{
    "node_domain_tag": "BarkShield/SHRINCS/Node/v3",
    "fors_node_domain_tag": "BarkShield/SHRINCS/FORS/Node/v3",
    "tree_height": 11,
    "max_leaves": 2048,
    "fors_one_time_only": true,
    "seed_hex": "{shrincs_seed_hex}",
    "pk_hex": "{shrincs_pk_hex}",
    "pk_bytes": {shrincs_pk_len},
    "msg_hex": "{shrincs_msg_hex}",
    "stateful_sig_hex": "{stateful_sig_hex}",
    "stateful_sig_bytes": {stateful_sig_len},
    "next_leaf": {next_leaf_after_stateful},
    "stateless_fors_sig_hex": "{stateless_fors_sig_hex}",
    "stateless_fors_sig_bytes": {stateless_fors_sig_len},
    "next_leaf_exhausted": {next_leaf_after_fallback}
  }},
  "bulletproof_vectors": {{
    "value_sat": {bp_value_sat},
    "context_hex": "{bp_ctx_hex}",
    "secp256k1": {{
      "value_sat": {bp_value_sat},
      "context_hex": "{bp_ctx_hex}",
      "blinding_hex": "{secp_blind_hex}",
      "commit_hex": "{secp_commit_hex}",
      "proof_bytes": {secp_bp_len},
      "proof_hex": "{secp_bp_raw_hex}",
      "proof_wire_hex": "{secp_bp_wire_hex}"
    }},
    "p521": {{
      "value_sat": {bp_value_sat},
      "context_hex": "{bp_ctx_hex}",
      "blinding_hex": "{p521_blind_hex}",
      "commit_hex": "{p521_commit_hex}",
      "proof_bytes": {p521_bp_len},
      "proof_hex": "{p521_bp_raw_hex}",
      "proof_wire_hex": "{p521_bp_wire_hex}"
    }},
    "p521_packed66": {{
      "schnorr_pk_packed66_hex": "{p521_schnorr_pk_hex}",
      "schnorr_msg_hex": "{p521_schnorr_msg_hex}",
      "schnorr_sig_packed132_hex": "{p521_schnorr_sig_hex}",
      "adaptor_pk_packed66_hex": "{p521_ad_pk_hex}",
      "adaptor_t_secret_hex": "{p521_ad_t_hex}",
      "adaptor_t_packed66_hex": "{p521_ad_t_packed_hex}",
      "adaptor_msg_hex": "{p521_ad_msg_hex}",
      "adaptor_r_prime_packed66_hex": "{p521_ad_rp_hex}",
      "adaptor_r_comb_packed66_hex": "{p521_ad_rc_hex}",
      "adaptor_s_tilde_hex": "{p521_ad_stilde_hex}",
      "adaptor_completed_sig132_hex": "{p521_ad_sig_hex}"
    }},
    "secp256k1_aggregated_m4": {{
      "m": 4,
      "values_sat": {agg_values_json},
      "context_hex": "{agg_ctx_hex}",
      "blindings_hex": {agg_blinds_json},
      "commits_hex": {agg_commits_json},
      "proof_bytes": {agg_bp_len},
      "proof_hex": "{agg_bp_raw_hex}",
      "proof_wire_hex": "{agg_bp_wire_hex}"
    }},
    "wire_round_params_hex": "{wire_round_params_hex}",
    "wire_receipt_hex": "{wire_receipt_hex}",
    "kvac_pp_hex": "{kvac_pp_wire_hex}",
    "kvac_sk_x0_hex": "{kvac_sk_x0_hex}",
    "kvac_sk_x1_hex": "{kvac_sk_x1_hex}",
    "kvac_sk_x2_hex": "{kvac_sk_x2_hex}",
    "kvac_sk_x3_hex": "{kvac_sk_x3_hex}",
    "reissue_context_hex": "{reissue_ctx_hex}",
    "reissue_public_out_sat": 50000,
    "reissue_fee_sat": 0,
    "wire_reissue_compact_hex": "{wire_reissue_compact_hex}",
    "antidos_epoch": {ad_epoch},
    "antidos_wire_hex": "{ad_pres_wire_hex}",
    "honest_issue_vector": {{
      "context_hex": "{honest_issue_ctx_hex}",
      "req_wire_hex": "{honest_issue_req_wire_hex}",
      "resp_wire_hex": "{honest_issue_resp_wire_hex}"
    }}
  }},
  "interactive_connector_gate_vector": {{
    "round_id": {gate_round_id},
    "connector_chain_root_txid_hex": "{conn_root_txid_hex}",
    "connector_chain_root_vout": {conn_root_vout},
    "connector_chain_length": 3,
    "registered_input_vtxo_ids_hex": {gate_inputs_json},
    "holdout_culprit_vtxo_id_hex": "{holdout_culprit_hex}",
    "holdout_aborts_pre_broadcast": true,
    "full_forfeit_authorizes_broadcast": true,
    "forfeit_tx_vector": {{
      "vtxo_amount_sat": 100000,
      "connector_amount_sat": 330,
      "vtxo_prev_spk_hex": "{forfeit_vtxo_spk_hex}",
      "asp_xonly_hex": "{forfeit_asp_xonly_hex}",
      "tx_hex": "{forfeit_tx_hex}",
      "sighash_hex": "{forfeit_sh_hex}",
      "output0_sat": 100330,
      "output1_sat": 0,
      "fee_sat": 0
    }}
  }},
  "whir_stark_pq_vector": {{
    "merkle_node_iv_domain": "BarkShield/WHIR/MerkleNode/IV/v1",
    "merkle_node_iv_u32": {whir_merkle_node_iv},
    "statement": {{
      "merkle_root": "{pq_root_hex}",
      "nullifiers": {pq_nullifiers_json},
      "public_out_sat": {public_out_sat},
      "fee_sat": {fee_sat},
      "change_leaf_commits": {pq_changes_json},
      "context_digest": "{pq_ctx_digest_hex}"
    }},
    "journal_hex": "{pq_journal_hex}",
    "pub_inputs_len": {pq_pub_inputs_len},
    "proof_hex": "{pq_proof_hex}",
    "proof_bytes": {pq_proof_len},
    "merkle_depth": {merkle_depth},
    "profile": {pq_profile_u8},
    "profile_label": "{pq_profile_label}",
    "num_vars": {pq_num_vars},
    "whir_config": {{
      "digest_bytes": {cfg_digest_bytes},
      "ood_samples": {cfg_ood_samples},
      "fold_ks": {cfg_fold_ks},
      "inv_rate_log2s": {cfg_inv_rate_log2s},
      "queries": {cfg_queries},
      "pow_bits": {cfg_pow_bits}
    }},
    "log_c": {log_c},
    "l_len": {l_len},
    "t_len": {t_len},
    "num_priv": {num_priv},
    "num_constraints": {num_constraints},
    "n_bot": {n_bot},
    "m_bot": {m_bot},
    "m_top": {m_top},
    "slice_sz": {slice_sz},
    "blind_per_slice": {blind_per_slice},
    "data_per_slice": {data_per_slice},
    "logup_blind_start": {logup_blind_start},
    "sc1_mask_start": {sc1_mask_start},
    "gkr_mask_starts": [{gkr_mask_starts}],
    "sc3_mask_start": {sc3_mask_start}
  }},
  "stealth_and_mod500_vector": {{
    "tag": "{STEALTH_TWEAK_TAG}",
    "output_idx": {st_output_idx},
    "scan_sk_hex": "{st_scan_sk_hex}",
    "spend_sk_hex": "{st_spend_sk_hex}",
    "bshield1_address": "{st_addr_str}",
    "ephemeral_sk_hex": "{st_eph_sk_hex}",
    "ephemeral_pk_hex": "{st_eph_pk_hex}",
    "shared_point_hex": "{st_shared_hex}",
    "tweak_hex": "{st_tweak_hex}",
    "output_pk_hex": "{st_out_pk_hex}",
    "output_xonly_hex": "{st_xonly_hex}",
    "recovered_spend_sk_hex": "{st_rec_sk_hex}",
    "msg_hex": "{st_msg_hex}",
    "bip340_sig_hex": "{st_sig_hex}",
    "p521_stealth": {{
      "curve": "NIST-P521",
      "output_idx": {st_output_idx},
      "scan_sk_hex": "{p521_scan_sk_hex}",
      "spend_sk_hex": "{p521_spend_sk_hex}",
      "bshield1_address": "{p521_addr_str}",
      "ephemeral_sk_hex": "{p521_eph_sk_hex}",
      "ephemeral_pk_hex": "{p521_eph_pk_hex}",
      "shared_point_hex": "{p521_shared_hex}",
      "tweak_hex": "{p521_tweak_hex}",
      "output_pk_hex": "{p521_out_pk_hex}",
      "recovered_spend_sk_hex": "{p521_rec_sk_hex}"
    }},
    "phase1_fee_burn_anti_pattern": {{
      "total_clean_in_sat": 10000,
      "amount_sat": 6123,
      "phase1_fee_sat": 377,
      "phase1_net_sat": 9623,
      "recip_odd_sat": 623,
      "shared_residue_mod500": 123
    }},
    "arbitrary_send_tight_cap_rejected": {{
      "total_clean_in_sat": 1000000,
      "amount_sat": 6123,
      "max_outputs_per_side": 4,
      "policy": "Phase2UnredeemedBurn",
      "expected_result": null
    }},
    "arbitrary_send_6123_exact": {{
      "total_clean_in_sat": 10000,
      "amount_sat": 6123,
      "recip_clean": {arb_e6123_rc},
      "recip_quarantined": {arb_e6123_rq},
      "change_clean": {arb_e6123_cc},
      "change_quarantined": {arb_e6123_cq},
      "phase2_unredeemed_burn_sat": {arb_e6123_burn},
      "mod500_complement_pairs": {arb_exact_6123_pairs}
    }},
    "arbitrary_send_6123_phase2_burn": {{
      "total_clean_in_sat": 10000,
      "amount_sat": 6123,
      "recip_clean": {arb_b6123_rc},
      "recip_quarantined": {arb_b6123_rq},
      "change_clean": {arb_b6123_cc},
      "change_quarantined": null,
      "phase2_unredeemed_burn_sat": {arb_b6123_burn},
      "mod500_complement_pairs": {arb_burn_6123_pairs}
    }},
    "arbitrary_send_9800_exact": {{
      "total_clean_in_sat": 10500,
      "amount_sat": 9800,
      "recip_clean": {arb_e9800_rc},
      "recip_quarantined": {arb_e9800_rq},
      "change_clean": {arb_e9800_cc},
      "change_quarantined": {arb_e9800_cq},
      "phase2_unredeemed_burn_sat": {arb_e9800_burn},
      "mod500_complement_pairs": {arb_exact_9800_pairs}
    }}
  }},
  "oafe_ha_kvac_vector": {{
    "round_ctx_hex": "{oafe_round_ctx_hex}",
    "phase1_ctx_hex": "{oafe_p1_ctx_hex}",
    "phase2b_ctx_hex": "{oafe_p2b_ctx_hex}",
    "reissue_ctx_hex": "{oafe_re_ctx_hex}",
    "out_pk_hex": "{oafe_out_pk_hex}",
    "eph_pk_hex": "{oafe_eph_pk_hex}",
    "ownership_sig_hex": "{oafe_ow_sig_hex}",
    "user_pk_hex": "{oafe_u_pk_hex}",
    "asp_pk_hex": "{oafe_asp_pk_hex}",
    "issuer_pp_wire_hex": "{oafe_pp_wire_hex}",
    "issuer_sk_x0_hex": "{oafe_sk_x0_hex}",
    "issuer_sk_x1_hex": "{oafe_sk_x1_hex}",
    "issuer_sk_x2_hex": "{oafe_sk_x2_hex}",
    "issuer_sk_x3_hex": "{oafe_sk_x3_hex}",
    "blind_issue_req_wire_hex": "{oafe_req1_wire_hex}",
    "blind_issue_resp_wire_hex": "{oafe_resp1_wire_hex}",
    "show_direct_wire_hex": "{oafe_show_wire_hex}",
    "reissue_1to2_req_wire_hex": "{oafe_reissue_req_wire_hex}",
    "reissue_resp0_wire_hex": "{oafe_reissue_resp0_wire_hex}",
    "reissue_t_comb_hex": "{oafe_reissue_t_comb_hex}",
    "round_tx_hex": "{oafe_round_tx_hex}",
    "round_tx_signed_vsize": 154,
    "leaf_wire_hex": "{oafe_leaf_wire_hex}",
    "leaf_outpoint_txid_hex": "{oafe_leaf_op_txid_hex}",
    "leaf_outpoint_vout": {oafe_leaf_op_vout},
    "leaf_dest_spk_hex": "{oafe_dest_spk_hex}",
    "leaf_pre_sig_wire_hex": "{oafe_leaf_ps_wire_hex}",
    "leaf_claim_tx_hex": "{oafe_claim_tx_hex}",
    "leaf_claim_sighash_hex": "{oafe_claim_sh_hex}",
    "leaf_asp_completed_sig_hex": "{oafe_asp_claim_sig_hex}",
    "leaf_user_sig_hex": "{oafe_user_claim_sig_hex}",
    "old_vtxo_wire_hex": "{oafe_old_wire_hex}",
    "asp_sweep_spk_hex": "{oafe_asp_sweep_spk_hex}",
    "forfeit_tx_hex": "{oafe_ff_tx_hex}",
    "forfeit_sighash_hex": "{oafe_ff_sh_hex}",
    "forfeit_wal_wire_hex": "{oafe_wal_wire_hex}",
    "forfeit_final_sig_hex": "{oafe_ff_sig_hex}",
    "y_batch_hex": "{oafe_y_batch_hex}",
    "t_secret_hex": "{oafe_t_secret_hex}",
    "round_params_wire_hex": "{oafe_round_params_wire_hex}",
    "receipt_wire_hex": "{oafe_receipt_wire_hex}",
    "equivocation_fraud_wire_hex": "{oafe_fraud_wire_hex}",
    "p521_oafe": {{
      "curve": "NIST-P521",
      "ctx_hex": "{oafe_p521_ctx_hex}",
      "issuer_pp_wire_hex": "{oafe_p521_pp_wire_hex}",
      "issuer_sk_x0_hex": "{oafe_p521_sk_x0_hex}",
      "issuer_sk_x1_hex": "{oafe_p521_sk_x1_hex}",
      "issuer_sk_x2_hex": "{oafe_p521_sk_x2_hex}",
      "issuer_sk_x3_hex": "{oafe_p521_sk_x3_hex}",
      "blind_issue_req_wire_hex": "{oafe_p521_req_wire_hex}",
      "blind_issue_resp_wire_hex": "{oafe_p521_resp_wire_hex}",
      "show_direct_wire_hex": "{oafe_p521_show_wire_hex}"
    }}
  }}
}}
"#,
        th_entries = th_entries.join(",\n"),
        pq_ser_iv = json_u32_arr(&PQ_SER_IV),
        pq_node_iv = json_u32_arr(&PQ_NODE_IV),
        whir_merkle_node_iv = json_u32_arr(&MERKLE_NODE_IV),
        pq_left_hex = hex_encode(&pq_left),
        pq_right_hex = hex_encode(&pq_right),
        pq_ser_hex = hex_encode(&pq_ser_out),
        pq_node_hex = hex_encode(&pq_node_out),
        palette_sat = json_u64_arr(CANONICAL_DENOMS_SAT),
        denom_entries = denom_entries.join(",\n"),
        pr1_entries = pr1_entries.join(",\n"),
        alice_pk_hex = hex_encode(&policy.alice_pk.to_compressed_bytes()),
        alice_xonly_hex = hex_encode(&alice_xonly),
        gw_pk_hex = hex_encode(&policy.gateway_pk.to_compressed_bytes()),
        srv_pk_hex = hex_encode(&policy.server_pk.to_compressed_bytes()),
        internal_3of3_xonly_hex = hex_encode(&internal_3of3_ctx.agg_xonly),
        expiry_height = policy.expiry_height,
        exit_delta = policy.exit_delta,
        claim_exit_delta = policy.claim_exit_delta,
        leaf1_hex = hex_encode(leaf1.as_bytes()),
        leaf2_hex = hex_encode(leaf2.as_bytes()),
        leaf3_hex = hex_encode(leaf3.as_bytes()),
        ptlc_spk_hex = hex_encode(ptlc_txout.script_pubkey.as_bytes()),
        policy_wire_hex = hex_encode(&policy_wire),
        adaptor_point_hex = hex_encode(&adaptor_point.to_compressed_bytes()),
        adaptor_msg_hex = hex_encode(&adaptor_msg),
        pre_sig_wire_hex = hex_encode(&pre_sig_wire),
        completed_sig_hex = hex_encode(completed_sig.as_ref()),
        adaptor_claim_tx_hex = hex_encode(&adaptor_claim_tx_bytes),
        leaf3_sh_hex = hex_encode(&adaptor_claim_sh),
        leaf3_agg_xonly_hex = hex_encode(&leaf3_agg_xonly),
        leaf3_sig_hex = hex_encode(leaf3_completed_sig.as_ref()),
        leaf3_cb_hex = hex_encode(&leaf3_cb_bytes),
        leaf3_wit_json = json_str_arr(&leaf3_wit_hex),
        kp3_tx_hex = hex_encode(&kp3_tx_bytes),
        kp3_sh_hex = hex_encode(&kp3_sh),
        kp3_target_vtxo_spk_hex = hex_encode(&kp3_target_vtxo_spk),
        kp3_out_xonly_hex = hex_encode(&kp3_out_xonly),
        kp3_pub_a_hex = hex_encode(&kp3_pub_a_bytes),
        kp3_pub_g_hex = hex_encode(&kp3_pub_g_bytes),
        kp3_pub_s_hex = hex_encode(&kp3_pub_s_bytes),
        kp3_agg_hex = hex_encode(&kp3_agg_bytes),
        kp3_part_a_hex = hex_encode(&kp3_part_a.to_be_bytes()),
        kp3_part_g_hex = hex_encode(&kp3_part_g.to_be_bytes()),
        kp3_part_s_hex = hex_encode(&kp3_part_s.to_be_bytes()),
        kp3_presig_wire_hex = hex_encode(&kp3_presig_wire),
        kp3_completed_sig_hex = hex_encode(kp3_completed_sig.as_ref()),
        shrincs_seed_hex = hex_encode(&shrincs_seed),
        shrincs_pk_hex = hex_encode(&shrincs_pk),
        shrincs_pk_len = shrincs_pk.len(),
        shrincs_msg_hex = hex_encode(&shrincs_msg),
        stateful_sig_hex = hex_encode(&stateful_sig),
        stateful_sig_len = stateful_sig.len(),
        stateless_fors_sig_hex = hex_encode(&stateless_fors_sig),
        stateless_fors_sig_len = stateless_fors_sig.len(),
        bp_ctx_hex = hex_encode(bp_ctx),
        secp_blind_hex = hex_encode(&secp_blind.to_be_bytes()),
        secp_commit_hex = hex_encode(&secp_commit.to_compressed_bytes()),
        secp_bp_len = secp_bp_raw.len(),
        secp_bp_raw_hex = hex_encode(&secp_bp_raw),
        secp_bp_wire_hex = hex_encode(&secp_bp_wire),
        p521_blind_hex = hex_encode(&p521_blind.to_be_bytes_vec()),
        p521_commit_hex = hex_encode(&p521_commit.to_compressed_vec()),
        p521_bp_len = p521_bp_raw.len(),
        p521_bp_raw_hex = hex_encode(&p521_bp_raw),
        p521_bp_wire_hex = hex_encode(&p521_bp_wire),
        p521_schnorr_pk_hex = hex_encode(&p521_schnorr_pk),
        p521_schnorr_msg_hex = hex_encode(&p521_schnorr_msg),
        p521_schnorr_sig_hex = hex_encode(&p521_schnorr_sig),
        p521_ad_pk_hex = hex_encode(&p521_ad_pk),
        p521_ad_t_hex = hex_encode(&p521_ad_t.to_be_bytes_vec()),
        p521_ad_t_packed_hex = hex_encode(&p521_ad_t_packed),
        p521_ad_msg_hex = hex_encode(&p521_ad_msg),
        p521_ad_rp_hex = hex_encode(&p521_ad_ps.r_prime_packed66),
        p521_ad_rc_hex = hex_encode(&p521_ad_ps.r_comb_packed66),
        p521_ad_stilde_hex = hex_encode(&p521_ad_ps.s_tilde.to_be_bytes_vec()),
        p521_ad_sig_hex = hex_encode(&p521_ad_sig),
        agg_values_json = json_u64_arr(&agg_values_sat),
        agg_ctx_hex = hex_encode(agg_ctx),
        agg_blinds_json = json_str_arr(&agg_blinds_hex),
        agg_commits_json = json_str_arr(&agg_commits_hex),
        agg_bp_len = agg_bp_raw.len(),
        agg_bp_raw_hex = hex_encode(&agg_bp_raw),
        agg_bp_wire_hex = hex_encode(&agg_bp_wire),
        wire_round_params_hex = hex_encode(&wire_round_params),
        wire_receipt_hex = hex_encode(&wire_receipt),
        kvac_pp_wire_hex = hex_encode(&kvac_pp_wire),
        kvac_sk_x0_hex = hex_encode(&kvac_sk.x0.to_be_bytes()),
        kvac_sk_x1_hex = hex_encode(&kvac_sk.x1.to_be_bytes()),
        kvac_sk_x2_hex = hex_encode(&kvac_sk.x2.to_be_bytes()),
        kvac_sk_x3_hex = hex_encode(&kvac_sk.x3.to_be_bytes()),
        reissue_ctx_hex = hex_encode(reissue_ctx),
        wire_reissue_compact_hex = hex_encode(&wire_reissue_compact),
        ad_epoch = ad_epoch,
        ad_pres_wire_hex = ad_pres_wire_hex,
        honest_issue_ctx_hex = hex_encode(honest_issue_ctx),
        honest_issue_req_wire_hex = hex_encode(&honest_issue_req_wire),
        honest_issue_resp_wire_hex = hex_encode(&honest_issue_resp_wire),
        conn_root_txid_hex = hex_encode(&conn_root_txid_bytes),
        conn_root_vout = conn_root.vout,
        gate_inputs_json = json_str_arr(&gate_inputs_hex),
        holdout_culprit_hex = hex_encode(&holdout_culprit),
        forfeit_vtxo_spk_hex = hex_encode(forfeit_vtxo_txout.script_pubkey.as_bytes()),
        forfeit_asp_xonly_hex = hex_encode(&forfeit_asp_xonly.serialize()),
        forfeit_tx_hex = hex_encode(&forfeit_tx_bytes),
        forfeit_sh_hex = hex_encode(&forfeit_sh),
        pq_root_hex = hex_encode(&stmt.merkle_root),
        pq_nullifiers_json = json_str_arr(&nullifiers_hex),
        pq_changes_json = json_str_arr(&changes_hex),
        pq_ctx_digest_hex = hex_encode(&stmt.context_digest),
        pq_journal_hex = hex_encode(&stmt_journal),
        pq_pub_inputs_len = stmt_pub_inputs.len(),
        pq_proof_hex = hex_encode(&pq_proof),
        pq_proof_len = pq_proof.len(),
        pq_profile_u8 = PqStarkProfile::Pq100 as u8,
        pq_profile_label = PqStarkProfile::Pq100.label(),
        pq_num_vars = cfg.num_vars,
        cfg_digest_bytes = cfg.digest_bytes,
        cfg_ood_samples = cfg.ood_samples,
        cfg_fold_ks = json_u32_arr(&cfg.fold_ks),
        cfg_inv_rate_log2s = json_u32_arr(&cfg.inv_rate_log2s),
        cfg_queries = json_usize_arr(&cfg.queries),
        cfg_pow_bits = json_u32_arr(&cfg.pow_bits),
        log_c = layout.log_c,
        num_priv = layout.num_priv,
        num_constraints = cs_tmpl.constraints.len(),
        slice_sz = layout.slice_sz,
        blind_per_slice = layout.blind_per_slice,
        data_per_slice = layout.data_per_slice,
        logup_blind_start = layout.logup_blind_start,
        sc1_mask_start = layout.sc1_mask_start,
        gkr_mask_starts = gkr_starts_json.join(", "),
        sc3_mask_start = layout.sc3_mask_start,
        STEALTH_TWEAK_TAG = STEALTH_TWEAK_TAG,
        st_scan_sk_hex = hex_encode(&st_scan_sk.to_be_bytes()),
        st_spend_sk_hex = hex_encode(&st_spend_sk.to_be_bytes()),
        st_addr_str = st_addr_str,
        st_eph_sk_hex = hex_encode(&st_eph_sk.to_be_bytes()),
        st_eph_pk_hex = hex_encode(&st_out.ephemeral_pk.to_compressed_bytes()),
        st_shared_hex = hex_encode(&st_shared.to_compressed_bytes()),
        st_tweak_hex = hex_encode(&st_tweak.to_be_bytes()),
        st_out_pk_hex = hex_encode(&st_out.output_pk.to_compressed_bytes()),
        st_xonly_hex = hex_encode(&st_xonly.serialize()),
        st_rec_sk_hex = hex_encode(&st_recovered_sk.to_be_bytes()),
        st_msg_hex = hex_encode(&st_msg),
        st_sig_hex = hex_encode(st_sig.as_ref()),
        p521_scan_sk_hex = hex_encode(&p521_scan_sk.to_be_bytes_vec()),
        p521_spend_sk_hex = hex_encode(&p521_spend_sk.to_be_bytes_vec()),
        p521_addr_str = p521_addr_str,
        p521_eph_sk_hex = hex_encode(&p521_eph_sk.to_be_bytes_vec()),
        p521_eph_pk_hex = hex_encode(&p521_out.ephemeral_pk.to_compressed_vec()),
        p521_shared_hex = hex_encode(&p521_shared.to_compressed_vec()),
        p521_tweak_hex = hex_encode(&p521_tweak.to_be_bytes_vec()),
        p521_out_pk_hex = hex_encode(&p521_out.output_pk.to_compressed_vec()),
        p521_rec_sk_hex = hex_encode(&p521_rec_sk.to_be_bytes_vec()),
        arb_e6123_rc = json_u64_arr(&arb_exact_6123.recip_clean),
        arb_e6123_rq = arb_exact_6123.recip_quarantined.unwrap(),
        arb_e6123_cc = json_u64_arr(&arb_exact_6123.change_clean),
        arb_e6123_cq = arb_exact_6123.change_quarantined.unwrap(),
        arb_e6123_burn = arb_exact_6123.phase2_unredeemed_burn_sat,
        arb_exact_6123_pairs = arb_exact_6123_pairs,
        arb_b6123_rc = json_u64_arr(&arb_burn_6123.recip_clean),
        arb_b6123_rq = arb_burn_6123.recip_quarantined.unwrap(),
        arb_b6123_cc = json_u64_arr(&arb_burn_6123.change_clean),
        arb_b6123_burn = arb_burn_6123.phase2_unredeemed_burn_sat,
        arb_burn_6123_pairs = arb_burn_6123_pairs,
        arb_e9800_rc = json_u64_arr(&arb_exact_9800.recip_clean),
        arb_e9800_rq = arb_exact_9800.recip_quarantined.unwrap(),
        arb_e9800_cc = json_u64_arr(&arb_exact_9800.change_clean),
        arb_e9800_cq = arb_exact_9800.change_quarantined.unwrap(),
        arb_e9800_burn = arb_exact_9800.phase2_unredeemed_burn_sat,
        arb_exact_9800_pairs = arb_exact_9800_pairs,
        oafe_round_ctx_hex = hex_encode(&oafe_coord.round_ctx),
        oafe_p1_ctx_hex = hex_encode(&oafe_p1_ctx),
        oafe_p2b_ctx_hex = hex_encode(&oafe_p2b_ctx),
        oafe_re_ctx_hex = hex_encode(oafe_re_ctx),
        oafe_out_pk_hex = hex_encode(&oafe_out_pk.to_compressed_bytes()),
        oafe_eph_pk_hex = hex_encode(&oafe_eph_pk.to_compressed_bytes()),
        oafe_ow_sig_hex = hex_encode(oafe_ow_sigs[0].as_ref()),
        oafe_u_pk_hex = hex_encode(&oafe_u_pk.to_compressed_bytes()),
        oafe_asp_pk_hex = hex_encode(&oafe_coord.asp_pk.to_compressed_bytes()),
        oafe_pp_wire_hex = hex_encode(&oafe_coord.issuer_pp.to_wire_bytes()),
        oafe_sk_x0_hex = hex_encode(&oafe_coord.issuer_sk.x0.to_be_bytes()),
        oafe_sk_x1_hex = hex_encode(&oafe_coord.issuer_sk.x1.to_be_bytes()),
        oafe_sk_x2_hex = hex_encode(&oafe_coord.issuer_sk.x2.to_be_bytes()),
        oafe_sk_x3_hex = hex_encode(&oafe_coord.issuer_sk.x3.to_be_bytes()),
        oafe_req1_wire_hex = hex_encode(&oafe_req1.to_wire_bytes()),
        oafe_resp1_wire_hex = hex_encode(&oafe_resp1.to_wire_bytes()),
        oafe_show_wire_hex = hex_encode(&oafe_show.to_wire_bytes()),
        oafe_reissue_req_wire_hex = hex_encode(&oafe_reissue_req.to_wire_bytes()),
        oafe_reissue_resp0_wire_hex = hex_encode(&oafe_reissue_resps[0].to_wire_bytes()),
        oafe_reissue_t_comb_hex = hex_encode(&oafe_reissue_st.expected_t_comb.to_compressed_bytes()),
        oafe_round_tx_hex = hex_encode(&btc_serialize(&oafe_round_tx)),
        oafe_leaf_wire_hex = hex_encode(&oafe_leaf.to_wire_bytes()),
        oafe_leaf_op_txid_hex = hex_encode(&oafe_leaf_op.txid.to_byte_array()),
        oafe_leaf_op_vout = oafe_leaf_op.vout,
        oafe_dest_spk_hex = hex_encode(oafe_dest_spk.as_bytes()),
        oafe_leaf_ps_wire_hex = hex_encode(&oafe_pre_sigs[0].to_wire_bytes()),
        oafe_claim_tx_hex = hex_encode(&btc_serialize(&oafe_claim_unsigned)),
        oafe_claim_sh_hex = hex_encode(&oafe_claim_sh),
        oafe_asp_claim_sig_hex = hex_encode(oafe_asp_claim_sig.as_ref()),
        oafe_user_claim_sig_hex = hex_encode(oafe_user_claim_sig.as_ref()),
        oafe_old_wire_hex = hex_encode(&oafe_old.to_wire_bytes()),
        oafe_asp_sweep_spk_hex = hex_encode(oafe_asp_sweep_spk.as_bytes()),
        oafe_ff_tx_hex = hex_encode(&btc_serialize(&oafe_ff_tx)),
        oafe_ff_sh_hex = hex_encode(&oafe_ff_sh),
        oafe_wal_wire_hex = hex_encode(&oafe_wal[0].to_wire_bytes()),
        oafe_ff_sig_hex = hex_encode(oafe_ff_sigs[0].as_ref()),
        oafe_y_batch_hex = hex_encode(&oafe_y_batch.to_be_bytes()),
        oafe_t_secret_hex = hex_encode(&oafe_t_secret.to_be_bytes()),
        oafe_round_params_wire_hex = oafe_round_params_wire_hex,
        oafe_receipt_wire_hex = oafe_receipt_wire_hex,
        oafe_fraud_wire_hex = oafe_fraud_wire_hex,
        oafe_p521_ctx_hex = hex_encode(oafe_p521_ctx),
        oafe_p521_pp_wire_hex = hex_encode(&oafe_p521_pp.to_wire_bytes()),
        oafe_p521_sk_x0_hex = hex_encode(&oafe_p521_sk.x0.to_be_bytes_vec()),
        oafe_p521_sk_x1_hex = hex_encode(&oafe_p521_sk.x1.to_be_bytes_vec()),
        oafe_p521_sk_x2_hex = hex_encode(&oafe_p521_sk.x2.to_be_bytes_vec()),
        oafe_p521_sk_x3_hex = hex_encode(&oafe_p521_sk.x3.to_be_bytes_vec()),
        oafe_p521_req_wire_hex = hex_encode(&oafe_p521_req.to_wire_bytes()),
        oafe_p521_resp_wire_hex = hex_encode(&oafe_p521_resp.to_wire_bytes()),
        oafe_p521_show_wire_hex = hex_encode(&oafe_p521_show.to_wire_bytes()),
    );

    fs::write(&out_path, json.as_bytes()).expect("write spec/test_vectors.json");
    println!(
        "Exported canonical test vectors ({} bytes) -> {} [PQ proof={} B, log_w={}, secpBP={} B, aggBP(m=4)={} B, p521BP={} B, SHRINCS_stateful={} B, wireRoundParams={} B, wireReceipt={} B, wireReissueCompact={} B]",
        json.len(),
        out_path.display(),
        pq_proof.len(),
        cfg.num_vars,
        secp_bp_raw.len(),
        agg_bp_raw.len(),
        p521_bp_raw.len(),
        stateful_sig.len(),
        wire_round_params.len(),
        wire_receipt.len(),
        wire_reissue_compact.len(),
    );
}
