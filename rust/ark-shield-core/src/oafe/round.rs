//! `OafeCoordinator` & Phase 1–4 state machine for `[H1]` `HA-KVAC` OAFE.
//!
//! Enforces:
//! - `OAFE-Expiry-Guard` with `checked_add` overflow safety across every old VTXO's `exit_delta`,
//! - `OAFE-Single-Root-Forfeit` (checked in `kvac::check_single_root_batch`),
//! - signed `RoundParams/v6` (committing both value & Anti-DoS `HaIssuerPublicParams`),
//! - `OutputInclusionReceipt` (`OutputReceipt/v3`) & `Proposal/v4` signing for `EquivocationFraudProof`,
//! - unlocked epoch-scoped `AntiDosPresentation` (`314 B`) issuance & single-use spend tracking,
//! - stateful single-use `pending_reissue_nonces` for Phase 2a,
//! - ASP-first BIP-327 2-nonce MuSig2 adaptor forfeits using `crate::ptlc` (binding `Y_batch` into
//!   `"BarkShield/MuSig2Adaptor/noncecoef/v1"`, consuming `MuSig2SecNonce` by value immediately in Step 1,
//!   and atomically checking exact `user_nonces == stored_user_nonces` in Step 2),
//! - `ForfeitWalEntry` storing `crate::ptlc::AdaptorPreSig` for deterministic on-chain `y_batch` extraction,
//! - `Drop` zeroization of `asp_sk`, `issuer_sk`, `antidos_sk`, and `BatchState::y_batch`.

use std::collections::{HashMap, HashSet};

use bitcoin::hashes::Hash;
use bitcoin::secp256k1::schnorr;
use bitcoin::{OutPoint, ScriptBuf, Txid};
use rand::RngCore;
use zeroize::Zeroize;

use crate::group_trait::CurvePoint;
use crate::kvac::{
    ha_build_show_direct, ha_create_blind_issue_request, ha_issuer_blind_issue,
    ha_issuer_blind_issue_unlocked, ha_process_reissue, ha_user_verify_and_unblind,
    ha_verify_show_direct, AntiDosPresentation, HaBlindIssueRequest, HaBlindIssueResponse,
    HaCredential, HaIssuerPublicParams, HaIssuerSecretKey, HaKeyMode, HaShowDirect, KvacGens,
    OafeReissueRequest,
};
use crate::oafe::tx::{asp_sign_all_leaf_adaptors, HarkAdaptorLeafPolicy, OldVtxo};
use crate::ptlc::{
    adaptor_complete, adaptor_extract, adaptor_partial_agg, adaptor_partial_sign,
    adaptor_partial_verify, verify_bip340_with_libsecp256k1, AdaptorPreSig, LockMode,
    MuSig2PubNonce, MuSig2SecNonce, BITCOIN_LOCKTIME_HEIGHT_LIMIT,
};
use crate::secp_group::{tagged_hash, Point, Scalar, Secp256k1Group, MAX_ROUND_ITEMS, VALUE_BOUND};
use crate::signer::{Bip340SchnorrSigner, ReceiptSigner};
use crate::ws_ark::{
    proposal_digest, AnonOutputSpec, OutputInclusionReceipt, RoundParams,
    DEFAULT_VTXO_EXIT_DELTA, DEFAULT_WAKEUP_PREFIX_BITS, P2TR_DUST_SAT,
};

/// State-machine phases enforced by [`OafeCoordinator`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum OafePhase {
    CollectingInputs,
    CollectingOutputs,
    ProposalPublished,
    Finalized,
}

/// Canonical Phase-1 ownership attestation digest (`"BarkShield/OAFE/InputAttest/v1"`).
///
/// Binds the signed `RoundParams/v6` digest, input `OutPoint`, amount, `exit_delta`, `expiry_old`,
/// `user_pk`, `asp_pk`, and the Phase-1 `HaBlindIssueRequest::user_pk` so ownership signatures
/// cannot be replayed across inputs, rounds, or blind-issue requests.
pub fn oafe_input_attestation_digest(
    params_digest: &[u8; 32],
    vtxo: &OldVtxo,
    blind_req_user_pk: &Point,
) -> [u8; 32] {
    tagged_hash(
        "BarkShield/OAFE/InputAttest/v1",
        &[
            params_digest,
            &vtxo.outpoint.txid.to_byte_array(),
            &vtxo.outpoint.vout.to_be_bytes(),
            &vtxo.amount_sat.to_be_bytes(),
            &vtxo.exit_delta.to_be_bytes(),
            &vtxo.expiry_old.to_be_bytes(),
            &vtxo.user_pk.to_compressed_bytes(),
            &vtxo.asp_pk.to_compressed_bytes(),
            &blind_req_user_pk.to_compressed_bytes(),
        ],
    )
}

/// Enforce `OAFE-Expiry-Guard` with `checked_add` overflow safety and BIP-65 height-domain limits:
/// - `0 < cur_height, v.expiry_old, expiry_new < BITCOIN_LOCKTIME_HEIGHT_LIMIT`
/// - `cur_height + max(exit_delta, v.exit_delta) + safety_margin < v.expiry_old`
/// - `v.expiry_old + max(exit_delta, v.exit_delta) < expiry_new`
pub fn check_expiry_guard(
    cur_height: u32,
    exit_delta: u16,
    safety_margin: u32,
    old_vtxos: &[OldVtxo],
    expiry_new: u32,
) -> Result<(), &'static str> {
    if old_vtxos.is_empty() {
        return Err("empty old VTXO batch");
    }
    if exit_delta == 0 {
        return Err("OAFE-Expiry-Guard: exit_delta must be nonzero");
    }
    if cur_height == 0 || cur_height >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
        return Err("OAFE-Expiry-Guard: cur_height must be a valid BIP-65 block height");
    }
    if expiry_new == 0 || expiry_new >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
        return Err("OAFE-Expiry-Guard: expiry_new must be a valid BIP-65 block height");
    }
    for v in old_vtxos {
        if v.expiry_old == 0 || v.expiry_old >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return Err("OAFE-Expiry-Guard: expiry_old must be a valid BIP-65 block height");
        }
        let eff_delta = u32::from(exit_delta.max(v.exit_delta));
        let old_deadline = cur_height
            .checked_add(eff_delta)
            .and_then(|x| x.checked_add(safety_margin))
            .ok_or("OAFE-Expiry-Guard: cur_height + exit_delta + safety_margin overflow")?;
        if old_deadline >= v.expiry_old {
            return Err("OAFE-Expiry-Guard: old VTXO too close to expiry");
        }
        let new_deadline = v
            .expiry_old
            .checked_add(eff_delta)
            .ok_or("OAFE-Expiry-Guard: expiry_old + exit_delta overflow")?;
        if new_deadline >= expiry_new {
            return Err("OAFE-Expiry-Guard: expiry_new lacks exit_delta margin past expiry_old");
        }
    }
    Ok(())
}

/// Client-side WAL entry persisted before sending `user_adaptor_part_sig` to the ASP.
/// Stores `crate::ptlc::AdaptorPreSig` directly for deterministic on-chain `y_batch` extraction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForfeitWalEntry {
    pub batch_id: [u8; 32],
    pub outpoint: OutPoint,
    pub y_pt: Point,
    pub pre_sig: AdaptorPreSig,
}

impl ForfeitWalEntry {
    /// Extract `y_batch` from a completed on-chain forfeit signature and verify `y_batch * G == y_pt`.
    pub fn extract_y_batch(&self, sig: &schnorr::Signature) -> Result<Scalar, &'static str> {
        let y = adaptor_extract(&self.pre_sig, sig)?;
        if y.is_zero() || Point::GENERATOR.smul(y) != self.y_pt {
            return Err("extracted scalar does not match WAL y_pt");
        }
        Ok(y)
    }
}

/// ASP-side per-batch state storing the batch adaptor secret `y_batch` (zeroized on drop).
pub struct BatchState {
    pub y_batch: Scalar,
    pub y_pt: Point,
    pub old_vtxos: Vec<OldVtxo>,
    pub finalized_sigs: Vec<schnorr::Signature>,
}

impl Drop for BatchState {
    fn drop(&mut self) {
        self.y_batch.zeroize();
    }
}

type PendingSessionEntry = (
    ScriptBuf,
    Vec<MuSig2PubNonce>,
    Vec<MuSig2PubNonce>,
    Vec<Scalar>,
);
type Phase2aCacheEntry = (
    OafeReissueRequest<Secp256k1Group>,
    Vec<HaBlindIssueResponse<Secp256k1Group>>,
);
type Phase2bCacheEntry = (HaShowDirect<Secp256k1Group>, OutputInclusionReceipt);

/// Round-scoped `HA-KVAC` OAFE Coordinator (ASP) with signed `RoundParams/v6`,
/// strict `OafePhase` barriers, `OutputInclusionReceipt` / `Proposal/v4` equivocation
/// accountability, idempotent retry caches, and unified unlocked `AntiDosPresentation` support.
pub struct OafeCoordinator<S: ReceiptSigner = Bip340SchnorrSigner> {
    pub asp_sk: Scalar,
    pub asp_pk: Point,
    pub issuer_sk: HaIssuerSecretKey<Secp256k1Group>,
    pub issuer_pp: HaIssuerPublicParams<Secp256k1Group>,
    pub antidos_sk: HaIssuerSecretKey<Secp256k1Group>,
    pub antidos_pp: HaIssuerPublicParams<Secp256k1Group>,
    pub receipt_signer: S,
    pub params: RoundParams<Secp256k1Group>,
    pub round_ctx: Vec<u8>,
    pub phase: OafePhase,
    pub total_net_input_sat: u64,
    pub total_registered_output_sat: u64,
    pub spent_nullifiers: HashSet<Vec<u8>>,
    pub spent_antidos_nfs: HashSet<Vec<u8>>,
    pub pending_reissue_nonces: HashSet<[u8; 32]>,
    phase2a_reissue_cache: HashMap<[u8; 32], Phase2aCacheEntry>,
    phase2b_receipts: HashMap<Vec<u8>, Phase2bCacheEntry>,
    pub registered_inputs: HashSet<OutPoint>,
    pub registered_outputs: Vec<AnonOutputSpec>,
    pub registered_adaptor_pts: Vec<Point>,
    registered_output_pks: HashSet<[u8; 33]>,
    registered_ephemeral_pks: HashSet<[u8; 33]>,
    pub batches: HashMap<[u8; 32], BatchState>,
    /// Stored strictly without secret nonces (`MuSig2SecNonce` is moved & zeroized inside Step 1).
    pub pending_sessions: HashMap<[u8; 32], PendingSessionEntry>,
}

impl<S: ReceiptSigner> Drop for OafeCoordinator<S> {
    fn drop(&mut self) {
        self.asp_sk.zeroize();
    }
}

impl OafeCoordinator<Bip340SchnorrSigner> {
    /// Construct a default `Bip340SchnorrSigner`-backed `OafeCoordinator` with signed `RoundParams/v6`.
    pub fn new<R: RngCore>(rng: &mut R, round_id: &[u8]) -> Self {
        let asp_sk = Scalar::random(rng);
        let receipt_signer = Bip340SchnorrSigner::random(rng);
        Self::new_with_signer(
            rng,
            1,
            1,
            1,
            0,
            0,
            2_000,
            DEFAULT_VTXO_EXIT_DELTA,
            DEFAULT_WAKEUP_PREFIX_BITS,
            1,
            asp_sk,
            receipt_signer,
            round_id,
        )
        .expect("fresh Bip340SchnorrSigner must sign RoundParams/v6")
    }
}

impl<S: ReceiptSigner> OafeCoordinator<S> {
    /// Full parameterized fallible constructor committing value & Anti-DoS `HaIssuerPublicParams`
    /// inside signed `RoundParams/v6` (`LockMode::PtlcAdaptor`), using a fresh unlocked Anti-DoS key.
    #[allow(clippy::too_many_arguments)]
    pub fn new_with_signer<R: RngCore>(
        rng: &mut R,
        round_id: u64,
        epoch: u64,
        antidos_epoch: u64,
        fee_per_input_sat: u64,
        ppm_per_1000_blocks: u64,
        expiry_height: u32,
        vtxo_exit_delta: u16,
        wakeup_prefix_bits: u8,
        min_anon_set: usize,
        asp_sk: Scalar,
        receipt_signer: S,
        round_ctx: &[u8],
    ) -> Result<Self, &'static str> {
        let antidos_sk = HaIssuerSecretKey::<Secp256k1Group>::random_unlocked(rng);
        Self::new_with_signer_and_antidos(
            rng,
            round_id,
            epoch,
            antidos_epoch,
            fee_per_input_sat,
            ppm_per_1000_blocks,
            expiry_height,
            vtxo_exit_delta,
            wakeup_prefix_bits,
            min_anon_set,
            asp_sk,
            receipt_signer,
            antidos_sk,
            round_ctx,
        )
    }

    /// Full parameterized constructor accepting an external epoch-scoped unlocked Anti-DoS key.
    #[allow(clippy::too_many_arguments)]
    pub fn new_with_signer_and_antidos<R: RngCore>(
        rng: &mut R,
        round_id: u64,
        epoch: u64,
        antidos_epoch: u64,
        fee_per_input_sat: u64,
        ppm_per_1000_blocks: u64,
        expiry_height: u32,
        vtxo_exit_delta: u16,
        wakeup_prefix_bits: u8,
        min_anon_set: usize,
        asp_sk: Scalar,
        mut receipt_signer: S,
        antidos_sk: HaIssuerSecretKey<Secp256k1Group>,
        round_ctx: &[u8],
    ) -> Result<Self, &'static str> {
        if asp_sk.is_zero() {
            return Err("OafeCoordinator asp_sk cannot be zero");
        }
        if vtxo_exit_delta == 0 {
            return Err("RoundParams vtxo_exit_delta must be non-zero");
        }
        if ppm_per_1000_blocks != 0 {
            return Err("OafeCoordinator requires ppm_per_1000_blocks == 0");
        }
        if expiry_height == 0 || expiry_height >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return Err("RoundParams expiry_height must be a valid BIP-65 block height");
        }
        if antidos_epoch >= VALUE_BOUND {
            return Err("RoundParams antidos_epoch exceeds 51-bit VALUE_BOUND");
        }
        if min_anon_set == 0 || min_anon_set > MAX_ROUND_ITEMS {
            return Err("RoundParams min_anon_set out of valid range");
        }
        if !matches!(wakeup_prefix_bits, 6 | 8 | 10 | 12) {
            return Err("RoundParams wakeup_prefix_bits must be one of {6, 8, 10, 12}");
        }
        if antidos_sk.mode != HaKeyMode::Unlocked {
            return Err("OafeCoordinator antidos_sk must use HaKeyMode::Unlocked");
        }
        let asp_pk = Point::GENERATOR.smul(asp_sk);
        let issuer_sk = HaIssuerSecretKey::<Secp256k1Group>::random_locked(rng);
        let gens = KvacGens::<Secp256k1Group>::standard();
        let issuer_pp = issuer_sk.public_params(&gens);
        let antidos_pp = antidos_sk.public_params(&gens);
        if issuer_pp == antidos_pp {
            return Err("OafeCoordinator issuer_pp and antidos_pp must be distinct");
        }
        let mut params = RoundParams {
            round_id,
            attempt_seq: 0,
            epoch,
            antidos_epoch,
            fee_per_input_sat,
            ppm_per_1000_blocks,
            expiry_height,
            vtxo_exit_delta,
            wakeup_prefix_bits,
            min_anon_set,
            lock_mode: LockMode::PtlcAdaptor,
            kvac_params: issuer_pp,
            antidos_kvac_params: antidos_pp,
            signer_scheme: receipt_signer.scheme_id(),
            asp_receipt_pk: receipt_signer.public_key_bytes(),
            asp_sig: Vec::new(),
        };
        let digest = params.digest();
        params.asp_sig = receipt_signer.try_sign_digest(rng, &digest)?;
        let derived_ctx = tagged_hash(
            "BarkShield/OAFE/BatchId/v1",
            &[&digest, &(round_ctx.len() as u32).to_be_bytes(), round_ctx],
        )
        .to_vec();
        Ok(Self {
            asp_sk,
            asp_pk,
            issuer_sk,
            issuer_pp,
            antidos_sk,
            antidos_pp,
            receipt_signer,
            params,
            round_ctx: derived_ctx,
            phase: OafePhase::CollectingInputs,
            total_net_input_sat: 0,
            total_registered_output_sat: 0,
            spent_nullifiers: HashSet::new(),
            spent_antidos_nfs: HashSet::new(),
            pending_reissue_nonces: HashSet::new(),
            phase2a_reissue_cache: HashMap::new(),
            phase2b_receipts: HashMap::new(),
            registered_inputs: HashSet::new(),
            registered_outputs: Vec::new(),
            registered_adaptor_pts: Vec::new(),
            registered_output_pks: HashSet::new(),
            registered_ephemeral_pks: HashSet::new(),
            batches: HashMap::new(),
            pending_sessions: HashMap::new(),
        })
    }

    /// Domain-separated Phase-1 KVAC context bound to `self.params.digest()`.
    pub fn phase1_context(&self) -> Vec<u8> {
        let mut c = b"OAFE/Phase1/v1/".to_vec();
        c.extend_from_slice(&self.params.digest());
        c
    }

    /// Domain-separated Phase-2a KVAC reissue context bound to `self.params.digest()`.
    pub fn phase2a_context(&self) -> Vec<u8> {
        let mut c = b"OAFE/Phase2a/v1/".to_vec();
        c.extend_from_slice(&self.params.digest());
        c
    }

    /// Domain-separated Phase-2b KVAC `ShowDirect` context bound to `self.params.digest()`,
    /// `output_pubkey`, and `ephemeral_pk` (blocks Tor-exit output & stealth-hint substitution).
    pub fn phase2b_context_for_output(&self, output_pubkey: Point, ephemeral_pk: Point) -> Vec<u8> {
        let mut c = b"OAFE/Phase2b/OutBind/v1/".to_vec();
        c.extend_from_slice(&self.params.digest());
        c.extend_from_slice(&output_pubkey.to_compressed_bytes());
        c.extend_from_slice(&ephemeral_pk.to_compressed_bytes());
        c
    }

    /// Explicitly close Phase-1 input registration after verifying `batches.len() >= min_anon_set`.
    pub fn close_input_phase(&mut self) -> Result<(), &'static str> {
        match self.phase {
            OafePhase::CollectingInputs => {
                if self.batches.len() < self.params.min_anon_set {
                    return Err("cannot close input phase: registered batches below min_anon_set");
                }
                self.phase = OafePhase::CollectingOutputs;
                Ok(())
            }
            OafePhase::CollectingOutputs => Ok(()),
            OafePhase::ProposalPublished | OafePhase::Finalized => {
                Err("OAFE round already past input/output collection phases")
            }
        }
    }

    fn ensure_phase2_open(&mut self) -> Result<(), &'static str> {
        match self.phase {
            OafePhase::CollectingInputs => {
                if self.batches.len() < self.params.min_anon_set {
                    return Err(
                        "Phase-1 barrier active: cannot start Phase-2 below min_anon_set",
                    );
                }
                self.phase = OafePhase::CollectingOutputs;
                Ok(())
            }
            OafePhase::CollectingOutputs => Ok(()),
            OafePhase::ProposalPublished | OafePhase::Finalized => {
                Err("OAFE Phase-2 output registration is closed")
            }
        }
    }

    /// Issue an unlocked epoch-scoped Anti-DoS ticket (`lock_point = None`) under `antidos_sk`.
    pub fn issue_antidos_ticket<R: RngCore>(
        &mut self,
        rng: &mut R,
        req: &HaBlindIssueRequest<Secp256k1Group>,
        expected_epoch: u64,
        ctx: &[u8],
    ) -> Result<HaBlindIssueResponse<Secp256k1Group>, &'static str> {
        if expected_epoch >= VALUE_BOUND || expected_epoch != self.params.antidos_epoch {
            return Err("anti-DoS epoch out of range or does not match RoundParams");
        }
        if req.revealed_m1 != Some(Scalar::from_u64(expected_epoch)) {
            return Err("anti-DoS epoch mismatch");
        }
        ha_issuer_blind_issue_unlocked(rng, &self.antidos_sk, req, ctx)
    }

    /// Verify and atomically spend an unlocked epoch-scoped `AntiDosPresentation` (`314 B` wire).
    pub fn verify_and_spend_antidos(
        &mut self,
        pres: &AntiDosPresentation<Secp256k1Group>,
        current_epoch: u64,
    ) -> Result<Vec<u8>, &'static str> {
        pres.verify(&self.antidos_sk, current_epoch, &mut self.spent_antidos_nfs)?;
        Ok(pres.show.nullifier.to_compressed_vec())
    }

    /// Phase 1: Register a batch of `m >= 1` old VTXOs under one shared `Y_batch`, verify BIP-340
    /// ownership signatures against [`oafe_input_attestation_digest`], enforce `OAFE-Expiry-Guard`
    /// against `params.expiry_height`, deduct `params.fee_per_input_sat`, and issue a locked
    /// `HA-KVAC` credential covering the exact net value.
    pub fn phase1_register_batch<R: RngCore>(
        &mut self,
        rng: &mut R,
        old_vtxos: Vec<OldVtxo>,
        ownership_sigs: &[schnorr::Signature],
        req: &HaBlindIssueRequest<Secp256k1Group>,
    ) -> Result<([u8; 32], HaBlindIssueResponse<Secp256k1Group>), &'static str> {
        if self.phase != OafePhase::CollectingInputs {
            return Err("Phase-1 input registration is closed");
        }
        if old_vtxos.is_empty() {
            return Err("Phase-1 batch cannot be empty");
        }
        if ownership_sigs.len() != old_vtxos.len() {
            return Err("Phase-1 ownership_sigs length mismatch");
        }
        if self
            .registered_inputs
            .len()
            .checked_add(old_vtxos.len())
            .is_none_or(|n| n > MAX_ROUND_ITEMS)
        {
            return Err("round input capacity reached (MAX_ROUND_ITEMS)");
        }
        let params_digest = self.params.digest();
        let mut batch_seen = HashSet::with_capacity(old_vtxos.len());
        let mut total_sat: u64 = 0;
        for (v, sig) in old_vtxos.iter().zip(ownership_sigs.iter()) {
            if v.asp_pk != self.asp_pk {
                return Err("OldVtxo asp_pk does not match coordinator");
            }
            if v.amount_sat < P2TR_DUST_SAT || v.amount_sat >= VALUE_BOUND {
                return Err("OldVtxo amount_sat out of valid non-dust range");
            }
            if v.exit_delta == 0 {
                return Err("OldVtxo exit_delta must be nonzero");
            }
            if v.expiry_old == 0 || v.expiry_old >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
                return Err("OAFE-Expiry-Guard: OldVtxo expiry_old must be a valid BIP-65 height");
            }
            let eff_delta = u32::from(self.params.vtxo_exit_delta.max(v.exit_delta));
            let new_deadline = v
                .expiry_old
                .checked_add(eff_delta)
                .ok_or("OAFE-Expiry-Guard: expiry_old + exit_delta overflow")?;
            if new_deadline >= self.params.expiry_height {
                return Err(
                    "OAFE-Expiry-Guard: params.expiry_height lacks exit_delta margin past expiry_old",
                );
            }
            let attest_msg = oafe_input_attestation_digest(&params_digest, v, &req.user_pk);
            let (owner_xonly, _) = v
                .user_pk
                .to_xonly_with_parity()
                .ok_or("invalid OldVtxo user_pk (identity)")?;
            if !verify_bip340_with_libsecp256k1(&owner_xonly, &attest_msg, sig) {
                return Err("invalid Phase-1 BIP-340 ownership signature");
            }
            // Validate Taproot key aggregation upfront before accepting input.
            v.key_agg_tweaked()?;
            if !batch_seen.insert(v.outpoint) || self.registered_inputs.contains(&v.outpoint) {
                return Err("duplicate OutPoint in Phase-1 registration");
            }
            total_sat = total_sat
                .checked_add(v.amount_sat)
                .ok_or("Phase-1 batch total sat overflow")?;
        }
        let batch_fee = self
            .params
            .fee_per_input_sat
            .checked_mul(old_vtxos.len() as u64)
            .ok_or("Phase-1 batch fee overflow")?;
        let net_sat = total_sat
            .checked_sub(batch_fee)
            .ok_or("Phase-1 batch value below signed fee_per_input_sat")?;
        if net_sat < P2TR_DUST_SAT || net_sat >= VALUE_BOUND {
            return Err("Phase-1 batch net value out of valid non-dust 51-bit range");
        }
        if req.revealed_m1 != Some(Scalar::from_u64(net_sat)) {
            return Err("Phase-1 revealed_m1 does not match batch net input total");
        }
        let next_total_net = self
            .total_net_input_sat
            .checked_add(net_sat)
            .ok_or("round total_net_input_sat overflow")?;
        let mut y_batch = Scalar::random(rng);
        let y_pt = Point::GENERATOR.smul(y_batch);
        let ctx_len = (self.round_ctx.len() as u32).to_be_bytes();
        let batch_id = tagged_hash(
            "BarkShield/OAFE/BatchId/v1",
            &[&ctx_len, &self.round_ctx, &y_pt.to_compressed_bytes()],
        );
        if self.batches.contains_key(&batch_id) {
            y_batch.zeroize();
            return Err("batch_id collision; retry");
        }
        let p1_ctx = self.phase1_context();
        let resp = match ha_issuer_blind_issue(
            rng,
            &self.issuer_sk,
            req,
            Some(y_pt),
            Some(y_batch),
            &p1_ctx,
        ) {
            Ok(r) => r,
            Err(e) => {
                y_batch.zeroize();
                return Err(e);
            }
        };
        for op in batch_seen {
            self.registered_inputs.insert(op);
        }
        self.total_net_input_sat = next_total_net;
        self.batches.insert(
            batch_id,
            BatchState {
                y_batch,
                y_pt,
                old_vtxos,
                finalized_sigs: Vec::new(),
            },
        );
        y_batch.zeroize();
        Ok((batch_id, resp))
    }

    /// Phase 2a Step 1: Issue a fresh nonzero single-use `asp_nonce` (capped at `MAX_ROUND_ITEMS`).
    pub fn phase2a_issue_reissue_nonce<R: RngCore>(
        &mut self,
        rng: &mut R,
    ) -> Result<[u8; 32], &'static str> {
        self.ensure_phase2_open()?;
        if self.pending_reissue_nonces.len() >= MAX_ROUND_ITEMS {
            return Err("Phase-2a pending_reissue_nonces capacity reached (MAX_ROUND_ITEMS)");
        }
        loop {
            let mut nonce = [0u8; 32];
            rng.fill_bytes(&mut nonce);
            if nonce == [0u8; 32] || self.phase2a_reissue_cache.contains_key(&nonce) {
                continue;
            }
            if self.pending_reissue_nonces.insert(nonce) {
                return Ok(nonce);
            }
        }
    }

    /// Phase 2a Step 2: Verify the reissue request under `phase2a_context()`, support idempotent
    /// retries on identical `(asp_nonce, req)`, reject duplicate nullifiers, and atomically record
    /// all nullifiers + cached responses.
    pub fn phase2a_process_reissue<R: RngCore>(
        &mut self,
        rng: &mut R,
        req: &OafeReissueRequest<Secp256k1Group>,
    ) -> Result<Vec<HaBlindIssueResponse<Secp256k1Group>>, &'static str> {
        self.ensure_phase2_open()?;
        if let Some((cached_req, cached_resps)) = self.phase2a_reissue_cache.get(&req.asp_nonce) {
            if cached_req == req {
                return Ok(cached_resps.clone());
            }
            return Err("Phase-2a asp_nonce already consumed by a different request");
        }
        if !self.pending_reissue_nonces.contains(&req.asp_nonce) {
            return Err("unknown or already-consumed Phase-2a asp_nonce");
        }
        let p2a_ctx = self.phase2a_context();
        let (resps, nfs) =
            ha_process_reissue(rng, &self.issuer_sk, &req.asp_nonce, req, &p2a_ctx)?;
        for nf in &nfs {
            if self.spent_nullifiers.contains(nf) {
                return Err("duplicate nullifier in Phase-2a OafeReissue");
            }
        }
        self.pending_reissue_nonces.remove(&req.asp_nonce);
        for nf in nfs {
            self.spent_nullifiers.insert(nf);
        }
        self.phase2a_reissue_cache
            .insert(req.asp_nonce, (req.clone(), resps.clone()));
        Ok(resps)
    }

    /// Phase 2b (with equivocation accountability): Verify a locked `HaShowDirect` proof bound to
    /// `(params.digest(), output_pubkey, ephemeral_pk)`, enforce `OafePhase` barriers,
    /// `MAX_ROUND_ITEMS`, value conservation, and idempotent retry caching, sign an
    /// `OutputInclusionReceipt` (`OutputReceipt/v3`) BEFORE mutating round state, and record
    /// `(AnonOutputSpec, adaptor_pt)` for Phase 3.
    pub fn phase2b_register_output<R: RngCore>(
        &mut self,
        rng: &mut R,
        proof: &HaShowDirect<Secp256k1Group>,
        output_pubkey: Point,
        ephemeral_pk: Point,
    ) -> Result<OutputInclusionReceipt, &'static str> {
        self.ensure_phase2_open()?;
        let Some(adaptor_pt) = proof.t_pt else {
            return Err("OAFE Phase-2b requires locked ShowDirect (t_pt = Some)");
        };
        if proof.m1_sats < P2TR_DUST_SAT || proof.m1_sats >= VALUE_BOUND {
            return Err("ShowDirect output amount out of valid non-dust range");
        }
        let nf_bytes = proof.nullifier.to_compressed_vec();
        let p2b_ctx = self.phase2b_context_for_output(output_pubkey, ephemeral_pk);
        if let Some((cached_proof, cached_receipt)) = self.phase2b_receipts.get(&nf_bytes) {
            if cached_proof == proof
                && cached_receipt.output.output_pubkey == output_pubkey
                && cached_receipt.output.ephemeral_pk == ephemeral_pk
                && ha_verify_show_direct(&self.issuer_sk, proof, true, &p2b_ctx)
            {
                return Ok(cached_receipt.clone());
            }
            return Err("duplicate nullifier (double spend rejected)");
        }
        if self.registered_outputs.len() >= MAX_ROUND_ITEMS {
            return Err("round output capacity reached (MAX_ROUND_ITEMS)");
        }
        if output_pubkey.is_identity()
            || output_pubkey == self.asp_pk
            || output_pubkey == self.asp_pk.neg()
        {
            return Err("invalid or rogue output pubkey");
        }
        if ephemeral_pk.is_identity()
            || ephemeral_pk == self.asp_pk
            || ephemeral_pk == self.asp_pk.neg()
        {
            return Err("invalid or rogue ephemeral stealth pubkey");
        }
        let next_total_out = self
            .total_registered_output_sat
            .checked_add(proof.m1_sats)
            .ok_or("round total_registered_output_sat overflow")?;
        if next_total_out > self.total_net_input_sat {
            return Err("registered outputs exceed total net input value (conservation violated)");
        }
        let out_c = output_pubkey.to_compressed_bytes();
        let out_neg_c = output_pubkey.neg().to_compressed_bytes();
        if self.registered_output_pks.contains(&out_c)
            || self.registered_output_pks.contains(&out_neg_c)
        {
            return Err("duplicate or negated output pubkey");
        }
        let eph_c = ephemeral_pk.to_compressed_bytes();
        let eph_neg_c = ephemeral_pk.neg().to_compressed_bytes();
        if self.registered_ephemeral_pks.contains(&eph_c)
            || self.registered_ephemeral_pks.contains(&eph_neg_c)
        {
            return Err("duplicate or negated ephemeral stealth pubkey");
        }
        if self.spent_nullifiers.contains(&nf_bytes) {
            return Err("duplicate nullifier (double spend rejected)");
        }
        if !ha_verify_show_direct(&self.issuer_sk, proof, true, &p2b_ctx) {
            return Err("invalid HA-KVAC ShowDirect proof");
        }
        let output = AnonOutputSpec {
            output_pubkey,
            amount_sat: proof.m1_sats,
            ephemeral_pk,
        };
        let mut receipt = OutputInclusionReceipt {
            round_id: self.params.round_id,
            attempt_seq: self.params.attempt_seq,
            output: output.clone(),
            idempotency_nf: nf_bytes.clone(),
            asp_sig: Vec::new(),
        };
        let digest = receipt.digest();
        receipt.asp_sig = self.receipt_signer.try_sign_digest(rng, &digest)?;

        self.total_registered_output_sat = next_total_out;
        self.spent_nullifiers.insert(nf_bytes.clone());
        self.registered_output_pks.insert(out_c);
        self.registered_ephemeral_pks.insert(eph_c);
        self.registered_outputs.push(output);
        self.registered_adaptor_pts.push(adaptor_pt);
        self.phase2b_receipts
            .insert(nf_bytes, (proof.clone(), receipt.clone()));
        Ok(receipt)
    }

    /// Sign a `Proposal/v4` commitment binding `(round_id, attempt_seq, tx_round_txid,
    /// vtxo_tree_root_txid, registered_outputs)` and freeze `self.phase = ProposalPublished` so
    /// post-proposal output registrations can never frame an honest ASP with an equivocation proof.
    pub fn phase3_publish_proposal<R: RngCore>(
        &mut self,
        rng: &mut R,
        tx_round_txid: Txid,
        vtxo_tree_root_txid: Txid,
    ) -> Result<Vec<u8>, &'static str> {
        if self.phase != OafePhase::CollectingOutputs {
            return Err("phase3_publish_proposal requires OafePhase::CollectingOutputs");
        }
        if self.registered_outputs.is_empty() {
            return Err("cannot publish empty OAFE proposal");
        }
        if self.total_registered_output_sat > self.total_net_input_sat {
            return Err("proposal value conservation violated");
        }
        let digest = proposal_digest(
            self.params.round_id,
            self.params.attempt_seq,
            tx_round_txid,
            vtxo_tree_root_txid,
            &self.registered_outputs,
        );
        let sig = self.receipt_signer.try_sign_digest(rng, &digest)?;
        self.phase = OafePhase::ProposalPublished;
        Ok(sig)
    }

    /// Phase 3: Publish single-signer BIP-340 adaptor pre-signatures for ALL `M` leaves publicly,
    /// verifying 1-to-1 coupling with `registered_outputs`, `registered_adaptor_pts`, and
    /// `params.expiry_height`.
    pub fn phase3_sign_all_leaves<R: RngCore>(
        &self,
        rng: &mut R,
        leaves: &[HarkAdaptorLeafPolicy],
        outpoints: &[OutPoint],
        dest_spks: &[ScriptBuf],
    ) -> Result<Vec<AdaptorPreSig>, &'static str> {
        if !matches!(
            self.phase,
            OafePhase::ProposalPublished | OafePhase::Finalized
        ) {
            return Err("phase3_sign_all_leaves requires published proposal");
        }
        if leaves.len() != self.registered_outputs.len()
            || leaves.len() != self.registered_adaptor_pts.len()
        {
            return Err("leaf count does not match registered_outputs");
        }
        for ((leaf, out), &adaptor_pt) in leaves
            .iter()
            .zip(self.registered_outputs.iter())
            .zip(self.registered_adaptor_pts.iter())
        {
            if leaf.asp_pk != self.asp_pk
                || leaf.user_pk != out.output_pubkey
                || leaf.amount_sat != out.amount_sat
                || leaf.adaptor_pt != adaptor_pt
                || leaf.expiry_new != self.params.expiry_height
            {
                return Err("leaf policy does not match committed proposal output");
            }
        }
        asp_sign_all_leaf_adaptors(rng, self.asp_sk, leaves, outpoints, dest_spks)
    }

    /// Phase 4 Step 1 (ASP-first): Validate user nonces, generate hedged BIP-327 secret nonces,
    /// sign `asp_adaptor_part_sigs` using `crate::ptlc::adaptor_partial_sign` (binding `Y_batch`
    /// into `BarkShield/MuSig2Adaptor/noncecoef/v1` and moving/zeroizing `a_sn` immediately),
    /// and store `asp_sweep_spk` + strictly public nonces + `asp_parts`.
    pub fn phase4_asp_first_pre_sign<R: RngCore>(
        &mut self,
        rng: &mut R,
        batch_id: [u8; 32],
        asp_sweep_spk: &ScriptBuf,
        user_nonces: &[MuSig2PubNonce],
    ) -> Result<(Vec<MuSig2PubNonce>, Vec<Scalar>), &'static str> {
        if !matches!(
            self.phase,
            OafePhase::ProposalPublished | OafePhase::Finalized
        ) {
            return Err("phase4_asp_first_pre_sign requires published proposal");
        }
        let batch = self.batches.get(&batch_id).ok_or("unknown batch_id")?;
        if !batch.finalized_sigs.is_empty() {
            return Err("Phase-4 batch already finalized");
        }
        if user_nonces.len() != batch.old_vtxos.len() {
            return Err("user nonce count mismatch");
        }
        if self.pending_sessions.contains_key(&batch_id) {
            return Err("Phase-4 nonces already locked for batch_id");
        }
        for u_pn in user_nonces {
            u_pn.validate()?;
        }

        let mut asp_pubs = Vec::with_capacity(user_nonces.len());
        let mut asp_parts = Vec::with_capacity(user_nonces.len());
        for (vtxo, &u_pn) in batch.old_vtxos.iter().zip(user_nonces.iter()) {
            let (agg_tw, _) = vtxo.key_agg_tweaked()?;
            let ff_tx = vtxo.build_forfeit_tx(asp_sweep_spk.clone())?;
            let sh = vtxo.forfeit_sighash(&ff_tx)?;
            let (a_sn, a_pn) = MuSig2SecNonce::generate_hedged(
                rng,
                self.asp_sk,
                self.asp_pk,
                Some(&agg_tw.agg_xonly),
                Some(&sh),
            );
            let agg_nonce = MuSig2PubNonce::aggregate(&[u_pn, a_pn])?;
            // `a_sn` is moved & zeroized inside `adaptor_partial_sign` — never stored or reused.
            let a_part =
                adaptor_partial_sign(a_sn, self.asp_sk, &agg_tw, &agg_nonce, batch.y_pt, &sh)?;
            asp_pubs.push(a_pn);
            asp_parts.push(a_part);
        }
        self.pending_sessions.insert(
            batch_id,
            (
                asp_sweep_spk.clone(),
                user_nonces.to_vec(),
                asp_pubs.clone(),
                asp_parts.clone(),
            ),
        );
        Ok((asp_pubs, asp_parts))
    }

    /// Phase 4 Step 2: Validate `asp_sweep_spk`, exact `user_nonces == stored_user_nonces`, and
    /// every user adaptor partial signature BEFORE removing the pending session (prevents
    /// abort-retry MuSig2 pre-signing oracles). Aggregate + complete with `y_batch`, verify against
    /// `libsecp256k1`, and optionally release `y_batch`.
    pub fn phase4_finalize_and_release_y(
        &mut self,
        batch_id: [u8; 32],
        asp_sweep_spk: &ScriptBuf,
        user_nonces: &[MuSig2PubNonce],
        user_parts: &[Scalar],
        release_y: bool,
    ) -> Result<(Vec<schnorr::Signature>, Option<Scalar>), &'static str> {
        if !matches!(
            self.phase,
            OafePhase::ProposalPublished | OafePhase::Finalized
        ) {
            return Err("phase4_finalize_and_release_y requires published proposal");
        }
        let (stored_spk, stored_user_nonces, asp_pubs, asp_parts) = self
            .pending_sessions
            .get(&batch_id)
            .ok_or("no pending Phase-4 session")?;
        let batch = self.batches.get(&batch_id).ok_or("unknown batch_id")?;
        if !batch.finalized_sigs.is_empty() {
            return Err("Phase-4 batch already finalized");
        }
        if asp_sweep_spk != stored_spk {
            return Err("Phase-4 asp_sweep_spk mismatch");
        }
        if user_nonces.len() != batch.old_vtxos.len()
            || user_parts.len() != batch.old_vtxos.len()
            || user_nonces != stored_user_nonces.as_slice()
        {
            return Err("forfeit vector length or user nonce mismatch");
        }
        let mut final_sigs = Vec::with_capacity(user_parts.len());
        for i in 0..batch.old_vtxos.len() {
            let vtxo = &batch.old_vtxos[i];
            let (agg_tw, _) = vtxo.key_agg_tweaked()?;
            let ff_tx = vtxo.build_forfeit_tx(asp_sweep_spk.clone())?;
            let sh = vtxo.forfeit_sighash(&ff_tx)?;
            let agg_nonce = MuSig2PubNonce::aggregate(&[stored_user_nonces[i], asp_pubs[i]])?;
            if !adaptor_partial_verify(
                user_parts[i],
                &stored_user_nonces[i],
                vtxo.user_pk,
                &agg_tw,
                &agg_nonce,
                batch.y_pt,
                &sh,
            ) {
                return Err("invalid user adaptor partial signature");
            }
            let pre_sig = adaptor_partial_agg(
                &[asp_parts[i], user_parts[i]],
                &agg_tw,
                &agg_nonce,
                batch.y_pt,
                &sh,
            )?;
            let sig = adaptor_complete(&pre_sig, batch.y_batch);
            if !verify_bip340_with_libsecp256k1(&agg_tw.agg_xonly, &sh, &sig) {
                return Err("completed forfeit sig failed libsecp256k1 verify");
            }
            final_sigs.push(sig);
        }
        // Only consume pending session once every verification succeeds.
        self.pending_sessions.remove(&batch_id);
        let y_out = if release_y {
            Some(batch.y_batch)
        } else {
            None
        };
        if let Some(batch_mut) = self.batches.get_mut(&batch_id) {
            batch_mut.finalized_sigs = final_sigs.clone();
        }
        if self.batches.values().all(|b| !b.finalized_sigs.is_empty()) {
            self.phase = OafePhase::Finalized;
        }
        Ok((final_sigs, y_out))
    }
}

/// Output bundle returned by [`run_user_phase1_and_2b`].
pub struct OafeUserRun {
    pub cred: HaCredential<Secp256k1Group>,
    pub show: HaShowDirect<Secp256k1Group>,
    pub receipt: OutputInclusionReceipt,
    pub alpha_out: Scalar,
    pub beta_out: Scalar,
    pub batch_id: [u8; 32],
    pub leaf: HarkAdaptorLeafPolicy,
    pub user_sk: Scalar,
}

impl Drop for OafeUserRun {
    fn drop(&mut self) {
        self.alpha_out.zeroize();
        self.beta_out.zeroize();
        self.user_sk.zeroize();
    }
}

/// Helper signing Phase-1 ownership attestations for a batch of `OldVtxo`s under `user_sk`.
pub fn sign_oafe_input_attestations(
    params_digest: &[u8; 32],
    old_vtxos: &[OldVtxo],
    user_sk: Scalar,
    blind_req_user_pk: &Point,
) -> Vec<schnorr::Signature> {
    let secp = bitcoin::secp256k1::Secp256k1::signing_only();
    let kp = bitcoin::secp256k1::Keypair::from_seckey_slice(&secp, &user_sk.to_be_bytes())
        .expect("valid non-zero user_sk");
    let (_, parity) = kp.x_only_public_key();
    let kp = if parity == bitcoin::secp256k1::Parity::Odd {
        let neg = user_sk.neg();
        bitcoin::secp256k1::Keypair::from_seckey_slice(&secp, &neg.to_be_bytes())
            .expect("valid negated user_sk")
    } else {
        kp
    };
    old_vtxos
        .iter()
        .map(|v| {
            let msg = oafe_input_attestation_digest(params_digest, v, blind_req_user_pk);
            let m = bitcoin::secp256k1::Message::from_digest(msg);
            secp.sign_schnorr_no_aux_rand(&m, &kp)
        })
        .collect()
}

/// Execute Phases 1 and 2b (with `OutputInclusionReceipt` binding) for a single user batch.
/// Note: callers registering multiple users in one round with `min_anon_set > 1` should run
/// Phase 1 for all users first before invoking `phase2b_register_output`.
pub fn run_user_phase1_and_2b<S: ReceiptSigner, R: RngCore>(
    rng: &mut R,
    coord: &mut OafeCoordinator<S>,
    old_vtxos: Vec<OldVtxo>,
    user_sk: Scalar,
    expiry_new: u32,
) -> Result<OafeUserRun, &'static str> {
    let mut total_sat: u64 = 0;
    for v in &old_vtxos {
        total_sat = total_sat
            .checked_add(v.amount_sat)
            .ok_or("user batch total overflow")?;
    }
    let fee = coord
        .params
        .fee_per_input_sat
        .checked_mul(old_vtxos.len() as u64)
        .ok_or("user batch fee overflow")?;
    let net_sat = total_sat
        .checked_sub(fee)
        .ok_or("user batch below fee_per_input_sat")?;
    let p1_ctx = coord.phase1_context();
    let (req, u_state, mut r1) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(rng, net_sat, true, &p1_ctx)?;
    r1.zeroize();
    let ownership_sigs =
        sign_oafe_input_attestations(&coord.params.digest(), &old_vtxos, user_sk, &req.user_pk);
    let (batch_id, resp) =
        coord.phase1_register_batch(rng, old_vtxos, &ownership_sigs, &req)?;
    let expected_y = coord.batches.get(&batch_id).ok_or("missing batch")?.y_pt;
    let cred = ha_user_verify_and_unblind(
        &coord.issuer_pp,
        &req,
        &resp,
        &u_state,
        net_sat,
        true,
        Some(expected_y),
        Scalar::ONE,
        Scalar::ZERO,
        Some(batch_id),
        &p1_ctx,
    )?;
    let output_pk = Point::GENERATOR.smul(user_sk);
    let eph_sk = Scalar::random(rng);
    let eph_pk = Point::GENERATOR.smul(eph_sk);
    let p2b_ctx = coord.phase2b_context_for_output(output_pk, eph_pk);
    let (show, alpha_out, beta_out) =
        ha_build_show_direct(rng, &coord.issuer_pp, &cred, &p2b_ctx)?;
    let receipt = coord.phase2b_register_output(rng, &show, output_pk, eph_pk)?;
    let adaptor_pt = show.t_pt.ok_or("missing locked t_pt in ShowDirect")?;
    let leaf = HarkAdaptorLeafPolicy::new(
        output_pk,
        coord.asp_pk,
        expiry_new,
        net_sat,
        adaptor_pt,
    )?;
    Ok(OafeUserRun {
        cred,
        show,
        receipt,
        alpha_out,
        beta_out,
        batch_id,
        leaf,
        user_sk,
    })
}

/// Outcome returned by [`run_user_phase4_forfeit`]: `(wal_entries, forfeit_sigs, optional_y_batch)`.
pub type Phase4ForfeitOutcome = (
    Vec<ForfeitWalEntry>,
    Vec<schnorr::Signature>,
    Option<Scalar>,
);

/// Execute Phase 4 (ASP-first MuSig2 adaptor forfeits + WAL persistence) for a user batch.
#[allow(clippy::too_many_arguments)]
pub fn run_user_phase4_forfeit<S: ReceiptSigner, R: RngCore>(
    rng: &mut R,
    coord: &mut OafeCoordinator<S>,
    batch_id: [u8; 32],
    old_vtxos: &[OldVtxo],
    user_sk: Scalar,
    asp_sweep_spk: &ScriptBuf,
    cur_height: u32,
    exit_delta: u16,
    safety_margin: u32,
    expiry_new: u32,
    release_y: bool,
) -> Result<Phase4ForfeitOutcome, &'static str> {
    check_expiry_guard(cur_height, exit_delta, safety_margin, old_vtxos, expiry_new)?;
    let y_pt = coord.batches.get(&batch_id).ok_or("unknown batch")?.y_pt;
    let user_pk = Point::GENERATOR.smul(user_sk);

    let mut u_secs = Vec::with_capacity(old_vtxos.len());
    let mut u_pubs = Vec::with_capacity(old_vtxos.len());
    for vtxo in old_vtxos {
        let (agg_tw, _) = vtxo.key_agg_tweaked()?;
        let ff_tx = vtxo.build_forfeit_tx(asp_sweep_spk.clone())?;
        let sh = vtxo.forfeit_sighash(&ff_tx)?;
        let (sn, pn) = MuSig2SecNonce::generate_hedged(
            rng,
            user_sk,
            user_pk,
            Some(&agg_tw.agg_xonly),
            Some(&sh),
        );
        u_secs.push(sn);
        u_pubs.push(pn);
    }
    let (asp_pubs, asp_parts) =
        coord.phase4_asp_first_pre_sign(rng, batch_id, asp_sweep_spk, &u_pubs)?;

    // User verifies every ASP adaptor partial sig & WAL-persists `AdaptorPreSig` before sending own sig.
    let mut wal = Vec::with_capacity(old_vtxos.len());
    let mut u_parts = Vec::with_capacity(old_vtxos.len());
    for (i, u_sn) in u_secs.into_iter().enumerate() {
        let vtxo = &old_vtxos[i];
        let (agg_tw, _) = vtxo.key_agg_tweaked()?;
        let ff_tx = vtxo.build_forfeit_tx(asp_sweep_spk.clone())?;
        let sh = vtxo.forfeit_sighash(&ff_tx)?;
        let agg_nonce = MuSig2PubNonce::aggregate(&[u_pubs[i], asp_pubs[i]])?;
        if !adaptor_partial_verify(
            asp_parts[i],
            &asp_pubs[i],
            coord.asp_pk,
            &agg_tw,
            &agg_nonce,
            y_pt,
            &sh,
        ) {
            return Err("ASP sent invalid adaptor partial sig in Phase 4 Step 1");
        }
        let u_part = adaptor_partial_sign(u_sn, user_sk, &agg_tw, &agg_nonce, y_pt, &sh)?;
        let pre_sig = adaptor_partial_agg(&[asp_parts[i], u_part], &agg_tw, &agg_nonce, y_pt, &sh)?;
        wal.push(ForfeitWalEntry {
            batch_id,
            outpoint: vtxo.outpoint,
            y_pt,
            pre_sig,
        });
        u_parts.push(u_part);
    }

    let (sigs, y_opt) = coord.phase4_finalize_and_release_y(
        batch_id,
        asp_sweep_spk,
        &u_pubs,
        &u_parts,
        release_y,
    )?;
    Ok((wal, sigs, y_opt))
}
