//! `OafeCoordinator` & Phase 1–4 state machine for `[H1]` `HA-KVAC` OAFE.
//!
//! Enforces:
//! - `OAFE-Expiry-Guard` with `checked_add` overflow safety across every old VTXO's `exit_delta`,
//! - `OAFE-Single-Root-Forfeit` (checked in `ha_kvac::check_single_root_batch`),
//! - stateful single-use `pending_reissue_nonces` for Phase 2a,
//! - ASP-first BIP-327 2-nonce MuSig2 adaptor forfeits using `crate::ptlc` (binding `Y_batch` into
//!   `"BarkShield/MuSig2Adaptor/noncecoef/v1"`, consuming `MuSig2SecNonce` by value immediately in Step 1,
//!   and atomically checking exact `user_nonces == stored_user_nonces` in Step 2),
//! - `ForfeitWalEntry` storing `crate::ptlc::AdaptorPreSig` for deterministic on-chain `y_batch` extraction,
//! - `Drop` zeroization of `asp_sk`, `issuer_sk`, and `BatchState::y_batch`.

use std::collections::{HashMap, HashSet};

use bitcoin::secp256k1::schnorr;
use bitcoin::{OutPoint, ScriptBuf};
use rand::RngCore;
use zeroize::Zeroize;

use crate::group_trait::CurvePoint;
use crate::kvac::KvacGens;
use crate::oafe::ha_kvac::{
    ha_build_show_direct, ha_create_blind_issue_request, ha_issuer_blind_issue, ha_process_reissue,
    ha_user_verify_and_unblind, ha_verify_show_direct, HaBlindIssueRequest, HaBlindIssueResponse,
    HaCredential, HaIssuerPublicParams, HaIssuerSecretKey, HaShowDirect, OafeReissueRequest,
};
use crate::oafe::tx::{asp_sign_all_leaf_adaptors, HarkAdaptorLeafPolicy, OldVtxo};
use crate::ptlc::{
    adaptor_complete, adaptor_extract, adaptor_partial_agg, adaptor_partial_sign,
    adaptor_partial_verify, verify_bip340_with_libsecp256k1, AdaptorPreSig, MuSig2PubNonce,
    MuSig2SecNonce,
};
use crate::secp_group::{tagged_hash, Point, Scalar, Secp256k1Group, VALUE_BOUND};
use crate::ws_ark::P2TR_DUST_SAT;

/// Enforce `OAFE-Expiry-Guard` with `checked_add` overflow safety:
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
    for v in old_vtxos {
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

type PendingSessionEntry = (Vec<MuSig2PubNonce>, Vec<MuSig2PubNonce>, Vec<Scalar>);

/// Round-scoped `HA-KVAC` OAFE Coordinator (ASP).
pub struct OafeCoordinator {
    pub asp_sk: Scalar,
    pub asp_pk: Point,
    pub issuer_sk: HaIssuerSecretKey<Secp256k1Group>,
    pub issuer_pp: HaIssuerPublicParams<Secp256k1Group>,
    pub round_ctx: Vec<u8>,
    pub spent_nullifiers: HashSet<Vec<u8>>,
    pub pending_reissue_nonces: HashSet<[u8; 32]>,
    pub registered_inputs: HashSet<OutPoint>,
    pub batches: HashMap<[u8; 32], BatchState>,
    /// Stored strictly without secret nonces (`MuSig2SecNonce` is moved & zeroized inside Step 1).
    pub pending_sessions: HashMap<[u8; 32], PendingSessionEntry>,
}

impl Drop for OafeCoordinator {
    fn drop(&mut self) {
        self.asp_sk.zeroize();
    }
}

impl OafeCoordinator {
    pub fn new<R: RngCore>(rng: &mut R, round_id: &[u8]) -> Self {
        let asp_sk = Scalar::random(rng);
        let asp_pk = Point::GENERATOR.smul(asp_sk);
        let issuer_sk = HaIssuerSecretKey::<Secp256k1Group>::random(rng);
        let gens = KvacGens::<Secp256k1Group>::standard();
        let issuer_pp = issuer_sk.public_params(&gens);
        Self {
            asp_sk,
            asp_pk,
            issuer_sk,
            issuer_pp,
            round_ctx: round_id.to_vec(),
            spent_nullifiers: HashSet::new(),
            pending_reissue_nonces: HashSet::new(),
            registered_inputs: HashSet::new(),
            batches: HashMap::new(),
            pending_sessions: HashMap::new(),
        }
    }

    /// Phase 1: Register a batch of `m >= 1` old VTXOs under one shared `Y_batch` and issue
    /// a hardened `HA-KVAC` credential covering their exact total net value.
    pub fn phase1_register_batch<R: RngCore>(
        &mut self,
        rng: &mut R,
        old_vtxos: Vec<OldVtxo>,
        req: &HaBlindIssueRequest<Secp256k1Group>,
    ) -> Result<([u8; 32], HaBlindIssueResponse<Secp256k1Group>), &'static str> {
        if old_vtxos.is_empty() {
            return Err("Phase-1 batch cannot be empty");
        }
        let mut batch_seen = HashSet::with_capacity(old_vtxos.len());
        let mut total_sat: u64 = 0;
        for v in &old_vtxos {
            if v.asp_pk != self.asp_pk {
                return Err("OldVtxo asp_pk does not match coordinator");
            }
            if v.amount_sat < P2TR_DUST_SAT || v.amount_sat >= VALUE_BOUND {
                return Err("OldVtxo amount_sat out of valid non-dust range");
            }
            if v.exit_delta == 0 || v.expiry_old == 0 {
                return Err("OldVtxo exit_delta and expiry_old must be nonzero");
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
        if total_sat >= VALUE_BOUND {
            return Err("Phase-1 batch total exceeds 51-bit VALUE_BOUND");
        }
        if req.revealed_m1 != Some(Scalar::from_u64(total_sat)) {
            return Err("Phase-1 revealed_m1 does not match batch input total");
        }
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
        let resp = match ha_issuer_blind_issue(
            rng,
            &self.issuer_sk,
            req,
            y_pt,
            Some(y_batch),
            &self.round_ctx,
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

    /// Phase 2a Step 1: Issue a fresh single-use `asp_nonce` binding anti-cancellation merge weights.
    pub fn phase2a_issue_reissue_nonce<R: RngCore>(&mut self, rng: &mut R) -> [u8; 32] {
        loop {
            let mut nonce = [0u8; 32];
            rng.fill_bytes(&mut nonce);
            if self.pending_reissue_nonces.insert(nonce) {
                return nonce;
            }
        }
    }

    /// Phase 2a Step 2: Consume `req.asp_nonce`, verify the reissue request, reject any already-spent
    /// nullifier, record all nullifiers atomically, and return fresh output issuance responses.
    pub fn phase2a_process_reissue<R: RngCore>(
        &mut self,
        rng: &mut R,
        req: &OafeReissueRequest<Secp256k1Group>,
    ) -> Result<Vec<HaBlindIssueResponse<Secp256k1Group>>, &'static str> {
        if !self.pending_reissue_nonces.remove(&req.asp_nonce) {
            return Err("unknown or already-consumed Phase-2a asp_nonce");
        }
        let (resps, nfs) =
            ha_process_reissue(rng, &self.issuer_sk, &req.asp_nonce, req, &self.round_ctx)?;
        for nf in &nfs {
            if self.spent_nullifiers.contains(nf) {
                return Err("duplicate nullifier in Phase-2a OafeReissue");
            }
        }
        for nf in nfs {
            self.spent_nullifiers.insert(nf);
        }
        Ok(resps)
    }

    /// Phase 2b: Verify a direct anonymous output registration (`reveal_m1 = true`)
    /// and insert its nullifier atomically.
    pub fn phase2b_accept_direct(
        &mut self,
        proof: &HaShowDirect<Secp256k1Group>,
    ) -> Result<(), &'static str> {
        if proof.m1_sats < P2TR_DUST_SAT || proof.m1_sats >= VALUE_BOUND {
            return Err("ShowDirect output amount out of valid non-dust range");
        }
        let nf_bytes = proof.nullifier.to_compressed_vec();
        if self.spent_nullifiers.contains(&nf_bytes) {
            return Err("duplicate nullifier (double spend rejected)");
        }
        if !ha_verify_show_direct(&self.issuer_sk, proof, &self.round_ctx) {
            return Err("invalid HA-KVAC ShowDirect proof");
        }
        self.spent_nullifiers.insert(nf_bytes);
        Ok(())
    }

    /// Phase 3: Publish single-signer BIP-340 adaptor pre-signatures for ALL `M` leaves publicly.
    pub fn phase3_sign_all_leaves<R: RngCore>(
        &self,
        rng: &mut R,
        leaves: &[HarkAdaptorLeafPolicy],
        outpoints: &[OutPoint],
        dest_spks: &[ScriptBuf],
    ) -> Result<Vec<AdaptorPreSig>, &'static str> {
        asp_sign_all_leaf_adaptors(rng, self.asp_sk, leaves, outpoints, dest_spks)
    }

    /// Phase 4 Step 1 (ASP-first): Validate user nonces, generate hedged BIP-327 secret nonces,
    /// sign `asp_adaptor_part_sigs` using `crate::ptlc::adaptor_partial_sign` (binding `Y_batch`
    /// into `BarkShield/MuSig2Adaptor/noncecoef/v1` and moving/zeroizing `a_sn` immediately),
    /// and store strictly public nonces + `asp_parts`.
    pub fn phase4_asp_first_pre_sign<R: RngCore>(
        &mut self,
        rng: &mut R,
        batch_id: [u8; 32],
        asp_sweep_spk: &ScriptBuf,
        user_nonces: &[MuSig2PubNonce],
    ) -> Result<(Vec<MuSig2PubNonce>, Vec<Scalar>), &'static str> {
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
            (user_nonces.to_vec(), asp_pubs.clone(), asp_parts.clone()),
        );
        Ok((asp_pubs, asp_parts))
    }

    /// Phase 4 Step 2: Atomically consume pending session, require exact `user_nonces == stored_user_nonces`,
    /// verify every user adaptor partial signature, aggregate + complete with `y_batch`, verify
    /// against `libsecp256k1`, and optionally release `y_batch`.
    pub fn phase4_finalize_and_release_y(
        &mut self,
        batch_id: [u8; 32],
        asp_sweep_spk: &ScriptBuf,
        user_nonces: &[MuSig2PubNonce],
        user_parts: &[Scalar],
        release_y: bool,
    ) -> Result<(Vec<schnorr::Signature>, Option<Scalar>), &'static str> {
        let (stored_user_nonces, asp_pubs, asp_parts) = self
            .pending_sessions
            .remove(&batch_id)
            .ok_or("no pending Phase-4 session")?;
        let batch = self.batches.get_mut(&batch_id).ok_or("unknown batch_id")?;
        if !batch.finalized_sigs.is_empty() {
            return Err("Phase-4 batch already finalized");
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
        batch.finalized_sigs = final_sigs.clone();
        Ok((
            final_sigs,
            if release_y { Some(batch.y_batch) } else { None },
        ))
    }
}

/// Output bundle returned by [`run_user_phase1_and_2b`].
pub struct OafeUserRun {
    pub cred: HaCredential<Secp256k1Group>,
    pub show: HaShowDirect<Secp256k1Group>,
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

/// Execute Phases 1 and 2b for a single user batch (used by tests, vectors, and `bench_oafe`).
pub fn run_user_phase1_and_2b<R: RngCore>(
    rng: &mut R,
    coord: &mut OafeCoordinator,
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
    let (req, u_state, mut r1) =
        ha_create_blind_issue_request::<Secp256k1Group, _>(rng, total_sat, true, &coord.round_ctx)?;
    r1.zeroize();
    let (batch_id, resp) = coord.phase1_register_batch(rng, old_vtxos, &req)?;
    let expected_y = coord.batches.get(&batch_id).ok_or("missing batch")?.y_pt;
    let cred = ha_user_verify_and_unblind(
        &coord.issuer_pp,
        &req,
        &resp,
        &u_state,
        total_sat,
        true,
        Some(expected_y),
        Scalar::ONE,
        Scalar::ZERO,
        Some(batch_id),
        &coord.round_ctx,
    )?;
    let (show, alpha_out, beta_out) =
        ha_build_show_direct(rng, &coord.issuer_pp, &cred, &coord.round_ctx)?;
    coord.phase2b_accept_direct(&show)?;
    let leaf = HarkAdaptorLeafPolicy::new(
        Point::GENERATOR.smul(user_sk),
        coord.asp_pk,
        expiry_new,
        total_sat,
        show.t_pt,
    )?;
    Ok(OafeUserRun {
        cred,
        show,
        alpha_out,
        beta_out,
        batch_id,
        leaf,
        user_sk,
    })
}

/// Execute Phase 4 (ASP-first MuSig2 adaptor forfeits + WAL persistence) for a user batch.
#[allow(clippy::too_many_arguments)]
/// Outcome returned by [`run_user_phase4_forfeit`]: `(wal_entries, forfeit_sigs, optional_y_batch)`.
pub type Phase4ForfeitOutcome = (
    Vec<ForfeitWalEntry>,
    Vec<schnorr::Signature>,
    Option<Scalar>,
);

#[allow(clippy::too_many_arguments)]
pub fn run_user_phase4_forfeit<R: RngCore>(
    rng: &mut R,
    coord: &mut OafeCoordinator,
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
