//! Crypto-Agile `WS-Ark` Privacy Round Coordinator & Client State Machine!
//!
//! Parameterized over:
//!   - `G: PrimeGroup` for off-chain CMZ14 KVAC credentials & 51-bit range proofs
//!     (`Secp256k1Group` compact default OR `P521Group` immediate off-chain larger-curve hardening!),
//!   - `S: ReceiptSigner` for `RoundParams`, `OutputInclusionReceipt`, `RoundProposal`, and signed
//!     `BlameAbort` (`Bip340SchnorrSigner`, `P521SchnorrSigner`, OR pure-SHA-256 `ShrincsHashSigner`!),
//! while anchoring the settlement layer on **REAL Bitcoin Mainnet `secp256k1` Taproot TRUC v3
//! `tx_round` + input-cosigned VTXO trees + P2A connector forfeits** (verified by `libsecp256k1`)!

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use bitcoin::hashes::Hash;
use bitcoin::opcodes::all::{OP_CHECKSIG, OP_CLTV, OP_CSV, OP_DROP};
use bitcoin::script::Builder as ScriptBuilder;
use bitcoin::secp256k1::{schnorr, Secp256k1, XOnlyPublicKey};
use bitcoin::sighash::{Prevouts, SighashCache, TapSighashType};
use bitcoin::taproot::TaprootBuilder;
use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Txid, Witness};
use rand::RngCore;
use zeroize::Zeroize;

use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use crate::kvac::{
    ha_issuer_blind_issue_unlocked, ha_verify_reissue_unlocked, HaBlindIssueRequest,
    HaBlindIssueResponse, HaIssuerPublicParams, HaIssuerSecretKey, HaReissueRequest, KvacGens,
};
pub use crate::ptlc::sign_bip340;
use crate::ptlc::{
    bip340_challenge, musig2_effective_nonce, normalize_even_y, verify_bip340_with_libsecp256k1,
    KeyAggContext, LockMode, MuSig2AggNonce, MuSig2PubNonce, MuSig2SecNonce, Parity,
    BITCOIN_LOCKTIME_HEIGHT_LIMIT,
};
use crate::secp_group::{tagged_hash, Point, Scalar, MAX_ROUND_ITEMS, VALUE_BOUND};
use crate::session::bark_adapter::{ConnectorGateOutcome, InteractiveConnectorForfeitGate};
use crate::signer::ReceiptSigner;

/// Standard Bitcoin BIP-431 / BIP-433 Pay-to-Anchor (P2A) script (`OP_1 OP_PUSHBYTES_2 0x4e73`).
pub fn p2a_fee_anchor_script() -> ScriptBuf {
    ScriptBuf::from_bytes(vec![0x51, 0x02, 0x4e, 0x73])
}

/// Re-exported dust thresholds from `ark_shield_verified_core::quarantine` (single source of truth!).
pub use ark_shield_verified_core::quarantine::{
    BIP433_P2A_DUST_SAT, P2A_DUST_SAT, P2TR_DUST_SAT,
};

/// Default Ark VTXO unilateral exit relative timelock (`12` blocks).
pub const DEFAULT_VTXO_EXIT_DELTA: u16 = 12;

/// Default adaptive wakeup bucket prefix width (`12` bits for large `> 16k` user cohorts).
pub const DEFAULT_WAKEUP_PREFIX_BITS: u8 = 12;

/// Maximum child fanout per internal node of the multi-level radix-4 VTXO tree (`<= 4` P2TR
/// outputs + 1 `0 sat` P2A ephemeral anchor -> ~254 vB << BIP-431's `1,000 vB` child limit!).
pub const RADIX4_VTXO_FANOUT: usize = 4;

/// Bitcoin Core v28+/v29+ BIP-431 TRUC v3 parent transaction virtual size limit (`10,000 vB`).
pub const MAX_TRUC_V3_PARENT_VBYTES: usize = 10_000;

/// Bitcoin Core v28+/v29+ BIP-431 TRUC v3 child transaction virtual size limit (`1,000 vB`).
pub const MAX_TRUC_V3_CHILD_VBYTES: usize = 1_000;

/// Conservative estimated signed virtual size (in vBytes) of a Bitcoin transaction, accounting
/// for the minimal 64-byte BIP-340 P2TR keypath witness + SegWit header (`68 WU` = `17 vB`)
/// on every input whose `witness` is still empty.
pub fn estimated_signed_tx_vsize(tx: &Transaction) -> usize {
    let mut wu = tx.weight().to_wu();
    for inp in &tx.input {
        if inp.witness.is_empty() {
            wu = wu.saturating_add(68);
        }
    }
    usize::try_from(wu.div_ceil(4)).unwrap_or(usize::MAX)
}

/// Recompute an untweaked BIP-327 `KeyAggContext` from `ctx.keys` and verify exact equality
/// of sorted keys, coefficients, aggregated point, x-only key, parity, `gacc == 1`, and `tacc == 0`.
fn verify_untweaked_cosigner_ctx(ctx: &KeyAggContext) -> Result<KeyAggContext, &'static str> {
    let recomputed = KeyAggContext::aggregate_unique(ctx.keys.clone())?;
    if ctx.keys != recomputed.keys
        || ctx.coeffs != recomputed.coeffs
        || ctx.agg_point != recomputed.agg_point
        || ctx.agg_xonly != recomputed.agg_xonly
        || ctx.g_agg != recomputed.g_agg
        || ctx.gacc != Scalar::ONE
        || ctx.tacc != Scalar::ZERO
    {
        return Err("proposal cosigner_ctx failed BIP-327 KeyAgg recomputation");
    }
    Ok(recomputed)
}

/// Aggregate the untweaked BIP-327 MuSig2 `KeyAggContext` for all internal nodes of a `Radix4VtxoTree`,
/// combining `asp_l1_pk`, Phase-1 `input_cosigner_pks`, and optional SNOT `cosignerd` v0.4.0
/// `global_cosign_pubkeys` (matching `bark` `v0.9.3+` `vtxos_spec.global_cosign_pubkeys`).
///
/// Rejects identity points, duplicate keys, and opposite-parity negations `(P, -P)` across ALL
/// participants via x-only coordinate deduplication.
pub fn aggregate_tree_cosigners_with_global(
    asp_l1_pk: Point,
    input_cosigner_pks: &[Point],
    global_cosign_pubkeys: &[Point],
) -> Result<KeyAggContext, &'static str> {
    if asp_l1_pk.is_identity() {
        return Err("ASP L1 pubkey cannot be identity");
    }
    let mut cosigners =
        Vec::with_capacity(1 + input_cosigner_pks.len() + global_cosign_pubkeys.len());
    let mut seen_xonly = HashSet::<[u8; 32]>::with_capacity(
        1 + input_cosigner_pks.len() + global_cosign_pubkeys.len(),
    );
    let mut push_checked = |pk: Point, err_label: &'static str| -> Result<(), &'static str> {
        let (xonly, _) = pk.to_xonly_with_parity().ok_or(err_label)?;
        if !seen_xonly.insert(xonly) {
            return Err("duplicate or negated cosigner pubkey across ASP, inputs, and global cosigners");
        }
        cosigners.push(pk);
        Ok(())
    };
    push_checked(asp_l1_pk, "ASP L1 pubkey cannot be identity")?;
    for &pk in input_cosigner_pks {
        push_checked(pk, "input cosigner pubkey cannot be identity")?;
    }
    for &pk in global_cosign_pubkeys {
        push_checked(pk, "global cosigner pubkey cannot be identity")?;
    }
    KeyAggContext::aggregate_unique(cosigners)
}

/// Verify that `proposal.cosigner_ctx` recomputes cleanly under BIP-327 KeyAgg and contains every
/// expected SNOT `cosignerd` global cosigner public key (with no identity, duplicate, or negated
/// keys in `expected_global_cosign_pubkeys`).
pub fn verify_global_cosigners_present(
    proposal: &RoundProposal,
    expected_global_cosign_pubkeys: &[Point],
) -> Result<(), &'static str> {
    let ctx = verify_untweaked_cosigner_ctx(&proposal.cosigner_ctx)?;
    let mut seen_xonly = HashSet::<[u8; 32]>::with_capacity(expected_global_cosign_pubkeys.len());
    for &pk in expected_global_cosign_pubkeys {
        let (xonly, _) = pk
            .to_xonly_with_parity()
            .ok_or("expected global cosigner pubkey cannot be identity")?;
        if !seen_xonly.insert(xonly) {
            return Err("duplicate or negated expected global cosigner pubkey");
        }
        if ctx.coeff_for(pk).is_none() {
            return Err("expected global cosigner pubkey missing from proposal cosigner_ctx");
        }
    }
    Ok(())
}

/// Per-input expiry-weighted refresh fee schedule (matching `bark` `RefreshFees` economics).
///
/// - When `remaining_blocks == 0` or `ppm_per_1000_blocks == 0`, defaults to flat `base_fee_sat`.
/// - Otherwise adds `ceil(amount_sat * ppm_per_1000_blocks * remaining_blocks / 1_000_000_000)`
///   using checked integer arithmetic (zero floating-point non-determinism).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefreshFees {
    pub base_fee_sat: u64,
    pub ppm_per_1000_blocks: u64,
}

impl RefreshFees {
    pub fn flat(base_fee_sat: u64) -> Self {
        Self {
            base_fee_sat,
            ppm_per_1000_blocks: 0,
        }
    }

    pub fn expiry_weighted(base_fee_sat: u64, ppm_per_1000_blocks: u64) -> Self {
        Self {
            base_fee_sat,
            ppm_per_1000_blocks,
        }
    }

    pub fn refresh_fee(&self, amount_sat: u64, remaining_blocks: u32) -> u64 {
        if remaining_blocks == 0 || self.ppm_per_1000_blocks == 0 {
            return self.base_fee_sat;
        }
        let num = (amount_sat as u128)
            .saturating_mul(self.ppm_per_1000_blocks as u128)
            .saturating_mul(remaining_blocks as u128);
        let variable = u64::try_from(num.div_ceil(1_000_000_000u128)).unwrap_or(u64::MAX);
        self.base_fee_sat.saturating_add(variable)
    }
}

/// Hard cap on anonymous Anti-DoS ticket requests per Phase-1 input registration.
pub const MAX_ANTIDOS_TICKETS_PER_INPUT: usize = 4;

fn append_blind_req_binding<G: PrimeGroup>(buf: &mut Vec<u8>, req: &HaBlindIssueRequest<G>) {
    buf.extend_from_slice(&req.user_pk.to_compressed_vec());
    buf.extend_from_slice(&req.ct1.c1.to_compressed_vec());
    buf.extend_from_slice(&req.ct1.c2.to_compressed_vec());
    buf.extend_from_slice(&req.ct2.c1.to_compressed_vec());
    buf.extend_from_slice(&req.ct2.c2.to_compressed_vec());
}

/// Canonical Phase-1 `InputAttest/v4` digest signed by `owner_pk` over the complete Phase-1
/// registration statement: `params_digest`, `vtxo_id`, `prev_outpoint` (`txid || vout`),
/// `amount_sat`, `input_exit_delta`, `remaining_blocks`, `cosigner_pk`,
/// `value_cred_req.{user_pk, ct1, ct2}`, and a length-prefixed hash of all
/// `anti_dos_reqs[*].{user_pk, ct1, ct2}`.
///
/// Prevents a relay/MITM from swapping `value_cred_req`, `anti_dos_reqs`, `input_exit_delta`, or
/// `remaining_blocks` while keeping a victim's valid `ownership_sig`.
#[allow(clippy::too_many_arguments)]
pub fn input_attestation_digest<G: PrimeGroup>(
    params_digest: &[u8; 32],
    vtxo_id: &[u8; 32],
    prev_outpoint: OutPoint,
    amount_sat: u64,
    input_exit_delta: u16,
    remaining_blocks: u32,
    cosigner_pk: Point,
    value_cred_req: &HaBlindIssueRequest<G>,
    anti_dos_reqs: &[HaBlindIssueRequest<G>],
) -> [u8; 32] {
    let mut val_req_buf = Vec::with_capacity(5 * G::Point::COMPRESSED_LEN);
    append_blind_req_binding(&mut val_req_buf, value_cred_req);

    let mut ad_buf = Vec::with_capacity(4 + anti_dos_reqs.len() * 5 * G::Point::COMPRESSED_LEN);
    ad_buf.extend_from_slice(&(anti_dos_reqs.len() as u32).to_be_bytes());
    for ad in anti_dos_reqs {
        append_blind_req_binding(&mut ad_buf, ad);
    }
    let ad_hash = tagged_hash("BarkShield/WS-Ark/InputAttest/AntiDoS/v4", &[&ad_buf]);

    tagged_hash(
        "BarkShield/WS-Ark/InputAttest/v4",
        &[
            params_digest,
            vtxo_id,
            &prev_outpoint.txid.to_byte_array(),
            &prev_outpoint.vout.to_be_bytes(),
            &amount_sat.to_be_bytes(),
            &input_exit_delta.to_be_bytes(),
            &remaining_blocks.to_be_bytes(),
            &cosigner_pk.to_compressed_bytes(),
            &val_req_buf,
            &ad_hash,
        ],
    )
}

/// Client-side maximum blame-round retry cap preventing ASP-driven intersection attacks across
/// repeated forced round aborts (`attempt_seq > MAX_BLAME_ROUNDS` -> client waits for fresh round).
pub const MAX_BLAME_ROUNDS: u32 = 2;

/// Returns `true` iff a privacy-hardened client should participate in blame-round attempt `attempt_seq`.
pub fn should_client_join_blame_round(attempt_seq: u32) -> bool {
    attempt_seq <= MAX_BLAME_ROUNDS
}

/// Explicit round lifecycle phase enforcing strict Phase-1 -> Phase-2 -> SigningTree -> TreeSigned -> Finalized
/// (or terminal `Aborted`, requiring `restart_blame_round` for a fresh attempt).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoundPhase {
    CollectingInputs,
    CollectingOutputs,
    SigningTree,
    /// VTXO tree signatures are completely verified and published; clients may now verify the
    /// signed tree BEFORE releasing connector forfeit signatures!
    TreeSigned,
    Finalized,
    /// Round attempt aborted via signed `BlameAbort`; cannot finalize or broadcast until
    /// `restart_blame_round` rotates KVAC keys and starts a fresh attempt.
    Aborted,
}

/// Phase-0 publicly signed `RoundParams` (crypto-agile over `G: PrimeGroup` and `S: ReceiptSigner`).
///
/// Cryptographically commits (`BarkShield/WS-Ark/RoundParams/v6`):
/// - Round-scoped value KVAC params (`kvac_params`) AND epoch-scoped Anti-DoS KVAC params
///   (`antidos_kvac_params`, `antidos_epoch`),
/// - Full `RefreshFees` schedule (`fee_per_input_sat`, `ppm_per_1000_blocks`),
/// - Parameterized `vtxo_exit_delta` (CSV unilateral exit delta for new round VTXOs),
/// - Committed cohort-wide `wakeup_prefix_bits ∈ {6, 8, 10, 12}` (eliminating untrusted
///   `active_users` partitioning oracles!),
/// - Unified `HA-KVAC` public params (`HaIssuerPublicParams<G>`, `AggregatedBulletproof51` sole range proof).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundParams<G: PrimeGroup> {
    pub round_id: u64,
    pub attempt_seq: u32,
    pub epoch: u64,
    pub antidos_epoch: u64,
    pub fee_per_input_sat: u64,
    pub ppm_per_1000_blocks: u64,
    pub expiry_height: u32,
    pub vtxo_exit_delta: u16,
    pub wakeup_prefix_bits: u8,
    pub min_anon_set: usize,
    pub lock_mode: LockMode,
    pub kvac_params: HaIssuerPublicParams<G>,
    pub antidos_kvac_params: HaIssuerPublicParams<G>,
    pub signer_scheme: &'static str,
    pub asp_receipt_pk: Vec<u8>,
    pub asp_sig: Vec<u8>,
}

impl<G: PrimeGroup> RoundParams<G> {
    pub fn digest(&self) -> [u8; 32] {
        let mode_byte = [match self.lock_mode {
            LockMode::PtlcAdaptor => 1u8,
            LockMode::PureHashHtlc => 2u8,
        }];
        tagged_hash(
            "BarkShield/WS-Ark/RoundParams/v6",
            &[
                &(G::NAME.len() as u32).to_be_bytes(),
                G::NAME.as_bytes(),
                &(self.signer_scheme.len() as u32).to_be_bytes(),
                self.signer_scheme.as_bytes(),
                &mode_byte,
                &self.round_id.to_be_bytes(),
                &self.attempt_seq.to_be_bytes(),
                &self.epoch.to_be_bytes(),
                &self.antidos_epoch.to_be_bytes(),
                &self.fee_per_input_sat.to_be_bytes(),
                &self.ppm_per_1000_blocks.to_be_bytes(),
                &self.expiry_height.to_be_bytes(),
                &self.vtxo_exit_delta.to_be_bytes(),
                &[self.wakeup_prefix_bits],
                &(self.min_anon_set as u64).to_be_bytes(),
                &self.kvac_params.to_bytes_vec(),
                &self.antidos_kvac_params.to_bytes_vec(),
                &self.asp_receipt_pk,
            ],
        )
    }

    pub fn verify_asp_sig<S: ReceiptSigner>(&self) -> bool {
        if self.vtxo_exit_delta == 0 || !matches!(self.wakeup_prefix_bits, 6 | 8 | 10 | 12) {
            return false;
        }
        if self.expiry_height == 0 || self.expiry_height >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return false;
        }
        if self.antidos_epoch >= VALUE_BOUND {
            return false;
        }
        if self.kvac_params == self.antidos_kvac_params {
            return false;
        }
        if self.kvac_params.has_identity() || self.antidos_kvac_params.has_identity() {
            return false;
        }
        S::verify_digest(&self.asp_receipt_pk, &self.digest(), &self.asp_sig)
    }
}

/// Phase-1 registered VTXO input with bound input-side tree-cosigner key `cosigner_pk`,
/// per-VTXO `input_exit_delta`, and `remaining_blocks` for optional expiry-weighted `RefreshFees`.
#[derive(Clone, Debug)]
pub struct Phase1InputRegistration<G: PrimeGroup> {
    pub vtxo_id: [u8; 32],
    pub prev_outpoint: OutPoint,
    pub amount_sat: u64,
    pub input_exit_delta: u16,
    pub remaining_blocks: u32,
    pub owner_pk: Point,
    pub cosigner_pk: Point,
    pub ownership_sig: schnorr::Signature,
    pub value_cred_req: HaBlindIssueRequest<G>,
    pub anti_dos_reqs: Vec<HaBlindIssueRequest<G>>,
}

impl<G: PrimeGroup> Phase1InputRegistration<G> {
    /// Compute this input's refresh fee under `RefreshFees` (defaults to flat `base_fee_sat` when
    /// `self.remaining_blocks == 0` or `ppm_per_1000_blocks == 0`).
    pub fn refresh_fee(&self, base_fee_sat: u64, ppm_per_1000_blocks: u64) -> u64 {
        RefreshFees::expiry_weighted(base_fee_sat, ppm_per_1000_blocks)
            .refresh_fee(self.amount_sat, self.remaining_blocks)
    }
}

/// Phase-2 anonymously registered VTXO output (ZERO tree-signing key!).
///
/// `ephemeral_pk` is a mandatory non-identity 33-byte compressed curve point committed inside
/// `OutBind/v3`, `OutputReceipt/v3`, `Proposal/v4`, and `EquivocationFraudProof`.
/// Payments set `ephemeral_pk = e * G` (real stealth nonce); self-refreshes set self-stealth or
/// a fresh random non-identity curve point so self-refreshes and payments are indistinguishable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonOutputSpec {
    pub output_pubkey: Point,
    pub amount_sat: u64,
    pub ephemeral_pk: Point,
}

/// Synchronous ASP-signed inclusion receipt returned at Phase 2 (crypto-agile signer `S`!).
///
/// Invariant: ONLY issued for real dust-valid P2TR VTXO outputs (`output.amount_sat >= P2TR_DUST_SAT`);
/// NEVER issued for `amount_sat == 0` credential-only splits (preventing false `EquivocationFraudProof`
/// framing of an honest ASP!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputInclusionReceipt {
    pub round_id: u64,
    pub attempt_seq: u32,
    pub output: AnonOutputSpec,
    pub idempotency_nf: Vec<u8>,
    pub asp_sig: Vec<u8>,
}

impl OutputInclusionReceipt {
    pub fn digest(&self) -> [u8; 32] {
        tagged_hash(
            "BarkShield/WS-Ark/OutputReceipt/v3",
            &[
                &self.round_id.to_be_bytes(),
                &self.attempt_seq.to_be_bytes(),
                &self.output.output_pubkey.to_compressed_bytes(),
                &self.output.ephemeral_pk.to_compressed_bytes(),
                &self.output.amount_sat.to_be_bytes(),
                &self.idempotency_nf,
            ],
        )
    }

    pub fn verify<S: ReceiptSigner>(&self, asp_receipt_pk: &[u8]) -> bool {
        if self.output.amount_sat < P2TR_DUST_SAT
            || self.output.output_pubkey.is_identity()
            || self.output.ephemeral_pk.is_identity()
        {
            return false;
        }
        S::verify_digest(asp_receipt_pk, &self.digest(), &self.asp_sig)
    }
}

/// Publicly verifiable fraud proof that the ASP omitted a receipted output from the proposed tree!
#[derive(Clone, Debug)]
pub struct EquivocationFraudProof {
    pub receipt: OutputInclusionReceipt,
    pub proposal_round_id: u64,
    pub proposal_attempt_seq: u32,
    pub proposal_tx_round_txid: Txid,
    pub proposal_vtxo_tree_root_txid: Txid,
    pub proposal_outputs: Vec<AnonOutputSpec>,
    pub proposal_asp_sig: Vec<u8>,
}

impl EquivocationFraudProof {
    pub fn verify<S: ReceiptSigner>(&self, asp_receipt_pk: &[u8]) -> bool {
        if !self.receipt.verify::<S>(asp_receipt_pk) {
            return false;
        }
        if self.receipt.round_id != self.proposal_round_id
            || self.receipt.attempt_seq != self.proposal_attempt_seq
        {
            return false;
        }
        let prop_digest = proposal_digest(
            self.proposal_round_id,
            self.proposal_attempt_seq,
            self.proposal_tx_round_txid,
            self.proposal_vtxo_tree_root_txid,
            &self.proposal_outputs,
        );
        if !S::verify_digest(asp_receipt_pk, &prop_digest, &self.proposal_asp_sig) {
            return false;
        }
        !self.proposal_outputs.contains(&self.receipt.output)
    }
}

/// Canonical `Proposal/v4` digest binding `(round_id, attempt_seq, tx_round_txid,
/// vtxo_tree_root_txid, outputs)` including every output's committed `ephemeral_pk`, so the ASP
/// signature commits to the exact Bitcoin L1 round transaction, radix-4 VTXO tree root, and every
/// anonymous output + stealth hint!
pub fn proposal_digest(
    round_id: u64,
    attempt_seq: u32,
    tx_round_txid: Txid,
    vtxo_tree_root_txid: Txid,
    outputs: &[AnonOutputSpec],
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(12 + 64 + 4 + outputs.len() * 74);
    buf.extend_from_slice(&round_id.to_be_bytes());
    buf.extend_from_slice(&attempt_seq.to_be_bytes());
    buf.extend_from_slice(&tx_round_txid.to_byte_array());
    buf.extend_from_slice(&vtxo_tree_root_txid.to_byte_array());
    buf.extend_from_slice(&(outputs.len() as u32).to_be_bytes());
    for o in outputs {
        buf.extend_from_slice(&o.output_pubkey.to_compressed_bytes());
        buf.extend_from_slice(&o.ephemeral_pk.to_compressed_bytes());
        buf.extend_from_slice(&o.amount_sat.to_be_bytes());
    }
    tagged_hash("BarkShield/WS-Ark/Proposal/v4", &[&buf])
}

/// Canonical digest signed by the ASP over every `BlameAbort` notice so clients can audit
/// blame-round churn and enforce `MAX_BLAME_ROUNDS`.
pub fn blame_abort_digest(
    round_id: u64,
    attempt_seq: u32,
    culprit_vtxo_ids: &[[u8; 32]],
) -> [u8; 32] {
    let mut sorted = culprit_vtxo_ids.to_vec();
    sorted.sort_unstable();
    let mut buf = Vec::with_capacity(16 + sorted.len() * 32);
    buf.extend_from_slice(&round_id.to_be_bytes());
    buf.extend_from_slice(&attempt_seq.to_be_bytes());
    buf.extend_from_slice(&(sorted.len() as u32).to_be_bytes());
    for id in &sorted {
        buf.extend_from_slice(id);
    }
    tagged_hash("BarkShield/WS-Ark/BlameAbort/v1", &[&buf])
}

/// Verify an ASP-signed `BlameAbort` notice.
pub fn verify_blame_abort<S: ReceiptSigner>(
    asp_receipt_pk: &[u8],
    round_id: u64,
    attempt_seq: u32,
    culprit_vtxo_ids: &[[u8; 32]],
    blame_sig: &[u8],
) -> bool {
    let d = blame_abort_digest(round_id, attempt_seq, culprit_vtxo_ids);
    S::verify_digest(asp_receipt_pk, &d, blame_sig)
}

/// Crash-safe persisted **BIP-327 2-Nonce MuSig2** single-use nonce store.
///
/// Delegates monotonic ID allocation, consumption, and crash-reload invariants directly to
/// `ark_shield_verified_core::wal::NonceWalCore` (single verified source of truth!) and
/// ALWAYS generates hedged nonces via [`MuSig2SecNonce::generate_hedged`].
pub struct CrashSafeNonceStore {
    core: ark_shield_verified_core::wal::NonceWalCore,
    pending_secrets: HashMap<u64, (MuSig2PubNonce, MuSig2SecNonce)>,
    spent_msgs: HashMap<u64, [u8; 32]>,
}

impl CrashSafeNonceStore {
    pub fn new() -> Self {
        Self {
            core: ark_shield_verified_core::wal::NonceWalCore::new(),
            pending_secrets: HashMap::new(),
            spent_msgs: HashMap::new(),
        }
    }

    /// Reference to the underlying formally verified `NonceWalCore` state machine.
    pub fn verified_core(&self) -> &ark_shield_verified_core::wal::NonceWalCore {
        &self.core
    }

    /// Allocate a fresh BIP-327 key-hedged 2-nonce pair bound to `(sk, pk, agg_pk_x, msg)` via
    /// [`MuSig2SecNonce::generate_hedged`] and `NonceWalCore::alloc()`.
    pub fn allocate_fresh_hedged<R: RngCore>(
        &mut self,
        rng: &mut R,
        sk: Scalar,
        pk: Point,
        agg_pk_x: Option<&[u8; 32]>,
        msg: Option<&[u8]>,
    ) -> Result<(u64, MuSig2PubNonce), &'static str> {
        let id = self.core.alloc()?;
        let (sec, pub_n) = MuSig2SecNonce::generate_hedged(rng, sk, pk, agg_pk_x, msg);
        self.pending_secrets.insert(id, (pub_n, sec));
        Ok((id, pub_n))
    }

    /// Allocate a fresh BIP-327 hedged 2-nonce pair using [`MuSig2SecNonce::generate_hedged`]
    /// (with an ephemeral zeroized hedging scalar + monotonic nonce ID binding) and
    /// `NonceWalCore::alloc()`.
    pub fn allocate_fresh<R: RngCore>(&mut self, rng: &mut R) -> (u64, MuSig2PubNonce) {
        let id = self.core.alloc().expect("nonce wal_next_id overflow");
        let mut hedge_sk = Scalar::random(rng);
        let hedge_pk = Point::GENERATOR.smul(hedge_sk);
        let id_bytes = id.to_be_bytes();
        let (sec, pub_n) =
            MuSig2SecNonce::generate_hedged(rng, hedge_sk, hedge_pk, None, Some(&id_bytes));
        hedge_sk.zeroize();
        self.pending_secrets.insert(id, (pub_n, sec));
        (id, pub_n)
    }

    /// Consume secret nonce pair `(k1, k2)` ONCE for `msg` with BIP-327 binding coefficient `b_coef`,
    /// delegating single-use enforcement to `NonceWalCore::fsync_and_consume` and immediately
    /// zeroizing secret state!
    pub fn consume_once(
        &mut self,
        id: u64,
        msg: [u8; 32],
        b_coef: Scalar,
    ) -> Result<Scalar, &'static str> {
        let msg_tag = u64::from_be_bytes(msg[0..8].try_into().expect("8-byte msg tag"));
        self.core.fsync_and_consume(id, msg_tag)?;
        let (_, sec) = self
            .pending_secrets
            .remove(&id)
            .ok_or("CRITICAL: refused MuSig2 secret nonce reuse!")?;
        self.spent_msgs.insert(id, msg);
        Ok(sec.consume_effective(b_coef))
    }

    /// Snapshot durable WAL state `(next_id, spent_pairs)` sorted deterministically by `nonce_id`.
    pub fn snapshot_wal(&self) -> (u64, Vec<(u64, [u8; 32])>) {
        let mut spent: Vec<(u64, [u8; 32])> =
            self.spent_msgs.iter().map(|(&id, &m)| (id, m)).collect();
        spent.sort_by_key(|(id, _)| *id);
        (self.core.wal_next_id, spent)
    }

    /// Restore after a crash: delegates directly to `NonceWalCore::crash_reload()`, wiping all
    /// volatile pending nonces while preserving `wal_next_id` and every spent `(id, msg)` so NO
    /// pre-crash nonce can EVER be reused!
    pub fn restore_after_crash(next_id: u64, spent: Vec<(u64, [u8; 32])>) -> Self {
        let mut safe_next_id = next_id;
        let mut wal_spent = Vec::with_capacity(spent.len());
        let mut spent_msgs = HashMap::with_capacity(spent.len());
        for (id, msg) in spent {
            safe_next_id = safe_next_id.max(id.saturating_add(1));
            let msg_tag = u64::from_be_bytes(msg[0..8].try_into().expect("8-byte msg tag"));
            wal_spent.push((id, msg_tag));
            spent_msgs.insert(id, msg);
        }
        let mut core = ark_shield_verified_core::wal::NonceWalCore {
            wal_next_id: safe_next_id,
            ram_pending: Vec::new(),
            wal_spent,
        };
        core.crash_reload();
        Self {
            core,
            pending_secrets: HashMap::new(),
            spent_msgs,
        }
    }
}

impl Default for CrashSafeNonceStore {
    fn default() -> Self {
        Self::new()
    }
}

/// One internal transaction node of a multi-level radix-4 Bitcoin TRUC v3 VTXO tree.
///
/// Every internal node has `<= 4` child P2TR outputs PLUS `1` `0 sat` BIP-433 P2A ephemeral
/// anchor (`OP_1 0x4e73`, `Amount::ZERO`) — keeping every node ~254 vB << BIP-431's `1,000 vB`
/// TRUC child limit even for 2,000-output rounds!
#[derive(Clone, Debug)]
pub struct Radix4TreeNode {
    pub level: usize,
    pub index_in_level: usize,
    pub tx: Transaction,
    pub prev_txout: TxOut,
    pub sighash: [u8; 32],
    /// Indices into [`Radix4VtxoTree::nodes`] for child internal nodes (empty when children are
    /// final `PubkeyVtxoPolicy` leaves).
    pub children_indices: Vec<usize>,
}

/// Complete multi-level radix-4 Bitcoin TRUC v3 VTXO tree rooted at `tx_round:0`.
#[derive(Clone, Debug)]
pub struct Radix4VtxoTree {
    pub fanout: usize,
    pub root_tx: Transaction,
    pub root_sighash: [u8; 32],
    pub nodes: Vec<Radix4TreeNode>,
    pub leaf_outpoints: Vec<(AnonOutputSpec, OutPoint)>,
}

/// Build a real multi-level **radix-4 Bitcoin TRUC v3 VTXO tree** rooted at `(batch_outpoint, batch_txout)`.
///
/// Uses exact bottom-up `chunks(RADIX4_VTXO_FANOUT)` grouping matching
/// `estimate_radix4_cosign_budget` (e.g., 17 leaves -> `5 + 2 + 1 = 8` internal nodes;
/// 9 leaves -> `3 + 1 = 4` internal nodes; `1..=4` leaves -> `1` root node).
///
/// Guarantees:
/// - Every internal node has `version = 3` (TRUC v3), `<= 4` P2TR child outputs, AND `1` trailing
///   `0 sat` BIP-433 P2A ephemeral anchor (`OP_1 0x4e73`, `Amount::ZERO`) for guaranteed unilateral
///   CPFP fee-bumping during L1 fee spikes, with `tx.vsize() <= MAX_TRUC_V3_CHILD_VBYTES` (`1,000 vB`).
/// - Every internal node preserves exact satoshi conservation (`sum(child_outputs) == prev_txout.value`, `fee == 0`).
/// - Final leaves use `pubkey_vtxo_txout_checked(o.output_pubkey, asp_l1_pk, vtxo_exit_delta, o.amount_sat)`.
pub fn build_radix4_vtxo_tree(
    batch_outpoint: OutPoint,
    batch_txout: TxOut,
    internal_branch_spk: ScriptBuf,
    asp_l1_pk: Point,
    vtxo_exit_delta: u16,
    outputs: &[AnonOutputSpec],
) -> Result<Radix4VtxoTree, &'static str> {
    if vtxo_exit_delta == 0 {
        return Err("vtxo_exit_delta must be non-zero");
    }
    if outputs.is_empty() {
        return Err("radix-4 VTXO tree requires at least one output");
    }
    if outputs.iter().any(|o| o.amount_sat < P2TR_DUST_SAT) {
        return Err("radix-4 VTXO tree output below P2TR dust threshold (330 sat)");
    }

    // Step 1: Plan the exact tree topology bottom-up with `chunks(RADIX4_VTXO_FANOUT)` so node
    // counts match `estimate_radix4_cosign_budget` identically for every leaf count.
    #[derive(Clone, Debug)]
    enum PlanNode {
        LeafParent {
            lo: usize,
            hi: usize,
            sum_sat: u64,
        },
        Internal {
            children: Vec<PlanNode>,
            sum_sat: u64,
        },
    }

    impl PlanNode {
        fn sum_sat(&self) -> u64 {
            match self {
                PlanNode::LeafParent { sum_sat, .. } => *sum_sat,
                PlanNode::Internal { sum_sat, .. } => *sum_sat,
            }
        }
    }

    let mut cur_level: Vec<PlanNode> = Vec::with_capacity(outputs.len().div_ceil(RADIX4_VTXO_FANOUT));
    let mut start = 0usize;
    while start < outputs.len() {
        let end = (start + RADIX4_VTXO_FANOUT).min(outputs.len());
        let sum_sat = outputs[start..end]
            .iter()
            .try_fold(0u64, |acc, o| acc.checked_add(o.amount_sat))
            .ok_or("radix-4 leaf group satoshi overflow")?;
        cur_level.push(PlanNode::LeafParent {
            lo: start,
            hi: end,
            sum_sat,
        });
        start = end;
    }

    while cur_level.len() > 1 {
        let mut next_level = Vec::with_capacity(cur_level.len().div_ceil(RADIX4_VTXO_FANOUT));
        let mut iter = cur_level.into_iter();
        loop {
            let mut group = Vec::with_capacity(RADIX4_VTXO_FANOUT);
            for _ in 0..RADIX4_VTXO_FANOUT {
                match iter.next() {
                    Some(node) => group.push(node),
                    None => break,
                }
            }
            if group.is_empty() {
                break;
            }
            let sum_sat = group
                .iter()
                .try_fold(0u64, |acc, c| acc.checked_add(c.sum_sat()))
                .ok_or("radix-4 internal node satoshi overflow")?;
            next_level.push(PlanNode::Internal {
                children: group,
                sum_sat,
            });
        }
        cur_level = next_level;
    }
    let root_plan = cur_level
        .pop()
        .ok_or("radix-4 tree plan unexpectedly empty")?;
    if root_plan.sum_sat() != batch_txout.value.to_sat() {
        return Err("radix-4 batch_txout value does not match sum of VTXO tree outputs");
    }

    // Step 2: Materialize Bitcoin TRUC v3 transactions top-down so `nodes[0]` is root and parent
    // txids flow into child prevouts.
    let mut nodes: Vec<Radix4TreeNode> = Vec::new();
    let mut leaf_outpoints: Vec<(AnonOutputSpec, OutPoint)> = Vec::with_capacity(outputs.len());
    let mut level_counters: Vec<usize> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn materialize_node(
        plan: &PlanNode,
        parent_outpoint: OutPoint,
        prev_txout: TxOut,
        level: usize,
        internal_branch_spk: &ScriptBuf,
        asp_l1_pk: Point,
        vtxo_exit_delta: u16,
        outputs: &[AnonOutputSpec],
        nodes: &mut Vec<Radix4TreeNode>,
        leaf_outpoints: &mut Vec<(AnonOutputSpec, OutPoint)>,
        level_counters: &mut Vec<usize>,
    ) -> Result<usize, &'static str> {
        while level_counters.len() <= level {
            level_counters.push(0);
        }
        let index_in_level = level_counters[level];
        level_counters[level] += 1;

        let p2a_zero = TxOut {
            value: Amount::ZERO,
            script_pubkey: p2a_fee_anchor_script(),
        };

        match plan {
            PlanNode::LeafParent { lo, hi, .. } => {
                let slice = &outputs[*lo..*hi];
                let mut txouts = Vec::with_capacity(slice.len() + 1);
                for o in slice {
                    let (txout, _, _, _) = pubkey_vtxo_txout_checked(
                        o.output_pubkey,
                        asp_l1_pk,
                        vtxo_exit_delta,
                        o.amount_sat,
                    )?;
                    txouts.push(txout);
                }
                txouts.push(p2a_zero);

                let tx = Transaction {
                    version: bitcoin::transaction::Version(3),
                    lock_time: bitcoin::absolute::LockTime::ZERO,
                    input: vec![TxIn {
                        previous_output: parent_outpoint,
                        script_sig: ScriptBuf::new(),
                        sequence: Sequence::MAX,
                        witness: Witness::new(),
                    }],
                    output: txouts,
                };
                if estimated_signed_tx_vsize(&tx) > MAX_TRUC_V3_CHILD_VBYTES {
                    return Err("radix-4 leaf parent tx exceeds BIP-431 1,000 vB TRUC limit");
                }
                let mut sh_cache = SighashCache::new(&tx);
                let sighash = sh_cache
                    .taproot_key_spend_signature_hash(
                        0,
                        &Prevouts::All(&[prev_txout.clone()]),
                        TapSighashType::Default,
                    )
                    .map_err(|_| "radix-4 leaf parent sighash error")?
                    .to_byte_array();
                let txid = tx.compute_txid();
                for (vout, o) in slice.iter().enumerate() {
                    leaf_outpoints.push((o.clone(), OutPoint::new(txid, vout as u32)));
                }
                let my_idx = nodes.len();
                nodes.push(Radix4TreeNode {
                    level,
                    index_in_level,
                    tx,
                    prev_txout,
                    sighash,
                    children_indices: Vec::new(),
                });
                Ok(my_idx)
            }
            PlanNode::Internal { children, .. } => {
                let mut txouts = Vec::with_capacity(children.len() + 1);
                for child in children {
                    txouts.push(TxOut {
                        value: Amount::from_sat(child.sum_sat()),
                        script_pubkey: internal_branch_spk.clone(),
                    });
                }
                txouts.push(p2a_zero);

                let tx = Transaction {
                    version: bitcoin::transaction::Version(3),
                    lock_time: bitcoin::absolute::LockTime::ZERO,
                    input: vec![TxIn {
                        previous_output: parent_outpoint,
                        script_sig: ScriptBuf::new(),
                        sequence: Sequence::MAX,
                        witness: Witness::new(),
                    }],
                    output: txouts.clone(),
                };
                if estimated_signed_tx_vsize(&tx) > MAX_TRUC_V3_CHILD_VBYTES {
                    return Err("radix-4 internal node tx exceeds BIP-431 1,000 vB TRUC limit");
                }
                let mut sh_cache = SighashCache::new(&tx);
                let sighash = sh_cache
                    .taproot_key_spend_signature_hash(
                        0,
                        &Prevouts::All(&[prev_txout.clone()]),
                        TapSighashType::Default,
                    )
                    .map_err(|_| "radix-4 internal node sighash error")?
                    .to_byte_array();
                let txid = tx.compute_txid();

                let my_idx = nodes.len();
                nodes.push(Radix4TreeNode {
                    level,
                    index_in_level,
                    tx,
                    prev_txout,
                    sighash,
                    children_indices: Vec::with_capacity(children.len()),
                });

                let mut child_indices = Vec::with_capacity(children.len());
                for (vout, child) in children.iter().enumerate() {
                    let child_idx = materialize_node(
                        child,
                        OutPoint::new(txid, vout as u32),
                        txouts[vout].clone(),
                        level + 1,
                        internal_branch_spk,
                        asp_l1_pk,
                        vtxo_exit_delta,
                        outputs,
                        nodes,
                        leaf_outpoints,
                        level_counters,
                    )?;
                    child_indices.push(child_idx);
                }
                nodes[my_idx].children_indices = child_indices;
                Ok(my_idx)
            }
        }
    }

    let root_idx = materialize_node(
        &root_plan,
        batch_outpoint,
        batch_txout,
        0,
        &internal_branch_spk,
        asp_l1_pk,
        vtxo_exit_delta,
        outputs,
        &mut nodes,
        &mut leaf_outpoints,
        &mut level_counters,
    )?;
    debug_assert_eq!(root_idx, 0);
    let root_tx = nodes[0].tx.clone();
    let root_sighash = nodes[0].sighash;

    Ok(Radix4VtxoTree {
        fanout: RADIX4_VTXO_FANOUT,
        root_tx,
        root_sighash,
        nodes,
        leaf_outpoints,
    })
}

/// Per-node locked ASP-last MuSig2 nonce session for internal node `node_index` of `Radix4VtxoTree`.
#[derive(Clone, Debug)]
pub struct LockedNodeNonceSession {
    pub node_index: usize,
    pub sighash: [u8; 32],
    pub user_tree_nonces: BTreeMap<[u8; 32], MuSig2PubNonce>,
    pub asp_nonce_id: u64,
    pub asp_pub_nonce: MuSig2PubNonce,
    pub agg_nonce: MuSig2AggNonce,
}

/// Locked stateful ASP-last Phase-3 MuSig2 tree-signing session stored inside [`WsArkCoordinator`]
/// covering EVERY internal node `0..proposal.vtxo_tree.nodes.len()`.
///
/// Guarantees:
/// 1. Every user's public nonces across ALL tree nodes are locked BEFORE the ASP samples & reveals
///    its per-node `asp_pub_nonce`s.
/// 2. `!raw_r_eff.is_identity()` is verified on EVERY internal node BEFORE any user computes or
///    publishes partial signatures.
/// 3. Each node's `asp_nonce_id` is tracked by `CrashSafeNonceStore` (backed by `NonceWalCore`)
///    and consumed strictly ONCE during [`WsArkCoordinator::finalize_tree_signing`].
#[derive(Clone, Debug)]
pub struct LockedTreeNonceSession {
    pub proposal_round_id: u64,
    pub proposal_attempt_seq: u32,
    pub nodes: Vec<LockedNodeNonceSession>,
}

/// Verified signed multi-level VTXO tree returned at the `SigningTree -> TreeSigned` boundary so
/// clients cryptographically verify EVERY internal node's signature and witness BEFORE signing
/// connector forfeits!
#[derive(Clone, Debug)]
pub struct SignedVtxoTree {
    pub round_id: u64,
    pub attempt_seq: u32,
    pub vtxo_tree_root_sig: schnorr::Signature,
    pub vtxo_tree_root_xonly: [u8; 32],
    pub vtxo_tree_root_sighash: [u8; 32],
    /// Aggregated BIP-340 Schnorr signatures for EVERY internal node `0..signed_nodes.len()`.
    pub node_sigs: Vec<schnorr::Signature>,
    /// Complete signed radix-4 tree nodes with `[node_sigs[k].as_ref()]` witnesses attached.
    pub signed_nodes: Vec<Radix4TreeNode>,
}

/// Result of Step 3a ([`WsArkCoordinator::finalize_tree_signing`]): either `TreeSigned` (ready
/// for Step 3b forfeits!) or an ASP-signed `BlameAbort` blaming exact stallers/forgers.
#[derive(Clone, Debug)]
pub enum TreeSigningOutcome {
    TreeSigned(SignedVtxoTree),
    BlameAbort {
        round_id: u64,
        attempt_seq: u32,
        culprit_vtxo_ids: Vec<[u8; 32]>,
        reason: &'static str,
        blame_sig: Vec<u8>,
    },
}

#[derive(Clone, Debug)]
pub struct RoundProposal {
    pub round_id: u64,
    pub attempt_seq: u32,
    pub tx_round: Transaction,
    pub vtxo_tree: Radix4VtxoTree,
    pub vtxo_tree_root_tx: Transaction,
    pub vtxo_tree_root_sighash: [u8; 32],
    pub batch_tap_tweak: Scalar,
    pub cosigner_ctx: KeyAggContext,
    pub outputs: Vec<AnonOutputSpec>,
    pub connector_outpoints: HashMap<[u8; 32], OutPoint>,
    pub asp_sig: Vec<u8>,
}

impl RoundProposal {
    /// Canonical `Proposal/v4` digest committed by `self.asp_sig`.
    pub fn digest(&self) -> [u8; 32] {
        proposal_digest(
            self.round_id,
            self.attempt_seq,
            self.tx_round.compute_txid(),
            self.vtxo_tree.root_tx.compute_txid(),
            &self.outputs,
        )
    }
}

#[derive(Clone, Debug)]
pub enum Phase3Outcome {
    BroadcastReady {
        tx_round: Transaction,
        vtxo_tree_root_sig: schnorr::Signature,
        vtxo_tree_root_xonly: [u8; 32],
        signed_forfeits: Vec<([u8; 32], Transaction, schnorr::Signature)>,
        /// Explicit accounting of `total_net_input_sat - total_registered_output_sat` (never
        /// silently hiding unredeemed sub-dust or residual burn!).
        unredeemed_dust_burn_sat: u64,
    },
    BlameAbort {
        round_id: u64,
        attempt_seq: u32,
        culprit_vtxo_ids: Vec<[u8; 32]>,
        reason: &'static str,
        blame_sig: Vec<u8>,
    },
    /// Aggregated MuSig2 nonce cancelled (`R1_agg + b*R2_agg == O`) despite every individual
    /// signer submitting a non-identity nonce and a valid BIP-327 partial signature.
    ///
    /// Because group addition is commutative, guessing culprits by Phase-1 registration order or
    /// blaming `registered_inputs.last()` would allow an attacker at index `0` to frame an
    /// innocent honest user! No VTXO is banned; callers retry Phase-3 nonce exchange with FRESH
    /// nonces using ASP-last nonce revelation ([`WsArkCoordinator::lock_user_tree_nonces_and_reveal_asp_nonce`]).
    NonceCancellationRetry {
        round_id: u64,
        attempt_seq: u32,
        reason: &'static str,
    },
}

pub fn build_connector_forfeit_tx(
    vtxo_outpoint: OutPoint,
    vtxo_amount_sat: u64,
    vtxo_prev_spk: ScriptBuf,
    connector_outpoint: OutPoint,
    asp_xonly: XOnlyPublicKey,
) -> (Transaction, [u8; 32]) {
    let secp = Secp256k1::verification_only();
    let conn_prev = TxOut {
        value: Amount::from_sat(P2TR_DUST_SAT),
        script_pubkey: ScriptBuf::new_p2tr(&secp, asp_xonly, None),
    };
    let vtxo_prev = TxOut {
        value: Amount::from_sat(vtxo_amount_sat),
        script_pubkey: vtxo_prev_spk,
    };
    let tx = Transaction {
        version: bitcoin::transaction::Version(3),
        lock_time: bitcoin::absolute::LockTime::ZERO,
        input: vec![
            TxIn {
                previous_output: vtxo_outpoint,
                sequence: Sequence::ZERO,
                script_sig: ScriptBuf::new(),
                witness: Witness::new(),
            },
            TxIn {
                previous_output: connector_outpoint,
                sequence: Sequence::ZERO,
                script_sig: ScriptBuf::new(),
                witness: Witness::new(),
            },
        ],
        output: vec![
            // ASP P2TR output absorbs the full `vtxo_amount_sat + P2TR_DUST_SAT` (330 sat connector)
            // so `fee == 0 sat`, strictly satisfying Bitcoin Core v29+ PR #30239 Ephemeral Dust
            // policy whenever a `0 sat` BIP-433 P2A fee anchor is present! Fees are paid via
            // BIP-431 1P1C CPFP child spending output[1].
            TxOut {
                value: Amount::from_sat(
                    vtxo_amount_sat
                        .checked_add(P2TR_DUST_SAT)
                        .expect("forfeit output satoshi overflow"),
                ),
                script_pubkey: ScriptBuf::new_p2tr(&secp, asp_xonly, None),
            },
            TxOut {
                value: Amount::ZERO,
                script_pubkey: p2a_fee_anchor_script(),
            },
        ],
    };
    let mut cache = SighashCache::new(&tx);
    let sh = cache
        .taproot_key_spend_signature_hash(
            0,
            &Prevouts::All(&[vtxo_prev, conn_prev]),
            TapSighashType::Default,
        )
        .expect("valid forfeit key-spend sighash");
    (tx, sh.to_byte_array())
}

pub fn pubkey_vtxo_txout_checked(
    user_pk: Point,
    asp_pk: Point,
    exit_delta: u16,
    amount_sat: u64,
) -> Result<(TxOut, KeyAggContext, Scalar, [u8; 32]), &'static str> {
    let secp = Secp256k1::new();
    let agg = KeyAggContext::aggregate_unique(vec![user_pk, asp_pk])?;
    let internal = XOnlyPublicKey::from_slice(&agg.agg_xonly).map_err(|_| "bad internal key")?;
    let user_xonly = user_pk.to_xonly_pk().ok_or("invalid user pubkey")?;
    let leaf = ScriptBuilder::new()
        .push_int(exit_delta as i64)
        .push_opcode(OP_CSV)
        .push_opcode(OP_DROP)
        .push_x_only_key(&user_xonly)
        .push_opcode(OP_CHECKSIG)
        .into_script();
    let info = TaprootBuilder::new()
        .add_leaf(0, leaf)
        .map_err(|_| "taproot leaf error")?
        .finalize(&secp, internal)
        .map_err(|_| "taproot finalize error")?;
    let tweak_scalar = Scalar::from_be_bytes_strict(&info.tap_tweak().to_byte_array())
        .ok_or("invalid taproot tweak")?;
    let out_xonly = info.output_key().to_x_only_public_key().serialize();
    let txout = TxOut {
        value: Amount::from_sat(amount_sat),
        script_pubkey: ScriptBuf::new_p2tr_tweaked(info.output_key()),
    };
    Ok((txout, agg, tweak_scalar, out_xonly))
}

pub fn pubkey_vtxo_txout(
    user_pk: Point,
    asp_pk: Point,
    exit_delta: u16,
    amount_sat: u64,
) -> (TxOut, KeyAggContext, Scalar) {
    let (txout, agg, tweak, _) =
        pubkey_vtxo_txout_checked(user_pk, asp_pk, exit_delta, amount_sat)
            .expect("valid pubkey VTXO keys");
    (txout, agg, tweak)
}

fn canonical_nullifier_set_key<G: PrimeGroup>(
    reissue: &HaReissueRequest<G>,
) -> Result<Vec<u8>, &'static str> {
    if reissue.inputs.is_empty() {
        return Err("empty KVAC inputs");
    }
    let mut nfs: Vec<Vec<u8>> = reissue
        .inputs
        .iter()
        .map(|inp| inp.nullifier.to_compressed_vec())
        .collect();
    nfs.sort_unstable();
    for w in nfs.windows(2) {
        if w[0] == w[1] {
            return Err("duplicate nullifier in HaReissueRequest");
        }
    }
    let total_bytes: usize = 4 + nfs.iter().map(|nf| 4 + nf.len()).sum::<usize>();
    let mut key = Vec::with_capacity(total_bytes);
    key.extend_from_slice(&(nfs.len() as u32).to_be_bytes());
    for nf in &nfs {
        key.extend_from_slice(&(nf.len() as u32).to_be_bytes());
        key.extend_from_slice(nf);
    }
    Ok(key)
}

fn reissue_outputs_fingerprint<G: PrimeGroup>(reissue: &HaReissueRequest<G>) -> [u8; 32] {
    let mut buf = Vec::with_capacity(12 + reissue.out_requests.len() * 6 * G::Point::COMPRESSED_LEN);
    buf.extend_from_slice(&reissue.public_out_sats.to_be_bytes());
    buf.extend_from_slice(&(reissue.out_requests.len() as u32).to_be_bytes());
    for (j, req) in reissue.out_requests.iter().enumerate() {
        buf.extend_from_slice(&req.user_pk.to_compressed_vec());
        buf.extend_from_slice(&req.ct1.c1.to_compressed_vec());
        buf.extend_from_slice(&req.ct1.c2.to_compressed_vec());
        buf.extend_from_slice(&req.ct2.c1.to_compressed_vec());
        buf.extend_from_slice(&req.ct2.c2.to_compressed_vec());
        buf.extend_from_slice(&reissue.out_commitments[j].to_compressed_vec());
    }
    tagged_hash("BarkShield/WS-Ark/ReissueFp/v3", &[&buf])
}

/// Optional zero-`cosignerd` interactive `WS-Ark` Privacy Round Coordinator (`G` for unified
/// unlocked `HA-KVAC`, `S` for receipts!). Prefer [`crate::oafe::OafeCoordinator`] for async
/// zero-connector rounds.
pub struct WsArkCoordinator<G: PrimeGroup, S: ReceiptSigner> {
    pub gens: KvacGens<G>,
    pub asp_l1_secret: Scalar,
    pub asp_l1_pk: Point,
    pub asp_l1_xonly: [u8; 32],
    pub receipt_signer: S,
    pub kvac_value_sk: HaIssuerSecretKey<G>,
    pub kvac_antidos_sk: HaIssuerSecretKey<G>,
    pub params: RoundParams<G>,
    pub refresh_fees: RefreshFees,
    pub phase: RoundPhase,
    pub banned_vtxos: HashSet<[u8; 32]>,
    /// Compressed public keys (and their negations) registered in prior aborted blame-round
    /// attempts — rejected on retry to prevent cross-attempt output intersection linking!
    pub prior_attempt_output_pks: HashSet<[u8; 33]>,
    /// Compressed ephemeral stealth keys (and their negations) registered in prior aborted
    /// blame-round attempts — rejected on retry to prevent cross-attempt hint linking!
    pub prior_attempt_ephemeral_pks: HashSet<[u8; 33]>,
    /// Optional global SNOT `cosignerd` cosigner public keys aggregated into every round tree.
    pub global_cosign_pubkeys: Vec<Point>,
    pub registered_inputs: Vec<Phase1InputRegistration<G>>,
    pub spent_value_nullifiers: HashSet<Vec<u8>>,
    pub phase2_receipts:
        HashMap<Vec<u8>, ([u8; 32], OutputInclusionReceipt, Vec<HaBlindIssueResponse<G>>)>,
    pub phase2_reissue_cache: HashMap<Vec<u8>, ([u8; 32], Vec<HaBlindIssueResponse<G>>)>,
    pub registered_outputs: Vec<AnonOutputSpec>,
    pub total_net_input_sat: u64,
    pub total_registered_output_sat: u64,
    /// WAL-tracked single-use ASP MuSig2 nonce store (delegating to `NonceWalCore`).
    pub asp_nonce_store: CrashSafeNonceStore,
    /// Locked ASP-last Phase-3 tree-signing nonce session (populated by
    /// [`Self::lock_user_tree_nonces_and_reveal_asp_nonce`], consumed once by
    /// [`Self::finalize_tree_signing`]).
    locked_tree_session: Option<LockedTreeNonceSession>,
    /// Verified signed VTXO tree bridging `RoundPhase::TreeSigned -> RoundPhase::Finalized`.
    signed_tree: Option<SignedVtxoTree>,
}

impl<G: PrimeGroup, S: ReceiptSigner> Drop for WsArkCoordinator<G, S> {
    fn drop(&mut self) {
        self.asp_l1_secret.zeroize();
    }
}

impl<G: PrimeGroup, S: ReceiptSigner> WsArkCoordinator<G, S> {
    /// Full parameterized fallible constructor committing `vtxo_exit_delta`, `wakeup_prefix_bits`,
    /// `RefreshFees` (`fee_per_input_sat`, `ppm_per_1000_blocks`), and epoch-scoped Anti-DoS KVAC
    /// params inside signed `RoundParams/v6`.
    #[allow(clippy::too_many_arguments)]
    pub fn try_new_full<R: RngCore>(
        rng: &mut R,
        round_id: u64,
        attempt_seq: u32,
        epoch: u64,
        antidos_epoch: u64,
        refresh_fees: RefreshFees,
        expiry_height: u32,
        vtxo_exit_delta: u16,
        wakeup_prefix_bits: u8,
        min_anon_set: usize,
        lock_mode: LockMode,
        asp_l1_secret: Scalar,
        mut receipt_signer: S,
        kvac_antidos_sk: HaIssuerSecretKey<G>,
        banned_vtxos: HashSet<[u8; 32]>,
    ) -> Result<Self, &'static str> {
        if vtxo_exit_delta == 0 {
            return Err("RoundParams vtxo_exit_delta must be non-zero");
        }
        if expiry_height == 0 || expiry_height >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return Err("RoundParams expiry_height must be a valid block height < 500_000_000");
        }
        if antidos_epoch >= VALUE_BOUND {
            return Err("RoundParams antidos_epoch exceeds 51-bit VALUE_BOUND");
        }
        if kvac_antidos_sk.mode != crate::kvac::HaKeyMode::Unlocked {
            return Err("WsArkCoordinator antidos key must use HaKeyMode::Unlocked");
        }
        if !matches!(wakeup_prefix_bits, 6 | 8 | 10 | 12) {
            return Err("RoundParams wakeup_prefix_bits must be one of {6, 8, 10, 12}");
        }
        let gens = KvacGens::<G>::standard();
        let (_, asp_l1_pk, asp_l1_xonly, _) = normalize_even_y(asp_l1_secret)?;
        let kvac_value_sk = HaIssuerSecretKey::<G>::random_unlocked(rng);
        let kvac_params = kvac_value_sk.public_params(&gens);
        let antidos_kvac_params = kvac_antidos_sk.public_params(&gens);
        if kvac_params == antidos_kvac_params {
            return Err("value and antidos KVAC keys must be distinct");
        }

        let mut params = RoundParams {
            round_id,
            attempt_seq,
            epoch,
            antidos_epoch,
            fee_per_input_sat: refresh_fees.base_fee_sat,
            ppm_per_1000_blocks: refresh_fees.ppm_per_1000_blocks,
            expiry_height,
            vtxo_exit_delta,
            wakeup_prefix_bits,
            min_anon_set,
            lock_mode,
            kvac_params,
            antidos_kvac_params,
            signer_scheme: receipt_signer.scheme_id(),
            asp_receipt_pk: receipt_signer.public_key_bytes(),
            asp_sig: Vec::new(),
        };
        let digest = params.digest();
        params.asp_sig = receipt_signer.try_sign_digest(rng, &digest)?;

        Ok(Self {
            gens,
            asp_l1_secret,
            asp_l1_pk,
            asp_l1_xonly,
            receipt_signer,
            kvac_value_sk,
            kvac_antidos_sk,
            params,
            refresh_fees,
            phase: RoundPhase::CollectingInputs,
            banned_vtxos,
            prior_attempt_output_pks: HashSet::new(),
            prior_attempt_ephemeral_pks: HashSet::new(),
            global_cosign_pubkeys: Vec::new(),
            registered_inputs: Vec::new(),
            spent_value_nullifiers: HashSet::new(),
            phase2_receipts: HashMap::new(),
            phase2_reissue_cache: HashMap::new(),
            registered_outputs: Vec::new(),
            total_net_input_sat: 0,
            total_registered_output_sat: 0,
            asp_nonce_store: CrashSafeNonceStore::new(),
            locked_tree_session: None,
            signed_tree: None,
        })
    }

    /// Fallible constructor propagating stateful [`ReceiptSigner::try_sign_digest`] exhaustion
    /// cleanly instead of emitting an empty invalid `RoundParams` signature.
    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_antidos_key<R: RngCore>(
        rng: &mut R,
        round_id: u64,
        attempt_seq: u32,
        epoch: u64,
        antidos_epoch: u64,
        fee_per_input_sat: u64,
        expiry_height: u32,
        min_anon_set: usize,
        lock_mode: LockMode,
        asp_l1_secret: Scalar,
        receipt_signer: S,
        kvac_antidos_sk: HaIssuerSecretKey<G>,
        banned_vtxos: HashSet<[u8; 32]>,
    ) -> Result<Self, &'static str> {
        Self::try_new_full(
            rng,
            round_id,
            attempt_seq,
            epoch,
            antidos_epoch,
            RefreshFees::flat(fee_per_input_sat),
            expiry_height,
            DEFAULT_VTXO_EXIT_DELTA,
            DEFAULT_WAKEUP_PREFIX_BITS,
            min_anon_set,
            lock_mode,
            asp_l1_secret,
            receipt_signer,
            kvac_antidos_sk,
            banned_vtxos,
        )
    }

    /// Construct a round coordinator with an explicit epoch-scoped Anti-DoS issuer secret key
    /// committed inside signed [`RoundParams<G>`].
    #[allow(clippy::too_many_arguments)]
    pub fn new_with_antidos_key<R: RngCore>(
        rng: &mut R,
        round_id: u64,
        attempt_seq: u32,
        epoch: u64,
        antidos_epoch: u64,
        fee_per_input_sat: u64,
        expiry_height: u32,
        min_anon_set: usize,
        lock_mode: LockMode,
        asp_l1_secret: Scalar,
        receipt_signer: S,
        kvac_antidos_sk: HaIssuerSecretKey<G>,
        banned_vtxos: HashSet<[u8; 32]>,
    ) -> Self {
        Self::try_new_with_antidos_key(
            rng,
            round_id,
            attempt_seq,
            epoch,
            antidos_epoch,
            fee_per_input_sat,
            expiry_height,
            min_anon_set,
            lock_mode,
            asp_l1_secret,
            receipt_signer,
            kvac_antidos_sk,
            banned_vtxos,
        )
        .expect("valid ASP secret key and non-exhausted ReceiptSigner for RoundParams")
    }

    /// Configure optional global SNOT `cosignerd` cosigner public keys to aggregate alongside
    /// `asp_l1_pk` and Phase-1 input cosigners in [`Self::build_proposal_with_funding`].
    pub fn with_global_cosign_pubkeys(mut self, keys: Vec<Point>) -> Result<Self, &'static str> {
        let mut seen_xonly = HashSet::<[u8; 32]>::with_capacity(1 + keys.len());
        let (asp_xonly, _) = self
            .asp_l1_pk
            .to_xonly_with_parity()
            .ok_or("ASP L1 pubkey cannot be identity")?;
        seen_xonly.insert(asp_xonly);
        for &pk in &keys {
            let (xonly, _) = pk
                .to_xonly_with_parity()
                .ok_or("global cosigner pubkey cannot be identity")?;
            if !seen_xonly.insert(xonly) {
                return Err(
                    "duplicate or negated global cosigner pubkey (or collides with ASP key)",
                );
            }
        }
        self.global_cosign_pubkeys = keys;
        Ok(self)
    }

    /// Convenience wrapper initializing a fresh Anti-DoS issuer key (`antidos_epoch = epoch.max(1)`)
    /// using the sole `AggregatedBulletproof51` range-proof mode.
    #[allow(clippy::too_many_arguments)]
    pub fn new<R: RngCore>(
        rng: &mut R,
        round_id: u64,
        attempt_seq: u32,
        epoch: u64,
        fee_per_input_sat: u64,
        expiry_height: u32,
        min_anon_set: usize,
        lock_mode: LockMode,
        asp_l1_secret: Scalar,
        receipt_signer: S,
        banned_vtxos: HashSet<[u8; 32]>,
    ) -> Self {
        let kvac_antidos_sk = HaIssuerSecretKey::<G>::random(rng);
        let antidos_epoch = epoch.max(1);
        Self::new_with_antidos_key(
            rng,
            round_id,
            attempt_seq,
            epoch,
            antidos_epoch,
            fee_per_input_sat,
            expiry_height,
            min_anon_set,
            lock_mode,
            asp_l1_secret,
            receipt_signer,
            kvac_antidos_sk,
            banned_vtxos,
        )
    }

    /// Explicitly close Phase-1 input registration and open the synchronized Phase-2 output window.
    /// Once closed, any late `register_input` attempt is strictly rejected!
    pub fn close_input_phase(&mut self) -> Result<(), &'static str> {
        match self.phase {
            RoundPhase::CollectingInputs => {
                if self.registered_inputs.len() < self.params.min_anon_set {
                    return Err("cannot close input phase: registered inputs below min_anon_set");
                }
                self.phase = RoundPhase::CollectingOutputs;
                Ok(())
            }
            RoundPhase::CollectingOutputs => Ok(()),
            RoundPhase::SigningTree
            | RoundPhase::TreeSigned
            | RoundPhase::Finalized
            | RoundPhase::Aborted => {
                Err("round already past input/output collection phases")
            }
        }
    }

    fn ensure_phase2_open(&mut self) -> Result<(), &'static str> {
        match self.phase {
            RoundPhase::CollectingInputs => {
                if self.registered_inputs.len() < self.params.min_anon_set {
                    return Err(
                        "Phase-1 barrier active: cannot start Phase-2 below min_anon_set",
                    );
                }
                self.phase = RoundPhase::CollectingOutputs;
                Ok(())
            }
            RoundPhase::CollectingOutputs => Ok(()),
            RoundPhase::SigningTree
            | RoundPhase::TreeSigned
            | RoundPhase::Finalized
            | RoundPhase::Aborted => Err("Phase-2 output registration is closed"),
        }
    }

    pub fn phase1_context(&self) -> Vec<u8> {
        let mut c = b"WS-Ark/Phase1/".to_vec();
        c.extend_from_slice(&self.params.digest());
        c
    }

    /// Phase-2 KVAC context **cryptographically bound to `(output_pubkey, ephemeral_pk)`** —
    /// prevents Tor-exit / relay MITM front-running from hijacking Alice's Phase-2
    /// `HaReissueRequest` to an attacker key or dropping/mutating her stealth hint `ephemeral_pk`!
    pub fn phase2_context_for_output(&self, output_pubkey: Point, ephemeral_pk: Point) -> Vec<u8> {
        let mut c = b"WS-Ark/Phase2/OutBind/v3/".to_vec();
        c.extend_from_slice(&self.params.digest());
        c.extend_from_slice(&output_pubkey.to_compressed_bytes());
        c.extend_from_slice(&ephemeral_pk.to_compressed_bytes());
        c
    }

    pub fn phase2_context(&self) -> Vec<u8> {
        let mut c = b"WS-Ark/Phase2/".to_vec();
        c.extend_from_slice(&self.params.digest());
        c
    }

    pub fn antidos_context(&self) -> Vec<u8> {
        let mut c = b"WS-Ark/AntiDoS/".to_vec();
        c.extend_from_slice(&self.params.antidos_epoch.to_be_bytes());
        c
    }

    pub fn register_input<R: RngCore>(
        &mut self,
        rng: &mut R,
        reg: Phase1InputRegistration<G>,
    ) -> Result<(HaBlindIssueResponse<G>, Vec<HaBlindIssueResponse<G>>), &'static str> {
        if self.phase != RoundPhase::CollectingInputs {
            return Err("Phase-1 input registration is closed (strict Phase-1 -> Phase-2 barrier)");
        }
        if self.banned_vtxos.contains(&reg.vtxo_id) {
            return Err("input VTXO is banned from this blame round");
        }
        if self.registered_inputs.len() >= MAX_ROUND_ITEMS {
            return Err("round full");
        }
        if reg.input_exit_delta == 0 {
            return Err("input_exit_delta must be non-zero");
        }
        let input_fee_sat = reg.refresh_fee(
            self.refresh_fees.base_fee_sat,
            self.refresh_fees.ppm_per_1000_blocks,
        );
        if reg.amount_sat <= input_fee_sat || reg.amount_sat >= VALUE_BOUND {
            return Err("invalid input amount");
        }
        if reg.anti_dos_reqs.len() > MAX_ANTIDOS_TICKETS_PER_INPUT {
            return Err("too many anti-DoS ticket requests per input");
        }
        if self
            .registered_inputs
            .iter()
            .any(|r| r.vtxo_id == reg.vtxo_id || r.prev_outpoint == reg.prev_outpoint)
        {
            return Err("duplicate input VTXO or prev_outpoint");
        }
        if reg.owner_pk.is_identity()
            || reg.owner_pk == self.asp_l1_pk
            || reg.owner_pk == self.asp_l1_pk.neg()
        {
            return Err("invalid or rogue owner pubkey");
        }
        if reg.cosigner_pk.is_identity()
            || reg.cosigner_pk == self.asp_l1_pk
            || reg.cosigner_pk == self.asp_l1_pk.neg()
        {
            return Err("invalid or rogue cosigner pubkey");
        }
        if self
            .registered_inputs
            .iter()
            .any(|r| r.cosigner_pk == reg.cosigner_pk || r.cosigner_pk == reg.cosigner_pk.neg())
        {
            return Err("duplicate or negated input cosigner pubkey");
        }
        if self
            .global_cosign_pubkeys
            .iter()
            .any(|&gk| gk == reg.cosigner_pk || gk == reg.cosigner_pk.neg())
        {
            return Err("cosigner pubkey conflicts with global cosigner");
        }
        let (owner_xonly, _) = reg
            .owner_pk
            .to_xonly_with_parity()
            .ok_or("invalid owner pk")?;
        let own_msg = input_attestation_digest(
            &self.params.digest(),
            &reg.vtxo_id,
            reg.prev_outpoint,
            reg.amount_sat,
            reg.input_exit_delta,
            reg.remaining_blocks,
            reg.cosigner_pk,
            &reg.value_cred_req,
            &reg.anti_dos_reqs,
        );
        if !verify_bip340_with_libsecp256k1(&owner_xonly, &own_msg, &reg.ownership_sig) {
            return Err("invalid input ownership attestation");
        }

        let net_sat = reg.amount_sat - input_fee_sat;
        if reg.value_cred_req.revealed_m1 != Some(G::Scalar::from_u64(net_sat)) {
            return Err("KVAC request revealed amount does not match net input value");
        }

        let val_resp = ha_issuer_blind_issue_unlocked(
            rng,
            &self.kvac_value_sk,
            &reg.value_cred_req,
            &self.phase1_context(),
        )?;

        let mut ad_resps = Vec::with_capacity(reg.anti_dos_reqs.len());
        let ad_ctx = self.antidos_context();
        for ad_req in &reg.anti_dos_reqs {
            if ad_req.revealed_m1 != Some(G::Scalar::from_u64(self.params.antidos_epoch)) {
                return Err("anti-DoS ticket request epoch mismatch");
            }
            let r = ha_issuer_blind_issue_unlocked(rng, &self.kvac_antidos_sk, ad_req, &ad_ctx)?;
            ad_resps.push(r);
        }

        self.total_net_input_sat += net_sat;
        self.registered_inputs.push(reg);
        Ok((val_resp, ad_resps))
    }

    /// Phase-2 anonymous public output registration (with optional hidden change credentials).
    ///
    /// Security invariants enforced:
    /// - Strict Phase-1 -> Phase-2 barrier (auto-closes Phase 1 iff `>= min_anon_set`).
    /// - Structurally zero Phase-2 fee (`HaReissueRequest` has no `fee_sats` field).
    /// - `reissue.public_out_sats >= P2TR_DUST_SAT` (NEVER signs a receipt for `amount_sat == 0`,
    ///   eliminating false `EquivocationFraudProof` framing of an honest ASP!).
    /// - `AggregatedBulletproof51` is the sole range proof (zero mode partitioning!).
    pub fn register_anonymous_output<R: RngCore>(
        &mut self,
        rng: &mut R,
        reissue: &HaReissueRequest<G>,
        output_pubkey: Point,
        ephemeral_pk: Point,
    ) -> Result<(OutputInclusionReceipt, Vec<HaBlindIssueResponse<G>>), &'static str> {
        self.ensure_phase2_open()?;
        if self.registered_outputs.len() >= MAX_ROUND_ITEMS {
            return Err("round output capacity reached (MAX_ROUND_ITEMS)");
        }

        if output_pubkey.is_identity()
            || output_pubkey == self.asp_l1_pk
            || output_pubkey == self.asp_l1_pk.neg()
        {
            return Err("invalid or rogue output pubkey");
        }
        if ephemeral_pk.is_identity()
            || ephemeral_pk == self.asp_l1_pk
            || ephemeral_pk == self.asp_l1_pk.neg()
        {
            return Err("invalid or rogue ephemeral stealth pubkey");
        }
        if reissue.inputs.is_empty() {
            return Err("empty KVAC inputs");
        }
        if reissue.public_out_sats < P2TR_DUST_SAT {
            return Err(
                "public output must be >= P2TR_DUST_SAT (use reissue_credentials_only for 0-sat credential splits)",
            );
        }

        // ALWAYS verify `HaReissueRequest` bound to `(output_pubkey, ephemeral_pk)` (defeats
        // Tor-exit output hijacking, ephemeral hint substitution, AND receipt scraping!).
        let ctx = self.phase2_context_for_output(output_pubkey, ephemeral_pk);
        ha_verify_reissue_unlocked(&self.kvac_value_sk, reissue, &ctx)?;

        let nf_set_key = canonical_nullifier_set_key(reissue)?;
        let fp = reissue_outputs_fingerprint(reissue);
        if let Some((cached_fp, existing_rcpt, existing_resps)) =
            self.phase2_receipts.get(&nf_set_key)
        {
            if *cached_fp == fp
                && existing_rcpt.output.output_pubkey == output_pubkey
                && existing_rcpt.output.ephemeral_pk == ephemeral_pk
                && existing_rcpt.output.amount_sat == reissue.public_out_sats
            {
                return Ok((existing_rcpt.clone(), existing_resps.clone()));
            } else {
                return Err(
                    "double-spend attempt with different output, ephemeral_pk, or change on same nullifier set!",
                );
            }
        }

        if self
            .prior_attempt_output_pks
            .contains(&output_pubkey.to_compressed_bytes())
        {
            return Err(
                "output_pubkey reused from a prior aborted blame-round attempt (intersection-linkability rejected)",
            );
        }
        if self
            .prior_attempt_ephemeral_pks
            .contains(&ephemeral_pk.to_compressed_bytes())
        {
            return Err(
                "ephemeral_pk reused from a prior aborted blame-round attempt (intersection-linkability rejected)",
            );
        }
        if self
            .registered_outputs
            .iter()
            .any(|o| o.output_pubkey == output_pubkey || o.output_pubkey == output_pubkey.neg())
        {
            return Err("duplicate or negated anonymous output pubkey");
        }
        if self
            .registered_outputs
            .iter()
            .any(|o| o.ephemeral_pk == ephemeral_pk || o.ephemeral_pk == ephemeral_pk.neg())
        {
            return Err("duplicate or negated ephemeral stealth pubkey");
        }

        let mut local_nfs = HashSet::new();
        for inp in &reissue.inputs {
            let nf = inp.nullifier.to_compressed_vec();
            if self.spent_value_nullifiers.contains(&nf) || !local_nfs.insert(nf) {
                return Err("KVAC nullifier already spent!");
            }
        }

        if self.total_registered_output_sat + reissue.public_out_sats > self.total_net_input_sat {
            return Err("registered outputs exceed total round inputs");
        }

        let mut change_resps = Vec::with_capacity(reissue.out_requests.len());
        for (j, out_req) in reissue.out_requests.iter().enumerate() {
            let out_ctx = crate::kvac::ha_reissue_output_ctx(&ctx, j);
            let resp = ha_issuer_blind_issue_unlocked(rng, &self.kvac_value_sk, out_req, &out_ctx)?;
            change_resps.push(resp);
        }

        let spec = AnonOutputSpec {
            output_pubkey,
            amount_sat: reissue.public_out_sats,
            ephemeral_pk,
        };
        let idempotency_nf =
            tagged_hash("BarkShield/WS-Ark/IdempotencyNfSet/v1", &[&nf_set_key]).to_vec();
        let mut receipt = OutputInclusionReceipt {
            round_id: self.params.round_id,
            attempt_seq: self.params.attempt_seq,
            output: spec.clone(),
            idempotency_nf,
            asp_sig: Vec::new(),
        };
        let d = receipt.digest();
        // Sign receipt BEFORE mutating round state so exhausted stateful signers (SHRINCS) fail
        // cleanly without spending nullifiers or emitting empty invalid signatures!
        receipt.asp_sig = self.receipt_signer.try_sign_digest(rng, &d)?;

        for nf in local_nfs {
            self.spent_value_nullifiers.insert(nf);
        }
        self.total_registered_output_sat += spec.amount_sat;
        self.registered_outputs.push(spec);
        self.phase2_receipts
            .insert(nf_set_key, (fp, receipt.clone(), change_resps.clone()));

        Ok((receipt, change_resps))
    }

    /// Pure hidden-credential split/merge reissuance (`public_out_sats == 0`).
    ///
    /// Returns ONLY `Vec<HaBlindIssueResponse<G>>` — NEVER signs or returns an
    /// `OutputInclusionReceipt` and NEVER adds a 0-sat output to the VTXO tree!
    pub fn reissue_credentials_only<R: RngCore>(
        &mut self,
        rng: &mut R,
        reissue: &HaReissueRequest<G>,
    ) -> Result<Vec<HaBlindIssueResponse<G>>, &'static str> {
        self.ensure_phase2_open()?;
        if self.registered_outputs.len() >= MAX_ROUND_ITEMS {
            return Err("round output capacity reached (MAX_ROUND_ITEMS)");
        }

        if reissue.inputs.is_empty() {
            return Err("empty KVAC inputs");
        }
        if reissue.public_out_sats != 0 {
            return Err("reissue_credentials_only requires public_out_sats == 0");
        }
        if reissue.out_requests.is_empty() {
            return Err("reissue_credentials_only requires at least one hidden output credential");
        }

        let ctx = self.phase2_context();
        ha_verify_reissue_unlocked(&self.kvac_value_sk, reissue, &ctx)?;

        let nf_set_key = canonical_nullifier_set_key(reissue)?;
        let fp = reissue_outputs_fingerprint(reissue);
        if let Some((cached_fp, cached_resps)) = self.phase2_reissue_cache.get(&nf_set_key) {
            if *cached_fp == fp {
                return Ok(cached_resps.clone());
            } else {
                return Err("double-spend attempt with different reissue outputs on same nullifier set!");
            }
        }

        let mut local_nfs = HashSet::new();
        for inp in &reissue.inputs {
            let nf = inp.nullifier.to_compressed_vec();
            if self.spent_value_nullifiers.contains(&nf) || !local_nfs.insert(nf) {
                return Err("KVAC nullifier already spent!");
            }
        }

        let mut resps = Vec::with_capacity(reissue.out_requests.len());
        for (j, out_req) in reissue.out_requests.iter().enumerate() {
            let out_ctx = crate::kvac::ha_reissue_output_ctx(&ctx, j);
            let resp = ha_issuer_blind_issue_unlocked(rng, &self.kvac_value_sk, out_req, &out_ctx)?;
            resps.push(resp);
        }

        for nf in local_nfs {
            self.spent_value_nullifiers.insert(nf);
        }
        self.phase2_reissue_cache
            .insert(nf_set_key, (fp, resps.clone()));
        Ok(resps)
    }

    /// Build a Phase-3 `RoundProposal` funded by an explicit ASP L1 UTXO (`funding_outpoint`).
    ///
    /// Enforces:
    /// - `self.phase == RoundPhase::CollectingOutputs`,
    /// - `self.registered_inputs.len() >= self.params.min_anon_set`,
    /// - `!self.registered_outputs.is_empty()`,
    /// - `tx_round.vsize() <= MAX_TRUC_V3_PARENT_VBYTES` (`10,000 vB` BIP-431 TRUC v3 parent limit),
    /// - ASP signature over `Proposal/v4` binding `(round_id, attempt_seq, tx_round.compute_txid(),
    ///   vtxo_tree.root_tx.compute_txid(), outputs)`.
    pub fn build_proposal_with_funding<R: RngCore>(
        &mut self,
        rng: &mut R,
        funding_outpoint: OutPoint,
    ) -> Result<RoundProposal, &'static str> {
        if self.phase != RoundPhase::CollectingOutputs {
            return Err("build_proposal requires RoundPhase::CollectingOutputs");
        }
        if self.registered_inputs.len() < self.params.min_anon_set {
            return Err("anonymity set below min_anon_set");
        }
        if self.registered_outputs.is_empty() {
            return Err("cannot build RoundProposal with zero registered outputs");
        }

        let input_cosigner_pks: Vec<Point> =
            self.registered_inputs.iter().map(|inp| inp.cosigner_pk).collect();
        let cosigner_ctx = aggregate_tree_cosigners_with_global(
            self.asp_l1_pk,
            &input_cosigner_pks,
            &self.global_cosign_pubkeys,
        )?;

        let secp = Secp256k1::new();
        let internal_xonly =
            XOnlyPublicKey::from_slice(&cosigner_ctx.agg_xonly).map_err(|_| "bad agg key")?;
        let asp_xonly_pk =
            XOnlyPublicKey::from_slice(&self.asp_l1_xonly).map_err(|_| "bad asp xonly")?;

        let expiry_leaf = ScriptBuilder::new()
            .push_int(self.params.expiry_height as i64)
            .push_opcode(OP_CLTV)
            .push_opcode(OP_DROP)
            .push_x_only_key(&asp_xonly_pk)
            .push_opcode(OP_CHECKSIG)
            .into_script();
        let batch_taproot = TaprootBuilder::new()
            .add_leaf(0, expiry_leaf)
            .map_err(|_| "batch taproot leaf error")?
            .finalize(&secp, internal_xonly)
            .map_err(|_| "batch taproot finalize error")?;
        let batch_tap_tweak =
            Scalar::from_be_bytes_strict(&batch_taproot.tap_tweak().to_byte_array())
                .ok_or("bad batch taproot tweak")?;

        let batch_txout = TxOut {
            value: Amount::from_sat(self.total_registered_output_sat),
            script_pubkey: ScriptBuf::new_p2tr_tweaked(batch_taproot.output_key()),
        };

        let mut round_outputs = Vec::with_capacity(1 + self.registered_inputs.len());
        round_outputs.push(batch_txout.clone());
        for _ in &self.registered_inputs {
            round_outputs.push(TxOut {
                value: Amount::from_sat(P2TR_DUST_SAT),
                script_pubkey: ScriptBuf::new_p2tr(&secp, asp_xonly_pk, None),
            });
        }
        let tx_round = Transaction {
            version: bitcoin::transaction::Version(3),
            lock_time: bitcoin::absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: funding_outpoint,
                script_sig: ScriptBuf::new(),
                sequence: Sequence::MAX,
                witness: Witness::new(),
            }],
            output: round_outputs,
        };
        if estimated_signed_tx_vsize(&tx_round) > MAX_TRUC_V3_PARENT_VBYTES {
            return Err("tx_round exceeds BIP-431 10,000 vB TRUC v3 parent limit");
        }
        let round_txid = tx_round.compute_txid();

        let mut connector_outpoints = HashMap::new();
        for (i, inp) in self.registered_inputs.iter().enumerate() {
            connector_outpoints.insert(inp.vtxo_id, OutPoint::new(round_txid, (i + 1) as u32));
        }

        let vtxo_tree = build_radix4_vtxo_tree(
            OutPoint::new(round_txid, 0),
            batch_txout.clone(),
            batch_txout.script_pubkey.clone(),
            self.asp_l1_pk,
            self.params.vtxo_exit_delta,
            &self.registered_outputs,
        )?;
        let vtxo_tree_root_tx = vtxo_tree.root_tx.clone();
        let root_sighash = vtxo_tree.root_sighash;

        let prop_digest = proposal_digest(
            self.params.round_id,
            self.params.attempt_seq,
            round_txid,
            vtxo_tree_root_tx.compute_txid(),
            &self.registered_outputs,
        );
        let asp_sig = self.receipt_signer.try_sign_digest(rng, &prop_digest)?;
        self.locked_tree_session = None;
        self.signed_tree = None;
        self.phase = RoundPhase::SigningTree;

        Ok(RoundProposal {
            round_id: self.params.round_id,
            attempt_seq: self.params.attempt_seq,
            tx_round,
            vtxo_tree,
            vtxo_tree_root_tx,
            vtxo_tree_root_sighash: root_sighash,
            batch_tap_tweak,
            cosigner_ctx,
            outputs: self.registered_outputs.clone(),
            connector_outpoints,
            asp_sig,
        })
    }

    /// Test-placeholder convenience wrapper delegating to [`Self::build_proposal_with_funding`]
    /// with deterministic placeholder `OutPoint::new(Txid::all_zeros(), 0)`.
    ///
    /// Note: `Txid::all_zeros():0` is strictly a deterministic test placeholder, NOT a spendable
    /// mainnet UTXO; production deployments MUST call [`Self::build_proposal_with_funding`] with a
    /// confirmed ASP funding outpoint.
    pub fn build_proposal<R: RngCore>(&mut self, rng: &mut R) -> Result<RoundProposal, &'static str> {
        self.build_proposal_with_funding(rng, OutPoint::new(Txid::all_zeros(), 0))
    }

    /// Stateful ASP-last Phase-3 MuSig2 nonce revelation across **EVERY** internal node
    /// `0..proposal.vtxo_tree.nodes.len()` (primary defense against nonce-cancellation DoS!).
    ///
    /// Locks ALL registered input-cosigner public nonces for EVERY tree node INSIDE `self` FIRST
    /// (rejecting missing, invalid, or cross-node reused nonces), then samples fresh WAL-protected
    /// hedged ASP nonces for EVERY node via `self.asp_nonce_store.allocate_fresh_hedged(...)` and
    /// guarantees `!raw_r_eff.is_identity()` on EVERY node BEFORE any user computes or publishes
    /// partial signatures! Returns `(asp_pub_nonces, agg_nonces)` indexed by `0..nodes.len()`.
    pub fn lock_user_tree_nonces_and_reveal_asp_nonce<R: RngCore>(
        &mut self,
        rng: &mut R,
        proposal: &RoundProposal,
        user_node_nonces: &[BTreeMap<[u8; 32], MuSig2PubNonce>],
    ) -> Result<(Vec<MuSig2PubNonce>, Vec<MuSig2AggNonce>), (Vec<[u8; 32]>, &'static str)> {
        if self.phase != RoundPhase::SigningTree {
            return Err((
                Vec::new(),
                "lock_user_tree_nonces_and_reveal_asp_nonce called outside SigningTree phase",
            ));
        }
        if proposal.round_id != self.params.round_id
            || proposal.attempt_seq != self.params.attempt_seq
        {
            return Err((Vec::new(), "proposal round_id or attempt_seq mismatch"));
        }
        if self.locked_tree_session.is_some() {
            return Err((
                Vec::new(),
                "Phase-3 tree nonce session already locked for this round attempt",
            ));
        }
        let n_nodes = proposal.vtxo_tree.nodes.len();
        if n_nodes == 0 || user_node_nonces.len() != n_nodes {
            return Err((
                Vec::new(),
                "user_node_nonces length must match proposal.vtxo_tree.nodes.len()",
            ));
        }

        let mut culprit_set: HashSet<[u8; 32]> = HashSet::new();
        let mut seen_user_nonces: HashMap<[u8; 32], HashSet<([u8; 33], [u8; 33])>> = HashMap::new();
        for node_map in user_node_nonces {
            for inp in &self.registered_inputs {
                match node_map.get(&inp.vtxo_id) {
                    None => {
                        culprit_set.insert(inp.vtxo_id);
                    }
                    Some(pn) if pn.validate().is_err() => {
                        culprit_set.insert(inp.vtxo_id);
                    }
                    Some(pn) => {
                        let key = (pn.r1.to_compressed_bytes(), pn.r2.to_compressed_bytes());
                        if !seen_user_nonces
                            .entry(inp.vtxo_id)
                            .or_default()
                            .insert(key)
                        {
                            // Reject cross-node nonce reuse by the same input cosigner!
                            culprit_set.insert(inp.vtxo_id);
                        }
                    }
                }
            }
        }
        if !culprit_set.is_empty() {
            let culprits: Vec<[u8; 32]> = self
                .registered_inputs
                .iter()
                .filter(|inp| culprit_set.contains(&inp.vtxo_id))
                .map(|inp| inp.vtxo_id)
                .collect();
            return Err((
                culprits,
                "missing, invalid, or cross-node reused input-cosigner tree nonce before ASP nonce reveal",
            ));
        }

        let tweaked_ctx = proposal
            .cosigner_ctx
            .apply_tweak(proposal.batch_tap_tweak, true)
            .map_err(|e| (Vec::new(), e))?;
        let q_x = tweaked_ctx.agg_xonly;
        let (mut d_asp_even, _, _, _) =
            normalize_even_y(self.asp_l1_secret).map_err(|e| (Vec::new(), e))?;

        let mut node_sessions = Vec::with_capacity(n_nodes);
        let mut asp_pub_nonces = Vec::with_capacity(n_nodes);
        let mut agg_nonces = Vec::with_capacity(n_nodes);

        for (node_idx, (node, node_map)) in proposal
            .vtxo_tree
            .nodes
            .iter()
            .zip(user_node_nonces.iter())
            .enumerate()
        {
            let mut user_nonces_vec = Vec::with_capacity(self.registered_inputs.len());
            for inp in &self.registered_inputs {
                user_nonces_vec.push(node_map[&inp.vtxo_id]);
            }
            let users_agg = MuSig2PubNonce::aggregate_bip327(&user_nonces_vec);

            loop {
                let (asp_nonce_id, asp_pub) = match self.asp_nonce_store.allocate_fresh_hedged(
                    rng,
                    d_asp_even,
                    self.asp_l1_pk,
                    Some(&q_x),
                    Some(&node.sighash),
                ) {
                    Ok(v) => v,
                    Err(e) => {
                        d_asp_even.zeroize();
                        return Err((Vec::new(), e));
                    }
                };
                let agg_nonce = MuSig2AggNonce {
                    r1: users_agg.r1.add(asp_pub.r1),
                    r2: users_agg.r2.add(asp_pub.r2),
                };
                let (b_coef, _) = musig2_effective_nonce(&agg_nonce, &q_x, &node.sighash);
                let raw_r_eff = agg_nonce.r1.add(agg_nonce.r2.smul(b_coef));
                if !(agg_nonce.r1.is_identity() && agg_nonce.r2.is_identity())
                    && !raw_r_eff.is_identity()
                {
                    node_sessions.push(LockedNodeNonceSession {
                        node_index: node_idx,
                        sighash: node.sighash,
                        user_tree_nonces: node_map.clone(),
                        asp_nonce_id,
                        asp_pub_nonce: asp_pub,
                        agg_nonce,
                    });
                    asp_pub_nonces.push(asp_pub);
                    agg_nonces.push(agg_nonce);
                    break;
                }
                // Degenerate 2^-256 cancellation: abandon `asp_nonce_id` (never reused!) and resample.
            }
        }
        d_asp_even.zeroize();

        self.locked_tree_session = Some(LockedTreeNonceSession {
            proposal_round_id: proposal.round_id,
            proposal_attempt_seq: proposal.attempt_seq,
            nodes: node_sessions,
        });
        Ok((asp_pub_nonces, agg_nonces))
    }

    /// Stateless helper for callers who want an ASP-last nonce without binding coordinator session
    /// state directly; production coordinators MUST prefer
    /// [`Self::lock_user_tree_nonces_and_reveal_asp_nonce`].
    pub fn provide_asp_tree_nonce_after_users<R: RngCore>(
        &self,
        rng: &mut R,
        proposal: &RoundProposal,
        user_tree_nonces: &HashMap<[u8; 32], MuSig2PubNonce>,
    ) -> Result<(MuSig2SecNonce, MuSig2PubNonce, MuSig2AggNonce), (Vec<[u8; 32]>, &'static str)>
    {
        if self.phase != RoundPhase::SigningTree {
            return Err((
                Vec::new(),
                "provide_asp_tree_nonce_after_users called outside SigningTree phase",
            ));
        }
        if proposal.round_id != self.params.round_id
            || proposal.attempt_seq != self.params.attempt_seq
        {
            return Err((Vec::new(), "proposal round_id or attempt_seq mismatch"));
        }

        let mut culprits = Vec::new();
        for inp in &self.registered_inputs {
            match user_tree_nonces.get(&inp.vtxo_id) {
                None => culprits.push(inp.vtxo_id),
                Some(pn) if pn.validate().is_err() => culprits.push(inp.vtxo_id),
                Some(_) => {}
            }
        }
        if !culprits.is_empty() {
            return Err((
                culprits,
                "missing or invalid input-cosigner tree nonce before ASP nonce reveal",
            ));
        }

        let tweaked_ctx = proposal
            .cosigner_ctx
            .apply_tweak(proposal.batch_tap_tweak, true)
            .map_err(|e| (Vec::new(), e))?;
        let q_x = tweaked_ctx.agg_xonly;
        let (mut d_asp_even, _, _, _) =
            normalize_even_y(self.asp_l1_secret).map_err(|e| (Vec::new(), e))?;

        let mut user_nonces_vec = Vec::with_capacity(self.registered_inputs.len());
        for inp in &self.registered_inputs {
            user_nonces_vec.push(user_tree_nonces[&inp.vtxo_id]);
        }
        let users_agg = MuSig2PubNonce::aggregate_bip327(&user_nonces_vec);

        loop {
            let (asp_sec, asp_pub) = MuSig2SecNonce::generate_hedged(
                rng,
                d_asp_even,
                self.asp_l1_pk,
                Some(&q_x),
                Some(&proposal.vtxo_tree_root_sighash),
            );
            let agg_nonce = MuSig2AggNonce {
                r1: users_agg.r1.add(asp_pub.r1),
                r2: users_agg.r2.add(asp_pub.r2),
            };
            let (b_coef, _) =
                musig2_effective_nonce(&agg_nonce, &q_x, &proposal.vtxo_tree_root_sighash);
            let raw_r_eff = agg_nonce.r1.add(agg_nonce.r2.smul(b_coef));
            if !(agg_nonce.r1.is_identity() && agg_nonce.r2.is_identity())
                && !raw_r_eff.is_identity()
            {
                d_asp_even.zeroize();
                return Ok((asp_sec, asp_pub, agg_nonce));
            }
            drop(asp_sec);
        }
    }

    fn sign_blame_abort<R: RngCore>(
        &mut self,
        rng: &mut R,
        culprit_vtxo_ids: Vec<[u8; 32]>,
        reason: &'static str,
    ) -> Phase3Outcome {
        self.phase = RoundPhase::Aborted;
        self.locked_tree_session = None;
        self.signed_tree = None;
        for id in &culprit_vtxo_ids {
            self.banned_vtxos.insert(*id);
        }
        let d = blame_abort_digest(
            self.params.round_id,
            self.params.attempt_seq,
            &culprit_vtxo_ids,
        );
        // Note: if a stateful signer is exhausted, `try_sign_digest` returns Err and we emit
        // an empty signature (strictly rejected by `verify_blame_abort`, zero panics).
        let blame_sig = self
            .receipt_signer
            .try_sign_digest(rng, &d)
            .unwrap_or_default();
        Phase3Outcome::BlameAbort {
            round_id: self.params.round_id,
            attempt_seq: self.params.attempt_seq,
            culprit_vtxo_ids,
            reason,
            blame_sig,
        }
    }

    /// Explicitly abort a Phase-3a tree-signing attempt with ASP-signed [`TreeSigningOutcome::BlameAbort`]
    /// when one or more registered input cosigners stall, submit invalid nonces, or reuse nonces across
    /// tree nodes (e.g., after [`Self::lock_user_tree_nonces_and_reveal_asp_nonce`] returns
    /// `Err((culprits, reason))`).
    ///
    /// Validates `self.phase == RoundPhase::SigningTree`, `!culprit_vtxo_ids.is_empty()`, and EVERY
    /// culprit is a registered Phase-1 input; signs `BlameAbort`, bans all culprits, clears
    /// `locked_tree_session`/`signed_tree`, and transitions `self.phase = RoundPhase::Aborted` so
    /// [`Self::restart_blame_round`] can cleanly launch the blame round.
    pub fn abort_nonce_phase_with_blame<R: RngCore>(
        &mut self,
        rng: &mut R,
        culprit_vtxo_ids: Vec<[u8; 32]>,
        reason: &'static str,
    ) -> Result<TreeSigningOutcome, &'static str> {
        if self.phase != RoundPhase::SigningTree {
            return Err("abort_nonce_phase_with_blame called outside SigningTree phase");
        }
        if culprit_vtxo_ids.is_empty() {
            return Err("abort_nonce_phase_with_blame requires at least one culprit VTXO");
        }
        let registered_set: HashSet<[u8; 32]> =
            self.registered_inputs.iter().map(|inp| inp.vtxo_id).collect();
        let mut seen = HashSet::with_capacity(culprit_vtxo_ids.len());
        let mut deduped = Vec::with_capacity(culprit_vtxo_ids.len());
        for id in culprit_vtxo_ids {
            if !registered_set.contains(&id) {
                return Err("culprit VTXO is not a registered Phase-1 input of this round");
            }
            if seen.insert(id) {
                deduped.push(id);
            }
        }
        Ok(self.sign_tree_blame_abort(rng, deduped, reason))
    }

    fn sign_tree_blame_abort<R: RngCore>(
        &mut self,
        rng: &mut R,
        culprit_vtxo_ids: Vec<[u8; 32]>,
        reason: &'static str,
    ) -> TreeSigningOutcome {
        match self.sign_blame_abort(rng, culprit_vtxo_ids, reason) {
            Phase3Outcome::BlameAbort {
                round_id,
                attempt_seq,
                culprit_vtxo_ids,
                reason,
                blame_sig,
            } => TreeSigningOutcome::BlameAbort {
                round_id,
                attempt_seq,
                culprit_vtxo_ids,
                reason,
                blame_sig,
            },
            _ => unreachable!(),
        }
    }

    /// Step 3a (strict 2-step `SigningTree -> TreeSigned` across EVERY internal radix-4 node):
    /// Verify every user's MuSig2 tree partial signature on EVERY node `0..nodes.len()` against the
    /// **stored locked nonces** and WAL-backed one-shot ASP nonces from
    /// [`Self::lock_user_tree_nonces_and_reveal_asp_nonce`], attach `[sig.as_ref()]` witnesses onto
    /// every `signed_nodes[k].tx.input[0].witness`, transition `SigningTree -> TreeSigned`, and
    /// return the complete verified [`SignedVtxoTree`] so clients verify the signed tree BEFORE
    /// signing connector forfeits!
    pub fn finalize_tree_signing<R: RngCore>(
        &mut self,
        rng: &mut R,
        proposal: &RoundProposal,
        user_node_partials: &[BTreeMap<[u8; 32], Scalar>],
    ) -> TreeSigningOutcome {
        if self.phase != RoundPhase::SigningTree {
            return self.sign_tree_blame_abort(
                rng,
                Vec::new(),
                "finalize_tree_signing called outside SigningTree phase",
            );
        }
        if proposal.round_id != self.params.round_id
            || proposal.attempt_seq != self.params.attempt_seq
        {
            return self.sign_tree_blame_abort(
                rng,
                Vec::new(),
                "proposal round_id or attempt_seq mismatch",
            );
        }
        let Some(session) = self.locked_tree_session.take() else {
            return self.sign_tree_blame_abort(
                rng,
                Vec::new(),
                "finalize_tree_signing called without locked ASP-last nonce session",
            );
        };
        let n_nodes = proposal.vtxo_tree.nodes.len();
        if session.proposal_round_id != proposal.round_id
            || session.proposal_attempt_seq != proposal.attempt_seq
            || n_nodes == 0
            || session.nodes.len() != n_nodes
            || user_node_partials.len() != n_nodes
        {
            return self.sign_tree_blame_abort(
                rng,
                Vec::new(),
                "locked tree nonce session or partial count does not match proposal",
            );
        }
        for (k, (ns, pnode)) in session
            .nodes
            .iter()
            .zip(proposal.vtxo_tree.nodes.iter())
            .enumerate()
        {
            if ns.node_index != k || ns.sighash != pnode.sighash {
                return self.sign_tree_blame_abort(
                    rng,
                    Vec::new(),
                    "locked tree node sighash does not match proposal",
                );
            }
        }

        let mut culprit_set: HashSet<[u8; 32]> = HashSet::new();
        for node_partials in user_node_partials {
            for inp in &self.registered_inputs {
                if !node_partials.contains_key(&inp.vtxo_id) {
                    culprit_set.insert(inp.vtxo_id);
                }
            }
        }
        if !culprit_set.is_empty() {
            let culprits: Vec<[u8; 32]> = self
                .registered_inputs
                .iter()
                .filter(|inp| culprit_set.contains(&inp.vtxo_id))
                .map(|inp| inp.vtxo_id)
                .collect();
            return self.sign_tree_blame_abort(
                rng,
                culprits,
                "missing input-cosigner tree partial signature",
            );
        }

        let Ok(tweaked_ctx) = proposal
            .cosigner_ctx
            .apply_tweak(proposal.batch_tap_tweak, true)
        else {
            return self.sign_tree_blame_abort(rng, Vec::new(), "invalid proposal Taproot key");
        };
        let q_x = tweaked_ctx.agg_xonly;
        let g_eff = tweaked_ctx.effective_key_sign();

        let Some(a_asp) = tweaked_ctx.coeff_for(self.asp_l1_pk) else {
            return self.sign_tree_blame_abort(
                rng,
                Vec::new(),
                "ASP key missing from cosigner context",
            );
        };

        // Pass 1: Verify EVERY user partial signature across ALL internal nodes BEFORE consuming
        // any ASP WAL nonce, collecting all culprits deterministically.
        struct PreparedNode {
            b_coef: Scalar,
            r_x: [u8; 32],
            b_r: Parity,
            e: Scalar,
            user_s_sum: Scalar,
        }
        let mut prepared = Vec::with_capacity(n_nodes);

        for (ns, node_partials) in session.nodes.iter().zip(user_node_partials.iter()) {
            let (b_coef, r_eff) = musig2_effective_nonce(&ns.agg_nonce, &q_x, &ns.sighash);
            let raw_r_eff = ns.agg_nonce.r1.add(ns.agg_nonce.r2.smul(b_coef));
            if raw_r_eff.is_identity() {
                return self.sign_tree_blame_abort(
                    rng,
                    Vec::new(),
                    "locked ASP-last nonce session unexpectedly cancelled",
                );
            }
            let Some((r_x, r_even)) = r_eff.to_xonly_with_parity() else {
                return self.sign_tree_blame_abort(
                    rng,
                    Vec::new(),
                    "degenerate effective MuSig2 nonce xonly",
                );
            };
            let b_r = Parity::from_is_even(r_even);
            let e = bip340_challenge(&r_x, &q_x, &ns.sighash);

            let mut user_s_sum = Scalar::ZERO;
            for inp in &self.registered_inputs {
                let s_i = node_partials[&inp.vtxo_id];
                let pn_i = ns.user_tree_nonces[&inp.vtxo_id];
                let r_i_eff = pn_i.r1.add(pn_i.r2.smul(b_coef));
                let Some(a_i) = tweaked_ctx.coeff_for(inp.cosigner_pk) else {
                    culprit_set.insert(inp.vtxo_id);
                    continue;
                };
                let lhs = Point::GENERATOR.smul(s_i);
                let rhs = b_r
                    .apply_point(r_i_eff)
                    .add(inp.cosigner_pk.smul(e.mul(g_eff.mul(a_i))));
                if lhs != rhs {
                    culprit_set.insert(inp.vtxo_id);
                } else {
                    user_s_sum = user_s_sum.add(s_i);
                }
            }
            prepared.push(PreparedNode {
                b_coef,
                r_x,
                b_r,
                e,
                user_s_sum,
            });
        }
        if !culprit_set.is_empty() {
            let culprits: Vec<[u8; 32]> = self
                .registered_inputs
                .iter()
                .filter(|inp| culprit_set.contains(&inp.vtxo_id))
                .map(|inp| inp.vtxo_id)
                .collect();
            return self.sign_tree_blame_abort(
                rng,
                culprits,
                "invalid input-cosigner tree partial signature",
            );
        }

        // Pass 2: Consume each node's WAL-tracked ASP nonce, aggregate final BIP-340 signature,
        // verify with `libsecp256k1`, attach witness onto `signed_nodes[k].tx.input[0].witness`,
        // and verify BIP-431 `<= 1,000 vB` signed child size!
        let Ok((mut d_asp_even, _, _, _)) = normalize_even_y(self.asp_l1_secret) else {
            return self.sign_tree_blame_abort(rng, Vec::new(), "invalid ASP signing secret");
        };

        let mut node_sigs = Vec::with_capacity(n_nodes);
        let mut signed_nodes = Vec::with_capacity(n_nodes);

        for (k, (ns, prep)) in session.nodes.iter().zip(prepared.iter()).enumerate() {
            let Ok(mut asp_k_eff) =
                self.asp_nonce_store
                    .consume_once(ns.asp_nonce_id, ns.sighash, prep.b_coef)
            else {
                d_asp_even.zeroize();
                return self.sign_tree_blame_abort(
                    rng,
                    Vec::new(),
                    "ASP tree nonce already consumed or missing from WAL",
                );
            };
            let asp_partial = prep
                .b_r
                .apply_scalar(asp_k_eff)
                .add(prep.e.mul(g_eff.mul(a_asp).mul(d_asp_even)));
            asp_k_eff.zeroize();

            let s_total = asp_partial
                .add(prep.user_s_sum)
                .add(prep.e.mul(tweaked_ctx.effective_tweak()));
            let mut sig_bytes = [0u8; 64];
            sig_bytes[0..32].copy_from_slice(&prep.r_x);
            sig_bytes[32..64].copy_from_slice(&s_total.to_be_bytes());
            let Ok(node_sig) = schnorr::Signature::from_slice(&sig_bytes) else {
                d_asp_even.zeroize();
                return self.sign_tree_blame_abort(
                    rng,
                    Vec::new(),
                    "invalid aggregated tree node signature bytes",
                );
            };
            if !verify_bip340_with_libsecp256k1(&q_x, &ns.sighash, &node_sig) {
                d_asp_even.zeroize();
                return self.sign_tree_blame_abort(
                    rng,
                    Vec::new(),
                    "aggregated MuSig2 tree node signature failed BIP-340 verification",
                );
            }

            let mut signed_node = proposal.vtxo_tree.nodes[k].clone();
            signed_node.tx.input[0].witness = Witness::from_slice(&[node_sig.as_ref()]);
            if signed_node.tx.vsize() > MAX_TRUC_V3_CHILD_VBYTES {
                d_asp_even.zeroize();
                return self.sign_tree_blame_abort(
                    rng,
                    Vec::new(),
                    "signed radix-4 tree node exceeds BIP-431 1,000 vB TRUC child limit",
                );
            }
            node_sigs.push(node_sig);
            signed_nodes.push(signed_node);
        }
        d_asp_even.zeroize();

        let signed = SignedVtxoTree {
            round_id: proposal.round_id,
            attempt_seq: proposal.attempt_seq,
            vtxo_tree_root_sig: node_sigs[0],
            vtxo_tree_root_xonly: q_x,
            vtxo_tree_root_sighash: proposal.vtxo_tree.nodes[0].sighash,
            node_sigs,
            signed_nodes,
        };
        self.signed_tree = Some(signed.clone());
        self.phase = RoundPhase::TreeSigned;
        TreeSigningOutcome::TreeSigned(signed)
    }

    /// Step 3b (ONLY callable in [`RoundPhase::TreeSigned`]):
    /// Collect and verify 100% of connector forfeits via [`InteractiveConnectorForfeitGate`]
    /// (delegating to `ark_shield_verified_core::connector_gate::ConnectorForfeitGateCore`) using
    /// each input's parameterized `input_exit_delta`, then transition `TreeSigned -> Finalized`
    /// and surface explicit `unredeemed_dust_burn_sat`!
    pub fn submit_forfeits_and_broadcast<R: RngCore>(
        &mut self,
        rng: &mut R,
        proposal: &RoundProposal,
        user_forfeit_sigs: &HashMap<[u8; 32], (Transaction, schnorr::Signature)>,
    ) -> Phase3Outcome {
        if self.phase != RoundPhase::TreeSigned {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "submit_forfeits_and_broadcast called outside TreeSigned phase",
            );
        }
        if proposal.round_id != self.params.round_id
            || proposal.attempt_seq != self.params.attempt_seq
        {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "proposal round_id or attempt_seq mismatch",
            );
        }
        let Some(signed_tree) = self.signed_tree.clone() else {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "missing signed VTXO tree in TreeSigned phase",
            );
        };
        if signed_tree.round_id != proposal.round_id
            || signed_tree.attempt_seq != proposal.attempt_seq
            || signed_tree.vtxo_tree_root_sighash != proposal.vtxo_tree_root_sighash
            || signed_tree.node_sigs.len() != proposal.vtxo_tree.nodes.len()
            || signed_tree.signed_nodes.len() != proposal.vtxo_tree.nodes.len()
        {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "signed VTXO tree does not match proposal",
            );
        }
        let Ok(asp_xonly_pk) = XOnlyPublicKey::from_slice(&self.asp_l1_xonly) else {
            return self.sign_blame_abort(rng, Vec::new(), "invalid ASP xonly key");
        };

        let reg_ids: Vec<[u8; 32]> = self.registered_inputs.iter().map(|i| i.vtxo_id).collect();
        let conn_root = OutPoint::new(proposal.tx_round.compute_txid(), 1);
        let Ok(mut gate) =
            InteractiveConnectorForfeitGate::new(self.params.round_id, conn_root, reg_ids)
        else {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "cannot initialize InteractiveConnectorForfeitGate for empty/duplicate inputs",
            );
        };

        let mut signed_forfeits = Vec::with_capacity(self.registered_inputs.len());
        for inp in &self.registered_inputs {
            match user_forfeit_sigs.get(&inp.vtxo_id) {
                None => {}
                Some((ff_tx, ff_sig)) => {
                    let Some(&expected_conn) = proposal.connector_outpoints.get(&inp.vtxo_id) else {
                        let _ = gate.submit_forfeit(inp.vtxo_id, [0u8; 32], false);
                        continue;
                    };
                    let Ok((vtxo_txout, _, _, expected_vtxo_q_x)) = pubkey_vtxo_txout_checked(
                        inp.owner_pk,
                        self.asp_l1_pk,
                        inp.input_exit_delta,
                        inp.amount_sat,
                    ) else {
                        let _ = gate.submit_forfeit(inp.vtxo_id, [0u8; 32], false);
                        continue;
                    };
                    let (expected_ff_tx, sh) = build_connector_forfeit_tx(
                        inp.prev_outpoint,
                        inp.amount_sat,
                        vtxo_txout.script_pubkey,
                        expected_conn,
                        asp_xonly_pk,
                    );
                    let valid_structure = ff_tx.version == expected_ff_tx.version
                        && ff_tx.lock_time == expected_ff_tx.lock_time
                        && ff_tx.input.len() == 2
                        && ff_tx.input[0].previous_output == inp.prev_outpoint
                        && ff_tx.input[1].previous_output == expected_conn
                        && ff_tx.input[0].sequence == expected_ff_tx.input[0].sequence
                        && ff_tx.input[1].sequence == expected_ff_tx.input[1].sequence
                        && ff_tx.input[0].script_sig.is_empty()
                        && ff_tx.input[1].script_sig.is_empty()
                        && ff_tx.output == expected_ff_tx.output;
                    let sig_valid = valid_structure
                        && verify_bip340_with_libsecp256k1(&expected_vtxo_q_x, &sh, ff_sig);
                    let ff_txid = expected_ff_tx.compute_txid().to_byte_array();
                    if gate.submit_forfeit(inp.vtxo_id, ff_txid, sig_valid).is_ok() {
                        signed_forfeits.push((inp.vtxo_id, expected_ff_tx, *ff_sig));
                    }
                }
            }
        }

        match gate.finalize_pre_broadcast() {
            ConnectorGateOutcome::BroadcastAuthorized { .. } => {
                self.phase = RoundPhase::Finalized;
                let unredeemed_dust_burn_sat = self
                    .total_net_input_sat
                    .saturating_sub(self.total_registered_output_sat);
                Phase3Outcome::BroadcastReady {
                    tx_round: proposal.tx_round.clone(),
                    vtxo_tree_root_sig: signed_tree.vtxo_tree_root_sig,
                    vtxo_tree_root_xonly: signed_tree.vtxo_tree_root_xonly,
                    signed_forfeits,
                    unredeemed_dust_burn_sat,
                }
            }
            ConnectorGateOutcome::PreBroadcastBlameAbort {
                culprit_vtxo_ids, ..
            } => self.sign_blame_abort(
                rng,
                culprit_vtxo_ids,
                "missing or invalid connector forfeit signature",
            ),
        }
    }

    /// Honest full Blinded-Round blame restart (`RoundPhase::Aborted` -> fresh attempt):
    /// - Requires `self.phase == RoundPhase::Aborted`, `!culprit_vtxo_ids.is_empty()`, and
    ///   `self.params.attempt_seq < MAX_BLAME_ROUNDS`,
    /// - Bans all `culprit_vtxo_ids`,
    /// - Checks surviving honest inputs `>= params.min_anon_set` (aborts instead of shrinking
    ///   anonymity set below threshold!),
    /// - Rotates `kvac_value_sk` & increments `attempt_seq`, signing fresh `RoundParams/v6`
    ///   BEFORE mutating round state,
    /// - Records all prior Phase-2 `output_pubkey`s in `prior_attempt_output_pks` (rejecting any
    ///   reused `output_pubkey` on the retry!),
    /// - Wipes Phase-1/Phase-2/Phase-3 attempt state and resets `phase = CollectingInputs`!
    pub fn restart_blame_round<R: RngCore>(
        &mut self,
        rng: &mut R,
        culprit_vtxo_ids: &[[u8; 32]],
    ) -> Result<RoundParams<G>, &'static str> {
        if self.phase != RoundPhase::Aborted {
            return Err("restart_blame_round requires RoundPhase::Aborted");
        }
        if culprit_vtxo_ids.is_empty() {
            return Err("restart_blame_round requires at least one culprit VTXO");
        }
        if self.params.attempt_seq >= MAX_BLAME_ROUNDS {
            return Err("MAX_BLAME_ROUNDS exceeded; abort round instead of restarting");
        }
        let mut next_banned = self.banned_vtxos.clone();
        for id in culprit_vtxo_ids {
            next_banned.insert(*id);
        }
        let surviving = self
            .registered_inputs
            .iter()
            .filter(|inp| !next_banned.contains(&inp.vtxo_id))
            .count();
        if surviving < self.params.min_anon_set {
            return Err(
                "surviving honest inputs below min_anon_set after banning culprits; abort round instead of restarting",
            );
        }

        let next_attempt_seq = self
            .params
            .attempt_seq
            .checked_add(1)
            .ok_or("RoundParams attempt_seq overflow")?;
        let new_kvac_value_sk = HaIssuerSecretKey::<G>::random(rng);
        let new_kvac_params = new_kvac_value_sk.public_params(&self.gens);

        let mut new_params = RoundParams {
            round_id: self.params.round_id,
            attempt_seq: next_attempt_seq,
            epoch: self.params.epoch,
            antidos_epoch: self.params.antidos_epoch,
            fee_per_input_sat: self.params.fee_per_input_sat,
            ppm_per_1000_blocks: self.params.ppm_per_1000_blocks,
            expiry_height: self.params.expiry_height,
            vtxo_exit_delta: self.params.vtxo_exit_delta,
            wakeup_prefix_bits: self.params.wakeup_prefix_bits,
            min_anon_set: self.params.min_anon_set,
            lock_mode: self.params.lock_mode,
            kvac_params: new_kvac_params,
            antidos_kvac_params: self.params.antidos_kvac_params,
            signer_scheme: self.receipt_signer.scheme_id(),
            asp_receipt_pk: self.receipt_signer.public_key_bytes(),
            asp_sig: Vec::new(),
        };
        let digest = new_params.digest();
        new_params.asp_sig = self.receipt_signer.try_sign_digest(rng, &digest)?;

        // Record every prior Phase-2 output_pubkey and ephemeral_pk (and negations) so retries reject reuse!
        for o in &self.registered_outputs {
            self.prior_attempt_output_pks
                .insert(o.output_pubkey.to_compressed_bytes());
            self.prior_attempt_output_pks
                .insert(o.output_pubkey.neg().to_compressed_bytes());
            self.prior_attempt_ephemeral_pks
                .insert(o.ephemeral_pk.to_compressed_bytes());
            self.prior_attempt_ephemeral_pks
                .insert(o.ephemeral_pk.neg().to_compressed_bytes());
        }

        self.banned_vtxos = next_banned;
        self.kvac_value_sk = new_kvac_value_sk;
        self.params = new_params;
        self.registered_inputs.clear();
        self.spent_value_nullifiers.clear();
        self.phase2_receipts.clear();
        self.phase2_reissue_cache.clear();
        self.registered_outputs.clear();
        self.total_net_input_sat = 0;
        self.total_registered_output_sat = 0;
        self.locked_tree_session = None;
        self.signed_tree = None;
        self.phase = RoundPhase::CollectingInputs;
        Ok(self.params.clone())
    }

    /// Single-node convenience combined Phase-3 driver calling the strict 2-step tree verification
    /// followed by [`Self::submit_forfeits_and_broadcast`].
    ///
    /// Production and multi-level radix-4 (`nodes.len() > 1`) deployments MUST run the explicit
    /// 2-step sequence `lock_user_tree_nonces_and_reveal_asp_nonce` -> `finalize_tree_signing`
    /// (returning `SignedVtxoTree` to clients!) -> `submit_forfeits_and_broadcast` so every
    /// internal node is signed and clients ALWAYS verify the signed tree BEFORE signing forfeits!
    pub fn finalize_or_blame<R: RngCore>(
        &mut self,
        rng: &mut R,
        proposal: &RoundProposal,
        asp_tree_nonce: MuSig2SecNonce,
        user_tree_nonces: &HashMap<[u8; 32], MuSig2PubNonce>,
        user_tree_partials: &HashMap<[u8; 32], Scalar>,
        user_forfeit_sigs: &HashMap<[u8; 32], (Transaction, schnorr::Signature)>,
    ) -> Phase3Outcome {
        if self.phase != RoundPhase::SigningTree {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "finalize_or_blame called outside SigningTree phase",
            );
        }
        if proposal.round_id != self.params.round_id
            || proposal.attempt_seq != self.params.attempt_seq
        {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "proposal round_id or attempt_seq mismatch",
            );
        }
        if proposal.vtxo_tree.nodes.len() != 1 {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "multi-node radix-4 VTXO tree requires lock_user_tree_nonces_and_reveal_asp_nonce + finalize_tree_signing",
            );
        }

        let mut culprits = Vec::new();
        for inp in &self.registered_inputs {
            match user_tree_nonces.get(&inp.vtxo_id) {
                None => culprits.push(inp.vtxo_id),
                Some(pn) => {
                    if pn.validate().is_err() || !user_tree_partials.contains_key(&inp.vtxo_id) {
                        culprits.push(inp.vtxo_id);
                    }
                }
            }
        }
        if !culprits.is_empty() {
            return self.sign_blame_abort(
                rng,
                culprits,
                "missing or invalid input-cosigner tree nonce/partial signature",
            );
        }

        let asp_pub_nonce = MuSig2PubNonce {
            r1: Point::GENERATOR.smul(asp_tree_nonce.k1),
            r2: Point::GENERATOR.smul(asp_tree_nonce.k2),
        };
        let mut all_nonces = Vec::with_capacity(1 + self.registered_inputs.len());
        all_nonces.push(asp_pub_nonce);
        for inp in &self.registered_inputs {
            all_nonces.push(user_tree_nonces[&inp.vtxo_id]);
        }
        let agg_nonce = MuSig2PubNonce::aggregate_bip327(&all_nonces);

        let Ok(tweaked_ctx) = proposal
            .cosigner_ctx
            .apply_tweak(proposal.batch_tap_tweak, true)
        else {
            return self.sign_blame_abort(rng, Vec::new(), "invalid proposal Taproot key");
        };
        let q_x = tweaked_ctx.agg_xonly;
        let (b_coef, r_eff) =
            musig2_effective_nonce(&agg_nonce, &q_x, &proposal.vtxo_tree_root_sighash);
        let raw_r_eff = agg_nonce.r1.add(agg_nonce.r2.smul(b_coef));
        let Some((r_x, r_even)) = r_eff.to_xonly_with_parity() else {
            return self.sign_blame_abort(rng, Vec::new(), "degenerate effective MuSig2 nonce xonly");
        };
        let b_r = Parity::from_is_even(r_even);
        let e = bip340_challenge(&r_x, &q_x, &proposal.vtxo_tree_root_sighash);
        let g_eff = tweaked_ctx.effective_key_sign();

        let Some(a_asp) = tweaked_ctx.coeff_for(self.asp_l1_pk) else {
            return self.sign_blame_abort(rng, Vec::new(), "ASP key missing from cosigner context");
        };
        let Ok((mut d_asp_even, _, _, _)) = normalize_even_y(self.asp_l1_secret) else {
            return self.sign_blame_abort(rng, Vec::new(), "invalid ASP signing secret");
        };
        let mut asp_k_eff = asp_tree_nonce.consume_effective(b_coef);
        let mut s_total = {
            let partial = b_r
                .apply_scalar(asp_k_eff)
                .add(e.mul(g_eff.mul(a_asp).mul(d_asp_even)));
            d_asp_even.zeroize();
            partial
        };
        asp_k_eff.zeroize();

        for inp in &self.registered_inputs {
            let s_i = user_tree_partials[&inp.vtxo_id];
            let pn_i = user_tree_nonces[&inp.vtxo_id];
            let r_i_eff = pn_i.r1.add(pn_i.r2.smul(b_coef));
            let Some(a_i) = tweaked_ctx.coeff_for(inp.cosigner_pk) else {
                culprits.push(inp.vtxo_id);
                continue;
            };
            let lhs = Point::GENERATOR.smul(s_i);
            let rhs = b_r
                .apply_point(r_i_eff)
                .add(inp.cosigner_pk.smul(e.mul(g_eff.mul(a_i))));
            if lhs != rhs {
                culprits.push(inp.vtxo_id);
            } else {
                s_total = s_total.add(s_i);
            }
        }
        if !culprits.is_empty() {
            return self.sign_blame_abort(
                rng,
                culprits,
                "invalid input-cosigner tree partial signature",
            );
        }
        if (agg_nonce.r1.is_identity() && agg_nonce.r2.is_identity()) || raw_r_eff.is_identity() {
            return Phase3Outcome::NonceCancellationRetry {
                round_id: self.params.round_id,
                attempt_seq: self.params.attempt_seq,
                reason: "MuSig2 aggregated nonce cancelled despite valid individual partials; retry with fresh nonces under ASP-last nonce revelation (no VTXO banned)",
            };
        }
        s_total = s_total.add(e.mul(tweaked_ctx.effective_tweak()));
        let mut root_sig_bytes = [0u8; 64];
        root_sig_bytes[0..32].copy_from_slice(&r_x);
        root_sig_bytes[32..64].copy_from_slice(&s_total.to_be_bytes());
        let Ok(vtxo_tree_root_sig) = schnorr::Signature::from_slice(&root_sig_bytes) else {
            return self.sign_blame_abort(rng, Vec::new(), "invalid aggregated root signature bytes");
        };
        if !verify_bip340_with_libsecp256k1(&q_x, &proposal.vtxo_tree_root_sighash, &vtxo_tree_root_sig) {
            return self.sign_blame_abort(
                rng,
                Vec::new(),
                "aggregated MuSig2 root signature failed BIP-340 verification",
            );
        }

        // Transition strictly through `RoundPhase::TreeSigned` and delegate forfeits to
        // `submit_forfeits_and_broadcast` (which runs `InteractiveConnectorForfeitGate`!).
        let mut signed_root = proposal.vtxo_tree.nodes[0].clone();
        signed_root.tx.input[0].witness = Witness::from_slice(&[vtxo_tree_root_sig.as_ref()]);
        self.signed_tree = Some(SignedVtxoTree {
            round_id: proposal.round_id,
            attempt_seq: proposal.attempt_seq,
            vtxo_tree_root_sig,
            vtxo_tree_root_xonly: q_x,
            vtxo_tree_root_sighash: proposal.vtxo_tree_root_sighash,
            node_sigs: vec![vtxo_tree_root_sig],
            signed_nodes: vec![signed_root],
        });
        self.phase = RoundPhase::TreeSigned;

        self.submit_forfeits_and_broadcast(rng, proposal, user_forfeit_sigs)
    }
}

/// Client BIP-327 2-nonce MuSig2 partial signature for internal tree node `node_index` (strictly
/// consumes single-use nonce pair, validates `node.tx`, recomputes `proposal.cosigner_ctx` and
/// exact BIP-341 Taproot keypath sighash, and rejects identity effective nonces!).
pub fn client_sign_tree_node_partial(
    nonce_store: &mut CrashSafeNonceStore,
    nonce_id: u64,
    cosigner_secret: Scalar,
    cosigner_pk: Point,
    proposal: &RoundProposal,
    node_index: usize,
    agg_nonce: &MuSig2AggNonce,
) -> Result<Scalar, &'static str> {
    let node = proposal
        .vtxo_tree
        .nodes
        .get(node_index)
        .ok_or("node_index out of range for proposal.vtxo_tree.nodes")?;
    if node.tx.version != bitcoin::transaction::Version(3)
        || node.tx.lock_time != bitcoin::absolute::LockTime::ZERO
        || node.tx.input.len() != 1
        || node.tx.input[0].sequence != Sequence::MAX
        || !node.tx.input[0].script_sig.is_empty()
        || node.tx.output.is_empty()
    {
        return Err("radix-4 tree node transaction failed client structural validation");
    }
    let recomputed_ctx = verify_untweaked_cosigner_ctx(&proposal.cosigner_ctx)?;
    let mut sh_cache = SighashCache::new(&node.tx);
    let recomputed_sighash = sh_cache
        .taproot_key_spend_signature_hash(
            0,
            &Prevouts::All(&[node.prev_txout.clone()]),
            TapSighashType::Default,
        )
        .map_err(|_| "failed to recompute radix-4 node BIP-341 sighash")?
        .to_byte_array();
    if recomputed_sighash != node.sighash {
        return Err("tree node sighash does not match BIP-341 recomputation");
    }

    let tweaked_ctx = recomputed_ctx.apply_tweak(proposal.batch_tap_tweak, true)?;
    let q_x = tweaked_ctx.agg_xonly;
    let a_i = tweaked_ctx
        .coeff_for(cosigner_pk)
        .ok_or("client cosigner missing from proposal!")?;
    let (b_coef, r_eff) = musig2_effective_nonce(agg_nonce, &q_x, &recomputed_sighash);
    let raw_r_eff = agg_nonce.r1.add(agg_nonce.r2.smul(b_coef));
    if (agg_nonce.r1.is_identity() && agg_nonce.r2.is_identity()) || raw_r_eff.is_identity() {
        return Err("degenerate or cancelled effective MuSig2 nonce");
    }
    let (r_x, r_even) = r_eff.to_xonly_with_parity().ok_or("degenerate R_eff")?;
    let mut k_eff = nonce_store.consume_once(nonce_id, recomputed_sighash, b_coef)?;
    let b_r = Parity::from_is_even(r_even);
    let e = bip340_challenge(&r_x, &q_x, &recomputed_sighash);
    let g_eff = tweaked_ctx.effective_key_sign();
    let partial = b_r
        .apply_scalar(k_eff)
        .add(e.mul(g_eff.mul(a_i).mul(cosigner_secret)));
    k_eff.zeroize();
    Ok(partial)
}

/// Client BIP-327 2-nonce MuSig2 partial signatures across **EVERY** internal node
/// `0..proposal.vtxo_tree.nodes.len()`, consuming one distinct single-use nonce per node.
pub fn client_sign_tree_partials(
    nonce_store: &mut CrashSafeNonceStore,
    nonce_ids: &[u64],
    cosigner_secret: Scalar,
    cosigner_pk: Point,
    proposal: &RoundProposal,
    agg_nonces: &[MuSig2AggNonce],
) -> Result<Vec<Scalar>, &'static str> {
    let n_nodes = proposal.vtxo_tree.nodes.len();
    if n_nodes == 0 || nonce_ids.len() != n_nodes || agg_nonces.len() != n_nodes {
        return Err("nonce_ids and agg_nonces lengths must match proposal.vtxo_tree.nodes.len()");
    }
    let mut partials = Vec::with_capacity(n_nodes);
    for k in 0..n_nodes {
        partials.push(client_sign_tree_node_partial(
            nonce_store,
            nonce_ids[k],
            cosigner_secret,
            cosigner_pk,
            proposal,
            k,
            &agg_nonces[k],
        )?);
    }
    Ok(partials)
}

/// Client BIP-327 2-nonce MuSig2 tree partial signature for root node `0` (delegating to
/// [`client_sign_tree_node_partial`]).
pub fn client_sign_tree_partial(
    nonce_store: &mut CrashSafeNonceStore,
    nonce_id: u64,
    cosigner_secret: Scalar,
    cosigner_pk: Point,
    proposal: &RoundProposal,
    agg_nonce: &MuSig2AggNonce,
) -> Result<Scalar, &'static str> {
    client_sign_tree_node_partial(
        nonce_store,
        nonce_id,
        cosigner_secret,
        cosigner_pk,
        proposal,
        0,
        agg_nonce,
    )
}

/// Full client-side verification of a Phase-3 `RoundProposal` and its complete [`SignedVtxoTree`]
/// BEFORE releasing connector forfeit signatures!
///
/// Independently verifies:
/// 1. ASP signature on `Proposal/v4` (`proposal.digest()`).
/// 2. Exact BIP-327 recomputation of `proposal.cosigner_ctx` (`gacc == 1`, `tacc == 0`, ASP present,
///    and optional `expected_cosigner_pk` present) AND exact BIP-341 recomputation of
///    `proposal.batch_tap_tweak` against the canonical 1-leaf expiry Tapscript
///    `<expected_expiry_height> OP_CLTV OP_DROP <asp_l1_xonly> OP_CHECKSIG`.
/// 3. `tx_round` TRUC v3 version, `lock_time == 0`, estimated signed `vsize <= 10,000 vB`,
///    `output[0]` Taproot scriptPubKey == `q_x` with exact sum of `proposal.outputs`, AND every
///    `proposal.connector_outpoints` entry anchored to distinct `vout >= 1` P2TR `330 sat` ASP
///    outputs on `tx_round`.
/// 4. Exact binding of `proposal.vtxo_tree.root_tx`, `proposal.vtxo_tree_root_tx`, and
///    `root_sighash` to verified `nodes[0]`, plus exact radix-4 tree topology from `tx_round:0`
///    down to every leaf matching `proposal.outputs` and `pubkey_vtxo_txout_checked`.
/// 5. Every internal node `k` has version 3, `lock_time == 0`, `sequence == Sequence::MAX`,
///    empty `script_sig`, trailing `0 sat` P2A anchor, `fee == 0 sat`, non-anchor outputs
///    `>= 330 sat` (`dust_outputs <= 1`), signed `vsize() <= 1,000 vB`, attached 64-byte Schnorr
///    witness, matching recomputed BIP-341 sighash, and valid `libsecp256k1` signature!
#[allow(clippy::too_many_arguments)]
pub fn verify_proposal_and_signed_tree<S: ReceiptSigner>(
    asp_receipt_pk: &[u8],
    asp_l1_pk: Point,
    vtxo_exit_delta: u16,
    expected_expiry_height: u32,
    expected_cosigner_pk: Option<Point>,
    proposal: &RoundProposal,
    signed_tree: &SignedVtxoTree,
) -> Result<(), &'static str> {
    if vtxo_exit_delta == 0 {
        return Err("vtxo_exit_delta must be non-zero");
    }
    if expected_expiry_height == 0
        || expected_expiry_height >= crate::ptlc::BITCOIN_LOCKTIME_HEIGHT_LIMIT
    {
        return Err("expected_expiry_height must be a valid block height in 1..500_000_000");
    }
    if proposal.round_id != signed_tree.round_id || proposal.attempt_seq != signed_tree.attempt_seq {
        return Err("SignedVtxoTree round_id or attempt_seq mismatch against proposal");
    }
    if !S::verify_digest(asp_receipt_pk, &proposal.digest(), &proposal.asp_sig) {
        return Err("invalid ASP Proposal/v4 signature");
    }
    if proposal.outputs.is_empty() {
        return Err("proposal contains zero outputs");
    }
    if proposal.tx_round.version != bitcoin::transaction::Version(3) {
        return Err("tx_round is not TRUC v3");
    }
    if proposal.tx_round.lock_time != bitcoin::absolute::LockTime::ZERO {
        return Err("tx_round lock_time must be zero");
    }
    if estimated_signed_tx_vsize(&proposal.tx_round) > MAX_TRUC_V3_PARENT_VBYTES {
        return Err("tx_round exceeds BIP-431 10,000 vB TRUC parent limit");
    }
    if proposal.tx_round.output.is_empty() {
        return Err("tx_round has no batch output");
    }

    let recomputed_cosigner_ctx = verify_untweaked_cosigner_ctx(&proposal.cosigner_ctx)?;
    if recomputed_cosigner_ctx.coeff_for(asp_l1_pk).is_none() {
        return Err("ASP key missing from proposal cosigner context");
    }
    if let Some(pk) = expected_cosigner_pk {
        if recomputed_cosigner_ctx.coeff_for(pk).is_none() {
            return Err("expected client cosigner key missing from proposal cosigner context");
        }
    }

    let secp = Secp256k1::new();
    let internal_xonly = XOnlyPublicKey::from_slice(&recomputed_cosigner_ctx.agg_xonly)
        .map_err(|_| "bad agg key")?;
    let (asp_l1_xonly, _) = asp_l1_pk
        .to_xonly_with_parity()
        .ok_or("invalid ASP L1 public key")?;
    let asp_xonly_pk = XOnlyPublicKey::from_slice(&asp_l1_xonly).map_err(|_| "bad asp xonly")?;
    let expiry_leaf = ScriptBuilder::new()
        .push_int(expected_expiry_height as i64)
        .push_opcode(OP_CLTV)
        .push_opcode(OP_DROP)
        .push_x_only_key(&asp_xonly_pk)
        .push_opcode(OP_CHECKSIG)
        .into_script();
    let batch_taproot = TaprootBuilder::new()
        .add_leaf(0, expiry_leaf)
        .map_err(|_| "batch taproot leaf error")?
        .finalize(&secp, internal_xonly)
        .map_err(|_| "batch taproot finalize error")?;
    let recomputed_tweak =
        Scalar::from_be_bytes_strict(&batch_taproot.tap_tweak().to_byte_array())
            .ok_or("bad batch taproot tweak")?;
    if recomputed_tweak != proposal.batch_tap_tweak {
        return Err("proposal batch_tap_tweak does not match canonical expiry Tapscript");
    }

    let tweaked_ctx = recomputed_cosigner_ctx.apply_tweak(recomputed_tweak, true)?;
    let q_x = tweaked_ctx.agg_xonly;
    if signed_tree.vtxo_tree_root_xonly != q_x {
        return Err("SignedVtxoTree root xonly key mismatch");
    }
    let mut expected_batch_spk = [0u8; 34];
    expected_batch_spk[0] = 0x51;
    expected_batch_spk[1] = 0x20;
    expected_batch_spk[2..34].copy_from_slice(&q_x);
    let batch_txout = &proposal.tx_round.output[0];
    if batch_txout.script_pubkey.as_bytes() != expected_batch_spk {
        return Err("tx_round.output[0] scriptPubKey does not match tweaked cosigner key");
    }

    let expected_total_sat = proposal
        .outputs
        .iter()
        .try_fold(0u64, |acc, o| {
            if o.amount_sat < P2TR_DUST_SAT {
                return None;
            }
            acc.checked_add(o.amount_sat)
        })
        .ok_or("proposal output below dust or satoshi overflow")?;
    if batch_txout.value.to_sat() != expected_total_sat {
        return Err("tx_round batch output value does not match sum of proposal.outputs");
    }

    let round_txid = proposal.tx_round.compute_txid();
    if proposal.connector_outpoints.is_empty() {
        return Err("proposal contains zero connector outpoints");
    }
    let expected_conn_txout = TxOut {
        value: Amount::from_sat(P2TR_DUST_SAT),
        script_pubkey: ScriptBuf::new_p2tr(&secp, asp_xonly_pk, None),
    };
    let mut seen_conn_vouts = BTreeSet::<u32>::new();
    for (_vid, &conn_op) in &proposal.connector_outpoints {
        if conn_op.txid != round_txid {
            return Err("proposal connector outpoint is not anchored to tx_round");
        }
        if conn_op.vout < 1 || (conn_op.vout as usize) >= proposal.tx_round.output.len() {
            return Err("proposal connector outpoint vout out of range for tx_round");
        }
        if !seen_conn_vouts.insert(conn_op.vout) {
            return Err("duplicate connector outpoint vout in proposal");
        }
        if proposal.tx_round.output[conn_op.vout as usize] != expected_conn_txout {
            return Err("tx_round connector output does not match expected ASP P2TR dust output");
        }
    }

    let n_nodes = proposal.vtxo_tree.nodes.len();
    if n_nodes == 0
        || signed_tree.node_sigs.len() != n_nodes
        || signed_tree.signed_nodes.len() != n_nodes
    {
        return Err("SignedVtxoTree node or signature count mismatch");
    }
    if proposal.vtxo_tree.nodes[0].tx != proposal.vtxo_tree.root_tx
        || proposal.vtxo_tree.nodes[0].tx != proposal.vtxo_tree_root_tx
        || proposal.vtxo_tree.root_sighash != proposal.vtxo_tree.nodes[0].sighash
        || proposal.vtxo_tree_root_sighash != proposal.vtxo_tree.nodes[0].sighash
    {
        return Err("proposal root_tx or root_sighash does not match vtxo_tree.nodes[0]");
    }
    if signed_tree.vtxo_tree_root_sig != signed_tree.node_sigs[0]
        || signed_tree.vtxo_tree_root_sighash != proposal.vtxo_tree.nodes[0].sighash
    {
        return Err("SignedVtxoTree root fields do not match node[0]");
    }

    let p2a_zero = TxOut {
        value: Amount::ZERO,
        script_pubkey: p2a_fee_anchor_script(),
    };
    if proposal.vtxo_tree.nodes[0].tx.input.len() != 1
        || proposal.vtxo_tree.nodes[0].tx.input[0].previous_output != OutPoint::new(round_txid, 0)
        || proposal.vtxo_tree.nodes[0].prev_txout != *batch_txout
    {
        return Err("vtxo_tree root node does not spend tx_round:0");
    }

    let mut visited = vec![false; n_nodes];
    let mut collected_leaves: Vec<(OutPoint, TxOut)> = Vec::with_capacity(proposal.outputs.len());

    #[allow(clippy::too_many_arguments)]
    fn verify_node_dfs(
        k: usize,
        proposal: &RoundProposal,
        signed_tree: &SignedVtxoTree,
        q_x: &[u8; 32],
        batch_spk: &ScriptBuf,
        p2a_zero: &TxOut,
        visited: &mut [bool],
        collected_leaves: &mut Vec<(OutPoint, TxOut)>,
    ) -> Result<(), &'static str> {
        let n_nodes = proposal.vtxo_tree.nodes.len();
        if k >= n_nodes || visited[k] {
            return Err("radix-4 tree invalid or cyclic node index");
        }
        visited[k] = true;

        let pnode = &proposal.vtxo_tree.nodes[k];
        let snode = &signed_tree.signed_nodes[k];
        let sig = &signed_tree.node_sigs[k];

        if pnode.tx.version != bitcoin::transaction::Version(3)
            || snode.tx.version != bitcoin::transaction::Version(3)
        {
            return Err("radix-4 tree node is not TRUC v3");
        }
        if pnode.tx.lock_time != bitcoin::absolute::LockTime::ZERO
            || snode.tx.lock_time != bitcoin::absolute::LockTime::ZERO
        {
            return Err("radix-4 tree node lock_time must be zero");
        }
        if pnode.tx.input.len() != 1
            || snode.tx.input.len() != 1
            || pnode.tx.input[0].sequence != Sequence::MAX
            || snode.tx.input[0].sequence != Sequence::MAX
            || !pnode.tx.input[0].script_sig.is_empty()
            || !snode.tx.input[0].script_sig.is_empty()
            || snode.tx.input[0].previous_output != pnode.tx.input[0].previous_output
            || snode.tx.output != pnode.tx.output
            || snode.prev_txout != pnode.prev_txout
        {
            return Err("signed tree node transaction structure mismatch");
        }
        if snode.tx.vsize() > MAX_TRUC_V3_CHILD_VBYTES {
            return Err("signed radix-4 tree node exceeds BIP-431 1,000 vB TRUC child limit");
        }
        if snode.tx.input[0].witness.len() != 1
            || snode.tx.input[0].witness.nth(0) != Some(sig.as_ref())
        {
            return Err("signed radix-4 tree node missing or mismatched Schnorr witness");
        }
        if pnode.tx.output.len() < 2 || pnode.tx.output.len() > RADIX4_VTXO_FANOUT + 1 {
            return Err("radix-4 tree node output count out of bounds");
        }
        if pnode.tx.output.last() != Some(p2a_zero) {
            return Err("radix-4 tree node missing trailing 0-sat P2A ephemeral anchor");
        }
        let non_anchor = &pnode.tx.output[..pnode.tx.output.len() - 1];
        let out_sum = non_anchor
            .iter()
            .try_fold(0u64, |acc, o| {
                if o.value.to_sat() < P2TR_DUST_SAT {
                    return None;
                }
                acc.checked_add(o.value.to_sat())
            })
            .ok_or("radix-4 tree node non-anchor output below dust or overflow")?;
        if out_sum != pnode.prev_txout.value.to_sat() {
            return Err("radix-4 tree node violates fee == 0 sat ephemeral-dust conservation");
        }

        let mut sh_cache = SighashCache::new(&snode.tx);
        let recomputed_sh = sh_cache
            .taproot_key_spend_signature_hash(
                0,
                &Prevouts::All(&[pnode.prev_txout.clone()]),
                TapSighashType::Default,
            )
            .map_err(|_| "failed to recompute radix-4 node BIP-341 sighash")?
            .to_byte_array();
        if recomputed_sh != pnode.sighash || recomputed_sh != snode.sighash {
            return Err("radix-4 tree node sighash mismatch");
        }
        if !verify_bip340_with_libsecp256k1(q_x, &recomputed_sh, sig) {
            return Err("radix-4 tree node BIP-340 signature failed libsecp256k1 verification");
        }

        let node_txid = snode.tx.compute_txid();
        if !pnode.children_indices.is_empty() {
            if pnode.children_indices.len() != non_anchor.len() {
                return Err("radix-4 internal node children_indices count mismatch");
            }
            for (vout, &child_idx) in pnode.children_indices.iter().enumerate() {
                if child_idx >= n_nodes {
                    return Err("radix-4 tree child node index out of bounds");
                }
                let child = &proposal.vtxo_tree.nodes[child_idx];
                if child.tx.input.len() != 1
                    || child.tx.input[0].previous_output != OutPoint::new(node_txid, vout as u32)
                    || child.prev_txout != non_anchor[vout]
                    || child.prev_txout.script_pubkey != *batch_spk
                {
                    return Err("radix-4 child node prevout or branch script mismatch");
                }
                verify_node_dfs(
                    child_idx,
                    proposal,
                    signed_tree,
                    q_x,
                    batch_spk,
                    p2a_zero,
                    visited,
                    collected_leaves,
                )?;
            }
        } else {
            for (vout, leaf_txout) in non_anchor.iter().enumerate() {
                collected_leaves.push((OutPoint::new(node_txid, vout as u32), leaf_txout.clone()));
            }
        }
        Ok(())
    }

    verify_node_dfs(
        0,
        proposal,
        signed_tree,
        &q_x,
        &batch_txout.script_pubkey,
        &p2a_zero,
        &mut visited,
        &mut collected_leaves,
    )?;

    if visited.iter().any(|&v| !v) {
        return Err("radix-4 tree contains unreachable orphan node");
    }
    if collected_leaves.len() != proposal.outputs.len()
        || proposal.vtxo_tree.leaf_outpoints.len() != proposal.outputs.len()
    {
        return Err("radix-4 tree leaf count does not match proposal.outputs");
    }
    for (idx, (o, (leaf_op, leaf_txout))) in proposal
        .outputs
        .iter()
        .zip(collected_leaves.iter())
        .enumerate()
    {
        let (expected_leaf_txout, _, _, _) =
            pubkey_vtxo_txout_checked(o.output_pubkey, asp_l1_pk, vtxo_exit_delta, o.amount_sat)?;
        if *leaf_txout != expected_leaf_txout {
            return Err("radix-4 leaf txout does not match proposal output policy");
        }
        if proposal.vtxo_tree.leaf_outpoints[idx] != (o.clone(), *leaf_op) {
            return Err("radix-4 leaf_outpoints metadata mismatch");
        }
    }

    Ok(())
}

/// 2-of-2 BIP-327 2-Nonce MuSig2 forfeit key-spend signature (returns `(sig, expected_q_x)`).
pub fn sign_forfeit_musig2_pair<R: RngCore>(
    rng: &mut R,
    owner_secret: Scalar,
    asp_secret: Scalar,
    tap_tweak: Scalar,
    forfeit_sighash: &[u8; 32],
) -> (schnorr::Signature, [u8; 32]) {
    let (mut d_asp_even, p2, _, _) =
        normalize_even_y(asp_secret).expect("non-zero ASP forfeit secret key");
    let p1 = Point::GENERATOR.smul(owner_secret);
    let base_ctx = KeyAggContext::aggregate_unique(vec![p1, p2]).expect("distinct forfeit keys");
    let ctx = base_ctx
        .apply_tweak(tap_tweak, true)
        .expect("valid forfeit taproot tweak");
    let a1 = ctx.coeff_for(p1).expect("owner coeff");
    let a2 = ctx.coeff_for(p2).expect("asp coeff");
    let q_x = ctx.agg_xonly;

    let (sec1, pub1) =
        MuSig2SecNonce::generate_hedged(rng, owner_secret, p1, Some(&q_x), Some(forfeit_sighash));
    let (sec2, pub2) =
        MuSig2SecNonce::generate_hedged(rng, d_asp_even, p2, Some(&q_x), Some(forfeit_sighash));
    let agg_nonce = MuSig2PubNonce::aggregate_bip327(&[pub1, pub2]);
    let (b_coef, r_eff) = musig2_effective_nonce(&agg_nonce, &q_x, forfeit_sighash);
    let mut k1_eff = sec1.consume_effective(b_coef);
    let mut k2_eff = sec2.consume_effective(b_coef);

    let (r_x, even) = r_eff.to_xonly_with_parity().expect("non-identity R_eff");
    let b = Parity::from_is_even(even);
    let e = bip340_challenge(&r_x, &q_x, forfeit_sighash);
    let g_eff = ctx.effective_key_sign();
    let s1 = b
        .apply_scalar(k1_eff)
        .add(e.mul(g_eff.mul(a1).mul(owner_secret)));
    let s2 = b
        .apply_scalar(k2_eff)
        .add(e.mul(g_eff.mul(a2).mul(d_asp_even)));
    k1_eff.zeroize();
    k2_eff.zeroize();
    d_asp_even.zeroize();
    let s = s1.add(s2).add(e.mul(ctx.effective_tweak()));
    let mut sig = [0u8; 64];
    sig[0..32].copy_from_slice(&r_x);
    sig[32..64].copy_from_slice(&s.to_be_bytes());
    (
        schnorr::Signature::from_slice(&sig).expect("valid 64-byte BIP-340 sig"),
        q_x,
    )
}
