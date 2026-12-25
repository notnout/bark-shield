//! Zero-connector Bitcoin Taproot TRUC v3 transactions, `HarkAdaptorLeafPolicy`,
//! and `OldVtxo` helpers for `[H1]` `HA-KVAC` OAFE.
//!
//! Reuses `crate::secp_group`, `crate::ptlc`, and `crate::ws_ark` directly with zero
//! duplicated curve/adaptor/script primitives and zero panic paths.

use bitcoin::hashes::Hash;
use bitcoin::opcodes::all::{OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_CLTV, OP_CSV, OP_DROP};
use bitcoin::script::Builder as ScriptBuilder;
use bitcoin::secp256k1::{schnorr, Secp256k1};
use bitcoin::sighash::{Prevouts, SighashCache, TapSighashType};
use bitcoin::taproot::{LeafVersion, TaprootBuilder, TaprootSpendInfo};
use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness};
use rand::RngCore;

use crate::ptlc::{
    adaptor_complete, adaptor_pre_sign, adaptor_verify_pre_sig, verify_bip340_with_libsecp256k1,
    AdaptorPreSig, KeyAggContext, BITCOIN_LOCKTIME_HEIGHT_LIMIT,
};
use crate::secp_group::{Point, Scalar, VALUE_BOUND};
use crate::ws_ark::{estimated_signed_tx_vsize, p2a_fee_anchor_script, P2TR_DUST_SAT};

/// BIP-431 TRUC v3 maximum virtual size for a parent transaction (`tx_round`).
pub const TRUC_V3_MAX_PARENT_VSIZE: usize = 10_000;

/// BIP-431 TRUC v3 maximum virtual size for a child transaction (claim / forfeit).
pub const TRUC_V3_MAX_CHILD_VSIZE: usize = 1_000;

/// Estimated signed virtual size (vB) of a transaction assuming 17 vB P2TR keypath witness per empty input.
pub fn estimated_signed_vsize(tx: &Transaction) -> usize {
    estimated_signed_tx_vsize(tx)
}

/// Build an OAFE TRUC v3 `tx_round` with ZERO flat connector outputs:
/// `1` input + `1` VTXO tree root + optional `1` ASP change output (`154 vB` regardless of `N`).
pub fn build_oafe_round_tx(
    funding_outpoint: OutPoint,
    tree_root_spk: ScriptBuf,
    tree_root_sat: u64,
    asp_change_spk: ScriptBuf,
    asp_change_sat: u64,
) -> Result<Transaction, &'static str> {
    if tree_root_spk.is_empty() {
        return Err("tree_root_spk cannot be empty");
    }
    if !(P2TR_DUST_SAT..VALUE_BOUND).contains(&tree_root_sat) {
        return Err("tree_root_sat out of valid non-dust range");
    }
    if tree_root_sat < tree_root_spk.minimal_non_dust().to_sat() {
        return Err("tree_root_sat below scriptPubKey dust limit");
    }
    let mut output = vec![TxOut {
        value: Amount::from_sat(tree_root_sat),
        script_pubkey: tree_root_spk,
    }];
    if asp_change_sat > 0 {
        if asp_change_spk.is_empty() {
            return Err("asp_change_spk cannot be empty when asp_change_sat > 0");
        }
        if !(P2TR_DUST_SAT..VALUE_BOUND).contains(&asp_change_sat) {
            return Err("asp_change_sat out of valid non-dust range");
        }
        if asp_change_sat < asp_change_spk.minimal_non_dust().to_sat() {
            return Err("asp_change_sat below scriptPubKey dust limit");
        }
        output.push(TxOut {
            value: Amount::from_sat(asp_change_sat),
            script_pubkey: asp_change_spk,
        });
    }
    let tx = Transaction {
        version: bitcoin::transaction::Version(3),
        lock_time: bitcoin::absolute::LockTime::ZERO,
        input: vec![TxIn {
            previous_output: funding_outpoint,
            script_sig: ScriptBuf::new(),
            sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
            witness: Witness::new(),
        }],
        output,
    };
    if estimated_signed_vsize(&tx) > TRUC_V3_MAX_PARENT_VSIZE {
        return Err("OAFE tx_round exceeds TRUC v3 parent vsize limit");
    }
    Ok(tx)
}

/// Comparison baseline: interactive flat `1 + N` P2TR connector outputs on `tx_round`
/// (`+43 vB` per participant input).
pub fn estimate_flat_connector_round_vsize(n_inputs: usize, oafe_round_vsize: usize) -> usize {
    oafe_round_vsize.saturating_add(43usize.saturating_mul(n_inputs))
}

/// `HarkAdaptorLeafPolicy` Taproot leaf policy (pure `secp256k1`, zero soft forks):
/// - Internal key: `MuSig2(user_pk, asp_pk)`
/// - Leaf 0 (expiry sweep): `OP_CLTV(expiry_new) OP_DROP <asp_pk_xonly> OP_CHECKSIG`
/// - Leaf 1 (adaptor unlock): `<user_pk_xonly> OP_CHECKSIGVERIFY <asp_pk_xonly> OP_CHECKSIG`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HarkAdaptorLeafPolicy {
    pub user_pk: Point,
    pub asp_pk: Point,
    pub expiry_new: u32,
    pub amount_sat: u64,
    pub adaptor_pt: Point,
}

impl HarkAdaptorLeafPolicy {
    /// Fallible constructor enforcing non-identity, unique x-only cosigner keys, non-zero expiry,
    /// and valid non-dust satoshi amount `< VALUE_BOUND`.
    pub fn new(
        user_pk: Point,
        asp_pk: Point,
        expiry_new: u32,
        amount_sat: u64,
        adaptor_pt: Point,
    ) -> Result<Self, &'static str> {
        if user_pk.is_identity() || asp_pk.is_identity() || adaptor_pt.is_identity() {
            return Err("HarkAdaptorLeafPolicy points cannot be identity");
        }
        // Reject duplicate or opposite (negated x-only) keys up front.
        KeyAggContext::aggregate_unique(vec![user_pk, asp_pk])?;
        if expiry_new == 0 || expiry_new >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return Err("HarkAdaptorLeafPolicy expiry_new must be a valid block height < 500_000_000");
        }
        if !(P2TR_DUST_SAT..VALUE_BOUND).contains(&amount_sat) {
            return Err("HarkAdaptorLeafPolicy amount_sat out of valid non-dust range");
        }
        Ok(Self {
            user_pk,
            asp_pk,
            expiry_new,
            amount_sat,
            adaptor_pt,
        })
    }

    pub fn expiry_script(&self) -> Result<ScriptBuf, &'static str> {
        if self.expiry_new == 0 || self.expiry_new >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return Err("HarkAdaptorLeafPolicy expiry_new must be a valid block height < 500_000_000");
        }
        let asp_x = self.asp_pk.to_xonly_pk().ok_or("invalid asp_pk xonly")?;
        Ok(ScriptBuilder::new()
            .push_int(self.expiry_new as i64)
            .push_opcode(OP_CLTV)
            .push_opcode(OP_DROP)
            .push_x_only_key(&asp_x)
            .push_opcode(OP_CHECKSIG)
            .into_script())
    }

    pub fn unlock_script(&self) -> Result<ScriptBuf, &'static str> {
        let user_x = self.user_pk.to_xonly_pk().ok_or("invalid user_pk xonly")?;
        let asp_x = self.asp_pk.to_xonly_pk().ok_or("invalid asp_pk xonly")?;
        Ok(ScriptBuilder::new()
            .push_x_only_key(&user_x)
            .push_opcode(OP_CHECKSIGVERIFY)
            .push_x_only_key(&asp_x)
            .push_opcode(OP_CHECKSIG)
            .into_script())
    }

    pub fn taproot(&self) -> Result<TaprootSpendInfo, &'static str> {
        let agg = KeyAggContext::aggregate_unique(vec![self.user_pk, self.asp_pk])?;
        let internal = agg
            .agg_point
            .to_xonly_pk()
            .ok_or("invalid MuSig2 internal key")?;
        let secp = Secp256k1::verification_only();
        TaprootBuilder::new()
            .add_leaf(1, self.expiry_script()?)
            .map_err(|_| "failed to add expiry leaf")?
            .add_leaf(1, self.unlock_script()?)
            .map_err(|_| "failed to add unlock leaf")?
            .finalize(&secp, internal)
            .map_err(|_| "failed to finalize HarkAdaptorLeaf taproot")
    }

    pub fn spk(&self) -> Result<ScriptBuf, &'static str> {
        let tr = self.taproot()?;
        let secp = Secp256k1::verification_only();
        Ok(ScriptBuf::new_p2tr(
            &secp,
            tr.internal_key(),
            tr.merkle_root(),
        ))
    }

    pub fn txout(&self) -> Result<TxOut, &'static str> {
        Ok(TxOut {
            value: Amount::from_sat(self.amount_sat),
            script_pubkey: self.spk()?,
        })
    }

    /// Build the TRUC v3 leaf claim transaction (`fee == 0` with `0 sat` BIP-433 P2A anchor).
    pub fn build_claim_tx(
        &self,
        leaf_outpoint: OutPoint,
        dest_spk: ScriptBuf,
    ) -> Result<Transaction, &'static str> {
        if dest_spk.is_empty() {
            return Err("dest_spk cannot be empty");
        }
        let min_dust = dest_spk.minimal_non_dust().to_sat().max(P2TR_DUST_SAT);
        if self.amount_sat < min_dust {
            return Err("HarkAdaptorLeaf claim amount below destination dust limit");
        }
        let tx = Transaction {
            version: bitcoin::transaction::Version(3),
            lock_time: bitcoin::absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: leaf_outpoint,
                script_sig: ScriptBuf::new(),
                sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
                witness: Witness::new(),
            }],
            output: vec![
                TxOut {
                    value: Amount::from_sat(self.amount_sat),
                    script_pubkey: dest_spk,
                },
                TxOut {
                    value: Amount::ZERO,
                    script_pubkey: p2a_fee_anchor_script(),
                },
            ],
        };
        if estimated_signed_vsize(&tx) > TRUC_V3_MAX_CHILD_VSIZE {
            return Err("leaf claim tx exceeds TRUC v3 child vsize limit");
        }
        Ok(tx)
    }

    /// Exact BIP-341 Tapscript sighash for the unlock script leaf.
    pub fn unlock_sighash(&self, claim_tx: &Transaction) -> Result<[u8; 32], &'static str> {
        let prevout = self.txout()?;
        let unlock = self.unlock_script()?;
        let leaf_hash = bitcoin::taproot::TapLeafHash::from_script(&unlock, LeafVersion::TapScript);
        let mut cache = SighashCache::new(claim_tx);
        let sh = cache
            .taproot_script_spend_signature_hash(
                0,
                &Prevouts::All(&[prevout]),
                leaf_hash,
                TapSighashType::Default,
            )
            .map_err(|_| "failed to compute Tapscript unlock sighash")?;
        Ok(sh.to_byte_array())
    }
}

/// Publicly audit ALL `M` leaf adaptor pre-signatures published in the round tree
/// before any user submits a Phase-4 forfeit (eliminates selective failure).
pub fn verify_all_leaf_adaptors(
    leaves: &[HarkAdaptorLeafPolicy],
    outpoints: &[OutPoint],
    dest_spks: &[ScriptBuf],
    pre_sigs: &[AdaptorPreSig],
) -> bool {
    if leaves.is_empty()
        || leaves.len() != outpoints.len()
        || leaves.len() != dest_spks.len()
        || leaves.len() != pre_sigs.len()
    {
        return false;
    }
    for i in 0..leaves.len() {
        let Ok(asp_x) = leaves[i].asp_pk.to_xonly_with_parity().ok_or(()) else {
            return false;
        };
        let Ok(tx) = leaves[i].build_claim_tx(outpoints[i], dest_spks[i].clone()) else {
            return false;
        };
        let Ok(sh) = leaves[i].unlock_sighash(&tx) else {
            return false;
        };
        if !adaptor_verify_pre_sig(&asp_x.0, leaves[i].adaptor_pt, &sh, &pre_sigs[i]) {
            return false;
        }
    }
    true
}

/// ASP signs BIP-340 adaptor pre-signatures for ALL `M` leaves in the round tree.
pub fn asp_sign_all_leaf_adaptors<R: RngCore>(
    rng: &mut R,
    asp_sk: Scalar,
    leaves: &[HarkAdaptorLeafPolicy],
    outpoints: &[OutPoint],
    dest_spks: &[ScriptBuf],
) -> Result<Vec<AdaptorPreSig>, &'static str> {
    if leaves.len() != outpoints.len() || leaves.len() != dest_spks.len() {
        return Err("leaf adaptor signing vector length mismatch");
    }
    let mut out = Vec::with_capacity(leaves.len());
    for i in 0..leaves.len() {
        let tx = leaves[i].build_claim_tx(outpoints[i], dest_spks[i].clone())?;
        let sh = leaves[i].unlock_sighash(&tx)?;
        let ps = adaptor_pre_sign(rng, asp_sk, leaves[i].adaptor_pt, &sh)?;
        out.push(ps);
    }
    Ok(out)
}

/// Complete a `HarkAdaptorLeaf` claim witness using `t_secret` and verify BOTH user & ASP
/// BIP-340 signatures directly against `libsecp256k1`, plus TRUC v3 child vsize `<= 1,000 vB`.
pub fn complete_and_verify_leaf_claim(
    leaf: &HarkAdaptorLeafPolicy,
    outpoint: OutPoint,
    dest_spk: ScriptBuf,
    asp_pre_sig: &AdaptorPreSig,
    t_secret: Scalar,
    user_sig: &schnorr::Signature,
) -> Result<(Transaction, schnorr::Signature), &'static str> {
    let mut tx = leaf.build_claim_tx(outpoint, dest_spk)?;
    let sh = leaf.unlock_sighash(&tx)?;
    let (asp_x, _) = leaf.asp_pk.to_xonly_with_parity().ok_or("invalid asp_pk")?;
    let (user_x, _) = leaf
        .user_pk
        .to_xonly_with_parity()
        .ok_or("invalid user_pk")?;
    if !adaptor_verify_pre_sig(&asp_x, leaf.adaptor_pt, &sh, asp_pre_sig) {
        return Err("ASP adaptor pre-signature failed verification");
    }
    let asp_sig = adaptor_complete(asp_pre_sig, t_secret);
    if !verify_bip340_with_libsecp256k1(&asp_x, &sh, &asp_sig) {
        return Err("completed ASP signature failed libsecp256k1 BIP-340 verify");
    }
    if !verify_bip340_with_libsecp256k1(&user_x, &sh, user_sig) {
        return Err("user signature failed libsecp256k1 BIP-340 verify");
    }
    let tr = leaf.taproot()?;
    let unlock_script = leaf.unlock_script()?;
    let ctrl = tr
        .control_block(&(unlock_script.clone(), LeafVersion::TapScript))
        .ok_or("missing Tapscript control block")?;
    let mut w = Witness::new();
    w.push(asp_sig.as_ref());
    w.push(user_sig.as_ref());
    w.push(unlock_script.as_bytes());
    w.push(ctrl.serialize());
    tx.input[0].witness = w;
    if tx.vsize() > TRUC_V3_MAX_CHILD_VSIZE {
        return Err("signed leaf claim tx exceeds TRUC v3 child vsize limit");
    }
    Ok((tx, asp_sig))
}

/// Old `PubkeyVtxo` Taproot description for Phase-4 ASP-first MuSig2 adaptor forfeits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OldVtxo {
    pub outpoint: OutPoint,
    pub amount_sat: u64,
    pub user_pk: Point,
    pub asp_pk: Point,
    pub expiry_old: u32,
    pub exit_delta: u16,
}

impl OldVtxo {
    /// Fallible constructor rejecting identity/duplicate/negated keys, dust, overflow, or zero delays.
    pub fn new(
        outpoint: OutPoint,
        amount_sat: u64,
        user_pk: Point,
        asp_pk: Point,
        expiry_old: u32,
        exit_delta: u16,
    ) -> Result<Self, &'static str> {
        if user_pk.is_identity() || asp_pk.is_identity() {
            return Err("OldVtxo keys cannot be identity");
        }
        KeyAggContext::aggregate_unique(vec![user_pk, asp_pk])?;
        if !(P2TR_DUST_SAT..VALUE_BOUND).contains(&amount_sat) {
            return Err("OldVtxo amount_sat out of valid non-dust range");
        }
        if expiry_old == 0 || expiry_old >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return Err("OldVtxo expiry_old must be a valid block height < 500_000_000");
        }
        if exit_delta == 0 {
            return Err("OldVtxo exit_delta must be nonzero");
        }
        Ok(Self {
            outpoint,
            amount_sat,
            user_pk,
            asp_pk,
            expiry_old,
            exit_delta,
        })
    }

    pub fn key_agg_tweaked(&self) -> Result<(KeyAggContext, TaprootSpendInfo), &'static str> {
        let untw = KeyAggContext::aggregate_unique(vec![self.user_pk, self.asp_pk])?;
        let internal = untw
            .agg_point
            .to_xonly_pk()
            .ok_or("invalid OldVtxo internal key")?;
        let user_x = self
            .user_pk
            .to_xonly_pk()
            .ok_or("invalid OldVtxo user_pk")?;
        let exit_script = ScriptBuilder::new()
            .push_int(self.exit_delta as i64)
            .push_opcode(OP_CSV)
            .push_opcode(OP_DROP)
            .push_x_only_key(&user_x)
            .push_opcode(OP_CHECKSIG)
            .into_script();
        let secp = Secp256k1::verification_only();
        let tr = TaprootBuilder::new()
            .add_leaf(0, exit_script)
            .map_err(|_| "failed to add OldVtxo exit leaf")?
            .finalize(&secp, internal)
            .map_err(|_| "failed to finalize OldVtxo taproot")?;
        let tw_bytes = tr.tap_tweak().to_byte_array();
        let tw =
            Scalar::from_be_bytes_strict(&tw_bytes).ok_or("invalid OldVtxo tap tweak scalar")?;
        let agg_tw = untw.apply_tweak(tw, true)?;
        let out_xonly = tr.output_key().to_x_only_public_key().serialize();
        if agg_tw.agg_xonly != out_xonly {
            return Err("OldVtxo KeyAggContext tweak mismatch with Taproot output key");
        }
        Ok((agg_tw, tr))
    }

    pub fn txout(&self) -> Result<TxOut, &'static str> {
        let (_, tr) = self.key_agg_tweaked()?;
        Ok(TxOut {
            value: Amount::from_sat(self.amount_sat),
            script_pubkey: ScriptBuf::new_p2tr_tweaked(tr.output_key()),
        })
    }

    /// Build TRUC v3 forfeit transaction sweeping this old VTXO directly to `asp_sweep_spk`
    /// with a `0 sat` BIP-433 P2A fee anchor (zero flat connector input).
    pub fn build_forfeit_tx(&self, asp_sweep_spk: ScriptBuf) -> Result<Transaction, &'static str> {
        if asp_sweep_spk.is_empty() {
            return Err("asp_sweep_spk cannot be empty");
        }
        let min_dust = asp_sweep_spk.minimal_non_dust().to_sat().max(P2TR_DUST_SAT);
        if self.amount_sat < min_dust {
            return Err("OldVtxo forfeit amount below asp_sweep_spk dust limit");
        }
        let tx = Transaction {
            version: bitcoin::transaction::Version(3),
            lock_time: bitcoin::absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: self.outpoint,
                script_sig: ScriptBuf::new(),
                sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
                witness: Witness::new(),
            }],
            output: vec![
                TxOut {
                    value: Amount::from_sat(self.amount_sat),
                    script_pubkey: asp_sweep_spk,
                },
                TxOut {
                    value: Amount::ZERO,
                    script_pubkey: p2a_fee_anchor_script(),
                },
            ],
        };
        if estimated_signed_vsize(&tx) > TRUC_V3_MAX_CHILD_VSIZE {
            return Err("forfeit tx exceeds TRUC v3 child vsize limit");
        }
        Ok(tx)
    }

    pub fn forfeit_sighash(&self, ff_tx: &Transaction) -> Result<[u8; 32], &'static str> {
        let prev = self.txout()?;
        let mut cache = SighashCache::new(ff_tx);
        let sh = cache
            .taproot_key_spend_signature_hash(0, &Prevouts::All(&[prev]), TapSighashType::Default)
            .map_err(|_| "failed to compute Taproot keyspend forfeit sighash")?;
        Ok(sh.to_byte_array())
    }
}
