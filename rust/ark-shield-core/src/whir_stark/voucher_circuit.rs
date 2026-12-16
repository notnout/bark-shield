//! Real Zero-Knowledge KoalaBear `F_{p^5}` WHIR-STARK Circuit, Prover & Verifier
//! for Bark-Shield's Pure-SHA-256 Post-Quantum Voucher Backend (`HashStarkVoucherBackend`).
//!
//! Proves in zero knowledge (ZERO ECC, ZERO lattices, 100% HNDL-proof!):
//!   For each private input voucher `i ∈ 0..n_in`:
//!     1. `amt_i < 2^51` (`b0 = 0`, `b1 ∈ T_u3`, `b2..b7 ∈ T_byte`),
//!     2. `serial_i[32], salt_i[32] ∈ T_byte`,
//!     3. `sc_i = sha256_compress(PQ_SER_IV, serial_i || salt_i)` (v2 single-block domain IV),
//!     4. `leaf_i = tagged_hash("BarkShield/PQ/Leaf/v1", amt_i_be || sc_i)`,
//!     5. `nf_i = tagged_hash("BarkShield/PQ/NF/v1", serial_i) == public_nullifiers[i]`,
//!     6. `merkle_depth` conditional swaps (`dir_l ∈ {0,1}`, Lean: `merkle_cond_swap_sound`)
//!        + `sha256_compress(PQ_NODE_IV, left || right)` (v2 single-block domain IV) ending in `public_merkle_root`,
//!   For each private change voucher `j ∈ 0..n_chg`:
//!     7. `chg_amt_j < 2^51`, `chg_sc_j[32] ∈ T_byte`,
//!     8. `tagged_hash("BarkShield/PQ/Leaf/v1", chg_amt_j_be || chg_sc_j) == public_change_commits[j]`,
//!   Global conservation (Lean: `koala_51bit_limb_conservation_exact`):
//!     9. Exact 51-bit two-limb conservation (`sum(in_i) = public_out_sat + fee_sat + sum(chg_j)`
//!        over `Nat` with biased carry `c_biased ∈ T_u4` — zero mod-`KOALA_P` wraparound!).
//!   Context binding:
//!    10. `context_digest[32]` is bound into both `pub_inputs` and the Fiat–Shamir transcript!

use std::collections::{HashMap, VecDeque};
use std::sync::{Arc, RwLock};

use crate::cred_backend::{
    PqVoucherInputWitness, PqVoucherStarkStatement, StarkVoucherVerifier, PQ_NODE_IV, PQ_SER_IV,
};
use crate::secp_group::VALUE_BOUND;

use super::koala::Fp;
use super::r1cs::{ConstraintSystem, LinearComb, Var};
use super::rng::zeroize_fp;
use super::sha256_gadget::{
    enforce_byte, enforce_u3, enforce_u4, gadget_sha256_domain_64, gadget_tagged_hash_short,
    register_sha256_voucher_tables,
};
use super::spartan_whir::{
    auto_whir_single_config, spartan_whir_prove, spartan_whir_verify, zk_required_log_w,
    SpartanWhirStats,
};
use super::whir_opt::{Regime, SecurityModel};
use super::whir_pcs::WhirConfig;

pub const PQ_VOUCHER_PROOF_MAGIC: [u8; 4] = *b"BSPQ";
pub const PQ_VOUCHER_PROOF_VERSION: u8 = 1;
pub const MAX_PQ_VOUCHER_INPUTS: usize = 4;
pub const MAX_PQ_VOUCHER_CHANGES: usize = 4;
pub const MAX_PQ_MERKLE_DEPTH: usize = 16;
/// Hard ceiling on distinct `(n_in, n_chg, merkle_depth)` circuit templates retained in RAM by
/// `WhirStarkVoucherVerifier` (defeats 320-shape OOM DoS across unauthenticated callers!).
pub const MAX_VERIFIER_CACHE_SHAPES: usize = 16;

/// Canonical fixed throughput anchor used for deterministic cross-platform `WhirConfig` selection.
const CANONICAL_SHA256_MHPS: f64 = 100.0;
const CANONICAL_MAX_PROVER_MS: f64 = 5000.0;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PqStarkProfile {
    /// Proven Johnson-rate **joint-Grover query+PoW QROM** `>= 100`-bit security on the **STIR
    /// query+PoW rounds** (`query_bits + pow_bits >= 2 * (100 + margin)` per WHIR round).
    ///
    /// **Honest end-to-end QROM ceilings** over `F_{p^5}` (`|F_{p^5}| ≈ 2^154.96`) + 256-bit
    /// SHA-256 + `n = 16` SHRINCS:
    /// - ~76-bit Grover on 0-PoW `F_{p^5}` sumcheck rounds (~67.6-bit CMS19 state-restoration),
    /// - BCIKS20 `F_{p^5}` proximity-gap ceiling (`> 2^-91` classical / `> 2^-45.5` QROM at `|L| = 2^26`;
    ///   full proven BCIKS20 algebraic soundness requires `F_{p^7}` (`Cl128`) or `F_{p^9}` (QROM `Pq100`)),
    /// - 85.3-bit BHT quantum collision bound on 256-bit SHA-256 Merkle commitments, and
    /// - 64-bit Grover query bound on `n = 16` (128-bit classical) SHRINCS WOTS+C / FORS.
    Pq100 = 1,
    /// Proven Johnson-bound Classical `128`-bit security.
    Cl128 = 2,
    /// Conjectured Capacity Classical `128`-bit security.
    Cap128 = 3,
}

impl PqStarkProfile {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::Pq100),
            2 => Some(Self::Cl128),
            3 => Some(Self::Cap128),
            _ => None,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::Pq100 => "pq100-johnson-qrom",
            Self::Cl128 => "cl128-johnson-classical",
            Self::Cap128 => "cap128-capacity-classical",
        }
    }

    pub fn build_whir_config(self, log_w: u32) -> WhirConfig {
        let (regime, model, target_bits) = match self {
            Self::Pq100 => (Regime::JohnsonBound, SecurityModel::QuantumQROM, 100),
            Self::Cl128 => (Regime::JohnsonBound, SecurityModel::ClassicalROM, 128),
            Self::Cap128 => (Regime::CapacityBound, SecurityModel::ClassicalROM, 128),
        };
        let (cfg, _) = auto_whir_single_config(
            self.label(),
            log_w,
            regime,
            model,
            target_bits,
            32, // full 256-bit SHA-256 digests
            CANONICAL_SHA256_MHPS,
            CANONICAL_MAX_PROVER_MS,
            None, // FULL PoW grinding — zero shortcuts!
        );
        cfg
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VoucherCircuitShape {
    pub n_in: usize,
    pub n_chg: usize,
    pub merkle_depth: usize,
}

impl VoucherCircuitShape {
    pub fn validate(&self) -> Result<(), &'static str> {
        if self.n_in == 0 || self.n_in > MAX_PQ_VOUCHER_INPUTS {
            return Err("PQ voucher n_in must be in 1..=4");
        }
        if self.n_chg > MAX_PQ_VOUCHER_CHANGES {
            return Err("PQ voucher n_chg must be in 0..=4");
        }
        if self.merkle_depth == 0 || self.merkle_depth > MAX_PQ_MERKLE_DEPTH {
            return Err("PQ voucher merkle_depth must be in 1..=16");
        }
        Ok(())
    }
}

/// Complete private witness for proving a `PqVoucherStarkStatement` in zero knowledge.
#[derive(Clone, Debug)]
pub struct PqVoucherPrivateWitness {
    pub inputs: Vec<PqVoucherInputWitness>,
    pub change_amounts: Vec<u64>,
    pub change_serial_commits: Vec<[u8; 32]>,
}

/// Canonical transcript journal + public field vector derived purely from `PqVoucherStarkStatement`.
pub fn encode_pq_voucher_publics(
    stmt: &PqVoucherStarkStatement,
    merkle_depth: usize,
) -> (Vec<u8>, Vec<Fp>) {
    let mut journal = Vec::with_capacity(
        28 + 12 + 32 + stmt.nullifiers.len() * 32 + 16 + stmt.change_leaf_commits.len() * 32 + 32,
    );
    journal.extend_from_slice(b"BarkShield/PQ/VoucherStmt/v1");
    journal.extend_from_slice(&(stmt.nullifiers.len() as u32).to_be_bytes());
    journal.extend_from_slice(&(stmt.change_leaf_commits.len() as u32).to_be_bytes());
    journal.extend_from_slice(&(merkle_depth as u32).to_be_bytes());
    journal.extend_from_slice(&stmt.merkle_root);
    for nf in &stmt.nullifiers {
        journal.extend_from_slice(nf);
    }
    journal.extend_from_slice(&stmt.public_out_sat.to_be_bytes());
    journal.extend_from_slice(&stmt.fee_sat.to_be_bytes());
    for cl in &stmt.change_leaf_commits {
        journal.extend_from_slice(cl);
    }
    journal.extend_from_slice(&stmt.context_digest);

    let mut pub_inputs = Vec::with_capacity(
        32 + stmt.nullifiers.len() * 32 + 16 + stmt.change_leaf_commits.len() * 32 + 32,
    );
    let push_bytes = |v: &mut Vec<Fp>, bs: &[u8]| {
        for &b in bs {
            v.push(Fp::new(b as u32));
        }
    };
    push_bytes(&mut pub_inputs, &stmt.merkle_root);
    for nf in &stmt.nullifiers {
        push_bytes(&mut pub_inputs, nf);
    }
    push_bytes(&mut pub_inputs, &stmt.public_out_sat.to_be_bytes());
    push_bytes(&mut pub_inputs, &stmt.fee_sat.to_be_bytes());
    for cl in &stmt.change_leaf_commits {
        push_bytes(&mut pub_inputs, cl);
    }
    push_bytes(&mut pub_inputs, &stmt.context_digest);

    (journal, pub_inputs)
}

/// Linear combination for the 24-bit low limb `b7 + 256*b6 + 65536*b5` of a big-endian 8-byte amount.
fn amount_lo24_lc(amt_be: &[Var; 8]) -> LinearComb {
    let mut lc = LinearComb::var(amt_be[7]);
    lc.add_term(amt_be[6], Fp::new(256));
    lc.add_term(amt_be[5], Fp::new(65536));
    lc
}

/// Linear combination for the 27-bit high limb `b4 + 256*b3 + 65536*b2 + 16777216*b1`.
fn amount_hi27_lc(amt_be: &[Var; 8]) -> LinearComb {
    let mut lc = LinearComb::var(amt_be[4]);
    lc.add_term(amt_be[3], Fp::new(256));
    lc.add_term(amt_be[2], Fp::new(65536));
    lc.add_term(amt_be[1], Fp::new(16_777_216));
    lc
}

/// Allocate a private 51-bit big-endian amount `[b0..b7]` and enforce exact `< 2^51` bounds
/// (`b0 = 0`, `b1 ∈ T_u3`, `b2..b7 ∈ T_byte` — Lean: `koala_51bit_bytes_bound`).
fn alloc_private_amount_51(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    id_u3: u32,
    amt_sat: u64,
) -> Result<[Var; 8], &'static str> {
    if amt_sat >= VALUE_BOUND {
        return Err("private amount exceeds 51-bit bound");
    }
    let be = amt_sat.to_be_bytes();
    let mut vars = [0usize; 8];
    for k in 0..8 {
        vars[k] = cs.alloc_witness(Fp::new(be[k] as u32));
    }
    // b0 == 0
    cs.enforce_eq(LinearComb::var(vars[0]), LinearComb::zero());
    // b1 ∈ [0..7] via T_u3
    enforce_u3(cs, id_u3, vars[1]);
    // b2..b7 ∈ [0..255] via T_byte
    for k in 2..8 {
        enforce_byte(cs, id_byte, vars[k]);
    }
    Ok(vars)
}

/// Build the complete KoalaBear R1CS + LogUp `ConstraintSystem` for `shape`.
///
/// When `stmt_and_witness` is `None`, constructs the exact public circuit template
/// (for caching inside `WhirStarkVoucherVerifier`) using deterministic zero placeholder values —
/// guaranteeing 100% identical circuit geometry (`constraints`, `tables`, `lookups`, `z.len()`)
/// with zero secret-dependent structure!
pub fn build_pq_voucher_cs(
    shape: VoucherCircuitShape,
    stmt_and_witness: Option<(&PqVoucherStarkStatement, &PqVoucherPrivateWitness)>,
) -> Result<(ConstraintSystem, Vec<u8>, Vec<Fp>), &'static str> {
    shape.validate()?;

    let (stmt_owned, wit_owned);
    let (stmt, wit): (&PqVoucherStarkStatement, &PqVoucherPrivateWitness) =
        if let Some((s, w)) = stmt_and_witness {
            if s.nullifiers.len() != shape.n_in
                || w.inputs.len() != shape.n_in
                || s.change_leaf_commits.len() != shape.n_chg
                || w.change_amounts.len() != shape.n_chg
                || w.change_serial_commits.len() != shape.n_chg
            {
                return Err("PQ voucher statement/witness shape mismatch");
            }
            if s.public_out_sat >= VALUE_BOUND || s.fee_sat >= VALUE_BOUND {
                return Err("public_out_sat or fee_sat exceeds 51-bit bound");
            }
            for inp in &w.inputs {
                if inp.merkle_path.len() != shape.merkle_depth {
                    return Err("input merkle_path length != shape.merkle_depth");
                }
            }
            (s, w)
        } else {
            // Deterministic zero-value placeholder strictly for verifier circuit-structure caching
            stmt_owned = PqVoucherStarkStatement {
                merkle_root: [0u8; 32],
                nullifiers: vec![[0u8; 32]; shape.n_in],
                public_out_sat: 0,
                fee_sat: 0,
                change_leaf_commits: vec![[0u8; 32]; shape.n_chg],
                context_digest: [0u8; 32],
            };
            wit_owned = PqVoucherPrivateWitness {
                inputs: (0..shape.n_in)
                    .map(|_| PqVoucherInputWitness {
                        amount_sat: 0,
                        serial: [0u8; 32],
                        salt: [0u8; 32],
                        leaf_index: 0,
                        merkle_path: vec![[0u8; 32]; shape.merkle_depth],
                    })
                    .collect(),
                change_amounts: vec![0u64; shape.n_chg],
                change_serial_commits: vec![[0u8; 32]; shape.n_chg],
            };
            (&stmt_owned, &wit_owned)
        };

    let (journal, pub_inputs) = encode_pq_voucher_publics(stmt, shape.merkle_depth);
    let mut cs = ConstraintSystem::new();
    let tids = register_sha256_voucher_tables(&mut cs);

    // 1. Allocate ALL public inputs first (strict order matching `encode_pq_voucher_publics`)
    let mut pub_root = [0usize; 32];
    for k in 0..32 {
        pub_root[k] = cs.alloc_public(Fp::new(stmt.merkle_root[k] as u32));
    }
    let mut pub_nfs = Vec::with_capacity(shape.n_in);
    for i in 0..shape.n_in {
        let mut nf_vars = [0usize; 32];
        for k in 0..32 {
            nf_vars[k] = cs.alloc_public(Fp::new(stmt.nullifiers[i][k] as u32));
        }
        pub_nfs.push(nf_vars);
    }
    let out_be = stmt.public_out_sat.to_be_bytes();
    let mut pub_out_vars = [0usize; 8];
    for k in 0..8 {
        pub_out_vars[k] = cs.alloc_public(Fp::new(out_be[k] as u32));
    }
    let fee_be = stmt.fee_sat.to_be_bytes();
    let mut pub_fee_vars = [0usize; 8];
    for k in 0..8 {
        pub_fee_vars[k] = cs.alloc_public(Fp::new(fee_be[k] as u32));
    }
    let mut pub_chg_commits = Vec::with_capacity(shape.n_chg);
    for j in 0..shape.n_chg {
        let mut c_vars = [0usize; 32];
        for k in 0..32 {
            c_vars[k] = cs.alloc_public(Fp::new(stmt.change_leaf_commits[j][k] as u32));
        }
        pub_chg_commits.push(c_vars);
    }
    for k in 0..32 {
        cs.alloc_public(Fp::new(stmt.context_digest[k] as u32));
    }

    // 2. Prove every input voucher: 51-bit amount, serial_commit, leaf, nullifier, Merkle path
    let mut in_amt_vars = Vec::with_capacity(shape.n_in);
    let mut sum_in_lo: u64 = 0;
    let mut sum_in_hi: u64 = 0;

    for i in 0..shape.n_in {
        let inp = &wit.inputs[i];
        let amt_vars = alloc_private_amount_51(&mut cs, tids.id_byte, tids.id_u3, inp.amount_sat)?;
        in_amt_vars.push(amt_vars);
        sum_in_lo += inp.amount_sat & 0xFF_FFFF;
        sum_in_hi += inp.amount_sat >> 24;

        let mut serial_vars = [0usize; 32];
        let mut salt_vars = [0usize; 32];
        for k in 0..32 {
            serial_vars[k] = cs.alloc_witness(Fp::new(inp.serial[k] as u32));
            enforce_byte(&mut cs, tids.id_byte, serial_vars[k]);
            salt_vars[k] = cs.alloc_witness(Fp::new(inp.salt[k] as u32));
            enforce_byte(&mut cs, tids.id_byte, salt_vars[k]);
        }

        // sc = sha256_compress(PQ_SER_IV, serial || salt) (1 compression!)
        let sc_vars =
            gadget_sha256_domain_64(&mut cs, tids, PQ_SER_IV, &serial_vars, &salt_vars);

        // leaf = tagged_hash("BarkShield/PQ/Leaf/v1", amt_be[8] || sc[32])
        let mut leaf_msg = [0usize; 40];
        leaf_msg[0..8].copy_from_slice(&amt_vars);
        leaf_msg[8..40].copy_from_slice(&sc_vars);
        let mut cur_node =
            gadget_tagged_hash_short(&mut cs, tids, "BarkShield/PQ/Leaf/v1", &leaf_msg);

        // nf = tagged_hash("BarkShield/PQ/NF/v1", serial) == pub_nfs[i]
        let nf_vars =
            gadget_tagged_hash_short(&mut cs, tids, "BarkShield/PQ/NF/v1", &serial_vars);
        for k in 0..32 {
            cs.enforce_eq(LinearComb::var(nf_vars[k]), LinearComb::var(pub_nfs[i][k]));
        }

        // Merkle path climbing with zero-leakage conditional swap (Lean: `merkle_cond_swap_sound`)
        let mut idx = inp.leaf_index;
        for lvl in 0..shape.merkle_depth {
            let dir_u32 = (idx & 1) as u32;
            let dir_v = cs.alloc_witness(Fp::new(dir_u32));
            cs.enforce_bool(dir_v);

            let sib_bytes = inp.merkle_path[lvl];
            let mut left = [0usize; 32];
            let mut right = [0usize; 32];
            for k in 0..32 {
                let sib_v = cs.alloc_witness(Fp::new(sib_bytes[k] as u32));
                enforce_byte(&mut cs, tids.id_byte, sib_v);
                let cur_val = cs.z[cur_node[k]];
                let sib_val = cs.z[sib_v];
                let (l_val, r_val) = if dir_u32 == 0 {
                    (cur_val, sib_val)
                } else {
                    (sib_val, cur_val)
                };
                let l_v = cs.alloc_witness(l_val);
                let r_v = cs.alloc_witness(r_val);

                // Constraint 1: dir * (sib - cur) = left - cur
                let mut diff_sc = LinearComb::var(sib_v);
                diff_sc.add_term(cur_node[k], -Fp::ONE);
                let mut diff_lc = LinearComb::var(l_v);
                diff_lc.add_term(cur_node[k], -Fp::ONE);
                cs.enforce(LinearComb::var(dir_v), diff_sc, diff_lc);

                // Constraint 2: left + right = cur + sib
                let mut sum_lr = LinearComb::var(l_v);
                sum_lr.add_term(r_v, Fp::ONE);
                let mut sum_cs = LinearComb::var(cur_node[k]);
                sum_cs.add_term(sib_v, Fp::ONE);
                cs.enforce_eq(sum_lr, sum_cs);

                left[k] = l_v;
                right[k] = r_v;
            }
            cur_node = gadget_sha256_domain_64(&mut cs, tids, PQ_NODE_IV, &left, &right);
            idx >>= 1;
        }

        // Final root equality: cur_node == pub_root
        for k in 0..32 {
            cs.enforce_eq(LinearComb::var(cur_node[k]), LinearComb::var(pub_root[k]));
        }
    }

    // 3. Prove every hidden change voucher leaf commitment
    let mut chg_amt_vars = Vec::with_capacity(shape.n_chg);
    let mut sum_chg_lo: u64 = 0;
    let mut sum_chg_hi: u64 = 0;
    for j in 0..shape.n_chg {
        let amt_vars =
            alloc_private_amount_51(&mut cs, tids.id_byte, tids.id_u3, wit.change_amounts[j])?;
        chg_amt_vars.push(amt_vars);
        sum_chg_lo += wit.change_amounts[j] & 0xFF_FFFF;
        sum_chg_hi += wit.change_amounts[j] >> 24;

        let mut sc_vars = [0usize; 32];
        for k in 0..32 {
            sc_vars[k] = cs.alloc_witness(Fp::new(wit.change_serial_commits[j][k] as u32));
            enforce_byte(&mut cs, tids.id_byte, sc_vars[k]);
        }
        let mut leaf_msg = [0usize; 40];
        leaf_msg[0..8].copy_from_slice(&amt_vars);
        leaf_msg[8..40].copy_from_slice(&sc_vars);
        let chg_leaf =
            gadget_tagged_hash_short(&mut cs, tids, "BarkShield/PQ/Leaf/v1", &leaf_msg);
        for k in 0..32 {
            cs.enforce_eq(
                LinearComb::var(chg_leaf[k]),
                LinearComb::var(pub_chg_commits[j][k]),
            );
        }
    }

    // 4. Exact 51-bit Two-Limb Conservation mod KOALA_P (Lean: `koala_51bit_limb_conservation_exact`)
    //    Low 24-bit limb:  sum(in_lo) + 8*2^24 == out_lo + fee_lo + sum(chg_lo) + c_biased*2^24
    //    High 27-bit limb: sum(in_hi) + c_biased == out_hi + fee_hi + sum(chg_hi) + 8
    //    Carry check:      c_biased ∈ T_u4 ([0..15])
    let rhs_lo_sum =
        (stmt.public_out_sat & 0xFF_FFFF) + (stmt.fee_sat & 0xFF_FFFF) + sum_chg_lo;
    let lhs_lo_biased = sum_in_lo + 8 * (1u64 << 24);
    let c_biased_val: u32 = if stmt_and_witness.is_some() {
        if lhs_lo_biased < rhs_lo_sum {
            return Err("PQ voucher low-limb balance underflow");
        }
        let diff = lhs_lo_biased - rhs_lo_sum;
        if (diff & 0xFF_FFFF) != 0 {
            return Err("PQ voucher exact integer value conservation failed");
        }
        let cb = diff >> 24;
        if cb >= 16 {
            return Err("PQ voucher conservation carry out of range");
        }
        // Authoritative delegation to `ark_shield_verified_core::koala_gadgets::koala_51bit_limb_check`
        // (exact 24-bit lo / 27-bit hi conservation + KOALA_P non-wraparound bounds) before proving!
        let mut in_lo = Vec::with_capacity(shape.n_in);
        let mut in_hi = Vec::with_capacity(shape.n_in);
        for i in 0..shape.n_in {
            let amt = wit.inputs[i].amount_sat;
            in_lo.push(amt & 0xFF_FFFF);
            in_hi.push(amt >> 24);
        }
        let mut out_lo = Vec::with_capacity(2 + shape.n_chg);
        let mut out_hi = Vec::with_capacity(2 + shape.n_chg);
        out_lo.push(stmt.public_out_sat & 0xFF_FFFF);
        out_hi.push(stmt.public_out_sat >> 24);
        out_lo.push(stmt.fee_sat & 0xFF_FFFF);
        out_hi.push(stmt.fee_sat >> 24);
        for j in 0..shape.n_chg {
            let amt = wit.change_amounts[j];
            out_lo.push(amt & 0xFF_FFFF);
            out_hi.push(amt >> 24);
        }
        if !ark_shield_verified_core::koala_gadgets::koala_51bit_limb_check(
            &in_lo, &in_hi, &out_lo, &out_hi, cb,
        ) {
            return Err("PQ voucher exact integer value conservation failed");
        }
        // Keep high-limb sum check consistent
        let rhs_hi_sum = (stmt.public_out_sat >> 24) + (stmt.fee_sat >> 24) + sum_chg_hi + 8;
        debug_assert_eq!(sum_in_hi + cb, rhs_hi_sum);
        cb as u32
    } else {
        8u32
    };

    let c_biased_v = cs.alloc_witness(Fp::new(c_biased_val));
    enforce_u4(&mut cs, tids.id_u4, c_biased_v);

    // Low-limb R1CS constraint
    let mut lo_lhs = LinearComb::constant(Fp::new(8 * 16_777_216));
    for av in &in_amt_vars {
        lo_lhs.add_lc(&amount_lo24_lc(av), Fp::ONE);
    }
    let mut lo_rhs = amount_lo24_lc(&pub_out_vars);
    lo_rhs.add_lc(&amount_lo24_lc(&pub_fee_vars), Fp::ONE);
    for cv in &chg_amt_vars {
        lo_rhs.add_lc(&amount_lo24_lc(cv), Fp::ONE);
    }
    lo_rhs.add_term(c_biased_v, Fp::new(16_777_216));
    cs.enforce_eq(lo_lhs, lo_rhs);

    // High-limb R1CS constraint
    let mut hi_lhs = LinearComb::var(c_biased_v);
    for av in &in_amt_vars {
        hi_lhs.add_lc(&amount_hi27_lc(av), Fp::ONE);
    }
    let mut hi_rhs = LinearComb::constant(Fp::new(8));
    hi_rhs.add_lc(&amount_hi27_lc(&pub_out_vars), Fp::ONE);
    hi_rhs.add_lc(&amount_hi27_lc(&pub_fee_vars), Fp::ONE);
    for cv in &chg_amt_vars {
        hi_rhs.add_lc(&amount_hi27_lc(cv), Fp::ONE);
    }
    cs.enforce_eq(hi_lhs, hi_rhs);

    Ok((cs, journal, pub_inputs))
}

/// Whole-circuit structural soundness auditor: checks that EVERY SINGLE private witness
/// variable (`v >= 1 + cs.num_pub`) appears in at least one R1CS constraint or LogUp lookup!
/// Returns `(total_private_vars, num_r1cs_constraints, num_logup_lookups, required_log_w)`.
pub fn audit_pq_voucher_circuit_soundness(
    cs: &ConstraintSystem,
) -> Result<(usize, usize, usize, u32), String> {
    let first_priv = 1 + cs.num_pub;
    let total_priv = cs.z.len() - first_priv;
    let mut constrained = vec![false; cs.z.len()];
    for (a, b, c) in &cs.constraints {
        for &(v, _) in &a.terms {
            constrained[v] = true;
        }
        for &(v, _) in &b.terms {
            constrained[v] = true;
        }
        for &(v, _) in &c.terms {
            constrained[v] = true;
        }
    }
    for lq in &cs.lookups {
        for col in &lq.cols {
            for &(v, _) in &col.terms {
                constrained[v] = true;
            }
        }
    }
    let mut unconstrained_vars = Vec::new();
    for v in first_priv..cs.z.len() {
        if !constrained[v] {
            unconstrained_vars.push(v);
        }
    }
    if !unconstrained_vars.is_empty() {
        return Err(format!(
            "SOUNDNESS AUDIT FAILED: {} unconstrained private witness vars (first: {:?})",
            unconstrained_vars.len(),
            &unconstrained_vars[..unconstrained_vars.len().min(10)]
        ));
    }
    Ok((
        total_priv,
        cs.constraints.len(),
        cs.lookups.len(),
        zk_required_log_w(cs),
    ))
}

/// Real Zero-Knowledge KoalaBear `F_{p^5}` WHIR-STARK Prover for `HashStarkVoucherBackend`!
pub struct WhirStarkVoucherProver {
    pub profile: PqStarkProfile,
}

impl WhirStarkVoucherProver {
    pub fn new(profile: PqStarkProfile) -> Self {
        Self { profile }
    }

    /// Generate a real Zero-Knowledge WHIR-STARK proof (`"BSPQ" || ver || profile || depth || stark_bytes`)
    /// and zeroize all private witness slots in RAM immediately after proving!
    pub fn prove_voucher_spend(
        &self,
        stmt: &PqVoucherStarkStatement,
        witness: &PqVoucherPrivateWitness,
    ) -> Result<(Vec<u8>, SpartanWhirStats), &'static str> {
        if witness.inputs.is_empty() {
            return Err("need at least 1 input voucher");
        }
        let merkle_depth = witness.inputs[0].merkle_path.len();
        let shape = VoucherCircuitShape {
            n_in: witness.inputs.len(),
            n_chg: witness.change_amounts.len(),
            merkle_depth,
        };
        let (mut cs, journal, _pub_inputs) = build_pq_voucher_cs(shape, Some((stmt, witness)))?;
        let log_w = zk_required_log_w(&cs);
        let cfg = self.profile.build_whir_config(log_w);
        let (raw_proof, stats) = spartan_whir_prove(&cs, &journal, &cfg);
        zeroize_fp(&mut cs.z);

        let mut framed = Vec::with_capacity(7 + raw_proof.len());
        framed.extend_from_slice(&PQ_VOUCHER_PROOF_MAGIC);
        framed.push(PQ_VOUCHER_PROOF_VERSION);
        framed.push(self.profile as u8);
        framed.push(merkle_depth as u8);
        framed.extend_from_slice(&raw_proof);
        Ok((framed, stats))
    }
}

/// Cached public circuit template and WHIR configuration held behind `Arc` so concurrent
/// verification never observes a lock-drop eviction race after [`WhirStarkVoucherVerifier::prewarm_shape`].
pub struct CachedCircuitData {
    pub cs: ConstraintSystem,
    pub cfg: WhirConfig,
}

struct BoundedVerifierCache {
    map: HashMap<VoucherCircuitShape, Arc<CachedCircuitData>>,
    order: VecDeque<VoucherCircuitShape>,
    max_entries: usize,
}

impl BoundedVerifierCache {
    fn new(max_entries: usize) -> Self {
        Self {
            map: HashMap::new(),
            order: VecDeque::new(),
            max_entries: max_entries.max(1),
        }
    }

    fn insert(&mut self, shape: VoucherCircuitShape, val: Arc<CachedCircuitData>) {
        if self.map.contains_key(&shape) {
            self.map.insert(shape, val);
            return;
        }
        while self.map.len() >= self.max_entries {
            if let Some(evicted) = self.order.pop_front() {
                self.map.remove(&evicted);
            } else {
                break;
            }
        }
        self.order.push_back(shape);
        self.map.insert(shape, val);
    }
}

/// Real Zero-Knowledge KoalaBear `F_{p^5}` WHIR-STARK Verifier implementing `StarkVoucherVerifier`!
///
/// Caches up to [`MAX_VERIFIER_CACHE_SHAPES`] prebuilt public `Arc<CachedCircuitData>`
/// templates per `(n_in, n_chg, depth)` with FIFO eviction (preventing 320-shape OOM DoS)
/// so verifying repeated proofs in a round takes `< 10 ms` per proof with bounded RAM!
pub struct WhirStarkVoucherVerifier {
    pub required_profile: PqStarkProfile,
    cache: RwLock<BoundedVerifierCache>,
}

impl WhirStarkVoucherVerifier {
    pub fn new(required_profile: PqStarkProfile) -> Self {
        Self::with_cache_capacity(required_profile, MAX_VERIFIER_CACHE_SHAPES)
    }

    pub fn with_cache_capacity(required_profile: PqStarkProfile, max_entries: usize) -> Self {
        Self {
            required_profile,
            cache: RwLock::new(BoundedVerifierCache::new(max_entries)),
        }
    }

    /// Number of circuit templates currently held in the bounded verifier cache.
    pub fn cached_shape_count(&self) -> usize {
        self.cache.read().map(|g| g.map.len()).unwrap_or(0)
    }

    /// Pre-warm a `(n_in, n_chg, merkle_depth)` circuit template in the bounded verifier cache
    /// and return its `Arc<CachedCircuitData>` directly (zero lock-drop eviction race!).
    pub fn prewarm_shape(
        &self,
        shape: VoucherCircuitShape,
    ) -> Result<Arc<CachedCircuitData>, &'static str> {
        shape.validate()?;
        {
            let guard = self.cache.read().map_err(|_| "verifier cache poisoned")?;
            if let Some(existing) = guard.map.get(&shape) {
                return Ok(Arc::clone(existing));
            }
        }
        let (cs_tmpl, _, _) = build_pq_voucher_cs(shape, None)?;
        let log_w = zk_required_log_w(&cs_tmpl);
        let cfg = self.required_profile.build_whir_config(log_w);
        let entry = Arc::new(CachedCircuitData { cs: cs_tmpl, cfg });
        let mut guard = self.cache.write().map_err(|_| "verifier cache poisoned")?;
        guard.insert(shape, Arc::clone(&entry));
        Ok(entry)
    }

    fn verify_with_optional_depth(
        &self,
        stmt: &PqVoucherStarkStatement,
        proof_bytes: &[u8],
        expected_merkle_depth: Option<usize>,
    ) -> Result<(), &'static str> {
        let (prof_u8, depth_u8) =
            ark_shield_verified_core::wire_framing::check_bspq_header(proof_bytes)?;
        let prof = PqStarkProfile::from_u8(prof_u8)
            .ok_or("PQ WHIR-STARK unknown security profile")?;
        if prof != self.required_profile {
            return Err("PQ WHIR-STARK security profile mismatch / downgrade rejected");
        }
        let merkle_depth = depth_u8 as usize;
        if let Some(exp_d) = expected_merkle_depth {
            if merkle_depth != exp_d {
                return Err("PQ WHIR-STARK merkle_depth does not match expected tree height");
            }
        }
        let raw_proof = &proof_bytes[7..];
        if raw_proof.len() < 32 {
            return Err("PQ WHIR-STARK proof payload too short");
        }

        if stmt.public_out_sat >= VALUE_BOUND || stmt.fee_sat >= VALUE_BOUND {
            return Err("PQ WHIR-STARK public amount exceeds 51-bit bound");
        }
        let shape = VoucherCircuitShape {
            n_in: stmt.nullifiers.len(),
            n_chg: stmt.change_leaf_commits.len(),
            merkle_depth,
        };
        shape.validate()?;

        // Obtain `Arc<CachedCircuitData>` atomically — even if another thread evicts `shape` from
        // the bounded FIFO cache right after `prewarm_shape`, this `Arc` stays live!
        let cached = {
            let guard = self.cache.read().map_err(|_| "verifier cache poisoned")?;
            guard.map.get(&shape).cloned()
        };
        let cached = match cached {
            Some(entry) => entry,
            None => self.prewarm_shape(shape)?,
        };
        let (journal, pub_inputs) = encode_pq_voucher_publics(stmt, merkle_depth);
        spartan_whir_verify(&cached.cs, &journal, &pub_inputs, &cached.cfg, raw_proof)
    }
}

impl StarkVoucherVerifier for WhirStarkVoucherVerifier {
    fn verify_voucher_stark(
        &self,
        stmt: &PqVoucherStarkStatement,
        proof_bytes: &[u8],
    ) -> Result<(), &'static str> {
        self.verify_with_optional_depth(stmt, proof_bytes, None)
    }

    fn verify_voucher_stark_with_depth(
        &self,
        stmt: &PqVoucherStarkStatement,
        proof_bytes: &[u8],
        expected_merkle_depth: usize,
    ) -> Result<(), &'static str> {
        self.verify_with_optional_depth(stmt, proof_bytes, Some(expected_merkle_depth))
    }
}
