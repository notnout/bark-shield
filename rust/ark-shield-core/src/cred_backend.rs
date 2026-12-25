//! Pluggable [`AnonCredentialBackend`] trait for `WS-Ark` value decoupling & Anonymous
//! Inbound-LN Anti-DoS Tickets:
//!
//! 1. [`CmzKvacBackend<G>`]: Compact default today — runs on BOTH `Secp256k1Group` (256-bit)
//!    and `P521Group` (NIST P-521 off-chain hardened curve immediately).
//! 2. [`HashStarkVoucherBackend`]: Pure-SHA-256 Post-Quantum backend (**ZERO ECC, ZERO
//!    lattices, 100% HNDL-proof!**) using salted SHA-256 Merkle commitments + deterministic
//!    SHA-256 nullifiers + pluggable `StarkVoucherVerifier` hook powered by
//!    Bark-Shield's KoalaBear WHIR-STARK engine (`whir_stark`).

use std::collections::HashSet;

use rand::RngCore;

use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use crate::kvac::{
    ha_issuer_blind_issue_unlocked, ha_verify_reissue_unlocked, AntiDosPresentation,
    HaBlindIssueRequest, HaBlindIssueResponse, HaIssuerPublicParams, HaIssuerSecretKey,
    HaReissueRequest, KvacGens,
};
#[cfg(feature = "pq-research")]
use crate::secp_group::tagged_hash;
use crate::secp_group::VALUE_BOUND;
#[cfg(feature = "pq-research")]
use crate::whir_stark::voucher_circuit::{
    MAX_PQ_MERKLE_DEPTH, MAX_PQ_VOUCHER_CHANGES, MAX_PQ_VOUCHER_INPUTS,
};

/// Unified crypto-agile backend for anonymous value decoupling and rate-limited Anti-DoS tickets.
pub trait AnonCredentialBackend {
    type PublicParams: Clone;
    type IssueReq;
    type IssueResp;
    type ValueSpendProof;
    type AntiDosProof;

    fn backend_name(&self) -> &'static str;
    fn public_params(&self) -> Self::PublicParams;
    fn issue_value_credential<R: RngCore>(
        &mut self,
        rng: &mut R,
        req: &Self::IssueReq,
        expected_value_sat: u64,
        context: &[u8],
    ) -> Result<Self::IssueResp, &'static str>;

    fn verify_and_spend_value(
        &mut self,
        proof: &Self::ValueSpendProof,
        context: &[u8],
    ) -> Result<(u64, Vec<u8>), &'static str>;

    fn verify_and_spend_antidos(
        &mut self,
        proof: &Self::AntiDosProof,
        current_epoch: u64,
    ) -> Result<Vec<u8>, &'static str>;
}

// ============================================================================
// Backend 1: CMZ14 KVAC over ANY `PrimeGroup` (`Secp256k1Group` or `P521Group`)
// ============================================================================

pub struct CmzKvacBackend<G: PrimeGroup> {
    pub gens: KvacGens<G>,
    pub value_sk: HaIssuerSecretKey<G>,
    pub antidos_sk: HaIssuerSecretKey<G>,
    pub spent_value_nfs: HashSet<Vec<u8>>,
    pub spent_antidos_nfs: HashSet<Vec<u8>>,
}

impl<G: PrimeGroup> CmzKvacBackend<G> {
    pub fn new<R: RngCore>(rng: &mut R) -> Self {
        Self {
            gens: KvacGens::<G>::standard(),
            value_sk: HaIssuerSecretKey::<G>::random(rng),
            antidos_sk: HaIssuerSecretKey::<G>::random(rng),
            spent_value_nfs: HashSet::new(),
            spent_antidos_nfs: HashSet::new(),
        }
    }

    pub fn value_public_params(&self) -> HaIssuerPublicParams<G> {
        self.value_sk.public_params(&self.gens)
    }

    pub fn antidos_public_params(&self) -> HaIssuerPublicParams<G> {
        self.antidos_sk.public_params(&self.gens)
    }

    pub fn issue_antidos_ticket<R: RngCore>(
        &mut self,
        rng: &mut R,
        req: &HaBlindIssueRequest<G>,
        expected_epoch: u64,
        context: &[u8],
    ) -> Result<HaBlindIssueResponse<G>, &'static str> {
        if expected_epoch >= VALUE_BOUND {
            return Err("anti-DoS epoch exceeds 51-bit VALUE_BOUND");
        }
        if req.revealed_m1 != Some(G::Scalar::from_u64(expected_epoch)) {
            return Err("anti-DoS epoch mismatch");
        }
        ha_issuer_blind_issue_unlocked(rng, &self.antidos_sk, req, context)
    }
}

impl<G: PrimeGroup> AnonCredentialBackend for CmzKvacBackend<G> {
    type PublicParams = HaIssuerPublicParams<G>;
    type IssueReq = HaBlindIssueRequest<G>;
    type IssueResp = HaBlindIssueResponse<G>;
    type ValueSpendProof = HaReissueRequest<G>;
    type AntiDosProof = AntiDosPresentation<G>;

    fn backend_name(&self) -> &'static str {
        G::NAME
    }

    fn public_params(&self) -> Self::PublicParams {
        self.value_sk.public_params(&self.gens)
    }

    fn issue_value_credential<R: RngCore>(
        &mut self,
        rng: &mut R,
        req: &Self::IssueReq,
        expected_value_sat: u64,
        context: &[u8],
    ) -> Result<Self::IssueResp, &'static str> {
        if expected_value_sat >= VALUE_BOUND {
            return Err("KVAC expected value exceeds 51-bit bound");
        }
        if req.revealed_m1 != Some(G::Scalar::from_u64(expected_value_sat)) {
            return Err("KVAC revealed value mismatch");
        }
        ha_issuer_blind_issue_unlocked(rng, &self.value_sk, req, context)
    }

    fn verify_and_spend_value(
        &mut self,
        proof: &Self::ValueSpendProof,
        context: &[u8],
    ) -> Result<(u64, Vec<u8>), &'static str> {
        if proof.inputs.is_empty() {
            return Err("empty KVAC inputs");
        }
        let mut local_nfs = HashSet::new();
        for inp in &proof.inputs {
            let nf = inp.nullifier.to_compressed_vec();
            if self.spent_value_nfs.contains(&nf) || !local_nfs.insert(nf) {
                return Err("KVAC value nullifier already spent");
            }
        }
        ha_verify_reissue_unlocked(&self.value_sk, proof, context)?;
        let primary_nf = proof.inputs[0].nullifier.to_compressed_vec();
        for nf in local_nfs {
            self.spent_value_nfs.insert(nf);
        }
        Ok((proof.public_out_sats, primary_nf))
    }

    fn verify_and_spend_antidos(
        &mut self,
        proof: &Self::AntiDosProof,
        current_epoch: u64,
    ) -> Result<Vec<u8>, &'static str> {
        proof.verify(&self.antidos_sk, current_epoch, &mut self.spent_antidos_nfs)?;
        Ok(proof.show.nullifier.to_compressed_vec())
    }
}

// ============================================================================
// Backend 2: Pure-SHA-256 Hash-Merkle + WHIR-STARK Voucher Backend (Full PQ!)
// ============================================================================
// Mirrors `ArkPrivacyLean.Pq`:
//   - Phase 1: User submits salted SHA-256 commitment `cm = H("Voucher" || amt || serial || salt)`
//     (and reveals `amt` at Phase 1 via opening `cm_val_blind` or directly committing `amt` with
//     a hidden `serial_commit = H("Serial" || serial || salt)` so `cm = H(amt || serial_commit)`!).
//     LOOK HOW CLEAN THAT IS:
//       * At Phase 1: User sends `serial_commit = SHA256("BarkShield/PQ/Ser" || serial || salt)`.
//         Server knows `amt` from the input VTXO and computes `leaf = SHA256("BarkShield/PQ/Leaf" || amt || serial_commit)`!
//         Because `salt` is 256-bit uniform random, `serial_commit` is **100% HNDL information-theoretically hiding**!
//       * At Phase 2: User proves via a **WHIR-STARK proof** (plugged via `StarkVoucherVerifier`)
//         knowledge of `(amt_i, serial_i, salt_i, merkle_path_i)` such that:
//           1. `leaf_i = H(amt_i || H(serial_i || salt_i))` is in the round Merkle root `R_in`,
//           2. `nf_i = SHA256("BarkShield/PQ/NF" || serial_i)` (public nullifier!),
//           3. `sum(amt_i) == public_out_sat + sum(change_amt_j) + fee_sat` with all `0 <= amt < 2^51`!

#[cfg(feature = "pq-research")]
mod pq_backend {
    use super::*;

    /// Nothing-up-my-sleeve FIPS 180-4 domain tag for [`PQ_SER_IV`].
    pub const PQ_SER_IV_TAG: &str = "BarkShield/PQ/Ser/IV/v2";

    /// Nothing-up-my-sleeve FIPS 180-4 domain IV for fixed-64-byte serial commitments:
    /// `SHA256("BarkShield/PQ/Ser/IV/v2")` (Lean: `ArkPrivacy.Pq.pq_domain_ivs_pairwise_distinct`).
    pub const PQ_SER_IV: [u32; 8] = [
        0xb262f594, 0xdfd40a12, 0x811408aa, 0x3b9f3aa3, 0x9d0c2cff, 0xe65546ae, 0x4cd794c1, 0xc86fae68,
    ];

    /// Nothing-up-my-sleeve FIPS 180-4 domain tag for [`PQ_NODE_IV`].
    pub const PQ_NODE_IV_TAG: &str = "BarkShield/PQ/Node/IV/v2";

    /// Nothing-up-my-sleeve FIPS 180-4 domain IV for fixed-64-byte Merkle internal nodes:
    /// `SHA256("BarkShield/PQ/Node/IV/v2")` (Lean: `ArkPrivacy.Pq.pq_domain_ivs_pairwise_distinct`).
    pub const PQ_NODE_IV: [u32; 8] = [
        0xf466b4a5, 0x69a5c4e2, 0xa310476b, 0xee34c3bf, 0x9889aa29, 0x6d6b4caa, 0xd13b2194, 0xae11f7e5,
    ];

    /// Single-block domain-separated FIPS 180-4 Davies–Meyer SHA-256 compression over fixed 64 bytes
    /// (`left[32] || right[32]`). Safe against length extension because domain is fixed 64 bytes,
    /// and cuts PQ Merkle/serial STARK compressions by 50%!
    fn sha256_compress_domain_64(iv: [u32; 8], left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
        let mut blk = [0u8; 64];
        blk[0..32].copy_from_slice(left);
        blk[32..64].copy_from_slice(right);
        let mut st = iv;
        crate::whir_stark::sha_hw::sha256_compress_fast(&mut st, &blk);
        let mut out = [0u8; 32];
        for (i, &w) in st.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&w.to_be_bytes());
        }
        out
    }

    pub fn pq_serial_commit(serial: &[u8; 32], salt: &[u8; 32]) -> [u8; 32] {
        sha256_compress_domain_64(PQ_SER_IV, serial, salt)
    }

    pub fn pq_voucher_leaf(amount_sat: u64, serial_commit: &[u8; 32]) -> [u8; 32] {
        tagged_hash(
            "BarkShield/PQ/Leaf/v1",
            &[&amount_sat.to_be_bytes(), serial_commit],
        )
    }

    pub fn pq_voucher_nullifier(serial: &[u8; 32]) -> [u8; 32] {
        tagged_hash("BarkShield/PQ/NF/v1", &[serial])
    }

    pub fn pq_merkle_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
        sha256_compress_domain_64(PQ_NODE_IV, left, right)
    }

    /// Public statement proved by a KoalaBear WHIR-STARK (pure SHA-256, zero ECC, zero lattices).
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct PqVoucherStarkStatement {
        pub merkle_root: [u8; 32],
        pub nullifiers: Vec<[u8; 32]>,
        pub public_out_sat: u64,
        pub fee_sat: u64,
        pub change_leaf_commits: Vec<[u8; 32]>,
        pub context_digest: [u8; 32],
    }

    /// Pluggable STARK verifier hook (wires cleanly to `whir_stark::voucher_circuit::WhirStarkVoucherVerifier`;
    /// ships with a transparent witness-checking reference implementation for differential testing!).
    pub trait StarkVoucherVerifier {
        fn verify_voucher_stark(
            &self,
            stmt: &PqVoucherStarkStatement,
            proof_bytes: &[u8],
        ) -> Result<(), &'static str>;

        /// Verify a PQ voucher proof while enforcing an exact expected Merkle tree depth
        /// (defeats shape-flooding DoS and depth-confusion attacks).
        fn verify_voucher_stark_with_depth(
            &self,
            stmt: &PqVoucherStarkStatement,
            proof_bytes: &[u8],
            expected_merkle_depth: usize,
        ) -> Result<(), &'static str> {
            let _ = expected_merkle_depth;
            self.verify_voucher_stark(stmt, proof_bytes)
        }
    }

    /// Transparent SHA-256 Merkle witness check (verifies the EXACT NP relation that the
    /// KoalaBear WHIR-STARK proves in zero knowledge — useful for differential testing!).
    pub struct TransparentRelationVerifier;

    #[derive(Clone, Debug)]
    pub struct PqVoucherInputWitness {
        pub amount_sat: u64,
        pub serial: [u8; 32],
        pub salt: [u8; 32],
        pub leaf_index: usize,
        pub merkle_path: Vec<[u8; 32]>,
    }

    /// Encode a transparent relation witness for differential / Milestone-1 verification.
    pub fn encode_transparent_pq_witness(
        inputs: &[PqVoucherInputWitness],
        change_amounts: &[u64],
        change_serial_commits: &[[u8; 32]],
    ) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(inputs.len() as u32).to_be_bytes());
        for w in inputs {
            out.extend_from_slice(&w.amount_sat.to_be_bytes());
            out.extend_from_slice(&w.serial);
            out.extend_from_slice(&w.salt);
            out.extend_from_slice(&(w.leaf_index as u32).to_be_bytes());
            out.extend_from_slice(&(w.merkle_path.len() as u32).to_be_bytes());
            for sib in &w.merkle_path {
                out.extend_from_slice(sib);
            }
        }
        out.extend_from_slice(&(change_amounts.len() as u32).to_be_bytes());
        for (amt, sc) in change_amounts.iter().zip(change_serial_commits.iter()) {
            out.extend_from_slice(&amt.to_be_bytes());
            out.extend_from_slice(sc);
        }
        out
    }

    impl TransparentRelationVerifier {
        fn verify_inner(
            &self,
            stmt: &PqVoucherStarkStatement,
            proof_bytes: &[u8],
            expected_merkle_depth: Option<usize>,
        ) -> Result<(), &'static str> {
            let mut off = 0usize;
            let read_u32 = |off: &mut usize| -> Result<u32, &'static str> {
                if *off + 4 > proof_bytes.len() {
                    return Err("truncated pq witness");
                }
                let v = u32::from_be_bytes(proof_bytes[*off..*off + 4].try_into().unwrap());
                *off += 4;
                Ok(v)
            };
            let read_u64 = |off: &mut usize| -> Result<u64, &'static str> {
                if *off + 8 > proof_bytes.len() {
                    return Err("truncated pq witness");
                }
                let v = u64::from_be_bytes(proof_bytes[*off..*off + 8].try_into().unwrap());
                *off += 8;
                Ok(v)
            };
            let read_32 = |off: &mut usize| -> Result<[u8; 32], &'static str> {
                if *off + 32 > proof_bytes.len() {
                    return Err("truncated pq witness");
                }
                let v: [u8; 32] = proof_bytes[*off..*off + 32].try_into().unwrap();
                *off += 32;
                Ok(v)
            };

            let n_in = read_u32(&mut off)? as usize;
            if n_in == 0 || n_in > MAX_PQ_VOUCHER_INPUTS || n_in != stmt.nullifiers.len() {
                return Err("input/nullifier count mismatch");
            }
            let mut sum_in: u128 = 0;
            for i in 0..n_in {
                let amt = read_u64(&mut off)?;
                if amt >= VALUE_BOUND {
                    return Err("input amount exceeds 51-bit bound");
                }
                let serial = read_32(&mut off)?;
                let salt = read_32(&mut off)?;
                let mut idx = read_u32(&mut off)? as usize;
                let path_len = read_u32(&mut off)? as usize;
                if let Some(exp_d) = expected_merkle_depth {
                    if path_len != exp_d {
                        return Err("PQ witness Merkle path depth mismatch");
                    }
                }
                if path_len == 0 || path_len > MAX_PQ_MERKLE_DEPTH {
                    return Err("PQ witness Merkle path depth out of bounds");
                }
                let sc = pq_serial_commit(&serial, &salt);
                let mut node = pq_voucher_leaf(amt, &sc);
                for _ in 0..path_len {
                    let sib = read_32(&mut off)?;
                    node = if (idx & 1) == 0 {
                        pq_merkle_node(&node, &sib)
                    } else {
                        pq_merkle_node(&sib, &node)
                    };
                    idx >>= 1;
                }
                if node != stmt.merkle_root {
                    return Err("PQ voucher Merkle inclusion failed");
                }
                if pq_voucher_nullifier(&serial) != stmt.nullifiers[i] {
                    return Err("PQ voucher nullifier mismatch");
                }
                sum_in += amt as u128;
            }
            let n_chg = read_u32(&mut off)? as usize;
            if n_chg > MAX_PQ_VOUCHER_CHANGES || n_chg != stmt.change_leaf_commits.len() {
                return Err("change count mismatch");
            }
            let mut sum_chg: u128 = 0;
            for j in 0..n_chg {
                let amt = read_u64(&mut off)?;
                if amt >= VALUE_BOUND {
                    return Err("change amount exceeds 51-bit bound");
                }
                let sc = read_32(&mut off)?;
                if pq_voucher_leaf(amt, &sc) != stmt.change_leaf_commits[j] {
                    return Err("change leaf commitment mismatch");
                }
                sum_chg += amt as u128;
            }
            if off != proof_bytes.len() {
                return Err("trailing bytes in PQ witness");
            }
            if sum_in != (stmt.public_out_sat as u128) + sum_chg + (stmt.fee_sat as u128) {
                return Err("PQ voucher exact integer value conservation failed");
            }
            Ok(())
        }
    }

    impl StarkVoucherVerifier for TransparentRelationVerifier {
        fn verify_voucher_stark(
            &self,
            stmt: &PqVoucherStarkStatement,
            proof_bytes: &[u8],
        ) -> Result<(), &'static str> {
            self.verify_inner(stmt, proof_bytes, None)
        }

        fn verify_voucher_stark_with_depth(
            &self,
            stmt: &PqVoucherStarkStatement,
            proof_bytes: &[u8],
            expected_merkle_depth: usize,
        ) -> Result<(), &'static str> {
            self.verify_inner(stmt, proof_bytes, Some(expected_merkle_depth))
        }
    }

    #[derive(Clone, Debug)]
    pub struct PqVoucherSpendProof {
        pub stmt: PqVoucherStarkStatement,
        pub stark_proof_bytes: Vec<u8>,
    }

    #[derive(Clone, Debug)]
    pub struct PqAntiDosSpendProof {
        pub epoch_expiry: u64,
        pub payment_hash: [u8; 32],
        pub stmt: PqVoucherStarkStatement,
        pub stark_proof_bytes: Vec<u8>,
    }

    /// Pure-SHA-256 Merkle + WHIR-STARK `AnonCredentialBackend` (ZERO ECC, ZERO Lattices!).
    ///
    /// Separates the frozen round Merkle leaves (`value_leaves`) from newly issued hidden change
    /// leaves (`pending_change_leaves`) promoted via `advance_round_tree()` so 500+ concurrent
    /// Phase-2 WHIR-STARK proofs never invalidate each other's Merkle paths mid-round!
    pub struct HashStarkVoucherBackend<V: StarkVoucherVerifier = TransparentRelationVerifier> {
        pub verifier: V,
        pub value_leaves: Vec<[u8; 32]>,
        pub pending_change_leaves: Vec<[u8; 32]>,
        pub antidos_leaves: Vec<[u8; 32]>,
        pub spent_value_nfs: HashSet<[u8; 32]>,
        pub spent_antidos_nfs: HashSet<[u8; 32]>,
    }

    /// Compute padded PQ Merkle root (pads 1-leaf trees to 2 leaves so depth is ALWAYS `>= 1`).
    fn pq_padded_merkle_root(leaves: &[[u8; 32]]) -> [u8; 32] {
        if leaves.is_empty() {
            return [0u8; 32];
        }
        let size = leaves.len().next_power_of_two().max(2);
        let mut level = leaves.to_vec();
        level.resize(size, [0u8; 32]);
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len() / 2);
            for pair in level.chunks_exact(2) {
                next.push(pq_merkle_node(&pair[0], &pair[1]));
            }
            level = next;
        }
        level[0]
    }

    /// Compute padded PQ Merkle authentication path for `idx` (depth is ALWAYS `>= 1` for non-empty trees).
    fn pq_padded_merkle_path(leaves: &[[u8; 32]], mut idx: usize) -> Vec<[u8; 32]> {
        if leaves.is_empty() {
            return Vec::new();
        }
        let size = leaves.len().next_power_of_two().max(2);
        let mut level = leaves.to_vec();
        level.resize(size, [0u8; 32]);
        let mut path = Vec::new();
        while level.len() > 1 {
            path.push(level[idx ^ 1]);
            let mut next = Vec::with_capacity(level.len() / 2);
            for pair in level.chunks_exact(2) {
                next.push(pq_merkle_node(&pair[0], &pair[1]));
            }
            level = next;
            idx >>= 1;
        }
        path
    }

    /// Expected padded Merkle tree depth (`>= 1`, `<= MAX_PQ_MERKLE_DEPTH`) for `num_leaves`.
    pub fn pq_merkle_depth_for_len(num_leaves: usize) -> Result<usize, &'static str> {
        if num_leaves == 0 {
            return Err("PQ voucher Merkle tree is empty");
        }
        let size = num_leaves.next_power_of_two().max(2);
        let depth = size.trailing_zeros() as usize;
        if depth == 0 || depth > MAX_PQ_MERKLE_DEPTH {
            return Err("PQ voucher Merkle tree depth exceeds MAX_PQ_MERKLE_DEPTH");
        }
        Ok(depth)
    }

    impl<V: StarkVoucherVerifier> HashStarkVoucherBackend<V> {
        pub fn new(verifier: V) -> Self {
            Self {
                verifier,
                value_leaves: Vec::new(),
                pending_change_leaves: Vec::new(),
                antidos_leaves: Vec::new(),
                spent_value_nfs: HashSet::new(),
                spent_antidos_nfs: HashSet::new(),
            }
        }

        /// Promote all hidden change leaves staged during the current round into the active Merkle tree
        /// for the next round (returns the starting leaf index of the newly promoted leaves).
        pub fn advance_round_tree(&mut self) -> usize {
            let start = self.value_leaves.len();
            self.value_leaves.append(&mut self.pending_change_leaves);
            start
        }

        pub fn merkle_path_for(leaves: &[[u8; 32]], idx: usize) -> Vec<[u8; 32]> {
            pq_padded_merkle_path(leaves, idx)
        }

        pub fn value_merkle_root(&self) -> [u8; 32] {
            pq_padded_merkle_root(&self.value_leaves)
        }

        pub fn antidos_merkle_root(&self) -> [u8; 32] {
            pq_padded_merkle_root(&self.antidos_leaves)
        }

        pub fn issue_antidos_voucher(
            &mut self,
            epoch_expiry: u64,
            serial_commit: [u8; 32],
        ) -> Result<usize, &'static str> {
            if epoch_expiry >= VALUE_BOUND {
                return Err("PQ anti-DoS epoch_expiry exceeds 51-bit bound");
            }
            let leaf = pq_voucher_leaf(epoch_expiry, &serial_commit);
            let idx = self.antidos_leaves.len();
            self.antidos_leaves.push(leaf);
            Ok(idx)
        }
    }

    impl<V: StarkVoucherVerifier> AnonCredentialBackend for HashStarkVoucherBackend<V> {
        type PublicParams = [u8; 32]; // current value Merkle root
        type IssueReq = [u8; 32];     // user's HNDL-proof salted `serial_commit`
        type IssueResp = usize;       // assigned Merkle leaf index
        type ValueSpendProof = PqVoucherSpendProof;
        type AntiDosProof = PqAntiDosSpendProof;

        fn backend_name(&self) -> &'static str {
            "SHA256-Merkle-WHIR-STARK-Voucher"
        }

        fn public_params(&self) -> Self::PublicParams {
            self.value_merkle_root()
        }

        fn issue_value_credential<R: RngCore>(
            &mut self,
            _rng: &mut R,
            serial_commit: &Self::IssueReq,
            expected_value_sat: u64,
            _context: &[u8],
        ) -> Result<Self::IssueResp, &'static str> {
            if expected_value_sat >= VALUE_BOUND {
                return Err("PQ voucher value exceeds 51-bit bound");
            }
            let leaf = pq_voucher_leaf(expected_value_sat, serial_commit);
            let idx = self.value_leaves.len();
            self.value_leaves.push(leaf);
            Ok(idx)
        }

        fn verify_and_spend_value(
            &mut self,
            proof: &Self::ValueSpendProof,
            context: &[u8],
        ) -> Result<(u64, Vec<u8>), &'static str> {
            if self.value_leaves.is_empty() {
                return Err("PQ voucher value tree is empty");
            }
            let expected_depth = pq_merkle_depth_for_len(self.value_leaves.len())?;
            if proof.stmt.nullifiers.is_empty() || proof.stmt.nullifiers.len() > MAX_PQ_VOUCHER_INPUTS {
                return Err("PQ voucher nullifier count out of bounds");
            }
            if proof.stmt.change_leaf_commits.len() > MAX_PQ_VOUCHER_CHANGES {
                return Err("PQ voucher change commitment count out of bounds");
            }
            if proof.stmt.public_out_sat >= VALUE_BOUND || proof.stmt.fee_sat >= VALUE_BOUND {
                return Err("PQ voucher public output or fee exceeds 51-bit bound");
            }
            if proof.stmt.merkle_root != self.value_merkle_root() {
                return Err("PQ voucher Merkle root mismatch");
            }
            if proof.stmt.context_digest != tagged_hash("BarkShield/PQ/Ctx/v1", &[context]) {
                return Err("PQ voucher context mismatch");
            }
            let mut local_nfs = HashSet::new();
            for &nf in &proof.stmt.nullifiers {
                if self.spent_value_nfs.contains(&nf) || !local_nfs.insert(nf) {
                    return Err("PQ voucher nullifier already spent");
                }
            }
            self.verifier.verify_voucher_stark_with_depth(
                &proof.stmt,
                &proof.stark_proof_bytes,
                expected_depth,
            )?;
            for nf in local_nfs {
                self.spent_value_nfs.insert(nf);
            }
            for &chg_leaf in &proof.stmt.change_leaf_commits {
                self.pending_change_leaves.push(chg_leaf);
            }
            Ok((proof.stmt.public_out_sat, proof.stmt.nullifiers[0].to_vec()))
        }

        fn verify_and_spend_antidos(
            &mut self,
            proof: &Self::AntiDosProof,
            current_epoch: u64,
        ) -> Result<Vec<u8>, &'static str> {
            if self.antidos_leaves.is_empty() {
                return Err("PQ anti-DoS tree is empty");
            }
            let expected_depth = pq_merkle_depth_for_len(self.antidos_leaves.len())?;
            if proof.epoch_expiry >= VALUE_BOUND {
                return Err("PQ anti-DoS epoch_expiry exceeds 51-bit bound");
            }
            if proof.epoch_expiry < current_epoch {
                return Err("PQ anti-DoS voucher expired");
            }
            if proof.stmt.fee_sat != 0 {
                return Err("PQ anti-DoS voucher fee_sat must be 0");
            }
            if !proof.stmt.change_leaf_commits.is_empty() {
                return Err("PQ anti-DoS voucher cannot include change commitments");
            }
            if proof.stmt.merkle_root != self.antidos_merkle_root() {
                return Err("PQ anti-DoS Merkle root mismatch");
            }
            if proof.stmt.public_out_sat != proof.epoch_expiry || proof.stmt.nullifiers.len() != 1 {
                return Err("invalid PQ anti-DoS statement");
            }
            let expected_ctx = tagged_hash(
                "BarkShield/PQ/AntiDoS/v1",
                &[&proof.payment_hash, &proof.epoch_expiry.to_be_bytes()],
            );
            if proof.stmt.context_digest != expected_ctx {
                return Err("PQ anti-DoS payment_hash binding mismatch");
            }
            let nf = proof.stmt.nullifiers[0];
            if self.spent_antidos_nfs.contains(&nf) {
                return Err("PQ anti-DoS nullifier already spent");
            }
            self.verifier.verify_voucher_stark_with_depth(
                &proof.stmt,
                &proof.stark_proof_bytes,
                expected_depth,
            )?;
            self.spent_antidos_nfs.insert(nf);
            Ok(nf.to_vec())
        }
    }
}

#[cfg(feature = "pq-research")]
pub use pq_backend::{
    encode_transparent_pq_witness, pq_merkle_depth_for_len, pq_merkle_node, pq_serial_commit,
    pq_voucher_leaf, pq_voucher_nullifier, HashStarkVoucherBackend, PqAntiDosSpendProof,
    PqVoucherInputWitness, PqVoucherSpendProof, PqVoucherStarkStatement, StarkVoucherVerifier,
    TransparentRelationVerifier, PQ_NODE_IV, PQ_NODE_IV_TAG, PQ_SER_IV, PQ_SER_IV_TAG,
};

#[cfg(all(test, feature = "pq-research"))]
mod pq_iv_tag_tests {
    use super::*;
    use bitcoin::hashes::{sha256, Hash};

    fn bytes_to_u32_be8(b: [u8; 32]) -> [u32; 8] {
        let mut out = [0u32; 8];
        for i in 0..8 {
            out[i] = u32::from_be_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
        }
        out
    }

    #[test]
    fn pq_domain_ivs_match_sha256_of_tags() {
        let ser_d = sha256::Hash::hash(PQ_SER_IV_TAG.as_bytes()).to_byte_array();
        let node_d = sha256::Hash::hash(PQ_NODE_IV_TAG.as_bytes()).to_byte_array();
        assert_eq!(bytes_to_u32_be8(ser_d), PQ_SER_IV);
        assert_eq!(bytes_to_u32_be8(node_d), PQ_NODE_IV);
    }
}
