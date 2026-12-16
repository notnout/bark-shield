//! Pluggable [`ReceiptSigner`] trait for `RoundParams`, `OutputInclusionReceipt`,
//! `RoundProposal`, and signed `BlameAbort` — enabling seamless crypto-agile migration:
//!
//! 1. [`Bip340SchnorrSigner`]: `secp256k1` BIP-340 Schnorr (verified by real `libsecp256k1`, 64 B)
//! 2. [`P521SchnorrSigner`]: NIST `P-521` packed66 Schnorr (`66 B` packed pk `[y000000x]`, `132 B` sig, zero x-only parity flips, `U64_BE`-framed 66 B XOF, strict `s < P521_N`)
//! 3. [`ShrincsHashSigner`]: Pure-SHA-256 **SHRINCS-style** stateful WOTS+C / Merkle XMSS
//!    signer (`SHRINCS_TREE_HEIGHT = 11` -> `2,048` stateful leaves, `1,461 B` stateful sig,
//!    covering an entire 500-user × 4-output round without mid-round exhaustion!) with
//!    monotonic leaf counter + **strictly ONE-TIME-ONLY FORS emergency fallback** (`2,369 B`,
//!    tracked via `fors_spent: bool`!) + 16-byte `pk_seed` + `(tree_height, node_idx)` Merkle
//!    domain separation (`BarkShield/SHRINCS/Node/v3`) (ZERO ECC, ZERO lattices, mirrors
//!    `ArkPrivacyLean.Pq.shrincs_advance_preserves_safe`!).
//!
//!    **Honest PQ security level:** BOTH stateful `WOTS_HASH_LEN = 16` (`1,461 B`) AND emergency
//!    one-time `FORS 16×8` (`FORS_ELEM_LEN = 16`, `2,369 B`) instantiate NIST Category-1 `n = 16`
//!    hash chains/leaves, providing **128-bit classical / 64-bit Grover PQ** query security
//!    (upgrading to `n = 24` or `n = 32` byte elements is required for 96–128-bit Grover PQ!).

use rand::RngCore;
use zeroize::Zeroize;

#[cfg(feature = "p521")]
use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
#[cfg(feature = "p521")]
use crate::p521_group::{P521Group, P521Point, P521Scalar};
use crate::ptlc::{normalize_even_y, sign_bip340, verify_bip340_with_libsecp256k1};
#[cfg(feature = "pq-research")]
use crate::secp_group::{binary_merkle_path_indexed, binary_merkle_root_indexed, tagged_hash};
use crate::secp_group::Scalar;
use bitcoin::secp256k1::schnorr;

/// Unified crypto-agile signature backend for ASP receipts, proposals, and auth.
pub trait ReceiptSigner {
    fn scheme_id(&self) -> &'static str;
    fn public_key_bytes(&self) -> Vec<u8>;
    /// Convenience signing entry point. Stateful backends (such as [`ShrincsHashSigner`]) can
    /// exhaust their one-time leaves; callers MUST prefer [`Self::try_sign_digest`] so exhaustion
    /// surfaces as an explicit `Err` instead of an empty invalid signature.
    fn sign_digest<R: RngCore>(&mut self, rng: &mut R, digest: &[u8; 32]) -> Vec<u8>;
    /// Fallible signing entry point propagating stateful-signer exhaustion cleanly.
    fn try_sign_digest<R: RngCore>(
        &mut self,
        rng: &mut R,
        digest: &[u8; 32],
    ) -> Result<Vec<u8>, &'static str> {
        Ok(self.sign_digest(rng, digest))
    }
    fn verify_digest(pk_bytes: &[u8], digest: &[u8; 32], sig_bytes: &[u8]) -> bool;
}

// ============================================================================
// Backend 1: BIP-340 secp256k1 Schnorr (64 bytes, libsecp256k1 verified!)
// ============================================================================

#[derive(Clone)]
pub struct Bip340SchnorrSigner {
    secret: Scalar,
    xonly: [u8; 32],
}

impl Drop for Bip340SchnorrSigner {
    fn drop(&mut self) {
        self.secret.zeroize();
    }
}

impl Bip340SchnorrSigner {
    pub fn try_from_secret(secret: Scalar) -> Result<Self, &'static str> {
        let (_, _, xonly, _) = normalize_even_y(secret)?;
        Ok(Self { secret, xonly })
    }

    pub fn from_secret(secret: Scalar) -> Self {
        Self::try_from_secret(secret).expect("non-zero BIP-340 signer secret")
    }

    pub fn random<R: RngCore>(rng: &mut R) -> Self {
        Self::from_secret(Scalar::random(rng))
    }

    pub fn secret(&self) -> Scalar {
        self.secret
    }

    pub fn xonly(&self) -> [u8; 32] {
        self.xonly
    }
}

impl ReceiptSigner for Bip340SchnorrSigner {
    fn scheme_id(&self) -> &'static str {
        "BIP340-secp256k1"
    }

    fn public_key_bytes(&self) -> Vec<u8> {
        self.xonly.to_vec()
    }

    fn sign_digest<R: RngCore>(&mut self, rng: &mut R, digest: &[u8; 32]) -> Vec<u8> {
        sign_bip340(rng, self.secret, digest).as_ref().to_vec()
    }

    fn verify_digest(pk_bytes: &[u8], digest: &[u8; 32], sig_bytes: &[u8]) -> bool {
        let Ok(qx): Result<[u8; 32], _> = pk_bytes.try_into() else {
            return false;
        };
        let Ok(sig) = schnorr::Signature::from_slice(sig_bytes) else {
            return false;
        };
        verify_bip340_with_libsecp256k1(&qx, digest, &sig)
    }
}

// ============================================================================
// Backend 2: NIST P-521 Packed66 Schnorr (66 B packed pk, 132 B packed sig)
// ============================================================================

#[cfg(feature = "p521")]
#[derive(Clone)]
pub struct P521SchnorrSigner {
    secret: P521Scalar,
    pubkey: P521Point,
}

#[cfg(feature = "p521")]
impl Drop for P521SchnorrSigner {
    fn drop(&mut self) {
        self.secret.zeroize();
    }
}

#[cfg(feature = "p521")]
impl P521SchnorrSigner {
    pub fn random<R: RngCore>(rng: &mut R) -> Self {
        let secret = P521Scalar::random(rng);
        let pubkey = P521Point::GENERATOR.smul(secret);
        Self { secret, pubkey }
    }

    pub fn from_secret(secret: P521Scalar) -> Option<Self> {
        if secret.is_zero() {
            return None;
        }
        let pubkey = P521Point::GENERATOR.smul(secret);
        Some(Self { secret, pubkey })
    }
}

#[cfg(feature = "p521")]
impl ReceiptSigner for P521SchnorrSigner {
    fn scheme_id(&self) -> &'static str {
        P521Group::NAME
    }

    /// Packed 66-byte `[y000000x][...]` full public key (zero x-only parity normalization).
    fn public_key_bytes(&self) -> Vec<u8> {
        self.pubkey
            .to_packed66()
            .expect("P521SchnorrSigner pubkey is non-identity")
            .to_vec()
    }

    /// Packed 132-byte Schnorr signature `C(R) || S(s)` (`66 B + 66 B`) with length-prefixed
    /// 66-byte XOF challenge (`BarkShield/P521Schnorr/Packed66/v2`) and zero parity flips.
    fn sign_digest<R: RngCore>(&mut self, rng: &mut R, digest: &[u8; 32]) -> Vec<u8> {
        let mut k = P521Scalar::random(rng);
        let r = P521Point::GENERATOR.smul(k);
        let r_bytes = r.to_packed66().expect("random P521 nonce is non-identity");
        let pk_bytes = self
            .pubkey
            .to_packed66()
            .expect("P521SchnorrSigner pubkey is non-identity");
        let e = P521Scalar::hash_to_scalar_framed(
            "BarkShield/P521Schnorr/Packed66/v2",
            &[&r_bytes, &pk_bytes, digest],
        );
        let s = k.add(e.mul(self.secret));
        k.zeroize();
        let mut out = Vec::with_capacity(66 + 66);
        out.extend_from_slice(&r_bytes);
        out.extend_from_slice(&s.to_be_bytes_vec());
        out
    }

    /// Strict canonical verification: enforces 66 B packed `[y000000x]` keys/nonces (rejecting
    /// nonzero reserved bits 521–526) and strict `0 < s < P521_N` (blocking all 127 malleable
    /// 7-spare-bit multiples `s + k*n`).
    fn verify_digest(pk_bytes: &[u8], digest: &[u8; 32], sig_bytes: &[u8]) -> bool {
        if pk_bytes.len() != 66 || sig_bytes.len() != 66 + 66 {
            return false;
        }
        let Ok(pk_arr): Result<[u8; 66], _> = pk_bytes.try_into() else {
            return false;
        };
        let Ok(r_arr): Result<[u8; 66], _> = sig_bytes[0..66].try_into() else {
            return false;
        };
        let Some(pk) = P521Point::from_packed66_strict(&pk_arr) else {
            return false;
        };
        let Some(r) = P521Point::from_packed66_strict(&r_arr) else {
            return false;
        };
        let Some(s) = P521Scalar::from_be_bytes_strict_slice(&sig_bytes[66..132]) else {
            return false;
        };
        if pk.is_identity() || r.is_identity() || s.is_zero() {
            return false;
        }
        let e = P521Scalar::hash_to_scalar_framed(
            "BarkShield/P521Schnorr/Packed66/v2",
            &[&r_arr, &pk_arr, digest],
        );
        P521Point::GENERATOR.smul(s) == r.add(pk.smul(e))
    }
}

// ============================================================================
// Backend 3: SHRINCS-Style Pure-SHA-256 Stateful WOTS+C / Merkle XMSS (2,048 Leaves) +
//            STRICTLY ONE-TIME-ONLY FORS Emergency Fallback
//            (BOTH stateful WOTS+C `n = 16` AND 1-time FORS `16×8` provide 128-bit classical /
//             64-bit Grover PQ query security; `n = 24/32` required for 96–128-bit Grover PQ!)
//            + `pk_seed` + `(tree_height, node_idx)` Multi-Target Hardening!
// ============================================================================

#[cfg(feature = "pq-research")]
mod shrincs_backend {
    use super::*;

    /// Winternitz base `w = 16` (4-bit nibbles): 64 message nibbles + 3 checksum nibbles = 67 chains,
    /// 16-byte (`n = 16`, NIST Cat-1 / FIPS 205 SLH-DSA-128 parameter: **128-bit classical / 64-bit
    /// Grover PQ** preimage bound; `n = 24/32` required for 96–128-bit Grover query security) chain
    /// elements + 16-byte `pk_seed` multi-target binding!
    const WOTS_NIBBLES: usize = 64;
    const WOTS_CSUM_NIBBLES: usize = 3;
    const WOTS_CHAINS: usize = WOTS_NIBBLES + WOTS_CSUM_NIBBLES; // 67
    const WOTS_HASH_LEN: usize = 16; // 128-bit classical / 64-bit Grover PQ (NIST Cat-1 `n=16`; `n=24/32` for 96–128-bit Grover)
    const PK_SEED_LEN: usize = 16;
    /// Stateful XMSS tree height (`2^11 = 2,048` one-time leaves, `1,461 B` stateful sig — covers a
    /// full 500-user × 4-output round with headroom, eliminating mid-round leaf exhaustion!).
    pub const SHRINCS_TREE_HEIGHT: usize = 11;
    const SHRINCS_STATEFUL_LEAVES: usize = 1 << SHRINCS_TREE_HEIGHT; // 2,048

    /// One-time emergency FORS fallback: `k = 16` trees × `2^8 = 256` leaves (`16 × 8 = 128`-bit
    /// classical / **64-bit Grover PQ** security on a SINGLE emergency fallback spend — matching the
    /// 128-bit classical / 64-bit Grover PQ bound of `WOTS_HASH_LEN = 16` NIST Cat-1 `n = 16`!
    /// Strictly ONE-TIME-ONLY via `fors_spent`; rotate keypair or upgrade to `n = 24/32` SLH-DSA
    /// for 96–128-bit Grover PQ security!).
    const FORS_TREES: usize = 16;
    const FORS_HEIGHT: usize = 8;
    const FORS_LEAVES: usize = 1 << FORS_HEIGHT; // 256
    const FORS_ELEM_LEN: usize = 16; // 128-bit classical / 64-bit Grover PQ FORS elements (`n=16`)

    /// Error message returned when all stateful leaves AND the one-time emergency FORS fallback are spent.
    pub const SHRINCS_FORS_SPENT_ERR: &str =
        "SHRINCS stateful leaves and one-time FORS exhausted; rotate keypair or use SLH-DSA";

    fn wots_chain(
        pk_seed: &[u8; PK_SEED_LEN],
        seed: &[u8; WOTS_HASH_LEN],
        start: u8,
        steps: u8,
        leaf_idx: u32,
        chain_idx: u8,
    ) -> [u8; WOTS_HASH_LEN] {
        let mut cur = *seed;
        for step in start..(start + steps) {
            let h = tagged_hash(
                "BarkShield/SHRINCS/WOTS/v2",
                &[pk_seed, &leaf_idx.to_be_bytes(), &[chain_idx, step], &cur],
            );
            cur.copy_from_slice(&h[0..WOTS_HASH_LEN]);
        }
        cur
    }

    fn wots_nibbles_with_checksum(digest: &[u8; 32]) -> [u8; WOTS_CHAINS] {
        let mut nibs = [0u8; WOTS_CHAINS];
        let mut csum: u32 = 0;
        for i in 0..32 {
            let hi = digest[i] >> 4;
            let lo = digest[i] & 0x0f;
            nibs[2 * i] = hi;
            nibs[2 * i + 1] = lo;
            csum += (15 - hi as u32) + (15 - lo as u32);
        }
        nibs[64] = ((csum >> 8) & 0x0f) as u8;
        nibs[65] = ((csum >> 4) & 0x0f) as u8;
        nibs[66] = (csum & 0x0f) as u8;
        nibs
    }

    fn wots_sk_element(
        master_seed: &[u8; 32],
        pk_seed: &[u8; PK_SEED_LEN],
        leaf_idx: u32,
        chain_idx: u8,
    ) -> [u8; WOTS_HASH_LEN] {
        let h = tagged_hash(
            "BarkShield/SHRINCS/SK/v2",
            &[master_seed, pk_seed, &leaf_idx.to_be_bytes(), &[chain_idx]],
        );
        let mut out = [0u8; WOTS_HASH_LEN];
        out.copy_from_slice(&h[0..WOTS_HASH_LEN]);
        out
    }

    fn wots_leaf_pk(master_seed: &[u8; 32], pk_seed: &[u8; PK_SEED_LEN], leaf_idx: u32) -> [u8; 32] {
        let mut all_pks = Vec::with_capacity(WOTS_CHAINS * WOTS_HASH_LEN);
        for c in 0..WOTS_CHAINS {
            let sk = wots_sk_element(master_seed, pk_seed, leaf_idx, c as u8);
            let pk = wots_chain(pk_seed, &sk, 0, 15, leaf_idx, c as u8);
            all_pks.extend_from_slice(&pk);
        }
        tagged_hash(
            "BarkShield/SHRINCS/LeafPK/v2",
            &[pk_seed, &leaf_idx.to_be_bytes(), &all_pks],
        )
    }

    /// Domain-separated SHRINCS XMSS Merkle parent node binding `(pk_seed, tree_height, node_idx)`
    /// under `"BarkShield/SHRINCS/Node/v3"`, closing cross-level collisions and the 11-bit
    /// multi-target security loss across internal nodes!
    fn merkle_parent_seeded(
        pk_seed: &[u8; PK_SEED_LEN],
        tree_height: u8,
        node_idx: u32,
        left: &[u8; 32],
        right: &[u8; 32],
    ) -> [u8; 32] {
        tagged_hash(
            "BarkShield/SHRINCS/Node/v3",
            &[pk_seed, &[tree_height], &node_idx.to_be_bytes(), left, right],
        )
    }

    fn fors_sk(
        fallback_seed: &[u8; 32],
        pk_seed: &[u8; PK_SEED_LEN],
        tree_idx: usize,
        leaf_idx: usize,
    ) -> [u8; FORS_ELEM_LEN] {
        let h = tagged_hash(
            "BarkShield/SHRINCS/FORS/SK/v2",
            &[
                fallback_seed,
                pk_seed,
                &(tree_idx as u32).to_be_bytes(),
                &(leaf_idx as u32).to_be_bytes(),
            ],
        );
        let mut out = [0u8; FORS_ELEM_LEN];
        out.copy_from_slice(&h[0..FORS_ELEM_LEN]);
        out
    }

    fn fors_leaf_pk(
        pk_seed: &[u8; PK_SEED_LEN],
        sk: &[u8; FORS_ELEM_LEN],
        tree_idx: usize,
        leaf_idx: usize,
    ) -> [u8; FORS_ELEM_LEN] {
        let h = tagged_hash(
            "BarkShield/SHRINCS/FORS/PK/v2",
            &[
                pk_seed,
                &(tree_idx as u32).to_be_bytes(),
                &(leaf_idx as u32).to_be_bytes(),
                sk,
            ],
        );
        let mut out = [0u8; FORS_ELEM_LEN];
        out.copy_from_slice(&h[0..FORS_ELEM_LEN]);
        out
    }

    /// Domain-separated SHRINCS FORS Merkle parent node binding
    /// `(pk_seed, tree_idx, height, node_idx, left, right)` under `"BarkShield/SHRINCS/FORS/Node/v3"`,
    /// eliminating multi-target preimage speedup across internal FORS tree nodes!
    fn fors_parent(
        pk_seed: &[u8; PK_SEED_LEN],
        tree_idx: usize,
        height: usize,
        node_idx: u32,
        left: &[u8; FORS_ELEM_LEN],
        right: &[u8; FORS_ELEM_LEN],
    ) -> [u8; FORS_ELEM_LEN] {
        let h = tagged_hash(
            "BarkShield/SHRINCS/FORS/Node/v3",
            &[
                pk_seed,
                &[tree_idx as u8, height as u8],
                &node_idx.to_be_bytes(),
                left,
                right,
            ],
        );
        let mut out = [0u8; FORS_ELEM_LEN];
        out.copy_from_slice(&h[0..FORS_ELEM_LEN]);
        out
    }

    fn fors_tree_root(
        pk_seed: &[u8; PK_SEED_LEN],
        tree_idx: usize,
        leaves: &[[u8; FORS_ELEM_LEN]],
    ) -> [u8; FORS_ELEM_LEN] {
        let mut level = leaves.to_vec();
        let mut h = 0usize;
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len() / 2);
            for (node_idx, pair) in level.chunks_exact(2).enumerate() {
                next.push(fors_parent(
                    pk_seed,
                    tree_idx,
                    h,
                    node_idx as u32,
                    &pair[0],
                    &pair[1],
                ));
            }
            level = next;
            h += 1;
        }
        level[0]
    }

    fn fors_auth_path(
        pk_seed: &[u8; PK_SEED_LEN],
        tree_idx: usize,
        leaves: &[[u8; FORS_ELEM_LEN]],
        mut idx: usize,
    ) -> Vec<[u8; FORS_ELEM_LEN]> {
        let mut path = Vec::with_capacity(FORS_HEIGHT);
        let mut level = leaves.to_vec();
        let mut h = 0usize;
        while level.len() > 1 {
            path.push(level[idx ^ 1]);
            let mut next = Vec::with_capacity(level.len() / 2);
            for (node_idx, pair) in level.chunks_exact(2).enumerate() {
                next.push(fors_parent(
                    pk_seed,
                    tree_idx,
                    h,
                    node_idx as u32,
                    &pair[0],
                    &pair[1],
                ));
            }
            level = next;
            idx >>= 1;
            h += 1;
        }
        path
    }

    /// Pure-SHA-256 SHRINCS-style stateful XMSS/WOTS+C signer (`2,048` stateful leaves, `1,461 B` sig)
    /// with **strictly ONE-TIME-ONLY FORS emergency fallback** (`fors_spent: bool`, `2,369 B` sig)
    /// + 16-byte `pk_seed` + `(tree_height, node_idx)` Merkle domain separation + `Drop` zeroization!
    ///
    /// **Security level (both modes):** Both stateful `WOTS_HASH_LEN = 16` (`1,461 B`) and one-time
    /// `FORS 16×8` (`FORS_ELEM_LEN = 16`, `2,369 B`) provide **128-bit classical / 64-bit Grover PQ**
    /// security (NIST Cat-1 `n = 16`; `n = 24/32` required for 96–128-bit Grover query security).
    ///
    /// Intentionally NOT `Clone`: duplicating a live stateful OTS signer in memory would allow
    /// catastrophic WOTS+C leaf or one-time FORS reuse!
    pub struct ShrincsHashSigner {
        master_seed: [u8; 32],
        pk_seed: [u8; PK_SEED_LEN],
        stateful_root: [u8; 32],
        stateless_fallback_root: [u8; 32],
        /// Combined 48-byte public key: `pk_seed[16] || root_commit[32]`.
        combined_pk: [u8; PK_SEED_LEN + 32],
        /// Monotonic stateful OTS counter (`ArkPrivacyLean.Pq.ShrincsState.nextLeaf`).
        next_leaf: usize,
        /// Strictly enforces that the emergency FORS fallback (128-bit classical / 64-bit PQ) can be
        /// spent AT MOST ONCE (preventing multi-signature FORS subset-resilience degradation!).
        fors_spent: bool,
        leaves: Vec<[u8; 32]>,
        fors_trees: Vec<Vec<[u8; FORS_ELEM_LEN]>>,
    }

    impl Drop for ShrincsHashSigner {
        fn drop(&mut self) {
            self.master_seed.zeroize();
        }
    }

    impl ShrincsHashSigner {
        /// Stateful Merkle tree height (`11` -> `2,048` leaves).
        pub const TREE_HEIGHT: usize = SHRINCS_TREE_HEIGHT;
        /// Maximum number of stateful WOTS+C / XMSS one-time leaves (`2^11 = 2,048`).
        pub const MAX_LEAVES: usize = SHRINCS_STATEFUL_LEAVES;
        /// Exact stateful WOTS+C + XMSS signature byte length (`1,461 B`).
        pub const STATEFUL_SIG_BYTES: usize =
            1 + 4 + 32 + WOTS_CHAINS * WOTS_HASH_LEN + SHRINCS_TREE_HEIGHT * 32;
        /// Exact one-time emergency FORS fallback signature byte length (`2,369 B`).
        pub const FORS_SIG_BYTES: usize =
            1 + 32 + 32 + FORS_TREES * (FORS_ELEM_LEN + FORS_HEIGHT * FORS_ELEM_LEN);

        pub fn from_seed(master_seed: [u8; 32]) -> Self {
            let pk_seed_full = tagged_hash("BarkShield/SHRINCS/PkSeed/v2", &[&master_seed]);
            let mut pk_seed = [0u8; PK_SEED_LEN];
            pk_seed.copy_from_slice(&pk_seed_full[0..PK_SEED_LEN]);

            let mut leaves = vec![[0u8; 32]; SHRINCS_STATEFUL_LEAVES];
            let n_threads = std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1)
                .min(16)
                .max(1);
            let chunk_sz = (SHRINCS_STATEFUL_LEAVES + n_threads - 1) / n_threads;
            std::thread::scope(|s| {
                for (chunk_idx, chunk) in leaves.chunks_mut(chunk_sz).enumerate() {
                    let start = chunk_idx * chunk_sz;
                    let ms = &master_seed;
                    let ps = &pk_seed;
                    s.spawn(move || {
                        for (off, slot) in chunk.iter_mut().enumerate() {
                            *slot = wots_leaf_pk(ms, ps, (start + off) as u32);
                        }
                    });
                }
            });
            let stateful_root = binary_merkle_root_indexed(&leaves, |h, idx, l, r| {
                merkle_parent_seeded(&pk_seed, h, idx, l, r)
            });

            let mut fallback_seed =
                tagged_hash("BarkShield/SHRINCS/FallbackSeed/v2", &[&master_seed, &pk_seed]);
            let mut fors_trees = Vec::with_capacity(FORS_TREES);
            let mut fors_roots_concat = Vec::with_capacity(FORS_TREES * FORS_ELEM_LEN);
            for t in 0..FORS_TREES {
                let mut t_leaves = Vec::with_capacity(FORS_LEAVES);
                for l in 0..FORS_LEAVES {
                    let mut sk = fors_sk(&fallback_seed, &pk_seed, t, l);
                    t_leaves.push(fors_leaf_pk(&pk_seed, &sk, t, l));
                    sk.zeroize();
                }
                let r = fors_tree_root(&pk_seed, t, &t_leaves);
                fors_roots_concat.extend_from_slice(&r);
                fors_trees.push(t_leaves);
            }
            fallback_seed.zeroize();

            let stateless_fallback_root = tagged_hash(
                "BarkShield/SHRINCS/FallbackRoot/v2",
                &[&pk_seed, &fors_roots_concat],
            );
            let root_commit = tagged_hash(
                "BarkShield/SHRINCS/CombinedPK/v2",
                &[&pk_seed, &stateful_root, &stateless_fallback_root],
            );
            let mut combined_pk = [0u8; PK_SEED_LEN + 32];
            combined_pk[0..PK_SEED_LEN].copy_from_slice(&pk_seed);
            combined_pk[PK_SEED_LEN..].copy_from_slice(&root_commit);
            Self {
                master_seed,
                pk_seed,
                stateful_root,
                stateless_fallback_root,
                combined_pk,
                next_leaf: 0,
                fors_spent: false,
                leaves,
                fors_trees,
            }
        }

        pub fn random<R: RngCore>(rng: &mut R) -> Self {
            let mut seed = [0u8; 32];
            rng.fill_bytes(&mut seed);
            let s = Self::from_seed(seed);
            seed.zeroize();
            s
        }

        pub fn from_seed_and_leaf(seed: [u8; 32], next_leaf: usize) -> Result<Self, &'static str> {
            Self::from_seed_and_state(seed, next_leaf, false)
        }

        pub fn from_seed_and_state(
            seed: [u8; 32],
            next_leaf: usize,
            fors_spent: bool,
        ) -> Result<Self, &'static str> {
            if next_leaf > Self::MAX_LEAVES {
                return Err("SHRINCS next_leaf exceeds MAX_LEAVES");
            }
            let mut signer = Self::from_seed(seed);
            signer.next_leaf = next_leaf;
            signer.fors_spent = fors_spent;
            Ok(signer)
        }

        pub fn next_leaf(&self) -> usize {
            self.next_leaf
        }

        pub fn fors_spent(&self) -> bool {
            self.fors_spent
        }

        /// Access master seed bytes strictly for encrypted/WAL local storage (`Drop` zeroization stays intact).
        pub fn seed_bytes(&self) -> &[u8; 32] {
            &self.master_seed
        }

        pub fn next_leaf_index(&self) -> usize {
            self.next_leaf
        }

        pub fn stateful_capacity(&self) -> usize {
            SHRINCS_STATEFUL_LEAVES
        }

        /// Fallible signing API enforcing monotonic stateful leaves AND strictly ONE-TIME-ONLY
        /// emergency FORS fallback!
        pub fn try_sign_digest<R: RngCore>(
            &mut self,
            rng: &mut R,
            digest: &[u8; 32],
        ) -> Result<Vec<u8>, &'static str> {
            if self.next_leaf < SHRINCS_STATEFUL_LEAVES {
                let leaf_idx = self.next_leaf;
                self.next_leaf += 1;
                let nibs = wots_nibbles_with_checksum(digest);
                let mut out = Vec::with_capacity(Self::STATEFUL_SIG_BYTES);
                out.push(0x00);
                out.extend_from_slice(&(leaf_idx as u32).to_be_bytes());
                out.extend_from_slice(&self.stateless_fallback_root);
                for c in 0..WOTS_CHAINS {
                    let mut sk =
                        wots_sk_element(&self.master_seed, &self.pk_seed, leaf_idx as u32, c as u8);
                    let sig_el =
                        wots_chain(&self.pk_seed, &sk, 0, nibs[c], leaf_idx as u32, c as u8);
                    sk.zeroize();
                    out.extend_from_slice(&sig_el);
                }
                for sib in binary_merkle_path_indexed(&self.leaves, leaf_idx, |h, idx, l, r| {
                    merkle_parent_seeded(&self.pk_seed, h, idx, l, r)
                }) {
                    out.extend_from_slice(&sib);
                }
                Ok(out)
            } else if !self.fors_spent {
                self.fors_spent = true;
                let mut rand_salt = [0u8; 32];
                rng.fill_bytes(&mut rand_salt);
                let mut fallback_seed = tagged_hash(
                    "BarkShield/SHRINCS/FallbackSeed/v2",
                    &[&self.master_seed, &self.pk_seed],
                );
                let idx_hash = tagged_hash(
                    "BarkShield/SHRINCS/FORS/Idx/v2",
                    &[&self.pk_seed, &rand_salt, digest],
                );
                let mut out = Vec::with_capacity(Self::FORS_SIG_BYTES);
                out.push(0x01);
                out.extend_from_slice(&self.stateful_root);
                out.extend_from_slice(&rand_salt);
                for t in 0..FORS_TREES {
                    let leaf_idx = idx_hash[t] as usize;
                    let mut sk = fors_sk(&fallback_seed, &self.pk_seed, t, leaf_idx);
                    out.extend_from_slice(&sk);
                    sk.zeroize();
                    for sib in fors_auth_path(&self.pk_seed, t, &self.fors_trees[t], leaf_idx) {
                        out.extend_from_slice(&sib);
                    }
                }
                fallback_seed.zeroize();
                Ok(out)
            } else {
                Err(SHRINCS_FORS_SPENT_ERR)
            }
        }
    }

    impl ReceiptSigner for ShrincsHashSigner {
        fn scheme_id(&self) -> &'static str {
            "SHRINCS-SHA256-WOTS+C"
        }

        fn public_key_bytes(&self) -> Vec<u8> {
            self.combined_pk.to_vec()
        }

        fn sign_digest<R: RngCore>(&mut self, rng: &mut R, digest: &[u8; 32]) -> Vec<u8> {
            self.try_sign_digest(rng, digest).unwrap_or_default()
        }

        fn try_sign_digest<R: RngCore>(
            &mut self,
            rng: &mut R,
            digest: &[u8; 32],
        ) -> Result<Vec<u8>, &'static str> {
            ShrincsHashSigner::try_sign_digest(self, rng, digest)
        }

        fn verify_digest(pk_bytes: &[u8], digest: &[u8; 32], sig_bytes: &[u8]) -> bool {
            if pk_bytes.len() != PK_SEED_LEN + 32 || sig_bytes.is_empty() {
                return false;
            }
            let Ok(pk_seed): Result<[u8; PK_SEED_LEN], _> = pk_bytes[0..PK_SEED_LEN].try_into()
            else {
                return false;
            };
            let Ok(expected_root): Result<[u8; 32], _> = pk_bytes[PK_SEED_LEN..].try_into() else {
                return false;
            };
            match sig_bytes[0] {
                0x00 => {
                    if sig_bytes.len() != Self::STATEFUL_SIG_BYTES {
                        return false;
                    }
                    let Ok(leaf_b): Result<[u8; 4], _> = sig_bytes[1..5].try_into() else {
                        return false;
                    };
                    let leaf_idx = u32::from_be_bytes(leaf_b);
                    if (leaf_idx as usize) >= SHRINCS_STATEFUL_LEAVES {
                        return false;
                    }
                    let Ok(fallback_root): Result<[u8; 32], _> = sig_bytes[5..37].try_into() else {
                        return false;
                    };
                    let nibs = wots_nibbles_with_checksum(digest);
                    let mut all_pks = Vec::with_capacity(WOTS_CHAINS * WOTS_HASH_LEN);
                    let mut off = 37;
                    for c in 0..WOTS_CHAINS {
                        let Ok(sig_el): Result<[u8; WOTS_HASH_LEN], _> =
                            sig_bytes[off..off + WOTS_HASH_LEN].try_into()
                        else {
                            return false;
                        };
                        off += WOTS_HASH_LEN;
                        let pk_el = wots_chain(
                            &pk_seed,
                            &sig_el,
                            nibs[c],
                            15 - nibs[c],
                            leaf_idx,
                            c as u8,
                        );
                        all_pks.extend_from_slice(&pk_el);
                    }
                    let mut node = tagged_hash(
                        "BarkShield/SHRINCS/LeafPK/v2",
                        &[&pk_seed, &leaf_idx.to_be_bytes(), &all_pks],
                    );
                    let mut idx = leaf_idx as usize;
                    for h in 0..SHRINCS_TREE_HEIGHT {
                        let Ok(sib): Result<[u8; 32], _> = sig_bytes[off..off + 32].try_into()
                        else {
                            return false;
                        };
                        off += 32;
                        let parent_idx = (idx >> 1) as u32;
                        node = if (idx & 1) == 0 {
                            merkle_parent_seeded(&pk_seed, h as u8, parent_idx, &node, &sib)
                        } else {
                            merkle_parent_seeded(&pk_seed, h as u8, parent_idx, &sib, &node)
                        };
                        idx >>= 1;
                    }
                    let recomputed = tagged_hash(
                        "BarkShield/SHRINCS/CombinedPK/v2",
                        &[&pk_seed, &node, &fallback_root],
                    );
                    recomputed == expected_root
                }
                0x01 => {
                    if sig_bytes.len() != Self::FORS_SIG_BYTES {
                        return false;
                    }
                    let Ok(stateful_root): Result<[u8; 32], _> = sig_bytes[1..33].try_into() else {
                        return false;
                    };
                    let Ok(rand_salt): Result<[u8; 32], _> = sig_bytes[33..65].try_into() else {
                        return false;
                    };
                    let idx_hash = tagged_hash(
                        "BarkShield/SHRINCS/FORS/Idx/v2",
                        &[&pk_seed, &rand_salt, digest],
                    );
                    let mut off = 65;
                    let mut fors_roots_concat = Vec::with_capacity(FORS_TREES * FORS_ELEM_LEN);
                    for t in 0..FORS_TREES {
                        let Ok(sk): Result<[u8; FORS_ELEM_LEN], _> =
                            sig_bytes[off..off + FORS_ELEM_LEN].try_into()
                        else {
                            return false;
                        };
                        off += FORS_ELEM_LEN;
                        let mut idx = idx_hash[t] as usize;
                        let mut node = fors_leaf_pk(&pk_seed, &sk, t, idx);
                        for h in 0..FORS_HEIGHT {
                            let Ok(sib): Result<[u8; FORS_ELEM_LEN], _> =
                                sig_bytes[off..off + FORS_ELEM_LEN].try_into()
                            else {
                                return false;
                            };
                            off += FORS_ELEM_LEN;
                            let parent_idx = (idx >> 1) as u32;
                            node = if (idx & 1) == 0 {
                                fors_parent(&pk_seed, t, h, parent_idx, &node, &sib)
                            } else {
                                fors_parent(&pk_seed, t, h, parent_idx, &sib, &node)
                            };
                            idx >>= 1;
                        }
                        fors_roots_concat.extend_from_slice(&node);
                    }
                    let fallback_root = tagged_hash(
                        "BarkShield/SHRINCS/FallbackRoot/v2",
                        &[&pk_seed, &fors_roots_concat],
                    );
                    let recomputed = tagged_hash(
                        "BarkShield/SHRINCS/CombinedPK/v2",
                        &[&pk_seed, &stateful_root, &fallback_root],
                    );
                    recomputed == expected_root
                }
                _ => false,
            }
        }
    }
}

#[cfg(feature = "pq-research")]
pub use shrincs_backend::{ShrincsHashSigner, SHRINCS_FORS_SPENT_ERR, SHRINCS_TREE_HEIGHT};
