//! Zero-dependency, crypto-agile 64-slot / exact 51-bit IPA Bulletproofs
//! (`BulletproofRange51<G>`) and Multi-Output Aggregated Bulletproofs
//! (`AggregatedBulletproof51<G>`, `m ∈ {1, 2, 4}`) generic over ANY `G: PrimeGroup`!
//!
//! Compiles and verifies identically over:
//! - `Secp256k1Group`:
//!   * `BulletproofRange51` (`m = 1`): `688 B` (**9.56x smaller** than `RangeProof51`)
//!   * `AggregatedBulletproof51` (`m = 2`): `754 B`
//!   * `AggregatedBulletproof51` (`m = 4`): `820 B` (**3.36x smaller** than `4 × 688 = 2,752 B`)
//! - `P521Group`:
//!   * `BulletproofRange51` (`m = 1`): `1,402 B` (**9.64x smaller** than `RangeProof51`)
//!   * `AggregatedBulletproof51` (`m = 2`): `1,536 B`
//!   * `AggregatedBulletproof51` (`m = 4`): `1,670 B`
//!
//! Security hardening & side-channel scope:
//! - Raw 32-byte SHA-256 rolling Fiat–Shamir transcript (never scalar-reduced) binding `bp_gens`
//!   generator vector hash (`H(g_vec[0..N] || h_vec[0..N])`), group name, slot count, output count,
//!   base generators, and all commitments.
//! - Prover commitments (`A`, `S`, `L_j`, `R_j`) avoid secret-indexed Pippenger bucket tables
//!   (fast 4-bit Pippenger `CurvePoint::msm` is used strictly for public verification!).
//!   **IMPORTANT:** The underlying pure-Rust `secp_group` / `p521_group` field and scalar
//!   arithmetic in this reference crate is **variable-time** (NOT constant-time); production
//!   `bark` deployments MUST use `libsecp256k1` / `secp256k1-zkp` (or an audited constant-time
//!   elliptic-curve backend) for all secret prover and key operations!
//! - Single-MSM randomized verification combining Check 1 (polynomial commitment) and Check 2
//!   (collapsed `O(N)` IPA) via a fresh verifier random scalar `w` sampled from `OsRng`.

use std::any::{Any, TypeId};
use std::borrow::Cow;
use std::sync::OnceLock;

use bitcoin::hashes::{sha256, Hash, HashEngine};
use rand::rngs::OsRng;
use rand::RngCore;
use zeroize::Zeroize;

use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
#[cfg(feature = "p521")]
use crate::p521_group::P521Group;
use crate::secp_group::{tagged_hash, Secp256k1Group, VALUE_BITS, VALUE_BOUND};

/// Number of IPA slots per output (smallest power of two `>= VALUE_BITS = 51`).
pub const BP_N: usize = 64;
/// Number of IPA folding rounds for single-output proofs (`log2(BP_N) = 6`).
pub const BP_LOG_N: usize = 6;
/// Maximum aggregated output power-of-two multiplicity (`m ∈ {1, 2, 4}`).
pub const BP_MAX_AGG_M: usize = 4;
/// Maximum aggregated IPA slots (`64 * 4 = 256`).
pub const BP_MAX_AGG_N: usize = BP_N * BP_MAX_AGG_M;
/// Maximum IPA folding rounds (`log2(256) = 8`).
pub const BP_MAX_LOG_N: usize = 8;

const IPA_L_LABELS: [&str; BP_MAX_LOG_N] = ["L0", "L1", "L2", "L3", "L4", "L5", "L6", "L7"];
const IPA_R_LABELS: [&str; BP_MAX_LOG_N] = ["R0", "R1", "R2", "R3", "R4", "R5", "R6", "R7"];
const IPA_U_LABELS: [&str; BP_MAX_LOG_N] = ["u0", "u1", "u2", "u3", "u4", "u5", "u6", "u7"];

fn compute_bp_gens_hash<G: PrimeGroup>(g_slice: &[G::Point], h_slice: &[G::Point]) -> [u8; 32] {
    debug_assert_eq!(g_slice.len(), h_slice.len());
    let tag_hash = sha256::Hash::hash(b"BarkShield/BP51/Gens/v2").to_byte_array();
    let mut eng = sha256::Hash::engine();
    eng.input(&tag_hash);
    eng.input(&tag_hash);
    eng.input(&(G::NAME.len() as u32).to_be_bytes());
    eng.input(G::NAME.as_bytes());
    eng.input(&(g_slice.len() as u32).to_be_bytes());
    for p in g_slice {
        eng.input(&p.to_compressed_vec());
    }
    for p in h_slice {
        eng.input(&p.to_compressed_vec());
    }
    sha256::Hash::from_engine(eng).to_byte_array()
}

/// Deterministic NUMS Pedersen vector generators `g_vec[64]`, `h_vec[64]` for `BulletproofRange51<G>`.
#[derive(Clone, Debug)]
pub struct BpGens<G: PrimeGroup> {
    pub g_vec: [G::Point; BP_N],
    pub h_vec: [G::Point; BP_N],
    gens_hash: [u8; 32],
}

impl<G: PrimeGroup> PartialEq for BpGens<G> {
    fn eq(&self, other: &Self) -> bool {
        self.g_vec == other.g_vec && self.h_vec == other.h_vec
    }
}

impl<G: PrimeGroup> Eq for BpGens<G> {}

impl<G: PrimeGroup> BpGens<G> {
    /// Deterministically derive 64 + 64 NUMS curve generators via domain-separated `hash_to_curve`.
    pub fn generate() -> Self {
        let mut g_vec = [G::Point::IDENTITY; BP_N];
        let mut h_vec = [G::Point::IDENTITY; BP_N];
        for i in 0..BP_N {
            let idx = (i as u32).to_be_bytes();
            g_vec[i] = G::Point::hash_to_curve("BarkShield/BP51/G/v1", &idx);
            h_vec[i] = G::Point::hash_to_curve("BarkShield/BP51/H/v1", &idx);
        }
        let gens_hash = compute_bp_gens_hash::<G>(&g_vec, &h_vec);
        Self {
            g_vec,
            h_vec,
            gens_hash,
        }
    }

    /// Cryptographic SHA-256 commitment `H(g_vec[0..64] || h_vec[0..64])` bound into `BpTranscript`.
    pub fn gens_hash(&self) -> [u8; 32] {
        self.gens_hash
    }

    /// Returns process-cached generators for `Secp256k1Group` and `P521Group` (zero-cost after
    /// first initialization), falling back to `Self::generate()` for any custom `PrimeGroup`.
    pub fn cached_or_generate() -> Cow<'static, Self> {
        static SECP_BP_GENS: OnceLock<BpGens<Secp256k1Group>> = OnceLock::new();
        #[cfg(feature = "p521")]
        static P521_BP_GENS: OnceLock<BpGens<P521Group>> = OnceLock::new();

        let tid = TypeId::of::<G>();
        if tid == TypeId::of::<Secp256k1Group>() {
            let gens: &'static dyn Any =
                SECP_BP_GENS.get_or_init(BpGens::<Secp256k1Group>::generate);
            return Cow::Borrowed(
                gens.downcast_ref::<Self>()
                    .expect("TypeId matched Secp256k1Group"),
            );
        }
        #[cfg(feature = "p521")]
        if tid == TypeId::of::<P521Group>() {
            let gens: &'static dyn Any =
                P521_BP_GENS.get_or_init(BpGens::<P521Group>::generate);
            return Cow::Borrowed(
                gens.downcast_ref::<Self>()
                    .expect("TypeId matched P521Group"),
            );
        }
        Cow::Owned(Self::generate())
    }
}

/// Deterministic NUMS Pedersen vector generators `g_vec[256]`, `h_vec[256]` for
/// [`AggregatedBulletproof51<G>`] (`m ∈ {1, 2, 4}`, `N = 64 * m`).
///
/// The first 64 entries are byte-for-byte identical to [`BpGens<G>`].
#[derive(Clone, Debug)]
pub struct AggBpGens<G: PrimeGroup> {
    pub g_vec: [G::Point; BP_MAX_AGG_N],
    pub h_vec: [G::Point; BP_MAX_AGG_N],
    gens_hash_m1: [u8; 32],
    gens_hash_m2: [u8; 32],
    gens_hash_m4: [u8; 32],
}

impl<G: PrimeGroup> PartialEq for AggBpGens<G> {
    fn eq(&self, other: &Self) -> bool {
        self.g_vec == other.g_vec && self.h_vec == other.h_vec
    }
}

impl<G: PrimeGroup> Eq for AggBpGens<G> {}

impl<G: PrimeGroup> AggBpGens<G> {
    pub fn generate() -> Self {
        let mut g_vec = [G::Point::IDENTITY; BP_MAX_AGG_N];
        let mut h_vec = [G::Point::IDENTITY; BP_MAX_AGG_N];
        for i in 0..BP_MAX_AGG_N {
            let idx = (i as u32).to_be_bytes();
            g_vec[i] = G::Point::hash_to_curve("BarkShield/BP51/G/v1", &idx);
            h_vec[i] = G::Point::hash_to_curve("BarkShield/BP51/H/v1", &idx);
        }
        let gens_hash_m1 = compute_bp_gens_hash::<G>(&g_vec[..BP_N], &h_vec[..BP_N]);
        let gens_hash_m2 = compute_bp_gens_hash::<G>(&g_vec[..2 * BP_N], &h_vec[..2 * BP_N]);
        let gens_hash_m4 = compute_bp_gens_hash::<G>(&g_vec[..4 * BP_N], &h_vec[..4 * BP_N]);
        Self {
            g_vec,
            h_vec,
            gens_hash_m1,
            gens_hash_m2,
            gens_hash_m4,
        }
    }

    pub fn gens_hash_for_m(&self, m: usize) -> Option<[u8; 32]> {
        match m {
            1 => Some(self.gens_hash_m1),
            2 => Some(self.gens_hash_m2),
            4 => Some(self.gens_hash_m4),
            _ => None,
        }
    }

    pub fn cached_or_generate() -> Cow<'static, Self> {
        static SECP_AGG_BP_GENS: OnceLock<AggBpGens<Secp256k1Group>> = OnceLock::new();
        #[cfg(feature = "p521")]
        static P521_AGG_BP_GENS: OnceLock<AggBpGens<P521Group>> = OnceLock::new();

        let tid = TypeId::of::<G>();
        if tid == TypeId::of::<Secp256k1Group>() {
            let gens: &'static dyn Any =
                SECP_AGG_BP_GENS.get_or_init(AggBpGens::<Secp256k1Group>::generate);
            return Cow::Borrowed(
                gens.downcast_ref::<Self>()
                    .expect("TypeId matched Secp256k1Group"),
            );
        }
        #[cfg(feature = "p521")]
        if tid == TypeId::of::<P521Group>() {
            let gens: &'static dyn Any =
                P521_AGG_BP_GENS.get_or_init(AggBpGens::<P521Group>::generate);
            return Cow::Borrowed(
                gens.downcast_ref::<Self>()
                    .expect("TypeId matched P521Group"),
            );
        }
        Cow::Owned(Self::generate())
    }
}

/// Domain-separated Fiat–Shamir transcript using a raw 32-byte SHA-256 rolling chain (never
/// scalar-reduced), binding the `bp_gens` generator hash, group parameters, and all commitments,
/// while squeezing non-zero `G::Scalar` challenges via `hash_to_scalar`.
struct BpTranscript<G: PrimeGroup> {
    state: [u8; 32],
    _marker: core::marker::PhantomData<G>,
}

impl<G: PrimeGroup> BpTranscript<G> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        bp_gens_hash: &[u8; 32],
        n_slots: usize,
        m_outputs: usize,
        real_commit_count: usize,
        context: &[u8],
        g_base: &G::Point,
        h_base: &G::Point,
        commits: &[G::Point],
    ) -> Self {
        let mut commits_buf = Vec::with_capacity(4 + commits.len() * G::Point::COMPRESSED_LEN);
        commits_buf.extend_from_slice(&(commits.len() as u32).to_be_bytes());
        for c in commits {
            commits_buf.extend_from_slice(&c.to_compressed_vec());
        }
        let state = tagged_hash(
            "BarkShield/BP51/Transcript/Init/v2",
            &[
                &(G::NAME.len() as u32).to_be_bytes(),
                G::NAME.as_bytes(),
                bp_gens_hash,
                &(n_slots as u32).to_be_bytes(),
                &(m_outputs as u32).to_be_bytes(),
                &(real_commit_count as u32).to_be_bytes(),
                &(VALUE_BITS as u32).to_be_bytes(),
                &(context.len() as u64).to_be_bytes(),
                context,
                &g_base.to_compressed_vec(),
                &h_base.to_compressed_vec(),
                &commits_buf,
            ],
        );
        Self {
            state,
            _marker: core::marker::PhantomData,
        }
    }

    fn absorb(&mut self, label: &str, data: &[u8]) {
        self.state = tagged_hash(
            "BarkShield/BP51/Transcript/Absorb/v2",
            &[
                &self.state,
                &(label.len() as u32).to_be_bytes(),
                label.as_bytes(),
                &(data.len() as u64).to_be_bytes(),
                data,
            ],
        );
    }

    fn absorb_point(&mut self, label: &str, p: G::Point) {
        self.absorb(label, &p.to_compressed_vec());
    }

    fn absorb_scalar(&mut self, label: &str, s: G::Scalar) {
        self.absorb(label, &s.to_be_bytes_vec());
    }

    fn challenge_nonzero(&mut self, label: &str) -> G::Scalar {
        let label_len = (label.len() as u32).to_be_bytes();
        for ctr in 0u32..u32::MAX {
            let ctr_b = ctr.to_be_bytes();
            let c = G::Scalar::hash_to_scalar(
                "BarkShield/BP51/Transcript/Challenge/v2",
                &[&self.state, &label_len, label.as_bytes(), &ctr_b],
            );
            if !c.is_zero() {
                self.state = tagged_hash(
                    "BarkShield/BP51/Transcript/Ratchet/v2",
                    &[
                        &self.state,
                        &label_len,
                        label.as_bytes(),
                        &ctr_b,
                        &c.to_be_bytes_vec(),
                    ],
                );
                return c;
            }
        }
        unreachable!("non-zero Fiat-Shamir challenge found with overwhelming probability")
    }
}

/// Inner product `<a, b>` over slices of equal length.
#[inline]
fn inner_product<S: PrimeScalar>(a: &[S], b: &[S]) -> S {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = S::ZERO;
    for i in 0..a.len() {
        acc = acc.add(a[i].mul(b[i]));
    }
    acc
}

/// Linear combination `sum_i scalars[i] * points[i]` using per-element `smul` instead of
/// secret-indexed Pippenger buckets for prover commitments (`A`, `S`, `L`, `R`).
/// Note: underlying pure-Rust field/scalar arithmetic is variable-time; production `bark` MUST
/// use `libsecp256k1` / `secp256k1-zkp` for constant-time prover operations.
fn ct_prover_lincomb<G: PrimeGroup>(points: &[G::Point], scalars: &[G::Scalar]) -> G::Point {
    debug_assert_eq!(points.len(), scalars.len());
    let mut acc = G::Point::IDENTITY;
    for i in 0..points.len() {
        acc = acc.add(points[i].smul(scalars[i]));
    }
    acc
}

/// Computes `delta_m(y, z) = (z - z^2) * <1^N, y^N> - (sum_{j=0}^{m-1} z^{3+j}) * (2^51 - 1)`
/// where `N = 64 * m`.
fn compute_delta_m<G: PrimeGroup>(y: G::Scalar, z: G::Scalar, m: usize) -> G::Scalar {
    let n = BP_N * m;
    let mut sum_y = G::Scalar::ZERO;
    let mut y_pow = G::Scalar::ONE;
    for _ in 0..n {
        sum_y = sum_y.add(y_pow);
        y_pow = y_pow.mul(y);
    }
    let z_sq = z.square();
    let mut sum_z_pows = G::Scalar::ZERO;
    let mut z_pow = z_sq.mul(z); // z^3
    for _ in 0..m {
        sum_z_pows = sum_z_pows.add(z_pow);
        z_pow = z_pow.mul(z);
    }
    let sum_d = G::Scalar::from_u64(VALUE_BOUND - 1);
    z.sub(z_sq).mul(sum_y).sub(sum_z_pows.mul(sum_d))
}

/// Fast 2-point Shamir linear combination `s0 * p0 + s1 * p1` for public IPA generator folding.
fn public_lincomb2<G: PrimeGroup>(
    p0: G::Point,
    s0: G::Scalar,
    p1: G::Point,
    s1: G::Scalar,
) -> G::Point {
    let mut tab = [G::Point::IDENTITY; 16];
    tab[1] = p1;
    tab[2] = p1.add(p1);
    tab[3] = tab[2].add(p1);
    tab[4] = p0;
    tab[8] = p0.add(p0);
    tab[12] = tab[8].add(p0);
    for a in 1..4 {
        let base = tab[a * 4];
        for b in 1..4 {
            tab[a * 4 + b] = base.add(tab[b]);
        }
    }
    let b0 = s0.to_be_bytes_vec();
    let b1 = s1.to_be_bytes_vec();
    let mut acc = G::Point::IDENTITY;
    for byte_idx in 0..G::Scalar::BYTE_LEN {
        let v0 = b0[byte_idx];
        let v1 = b1[byte_idx];
        for shift in [6u8, 4, 2, 0] {
            if !acc.is_identity() {
                acc = acc.add(acc);
                acc = acc.add(acc);
            }
            let idx = ((((v0 >> shift) & 3) << 2) | ((v1 >> shift) & 3)) as usize;
            if idx != 0 {
                acc = acc.add(tab[idx]);
            }
        }
    }
    acc
}

/// Montgomery's trick batch inversion for `k >= 1` non-zero verifier challenges `(y, u_0..u_{log_n-1})`.
fn batch_invert_slice<S: PrimeScalar>(inputs: &[S]) -> Option<Vec<S>> {
    let len = inputs.len();
    if len == 0 {
        return Some(Vec::new());
    }
    let mut prefix = vec![S::ZERO; len];
    prefix[0] = inputs[0];
    for i in 1..len {
        prefix[i] = prefix[i - 1].mul(inputs[i]);
    }
    let mut inv_acc = prefix[len - 1].inv()?;
    let mut out = vec![S::ZERO; len];
    for i in (1..len).rev() {
        out[i] = inv_acc.mul(prefix[i - 1]);
        inv_acc = inv_acc.mul(inputs[i]);
    }
    out[0] = inv_acc;
    Some(out)
}

/// Internal generalized proof components produced by `prove_core` for `m ∈ {1, 2, 4}`.
struct CoreProof<G: PrimeGroup> {
    a: G::Point,
    s: G::Point,
    t1: G::Point,
    t2: G::Point,
    tau_x: G::Scalar,
    mu: G::Scalar,
    t_hat: G::Scalar,
    l_vec: Vec<G::Point>,
    r_vec: Vec<G::Point>,
    a_final: G::Scalar,
    b_final: G::Scalar,
}

#[allow(clippy::too_many_arguments)]
fn prove_core<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    g_vec: &[G::Point],
    h_vec: &[G::Point],
    bp_gens_hash: &[u8; 32],
    g_base: &G::Point,
    h_base: &G::Point,
    values_and_blindings: &[(u64, G::Scalar)],
    context: &[u8],
) -> Result<(Vec<G::Point>, usize, CoreProof<G>), &'static str> {
    if values_and_blindings.is_empty() || values_and_blindings.len() > BP_MAX_AGG_M {
        return Err("bulletproof output count must be in 1..=4");
    }
    if g_base.is_identity() || h_base.is_identity() {
        return Err("base generator must not be identity");
    }
    let m = values_and_blindings.len().next_power_of_two();
    let n = BP_N * m;
    let log_n = BP_LOG_N + (m.trailing_zeros() as usize);
    if g_vec.len() < n || h_vec.len() < n {
        return Err("insufficient bulletproof generators for output multiplicity");
    }

    let mut real_commits = Vec::with_capacity(values_and_blindings.len());
    let mut padded_vals = vec![0u64; m];
    let mut padded_gammas = vec![G::Scalar::ONE; m];
    let mut padded_commits = vec![*h_base; m]; // deterministic dummy commit: 0*G + 1*H

    for (j, &(val, blind)) in values_and_blindings.iter().enumerate() {
        if val >= VALUE_BOUND {
            for g in &mut padded_gammas {
                g.zeroize();
            }
            return Err("value exceeds 51-bit range bound");
        }
        let v_sc = G::Scalar::from_u64(val);
        let commit = g_base.smul(v_sc).add(h_base.smul(blind));
        if commit.is_identity() {
            for g in &mut padded_gammas {
                g.zeroize();
            }
            return Err("Pedersen commitment must not be identity");
        }
        real_commits.push(commit);
        padded_vals[j] = val;
        padded_gammas[j] = blind;
        padded_commits[j] = commit;
    }

    // 1. Construct bit vectors a_L in {0,1}^N and a_R = a_L - 1 WITHOUT secret-bit branching!
    let neg_one = G::Scalar::ONE.neg();
    let mut a_l = vec![G::Scalar::ZERO; n];
    let mut a_r = vec![neg_one; n];
    for j in 0..m {
        let val = padded_vals[j];
        let base = j * BP_N;
        for i in 0..VALUE_BITS {
            let bit = (val >> i) & 1;
            let sc_bit = G::Scalar::from_u64(bit);
            a_l[base + i] = sc_bit;
            a_r[base + i] = sc_bit.sub(G::Scalar::ONE);
        }
    }

    // 2. Commit to (a_L, a_R) and blinding vectors (s_L, s_R) avoiding secret-indexed Pippenger
    //    bucket lookups (reference pure-Rust field/scalar arithmetic remains variable-time;
    //    production `bark` must use `libsecp256k1`).
    let mut alpha = G::Scalar::random(rng);
    let mut rho_s = G::Scalar::random(rng);
    let mut s_l = vec![G::Scalar::ZERO; n];
    let mut s_r = vec![G::Scalar::ZERO; n];
    for i in 0..n {
        s_l[i] = G::Scalar::random(rng);
        s_r[i] = G::Scalar::random(rng);
    }

    // A = alpha * H + sum_i (a_L[i] * g_i + a_R[i] * h_i)
    // Because (a_L[i], a_R[i]) is (1, 0) when bit == 1 and (0, -1) when bit == 0,
    // the exact contribution is `ct_select(g_i, -h_i, bit == 1)` (branch-reduced and avoids
    // 2 * 51 * m scalar muls; note underlying field/Jacobian arithmetic is still variable-time).
    let mut a_pt = h_base.smul(alpha);
    for j in 0..m {
        let val = padded_vals[j];
        let base = j * BP_N;
        for i in 0..VALUE_BITS {
            let idx = base + i;
            let bit_is_one = ((val >> i) & 1) == 1;
            let term = G::Point::ct_select(g_vec[idx], h_vec[idx].neg(), bit_is_one);
            a_pt = a_pt.add(term);
        }
        // Public padding slots VALUE_BITS..BP_N always have a_L = 0, a_R = -1 (public constant!)
        for i in VALUE_BITS..BP_N {
            let idx = base + i;
            a_pt = a_pt.add(h_vec[idx].neg());
        }
    }

    // S = rho_s * H + <s_L, g> + <s_R, h> via non-bucketed prover linear combination
    let mut s_points = Vec::with_capacity(1 + 2 * n);
    let mut s_scalars = Vec::with_capacity(1 + 2 * n);
    s_points.push(*h_base);
    s_scalars.push(rho_s);
    s_points.extend_from_slice(&g_vec[..n]);
    s_scalars.extend_from_slice(&s_l);
    s_points.extend_from_slice(&h_vec[..n]);
    s_scalars.extend_from_slice(&s_r);
    let s_pt = ct_prover_lincomb::<G>(&s_points, &s_scalars);
    for sc in &mut s_scalars {
        sc.zeroize();
    }

    // 3. Strong Fiat-Shamir challenges y, z (raw 32B SHA-256 chain binding bp_gens_hash
    //    and real uncommitted-padding count `values_and_blindings.len()`).
    let mut tr = BpTranscript::<G>::new(
        bp_gens_hash,
        n,
        m,
        values_and_blindings.len(),
        context,
        g_base,
        h_base,
        &padded_commits,
    );
    tr.absorb_point("A", a_pt);
    tr.absorb_point("S", s_pt);
    let y = tr.challenge_nonzero("y");
    let z = tr.challenge_nonzero("z");
    let z_sq = z.square();

    // 4. Construct linear vector polynomials l(X) = l_0 + l_1*X, r(X) = r_0 + r_1*X.
    let mut y_pows = vec![G::Scalar::ONE; n];
    for i in 1..n {
        y_pows[i] = y_pows[i - 1].mul(y);
    }
    let mut d_slot = [G::Scalar::ZERO; BP_N];
    for (i, slot) in d_slot.iter_mut().enumerate().take(VALUE_BITS) {
        *slot = G::Scalar::from_u64(1u64 << i);
    }

    let mut l_0 = vec![G::Scalar::ZERO; n];
    let mut l_1 = vec![G::Scalar::ZERO; n];
    let mut r_0 = vec![G::Scalar::ZERO; n];
    let mut r_1 = vec![G::Scalar::ZERO; n];
    let mut z_j_pow = z_sq; // z^{2 + j}
    for j in 0..m {
        let base = j * BP_N;
        for ell in 0..BP_N {
            let i = base + ell;
            l_0[i] = a_l[i].sub(z);
            l_1[i] = s_l[i];
            r_0[i] = y_pows[i]
                .mul(a_r[i].add(z))
                .add(z_j_pow.mul(d_slot[ell]));
            r_1[i] = y_pows[i].mul(s_r[i]);
        }
        z_j_pow = z_j_pow.mul(z);
    }

    let mut t_0 = inner_product(&l_0, &r_0);
    let mut t_1 = inner_product(&l_0, &r_1).add(inner_product(&l_1, &r_0));
    let mut t_2 = inner_product(&l_1, &r_1);
    #[cfg(debug_assertions)]
    {
        let mut expected_t0 = compute_delta_m::<G>(y, z, m);
        let mut zp = z_sq;
        for &v in &padded_vals {
            expected_t0 = expected_t0.add(zp.mul(G::Scalar::from_u64(v)));
            zp = zp.mul(z);
        }
        debug_assert_eq!(t_0, expected_t0);
    }

    // 5. Commit to t_1, t_2 and derive challenge x.
    let mut tau_1 = G::Scalar::random(rng);
    let mut tau_2 = G::Scalar::random(rng);
    let t1 = g_base.smul(t_1).add(h_base.smul(tau_1));
    let t2 = g_base.smul(t_2).add(h_base.smul(tau_2));

    tr.absorb_point("T1", t1);
    tr.absorb_point("T2", t2);
    let x = tr.challenge_nonzero("x");
    let x_sq = x.square();

    // 6. Evaluate l = l(x), r = r(x), t_hat = <l, r>, tau_x, mu.
    let mut l = vec![G::Scalar::ZERO; n];
    let mut r = vec![G::Scalar::ZERO; n];
    for i in 0..n {
        l[i] = l_0[i].add(l_1[i].mul(x));
        r[i] = r_0[i].add(r_1[i].mul(x));
    }
    let t_hat = inner_product(&l, &r);
    debug_assert_eq!(t_hat, t_0.add(t_1.mul(x)).add(t_2.mul(x_sq)));

    let mut tau_x = tau_2.mul(x_sq).add(tau_1.mul(x));
    let mut z_j = z_sq;
    for &gam in &padded_gammas {
        tau_x = tau_x.add(z_j.mul(gam));
        z_j = z_j.mul(z);
    }
    let mu = alpha.add(rho_s.mul(x));

    // 7. Bind (t_hat, tau_x, mu) and derive IPA scaling generator U = u_chal * G.
    tr.absorb_scalar("t_hat", t_hat);
    tr.absorb_scalar("tau_x", tau_x);
    tr.absorb_scalar("mu", mu);
    let u_chal = tr.challenge_nonzero("u_chal");
    let u_pt = g_base.smul(u_chal);

    // 8. `log_n`-round Inner Product Argument (prover commitments for L_j, R_j via `ct_prover_lincomb`).
    let y_inv = y.inv().ok_or("non-invertible challenge y")?;
    let mut y_inv_pows = vec![G::Scalar::ONE; n];
    for i in 1..n {
        y_inv_pows[i] = y_inv_pows[i - 1].mul(y_inv);
    }

    let mut l_vec = Vec::with_capacity(log_n);
    let mut r_vec = Vec::with_capacity(log_n);
    let mut a_cur = l.clone();
    let mut b_cur = r.clone();
    let mut g_cur: Vec<G::Point> = Vec::new();
    let mut h_cur: Vec<G::Point> = Vec::new();

    for round in 0..log_n {
        let half = a_cur.len() / 2;
        let (a_lo, a_hi) = a_cur.split_at(half);
        let (b_lo, b_hi) = b_cur.split_at(half);

        let mut c_l = inner_product(a_lo, b_hi);
        let mut c_r = inner_product(a_hi, b_lo);

        let mut l_pts = Vec::with_capacity(2 * half + 1);
        let mut l_scs = Vec::with_capacity(2 * half + 1);
        let mut r_pts = Vec::with_capacity(2 * half + 1);
        let mut r_scs = Vec::with_capacity(2 * half + 1);

        if round == 0 {
            l_pts.extend_from_slice(&g_vec[half..n]);
            l_scs.extend_from_slice(a_lo);
            l_pts.extend_from_slice(&h_vec[..half]);
            for i in 0..half {
                l_scs.push(b_hi[i].mul(y_inv_pows[i]));
            }
            l_pts.push(u_pt);
            l_scs.push(c_l);

            r_pts.extend_from_slice(&g_vec[..half]);
            r_scs.extend_from_slice(a_hi);
            r_pts.extend_from_slice(&h_vec[half..n]);
            for i in 0..half {
                r_scs.push(b_lo[i].mul(y_inv_pows[i + half]));
            }
            r_pts.push(u_pt);
            r_scs.push(c_r);
        } else {
            let (g_lo, g_hi) = g_cur.split_at(half);
            let (h_lo, h_hi) = h_cur.split_at(half);

            l_pts.extend_from_slice(g_hi);
            l_scs.extend_from_slice(a_lo);
            l_pts.extend_from_slice(h_lo);
            l_scs.extend_from_slice(b_hi);
            l_pts.push(u_pt);
            l_scs.push(c_l);

            r_pts.extend_from_slice(g_lo);
            r_scs.extend_from_slice(a_hi);
            r_pts.extend_from_slice(h_hi);
            r_scs.extend_from_slice(b_lo);
            r_pts.push(u_pt);
            r_scs.push(c_r);
        }

        // Prover commitments computed via non-bucketed per-element `smul` accumulation
        // (reference pure-Rust arithmetic is variable-time; production `bark` uses `libsecp256k1`).
        let l_pt = ct_prover_lincomb::<G>(&l_pts, &l_scs);
        let r_pt = ct_prover_lincomb::<G>(&r_pts, &r_scs);
        c_l.zeroize();
        c_r.zeroize();
        for sc in &mut l_scs {
            sc.zeroize();
        }
        for sc in &mut r_scs {
            sc.zeroize();
        }

        l_vec.push(l_pt);
        r_vec.push(r_pt);

        tr.absorb_point(IPA_L_LABELS[round], l_pt);
        tr.absorb_point(IPA_R_LABELS[round], r_pt);
        let u_j = tr.challenge_nonzero(IPA_U_LABELS[round]);
        let u_j_inv = u_j.inv().ok_or("non-invertible IPA challenge u_j")?;

        let mut a_next = Vec::with_capacity(half);
        let mut b_next = Vec::with_capacity(half);
        for i in 0..half {
            a_next.push(u_j.mul(a_lo[i]).add(u_j_inv.mul(a_hi[i])));
            b_next.push(u_j_inv.mul(b_lo[i]).add(u_j.mul(b_hi[i])));
        }
        for sc in &mut a_cur {
            sc.zeroize();
        }
        for sc in &mut b_cur {
            sc.zeroize();
        }
        a_cur = a_next;
        b_cur = b_next;

        if half > 1 {
            let mut g_next = Vec::with_capacity(half);
            let mut h_next = Vec::with_capacity(half);
            if round == 0 {
                for i in 0..half {
                    g_next.push(public_lincomb2::<G>(
                        g_vec[i],
                        u_j_inv,
                        g_vec[i + half],
                        u_j,
                    ));
                    h_next.push(public_lincomb2::<G>(
                        h_vec[i],
                        u_j.mul(y_inv_pows[i]),
                        h_vec[i + half],
                        u_j_inv.mul(y_inv_pows[i + half]),
                    ));
                }
            } else {
                for i in 0..half {
                    g_next.push(public_lincomb2::<G>(
                        g_cur[i],
                        u_j_inv,
                        g_cur[i + half],
                        u_j,
                    ));
                    h_next.push(public_lincomb2::<G>(
                        h_cur[i],
                        u_j,
                        h_cur[i + half],
                        u_j_inv,
                    ));
                }
            }
            g_cur = g_next;
            h_cur = h_next;
        }
    }

    let a_final = a_cur[0];
    let b_final = b_cur[0];

    // 9. Zeroize ALL secret prover scalars and vectors before returning.
    for g in &mut padded_gammas {
        g.zeroize();
    }
    alpha.zeroize();
    rho_s.zeroize();
    tau_1.zeroize();
    tau_2.zeroize();
    t_0.zeroize();
    t_1.zeroize();
    t_2.zeroize();
    for sc in &mut a_l {
        sc.zeroize();
    }
    for sc in &mut a_r {
        sc.zeroize();
    }
    for sc in &mut s_l {
        sc.zeroize();
    }
    for sc in &mut s_r {
        sc.zeroize();
    }
    for sc in &mut l_0 {
        sc.zeroize();
    }
    for sc in &mut l_1 {
        sc.zeroize();
    }
    for sc in &mut r_0 {
        sc.zeroize();
    }
    for sc in &mut r_1 {
        sc.zeroize();
    }
    for sc in &mut l {
        sc.zeroize();
    }
    for sc in &mut r {
        sc.zeroize();
    }
    for sc in &mut a_cur {
        sc.zeroize();
    }
    for sc in &mut b_cur {
        sc.zeroize();
    }

    if a_pt.is_identity()
        || s_pt.is_identity()
        || t1.is_identity()
        || t2.is_identity()
        || l_vec.iter().any(|p| p.is_identity())
        || r_vec.iter().any(|p| p.is_identity())
    {
        return Err("degenerate identity commitment in bulletproof");
    }

    Ok((
        real_commits,
        m,
        CoreProof {
            a: a_pt,
            s: s_pt,
            t1,
            t2,
            tau_x,
            mu,
            t_hat,
            l_vec,
            r_vec,
            a_final,
            b_final,
        },
    ))
}

#[allow(clippy::too_many_arguments)]
fn verify_core<G: PrimeGroup>(
    g_vec: &[G::Point],
    h_vec: &[G::Point],
    bp_gens_hash: &[u8; 32],
    g_base: &G::Point,
    h_base: &G::Point,
    commits: &[G::Point],
    context: &[u8],
    m: usize,
    a: G::Point,
    s_pt: G::Point,
    t1: G::Point,
    t2: G::Point,
    tau_x: G::Scalar,
    mu: G::Scalar,
    t_hat: G::Scalar,
    l_vec: &[G::Point],
    r_vec: &[G::Point],
    a_final: G::Scalar,
    b_final: G::Scalar,
) -> bool {
    if commits.is_empty() || commits.len() > BP_MAX_AGG_M {
        return false;
    }
    let expected_m = commits.len().next_power_of_two();
    if m != expected_m || !matches!(m, 1 | 2 | 4) {
        return false;
    }
    let n = BP_N * m;
    let log_n = BP_LOG_N + (m.trailing_zeros() as usize);
    if g_vec.len() < n || h_vec.len() < n || l_vec.len() != log_n || r_vec.len() != log_n {
        return false;
    }
    if g_base.is_identity()
        || h_base.is_identity()
        || a.is_identity()
        || s_pt.is_identity()
        || t1.is_identity()
        || t2.is_identity()
    {
        return false;
    }
    for &c in commits {
        if c.is_identity() {
            return false;
        }
    }
    for j in 0..log_n {
        if l_vec[j].is_identity() || r_vec[j].is_identity() {
            return false;
        }
    }

    // Pad commitments up to `m` deterministically with `0*G + 1*H = *h_base`
    let mut padded_commits = vec![*h_base; m];
    padded_commits[..commits.len()].copy_from_slice(commits);

    // 1. Replay strong Fiat-Shamir transcript identically to prover (binding real `commits.len()`).
    let mut tr = BpTranscript::<G>::new(
        bp_gens_hash,
        n,
        m,
        commits.len(),
        context,
        g_base,
        h_base,
        &padded_commits,
    );
    tr.absorb_point("A", a);
    tr.absorb_point("S", s_pt);
    let y = tr.challenge_nonzero("y");
    let z = tr.challenge_nonzero("z");

    tr.absorb_point("T1", t1);
    tr.absorb_point("T2", t2);
    let x = tr.challenge_nonzero("x");

    tr.absorb_scalar("t_hat", t_hat);
    tr.absorb_scalar("tau_x", tau_x);
    tr.absorb_scalar("mu", mu);
    let u_chal = tr.challenge_nonzero("u_chal");

    let mut u = Vec::with_capacity(log_n);
    for j in 0..log_n {
        tr.absorb_point(IPA_L_LABELS[j], l_vec[j]);
        tr.absorb_point(IPA_R_LABELS[j], r_vec[j]);
        u.push(tr.challenge_nonzero(IPA_U_LABELS[j]));
    }

    let z_sq = z.square();
    let x_sq = x.square();
    let delta = compute_delta_m::<G>(y, z, m);

    // 2. Batch-invert (y, u_0..u_{log_n - 1}) in ONE scalar inversion via Montgomery's trick.
    let mut to_invert = Vec::with_capacity(1 + log_n);
    to_invert.push(y);
    to_invert.extend_from_slice(&u);
    let invs = match batch_invert_slice(&to_invert) {
        Some(v) => v,
        None => return false,
    };
    let y_inv = invs[0];
    let mut u_sq = Vec::with_capacity(log_n);
    let mut u_inv_sq = Vec::with_capacity(log_n);
    for j in 0..log_n {
        u_sq.push(u[j].square());
        u_inv_sq.push(invs[j + 1].square());
    }

    // 3. Compute collapsed IPA challenge weights s[0..n] in O(n).
    let mut s = vec![G::Scalar::ZERO; n];
    let mut s0 = G::Scalar::ONE;
    for j in 0..log_n {
        s0 = s0.mul(invs[j + 1]);
    }
    s[0] = s0;
    for i in 1..n {
        let lg = (usize::BITS - 1 - i.leading_zeros()) as usize;
        let k = 1usize << lg;
        let round_j = log_n - 1 - lg;
        s[i] = s[i - k].mul(u_sq[round_j]);
    }

    // 4. SINGLE-MSM randomized verification combining Check 1 (polynomial commitment) and
    //    Check 2 (collapsed O(N) IPA) with a fresh cryptographically random verifier weight `w`!
    //
    //    Check 1: (t_hat - delta)*G + tau_x*H - sum_j z^{2+j}*V_j - x*T1 - x^2*T2 == O
    //    Check 2: sum_i (a_f*s_i + z)*g_i + sum_i ((b_f*s_{n-1-i} - z^{2+j}*d_ell)*y^{-i} - z)*h_i
    //             + (a_f*b_f - t_hat)*u_chal*G + mu*H - A - x*S - sum_k (u_k^2*L_k + u_k^{-2}*R_k) == O
    //    Combined: Check 2 + w * Check 1 == O  (ONE single `CurvePoint::msm`!)
    let w = G::Scalar::random(&mut OsRng);

    let mut points = Vec::with_capacity(2 * n + 5 + m + 2 * log_n);
    let mut scalars = Vec::with_capacity(2 * n + 5 + m + 2 * log_n);

    // g_i coefficients: a_final * s[i] + z
    for i in 0..n {
        points.push(g_vec[i]);
        scalars.push(a_final.mul(s[i]).add(z));
    }

    // h_i coefficients: (b_final * s[n - 1 - i] - z^{2+j} * d_ell) * y^{-i} - z
    let mut y_inv_pow = G::Scalar::ONE;
    let mut z_j_pow = z_sq;
    for j in 0..m {
        let base = j * BP_N;
        for ell in 0..BP_N {
            let i = base + ell;
            let mut coeff = b_final.mul(s[n - 1 - i]);
            if ell < VALUE_BITS {
                let d_ell = G::Scalar::from_u64(1u64 << ell);
                coeff = coeff.sub(z_j_pow.mul(d_ell));
            }
            points.push(h_vec[i]);
            scalars.push(coeff.mul(y_inv_pow).sub(z));
            y_inv_pow = y_inv_pow.mul(y_inv);
        }
        z_j_pow = z_j_pow.mul(z);
    }

    // Combined g_base scalar: (a_final * b_final - t_hat) * u_chal + w * (t_hat - delta)
    let g_scalar = a_final
        .mul(b_final)
        .sub(t_hat)
        .mul(u_chal)
        .add(w.mul(t_hat.sub(delta)));
    points.push(*g_base);
    scalars.push(g_scalar);

    // Combined h_base scalar: mu + w * tau_x
    points.push(*h_base);
    scalars.push(mu.add(w.mul(tau_x)));

    // -x * S
    points.push(s_pt.neg());
    scalars.push(x);

    // -sum_k (u_k^2 * L_k + u_k^{-2} * R_k)
    for k in 0..log_n {
        points.push(l_vec[k].neg());
        scalars.push(u_sq[k]);
        points.push(r_vec[k].neg());
        scalars.push(u_inv_sq[k]);
    }

    // -w * sum_{j=0}^{m-1} z^{2+j} * V_j
    let mut w_z_j = w.mul(z_sq);
    for &c_j in &padded_commits {
        points.push(c_j.neg());
        scalars.push(w_z_j);
        w_z_j = w_z_j.mul(z);
    }

    // -w * x * T1 - w * x^2 * T2
    points.push(t1.neg());
    scalars.push(w.mul(x));
    points.push(t2.neg());
    scalars.push(w.mul(x_sq));

    // Remaining -A term checked via single Jacobian subtraction (zero field inversions!).
    let combined_acc = G::Point::msm(&points, &scalars);
    combined_acc.sub(a).is_identity()
}

/// Compact 64-slot / exact 51-bit IPA Bulletproof (`0 <= v < 2^51`) generic over `G: PrimeGroup`.
///
/// Exact canonical wire size: `16 * COMPRESSED_LEN + 5 * BYTE_LEN`:
/// - `secp256k1`: `688 bytes`
/// - `NIST P-521`: `1,402 bytes`
#[derive(Clone, Debug)]
pub struct BulletproofRange51<G: PrimeGroup> {
    pub a: G::Point,
    pub s: G::Point,
    pub t1: G::Point,
    pub t2: G::Point,
    pub tau_x: G::Scalar,
    pub mu: G::Scalar,
    pub t_hat: G::Scalar,
    pub l_vec: [G::Point; BP_LOG_N],
    pub r_vec: [G::Point; BP_LOG_N],
    pub a_final: G::Scalar,
    pub b_final: G::Scalar,
}

impl<G: PrimeGroup> PartialEq for BulletproofRange51<G> {
    fn eq(&self, other: &Self) -> bool {
        self.a == other.a
            && self.s == other.s
            && self.t1 == other.t1
            && self.t2 == other.t2
            && self.tau_x == other.tau_x
            && self.mu == other.mu
            && self.t_hat == other.t_hat
            && self.l_vec == other.l_vec
            && self.r_vec == other.r_vec
            && self.a_final == other.a_final
            && self.b_final == other.b_final
    }
}

impl<G: PrimeGroup> Eq for BulletproofRange51<G> {}

impl<G: PrimeGroup> BulletproofRange51<G> {
    /// Exact canonical wire length in bytes (`16 * COMPRESSED_LEN + 5 * BYTE_LEN`).
    pub const WIRE_BYTES: usize = 16 * G::Point::COMPRESSED_LEN + 5 * G::Scalar::BYTE_LEN;

    /// Returns the exact canonical wire length in bytes.
    pub fn serialized_size_bytes(&self) -> usize {
        Self::WIRE_BYTES
    }

    /// Prove that `commit = value * g_base + blinding * h_base` opens to `0 <= value < 2^51`.
    pub fn prove<R: RngCore>(
        rng: &mut R,
        bp_gens: &BpGens<G>,
        g_base: &G::Point,
        h_base: &G::Point,
        value: u64,
        blinding: G::Scalar,
        context: &[u8],
    ) -> Result<(G::Point, Self), &'static str> {
        let gens_hash = bp_gens.gens_hash();
        let (commits, _m, core) = prove_core::<G, _>(
            rng,
            &bp_gens.g_vec,
            &bp_gens.h_vec,
            &gens_hash,
            g_base,
            h_base,
            &[(value, blinding)],
            context,
        )?;
        let l_vec: [G::Point; BP_LOG_N] = core
            .l_vec
            .try_into()
            .map_err(|_| "unexpected IPA L vector length")?;
        let r_vec: [G::Point; BP_LOG_N] = core
            .r_vec
            .try_into()
            .map_err(|_| "unexpected IPA R vector length")?;
        Ok((
            commits[0],
            Self {
                a: core.a,
                s: core.s,
                t1: core.t1,
                t2: core.t2,
                tau_x: core.tau_x,
                mu: core.mu,
                t_hat: core.t_hat,
                l_vec,
                r_vec,
                a_final: core.a_final,
                b_final: core.b_final,
            },
        ))
    }

    /// Verify a 64-slot / exact 51-bit IPA Bulletproof in ONE randomized MSM.
    pub fn verify(
        &self,
        bp_gens: &BpGens<G>,
        g_base: &G::Point,
        h_base: &G::Point,
        commit: G::Point,
        context: &[u8],
    ) -> bool {
        let gens_hash = bp_gens.gens_hash();
        verify_core::<G>(
            &bp_gens.g_vec,
            &bp_gens.h_vec,
            &gens_hash,
            g_base,
            h_base,
            &[commit],
            context,
            1,
            self.a,
            self.s,
            self.t1,
            self.t2,
            self.tau_x,
            self.mu,
            self.t_hat,
            &self.l_vec,
            &self.r_vec,
            self.a_final,
            self.b_final,
        )
    }

    /// Strict canonical encoding of exact length `16 * COMPRESSED_LEN + 5 * BYTE_LEN`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        out.extend_from_slice(&self.a.to_compressed_vec());
        out.extend_from_slice(&self.s.to_compressed_vec());
        out.extend_from_slice(&self.t1.to_compressed_vec());
        out.extend_from_slice(&self.t2.to_compressed_vec());
        for p in &self.l_vec {
            out.extend_from_slice(&p.to_compressed_vec());
        }
        for p in &self.r_vec {
            out.extend_from_slice(&p.to_compressed_vec());
        }
        out.extend_from_slice(&self.tau_x.to_be_bytes_vec());
        out.extend_from_slice(&self.mu.to_be_bytes_vec());
        out.extend_from_slice(&self.t_hat.to_be_bytes_vec());
        out.extend_from_slice(&self.a_final.to_be_bytes_vec());
        out.extend_from_slice(&self.b_final.to_be_bytes_vec());
        debug_assert_eq!(out.len(), Self::WIRE_BYTES);
        out
    }

    /// Strict canonical decoding: requires exact byte length, rejects identity points in
    /// `a, s, t1, t2, l_vec, r_vec`, and rejects non-canonical scalars (`>= q`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, &'static str> {
        if bytes.len() != Self::WIRE_BYTES {
            return Err("invalid bulletproof byte length");
        }
        let plen = G::Point::COMPRESSED_LEN;
        let slen = G::Scalar::BYTE_LEN;
        let mut off = 0usize;

        let mut read_point = || -> Result<G::Point, &'static str> {
            let p = G::Point::from_compressed_slice(&bytes[off..off + plen])
                .ok_or("invalid compressed curve point in bulletproof")?;
            if p.is_identity() {
                return Err("identity point not allowed in bulletproof");
            }
            off += plen;
            Ok(p)
        };

        let a = read_point()?;
        let s = read_point()?;
        let t1 = read_point()?;
        let t2 = read_point()?;
        let mut l_vec = [G::Point::IDENTITY; BP_LOG_N];
        for slot in &mut l_vec {
            *slot = read_point()?;
        }
        let mut r_vec = [G::Point::IDENTITY; BP_LOG_N];
        for slot in &mut r_vec {
            *slot = read_point()?;
        }

        let mut read_scalar = || -> Result<G::Scalar, &'static str> {
            let sc = G::Scalar::from_be_bytes_strict_slice(&bytes[off..off + slen])
                .ok_or("non-canonical scalar in bulletproof")?;
            off += slen;
            Ok(sc)
        };

        let tau_x = read_scalar()?;
        let mu = read_scalar()?;
        let t_hat = read_scalar()?;
        let a_final = read_scalar()?;
        let b_final = read_scalar()?;
        debug_assert_eq!(off, bytes.len());

        Ok(Self {
            a,
            s,
            t1,
            t2,
            tau_x,
            mu,
            t_hat,
            l_vec,
            r_vec,
            a_final,
            b_final,
        })
    }
}

// ============================================================================
// Multi-Output Aggregated 51-Bit Bulletproof (`m ∈ {1, 2, 4}`)
// ============================================================================

/// Multi-output aggregated 51-bit IPA Bulletproof supporting `1..=4` outputs (`m ∈ {1, 2, 4}`
/// padded deterministically with `0*G + 1*H = H`) in ONE single IPA proof!
///
/// Exact canonical wire sizes on `secp256k1`:
/// - `m = 1` (`log_n = 6`): `688 B`
/// - `m = 2` (`log_n = 7`): `754 B`
/// - `m = 4` (`log_n = 8`): `820 B` (**3.36x smaller** than `4 × 688 = 2,752 B`!)
#[derive(Clone, Debug)]
pub struct AggregatedBulletproof51<G: PrimeGroup> {
    pub m: usize,
    pub a: G::Point,
    pub s: G::Point,
    pub t1: G::Point,
    pub t2: G::Point,
    pub tau_x: G::Scalar,
    pub mu: G::Scalar,
    pub t_hat: G::Scalar,
    pub l_vec: Vec<G::Point>,
    pub r_vec: Vec<G::Point>,
    pub a_final: G::Scalar,
    pub b_final: G::Scalar,
}

impl<G: PrimeGroup> PartialEq for AggregatedBulletproof51<G> {
    fn eq(&self, other: &Self) -> bool {
        self.m == other.m
            && self.a == other.a
            && self.s == other.s
            && self.t1 == other.t1
            && self.t2 == other.t2
            && self.tau_x == other.tau_x
            && self.mu == other.mu
            && self.t_hat == other.t_hat
            && self.l_vec == other.l_vec
            && self.r_vec == other.r_vec
            && self.a_final == other.a_final
            && self.b_final == other.b_final
    }
}

impl<G: PrimeGroup> Eq for AggregatedBulletproof51<G> {}

impl<G: PrimeGroup> AggregatedBulletproof51<G> {
    /// Exact canonical byte length for `m ∈ {1, 2, 4}`:
    /// `(4 + 2 * (6 + log2(m))) * COMPRESSED_LEN + 5 * BYTE_LEN`.
    pub const fn wire_bytes_for_m(m: usize) -> Option<usize> {
        let log_n = match m {
            1 => 6,
            2 => 7,
            4 => 8,
            _ => return None,
        };
        Some((4 + 2 * log_n) * G::Point::COMPRESSED_LEN + 5 * G::Scalar::BYTE_LEN)
    }

    pub const MAX_WIRE_BYTES: usize =
        (4 + 2 * BP_MAX_LOG_N) * G::Point::COMPRESSED_LEN + 5 * G::Scalar::BYTE_LEN;

    pub fn serialized_size_bytes(&self) -> usize {
        Self::wire_bytes_for_m(self.m).unwrap_or(0)
    }

    /// Prove that `1..=4` Pedersen commitments `commits[j] = v_j * g_base + gamma_j * h_base`
    /// ALL open to `0 <= v_j < 2^51` in ONE aggregated IPA proof!
    pub fn prove<R: RngCore>(
        rng: &mut R,
        agg_gens: &AggBpGens<G>,
        g_base: &G::Point,
        h_base: &G::Point,
        values_and_blindings: &[(u64, G::Scalar)],
        context: &[u8],
    ) -> Result<(Vec<G::Point>, Self), &'static str> {
        if values_and_blindings.is_empty() || values_and_blindings.len() > BP_MAX_AGG_M {
            return Err("aggregated bulletproof requires 1..=4 outputs");
        }
        let m = values_and_blindings.len().next_power_of_two();
        let n = BP_N * m;
        let gens_hash = agg_gens
            .gens_hash_for_m(m)
            .ok_or("unsupported aggregated multiplicity")?;
        let (commits, actual_m, core) = prove_core::<G, _>(
            rng,
            &agg_gens.g_vec[..n],
            &agg_gens.h_vec[..n],
            &gens_hash,
            g_base,
            h_base,
            values_and_blindings,
            context,
        )?;
        Ok((
            commits,
            Self {
                m: actual_m,
                a: core.a,
                s: core.s,
                t1: core.t1,
                t2: core.t2,
                tau_x: core.tau_x,
                mu: core.mu,
                t_hat: core.t_hat,
                l_vec: core.l_vec,
                r_vec: core.r_vec,
                a_final: core.a_final,
                b_final: core.b_final,
            },
        ))
    }

    /// Verify an aggregated 51-bit Bulletproof against `1..=4` Pedersen commitments in ONE MSM.
    pub fn verify(
        &self,
        agg_gens: &AggBpGens<G>,
        g_base: &G::Point,
        h_base: &G::Point,
        commits: &[G::Point],
        context: &[u8],
    ) -> bool {
        let Some(gens_hash) = agg_gens.gens_hash_for_m(self.m) else {
            return false;
        };
        let n = BP_N * self.m;
        verify_core::<G>(
            &agg_gens.g_vec[..n],
            &agg_gens.h_vec[..n],
            &gens_hash,
            g_base,
            h_base,
            commits,
            context,
            self.m,
            self.a,
            self.s,
            self.t1,
            self.t2,
            self.tau_x,
            self.mu,
            self.t_hat,
            &self.l_vec,
            &self.r_vec,
            self.a_final,
            self.b_final,
        )
    }

    /// Strict canonical encoding (`688 B` for `m=1`, `754 B` for `m=2`, `820 B` for `m=4` on secp256k1).
    pub fn to_bytes(&self) -> Vec<u8> {
        let expected_len = Self::wire_bytes_for_m(self.m).unwrap_or(0);
        let mut out = Vec::with_capacity(expected_len);
        out.extend_from_slice(&self.a.to_compressed_vec());
        out.extend_from_slice(&self.s.to_compressed_vec());
        out.extend_from_slice(&self.t1.to_compressed_vec());
        out.extend_from_slice(&self.t2.to_compressed_vec());
        for p in &self.l_vec {
            out.extend_from_slice(&p.to_compressed_vec());
        }
        for p in &self.r_vec {
            out.extend_from_slice(&p.to_compressed_vec());
        }
        out.extend_from_slice(&self.tau_x.to_be_bytes_vec());
        out.extend_from_slice(&self.mu.to_be_bytes_vec());
        out.extend_from_slice(&self.t_hat.to_be_bytes_vec());
        out.extend_from_slice(&self.a_final.to_be_bytes_vec());
        out.extend_from_slice(&self.b_final.to_be_bytes_vec());
        out
    }

    /// Strict canonical decoding: infers `m ∈ {1, 2, 4}` unambiguously from exact byte length,
    /// rejects identity points and non-canonical scalars (`>= q`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, &'static str> {
        let (m, log_n) = if Some(bytes.len()) == Self::wire_bytes_for_m(1) {
            (1usize, 6usize)
        } else if Some(bytes.len()) == Self::wire_bytes_for_m(2) {
            (2usize, 7usize)
        } else if Some(bytes.len()) == Self::wire_bytes_for_m(4) {
            (4usize, 8usize)
        } else {
            return Err("invalid aggregated bulletproof byte length (expected m in {1, 2, 4})");
        };

        let plen = G::Point::COMPRESSED_LEN;
        let slen = G::Scalar::BYTE_LEN;
        let mut off = 0usize;

        let mut read_point = || -> Result<G::Point, &'static str> {
            let p = G::Point::from_compressed_slice(&bytes[off..off + plen])
                .ok_or("invalid compressed curve point in aggregated bulletproof")?;
            if p.is_identity() {
                return Err("identity point not allowed in aggregated bulletproof");
            }
            off += plen;
            Ok(p)
        };

        let a = read_point()?;
        let s = read_point()?;
        let t1 = read_point()?;
        let t2 = read_point()?;
        let mut l_vec = Vec::with_capacity(log_n);
        for _ in 0..log_n {
            l_vec.push(read_point()?);
        }
        let mut r_vec = Vec::with_capacity(log_n);
        for _ in 0..log_n {
            r_vec.push(read_point()?);
        }

        let mut read_scalar = || -> Result<G::Scalar, &'static str> {
            let sc = G::Scalar::from_be_bytes_strict_slice(&bytes[off..off + slen])
                .ok_or("non-canonical scalar in aggregated bulletproof")?;
            off += slen;
            Ok(sc)
        };

        let tau_x = read_scalar()?;
        let mu = read_scalar()?;
        let t_hat = read_scalar()?;
        let a_final = read_scalar()?;
        let b_final = read_scalar()?;
        debug_assert_eq!(off, bytes.len());

        Ok(Self {
            m,
            a,
            s,
            t1,
            t2,
            tau_x,
            mu,
            t_hat,
            l_vec,
            r_vec,
            a_final,
            b_final,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    use rand::rngs::StdRng;
    use rand::SeedableRng;

    use crate::kvac::{
        build_show_presentation, create_blind_issue_request, issuer_blind_issue,
        prove_value_reissue, prove_value_reissue_aggregated, prove_value_reissue_compact,
        user_verify_and_unblind, verify_show_presentation, verify_value_reissue, BitOrProof,
        IssuerSecretKey, KvacGens,
    };
    use crate::secp_group::MAX_BTC_SATS;

    fn test_msm_and_scalar_helpers_for_group<G: PrimeGroup>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);

        // 1. PrimeScalar::square & pow_u64
        let a = G::Scalar::random(&mut rng);
        assert_eq!(a.square(), a.mul(a));
        assert_eq!(a.pow_u64(0), G::Scalar::ONE);
        assert_eq!(a.pow_u64(1), a);
        assert_eq!(a.pow_u64(2), a.square());
        assert_eq!(a.pow_u64(5), a.square().square().mul(a));
        let mut naive_pow13 = G::Scalar::ONE;
        for _ in 0..13 {
            naive_pow13 = naive_pow13.mul(a);
        }
        assert_eq!(a.pow_u64(13), naive_pow13);

        // 2. CurvePoint::msm vs naive smul across small and large lengths
        let bp_gens = BpGens::<G>::cached_or_generate();
        for &len in &[0usize, 1, 2, 4, 7, 8, 16, 64] {
            let mut pts = Vec::with_capacity(len);
            let mut scs = Vec::with_capacity(len);
            let mut expected = G::Point::IDENTITY;
            for i in 0..len {
                let p = if i % 7 == 0 {
                    G::Point::IDENTITY
                } else {
                    bp_gens.g_vec[i % BP_N]
                };
                let s = if i % 5 == 0 {
                    G::Scalar::ZERO
                } else {
                    G::Scalar::random(&mut rng)
                };
                pts.push(p);
                scs.push(s);
                expected = expected.add(p.smul(s));
            }
            assert_eq!(
                G::Point::msm(&pts, &scs),
                expected,
                "{}: msm mismatch at len={}",
                G::NAME,
                len
            );
        }

        // 3. public_lincomb2 exactness
        let p0 = bp_gens.g_vec[3];
        let p1 = bp_gens.h_vec[9];
        let s0 = G::Scalar::random(&mut rng);
        let s1 = G::Scalar::random(&mut rng);
        assert_eq!(
            public_lincomb2::<G>(p0, s0, p1, s1),
            p0.smul(s0).add(p1.smul(s1))
        );
    }

    fn test_boundaries_wire_and_forgeries_for_group<G: PrimeGroup>(
        seed: u64,
        expected_wire_bytes: usize,
    ) {
        let mut rng = StdRng::seed_from_u64(seed);
        let gens = KvacGens::<G>::standard();
        let bp_gens = BpGens::<G>::cached_or_generate();
        let ctx = b"ark-shield-bp51-test-ctx";

        // 1. Exact boundary values MUST pass!
        let boundaries = [0u64, 1, 100_000, MAX_BTC_SATS, (1u64 << 51) - 1];
        let mut sample_commit = G::Point::IDENTITY;
        let mut sample_proof = None;

        let mut total_prove_ns = 0u128;
        let mut total_verify_ns = 0u128;

        for &val in &boundaries {
            let blinding = G::Scalar::random(&mut rng);
            let t0 = Instant::now();
            let (commit, proof) = BulletproofRange51::<G>::prove(
                &mut rng, &bp_gens, &gens.g, &gens.h, val, blinding, ctx,
            )
            .expect("valid 51-bit value must prove");
            total_prove_ns += t0.elapsed().as_nanos();

            assert_eq!(
                commit,
                gens.g
                    .smul(G::Scalar::from_u64(val))
                    .add(gens.h.smul(blinding))
            );
            assert_eq!(proof.serialized_size_bytes(), expected_wire_bytes);

            let t1 = Instant::now();
            assert!(
                proof.verify(&bp_gens, &gens.g, &gens.h, commit, ctx),
                "{}: boundary value {} failed verification!",
                G::NAME,
                val
            );
            total_verify_ns += t1.elapsed().as_nanos();

            // Canonical serialization roundtrip
            let bytes = proof.to_bytes();
            assert_eq!(bytes.len(), expected_wire_bytes);
            let decoded =
                BulletproofRange51::<G>::from_bytes(&bytes).expect("canonical decode must succeed");
            assert_eq!(decoded, proof);
            assert!(decoded.verify(&bp_gens, &gens.g, &gens.h, commit, ctx));

            if val == 100_000 {
                sample_commit = commit;
                sample_proof = Some(proof);
            }
        }

        println!(
            "[BP51 {}] wire={} B | avg single prove={:.2} ms, verify={:.2} ms (over {} boundaries)",
            G::NAME,
            expected_wire_bytes,
            (total_prove_ns as f64) / (boundaries.len() as f64) / 1e6,
            (total_verify_ns as f64) / (boundaries.len() as f64) / 1e6,
            boundaries.len(),
        );

        // 2. Out-of-range values MUST return Err cleanly!
        let blind = G::Scalar::random(&mut rng);
        assert!(BulletproofRange51::<G>::prove(
            &mut rng,
            &bp_gens,
            &gens.g,
            &gens.h,
            1u64 << 51,
            blind,
            ctx,
        )
        .is_err());
        assert!(BulletproofRange51::<G>::prove(
            &mut rng,
            &bp_gens,
            &gens.g,
            &gens.h,
            u64::MAX,
            blind,
            ctx,
        )
        .is_err());

        // 3. Negative wire decode tests
        let proof = sample_proof.unwrap();
        let valid_bytes = proof.to_bytes();
        let plen = G::Point::COMPRESSED_LEN;
        let slen = G::Scalar::BYTE_LEN;

        assert!(
            BulletproofRange51::<G>::from_bytes(&valid_bytes[..valid_bytes.len() - 1]).is_err()
        );
        assert!(BulletproofRange51::<G>::from_bytes(&[]).is_err());

        let mut trailing = valid_bytes.clone();
        trailing.push(0x00);
        assert!(BulletproofRange51::<G>::from_bytes(&trailing).is_err());

        for pt_idx in 0..16 {
            let mut bad = valid_bytes.clone();
            let start = pt_idx * plen;
            for b in &mut bad[start..start + plen] {
                *b = 0;
            }
            assert!(
                BulletproofRange51::<G>::from_bytes(&bad).is_err(),
                "{}: identity point at slot {} must fail decode",
                G::NAME,
                pt_idx
            );
        }

        let mut bad_prefix = valid_bytes.clone();
        bad_prefix[0] = 0x04;
        assert!(BulletproofRange51::<G>::from_bytes(&bad_prefix).is_err());

        let scalars_off = 16 * plen;
        for sc_idx in 0..5 {
            let mut bad = valid_bytes.clone();
            let start = scalars_off + sc_idx * slen;
            for b in &mut bad[start..start + slen] {
                *b = 0xFF;
            }
            assert!(
                BulletproofRange51::<G>::from_bytes(&bad).is_err(),
                "{}: non-canonical scalar at slot {} must fail decode",
                G::NAME,
                sc_idx
            );
        }

        // 4. Adversarial forgery tests (ALL MUST BE REJECTED!)
        let one = G::Scalar::ONE;

        let mut p = proof.clone();
        p.t_hat = p.t_hat.add(one);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.tau_x = p.tau_x.add(one);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.mu = p.mu.add(one);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.a_final = p.a_final.add(one);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.b_final = p.b_final.add(one);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.l_vec[0] = p.l_vec[0].add(gens.g);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.r_vec[5] = p.r_vec[5].add(gens.g);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.a = p.a.add(gens.g);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.s = p.s.add(gens.g);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.t1 = p.t1.add(gens.g);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        let mut p = proof.clone();
        p.t2 = p.t2.add(gens.g);
        assert!(!p.verify(&bp_gens, &gens.g, &gens.h, sample_commit, ctx));

        assert!(!proof.verify(
            &bp_gens,
            &gens.g,
            &gens.h,
            sample_commit.add(gens.g),
            ctx
        ));
        assert!(!proof.verify(&bp_gens, &gens.g, &gens.h, G::Point::IDENTITY, ctx));
        assert!(!proof.verify(&bp_gens, &gens.g, &gens.h, sample_commit, b"wrong-ctx"));
        assert!(!proof.verify(&bp_gens, &gens.g, &gens.h, sample_commit, b""));

        // Mutated bp_gens MUST fail verification because `bp_gens_hash` is bound in transcript!
        let mut rogue_gens = (*bp_gens).clone();
        rogue_gens.g_vec[0] = rogue_gens.g_vec[0].add(gens.g);
        rogue_gens.gens_hash = compute_bp_gens_hash::<G>(&rogue_gens.g_vec, &rogue_gens.h_vec);
        assert!(!proof.verify(&rogue_gens, &gens.g, &gens.h, sample_commit, ctx));
    }

    fn test_aggregated_bulletproof_for_group<G: PrimeGroup>(
        seed: u64,
        expected_bytes: [usize; 3], // [m=1, m=2, m=4]
    ) {
        let mut rng = StdRng::seed_from_u64(seed);
        let gens = KvacGens::<G>::standard();
        let agg_gens = AggBpGens::<G>::cached_or_generate();
        let ctx = b"ark-shield-agg-bp51-v1";

        let cases: [(&[u64], usize, usize); 4] = [
            (&[123_456], 1, expected_bytes[0]),
            (&[0, (1u64 << 51) - 1], 2, expected_bytes[1]),
            (&[50_000, 100_000, 200_000], 4, expected_bytes[2]), // k=3 padded to m=4
            (&[1, 50_000, MAX_BTC_SATS, (1u64 << 51) - 1], 4, expected_bytes[2]),
        ];

        for (vals, expected_m, expected_len) in cases {
            let vbs: Vec<(u64, G::Scalar)> = vals
                .iter()
                .map(|&v| (v, G::Scalar::random(&mut rng)))
                .collect();
            let t0 = Instant::now();
            let (commits, proof) = AggregatedBulletproof51::<G>::prove(
                &mut rng, &agg_gens, &gens.g, &gens.h, &vbs, ctx,
            )
            .expect("aggregated bulletproof must prove");
            let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

            assert_eq!(proof.m, expected_m);
            let raw = proof.to_bytes();
            assert_eq!(raw.len(), expected_len);
            assert_eq!(proof.serialized_size_bytes(), expected_len);

            let t1 = Instant::now();
            assert!(proof.verify(&agg_gens, &gens.g, &gens.h, &commits, ctx));
            let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;

            let dec = AggregatedBulletproof51::<G>::from_bytes(&raw).expect("decode agg bp");
            assert_eq!(dec, proof);
            assert!(dec.verify(&agg_gens, &gens.g, &gens.h, &commits, ctx));

            // Tampering any commitment or proof field MUST fail
            let mut bad_commits = commits.clone();
            bad_commits[0] = bad_commits[0].add(gens.g);
            assert!(!proof.verify(&agg_gens, &gens.g, &gens.h, &bad_commits, ctx));
            let mut bad_proof = proof.clone();
            bad_proof.t_hat = bad_proof.t_hat.add(G::Scalar::ONE);
            assert!(!bad_proof.verify(&agg_gens, &gens.g, &gens.h, &commits, ctx));

            println!(
                "[AggBP51 {} | k={}, m={}] wire={} B | prove={:.2} ms, verify={:.2} ms",
                G::NAME,
                vals.len(),
                expected_m,
                raw.len(),
                prove_ms,
                verify_ms
            );
        }

        // Empty or >4 outputs rejected cleanly
        assert!(
            AggregatedBulletproof51::<G>::prove(&mut rng, &agg_gens, &gens.g, &gens.h, &[], ctx)
                .is_err()
        );
        let five: Vec<_> = (0..5).map(|i| (1_000 + i, G::Scalar::random(&mut rng))).collect();
        assert!(
            AggregatedBulletproof51::<G>::prove(&mut rng, &agg_gens, &gens.g, &gens.h, &five, ctx)
                .is_err()
        );
    }

    fn test_2to3_value_reissue_compact_vs_aos_for_group<G: PrimeGroup>(
        seed: u64,
        expected_bp_bytes: usize,
        expected_agg_m4_bytes: usize,
        expected_aos_bytes: usize,
    ) {
        let mut rng = StdRng::seed_from_u64(seed);
        let gens = KvacGens::<G>::standard();
        let _ = BpGens::<G>::cached_or_generate();
        let _ = AggBpGens::<G>::cached_or_generate();

        let sk = IssuerSecretKey::<G>::random(&mut rng);
        let pp = sk.public_params(&gens);
        let ctx = b"bp51-kvac-2to3-reissue-v1";

        let ser1 = G::Scalar::random(&mut rng);
        let (req1, st1) = create_blind_issue_request::<G, _>(
            &mut rng,
            G::Scalar::from_u64(700_000),
            ser1,
            true,
            ctx,
        );
        let resp1 = issuer_blind_issue(&mut rng, &gens, &sk, &req1, ctx).unwrap();
        let cred1 = user_verify_and_unblind(&gens, &pp, &req1, &resp1, &st1, ctx).unwrap();

        let ser2 = G::Scalar::random(&mut rng);
        let (req2, st2) = create_blind_issue_request::<G, _>(
            &mut rng,
            G::Scalar::from_u64(300_000),
            ser2,
            true,
            ctx,
        );
        let resp2 = issuer_blind_issue(&mut rng, &gens, &sk, &req2, ctx).unwrap();
        let cred2 = user_verify_and_unblind(&gens, &pp, &req2, &resp2, &st2, ctx).unwrap();

        let new_outs = [
            (450_000u64, G::Scalar::random(&mut rng)),
            (250_000u64, G::Scalar::random(&mut rng)),
            (199_500u64, G::Scalar::random(&mut rng)),
        ];

        // 1. Compact per-output Bulletproof51
        let t0 = Instant::now();
        let (bp_reissue, bp_states) = prove_value_reissue_compact(
            &mut rng,
            &gens,
            &pp,
            &[cred1.clone(), cred2.clone()],
            &new_outs,
            100_000,
            500,
            ctx,
        )
        .expect("compact 2-to-3 reissue must prove");
        let bp_prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

        let t1 = Instant::now();
        verify_value_reissue(&gens, &sk, &bp_reissue, ctx)
            .expect("compact 2-to-3 reissue must verify");
        let bp_verify_ms = t1.elapsed().as_secs_f64() * 1000.0;

        for out in &bp_reissue.outputs {
            assert!(out.range_proof.bits.is_empty());
            let bp = out.bulletproof.as_ref().expect("BulletproofRange51");
            assert_eq!(bp.serialized_size_bytes(), expected_bp_bytes);
        }

        // 2. AggregatedBulletproof51 (all 3 outputs in ONE single IPA proof!)
        let t_agg0 = Instant::now();
        let (agg_reissue, _) = prove_value_reissue_aggregated(
            &mut rng,
            &gens,
            &pp,
            &[cred1.clone(), cred2.clone()],
            &new_outs,
            100_000,
            500,
            ctx,
        )
        .expect("aggregated 2-to-3 reissue must prove");
        let agg_prove_ms = t_agg0.elapsed().as_secs_f64() * 1000.0;

        let t_agg1 = Instant::now();
        verify_value_reissue(&gens, &sk, &agg_reissue, ctx)
            .expect("aggregated 2-to-3 reissue must verify");
        let agg_verify_ms = t_agg1.elapsed().as_secs_f64() * 1000.0;

        let agg_bp = agg_reissue
            .agg_bulletproof
            .as_ref()
            .expect("agg_bulletproof present");
        assert_eq!(agg_bp.serialized_size_bytes(), expected_agg_m4_bytes);
        for out in &agg_reissue.outputs {
            assert!(out.range_proof.bits.is_empty());
            assert!(out.bulletproof.is_none());
        }

        // Strict single-mode exclusivity: mixing agg_bulletproof + per-output bulletproof fails!
        let mut mixed = agg_reissue.clone();
        mixed.outputs[0].bulletproof = bp_reissue.outputs[0].bulletproof.clone();
        assert!(verify_value_reissue(&gens, &sk, &mixed, ctx).is_err());

        // Complete blind issuance & re-show of one newly reissued output credential
        let out0_resp =
            issuer_blind_issue(&mut rng, &gens, &sk, &bp_reissue.outputs[0].issue_req, ctx)
                .unwrap();
        let out0_cred = user_verify_and_unblind(
            &gens,
            &pp,
            &bp_reissue.outputs[0].issue_req,
            &out0_resp,
            &bp_states[0],
            ctx,
        )
        .unwrap();
        let (out0_show, _) =
            build_show_presentation(&mut rng, &gens, &pp, &out0_cred, false, None, ctx);
        assert!(verify_show_presentation(&gens, &sk, &out0_show, ctx));

        // Adversarial checks
        let mut dual = bp_reissue.clone();
        dual.outputs[0].range_proof.bits.push(BitOrProof {
            c_bit: gens.g,
            e0: G::Scalar::ONE,
            s0: G::Scalar::ONE,
            s1: G::Scalar::ONE,
        });
        assert!(verify_value_reissue(&gens, &sk, &dual, ctx).is_err());

        let mut tampered_bp = bp_reissue.clone();
        let bp0 = tampered_bp.outputs[1].bulletproof.as_mut().unwrap();
        bp0.a_final = bp0.a_final.add(G::Scalar::ONE);
        assert!(verify_value_reissue(&gens, &sk, &tampered_bp, ctx).is_err());

        let mut inflated = bp_reissue.clone();
        inflated.public_out_sats += 1;
        assert!(verify_value_reissue(&gens, &sk, &inflated, ctx).is_err());

        // 3. Compare against legacy Aos51
        let t2 = Instant::now();
        let (aos_reissue, _) = prove_value_reissue(
            &mut rng,
            &gens,
            &pp,
            &[cred1, cred2],
            &new_outs,
            100_000,
            500,
            ctx,
        )
        .expect("AOS 2-to-3 reissue must prove");
        let aos_prove_ms = t2.elapsed().as_secs_f64() * 1000.0;

        let t3 = Instant::now();
        verify_value_reissue(&gens, &sk, &aos_reissue, ctx)
            .expect("AOS 2-to-3 reissue must verify");
        let aos_verify_ms = t3.elapsed().as_secs_f64() * 1000.0;

        let aos_range_bytes = aos_reissue.outputs[0].range_proof.serialized_size_bytes();
        assert_eq!(aos_range_bytes, expected_aos_bytes);
        assert!(aos_reissue.outputs[0].bulletproof.is_none());

        println!(
            "[2-to-3 Reissue {}] AggBP51: {} B total (prove={:.2} ms, verify={:.2} ms) | BP51: {} B total (prove={:.2} ms, verify={:.2} ms) | AOS51: {} B total (prove={:.2} ms, verify={:.2} ms)",
            G::NAME,
            expected_agg_m4_bytes,
            agg_prove_ms,
            agg_verify_ms,
            3 * expected_bp_bytes,
            bp_prove_ms,
            bp_verify_ms,
            3 * aos_range_bytes,
            aos_prove_ms,
            aos_verify_ms,
        );
    }

    #[test]
    fn test_group_trait_msm_and_scalar_helpers_both_curves() {
        test_msm_and_scalar_helpers_for_group::<Secp256k1Group>(0xA101_0001);
        #[cfg(feature = "p521")]
        test_msm_and_scalar_helpers_for_group::<P521Group>(0xA101_0002);
    }

    #[test]
    fn test_bulletproof51_boundaries_wire_and_adversarial_secp256k1() {
        test_boundaries_wire_and_forgeries_for_group::<Secp256k1Group>(0xB510_0001, 688);
    }

    #[cfg(feature = "p521")]
    #[test]
    fn test_bulletproof51_boundaries_wire_and_adversarial_p521() {
        test_boundaries_wire_and_forgeries_for_group::<P521Group>(0xB510_0002, 1402);
    }

    #[test]
    fn test_aggregated_bulletproof51_m1_m2_m4_both_curves() {
        test_aggregated_bulletproof_for_group::<Secp256k1Group>(0xD510_0001, [688, 754, 820]);
        #[cfg(feature = "p521")]
        test_aggregated_bulletproof_for_group::<P521Group>(0xD510_0002, [1402, 1536, 1670]);
    }

    #[test]
    fn test_kvac_2to3_reissue_bulletproof51_vs_aos51_both_curves() {
        test_2to3_value_reissue_compact_vs_aos_for_group::<Secp256k1Group>(
            0xC510_0001,
            688,
            820,
            6579,
        );
        #[cfg(feature = "p521")]
        test_2to3_value_reissue_compact_vs_aos_for_group::<P521Group>(
            0xC510_0002,
            1402,
            1670,
            13515,
        );
    }
}
