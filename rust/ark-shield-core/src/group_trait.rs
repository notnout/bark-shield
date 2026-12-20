//! Crypto-agile `PrimeGroup` trait mirroring `ArkPrivacyLean.Group.PrimeGroup`.
//!
//! Enables CMZ14 KVAC, Pedersen commitments, 51-bit range proofs, anonymous Anti-DoS tickets,
//! and Schnorr adaptor PTLCs to compile and run identically over:
//!   - `Secp256k1Group` (Bitcoin mainnet `bark` today), and
//!   - `P521Group` (NIST P-521 drop-in larger-curve backend, usable off-chain immediately).

use core::fmt::Debug;
use rand::RngCore;
use zeroize::Zeroize;

/// Scalar element of `Z / q Z` for a prime-order group with `q > MAX_ROUND_ITEMS * 2^51`.
pub trait PrimeScalar: Copy + Clone + Debug + PartialEq + Eq + Zeroize + Sized {
    const ZERO: Self;
    const ONE: Self;
    const BYTE_LEN: usize;

    fn from_u64(v: u64) -> Self;
    fn random<R: RngCore>(rng: &mut R) -> Self;
    fn hash_to_scalar(tag: &str, parts: &[&[u8]]) -> Self;
    /// Length-prefixed, output-length-bound XOF hash-to-scalar (defaults to `hash_to_scalar`;
    /// overridden on `P521Scalar` to use 66-byte `framed_xof_sha256("BarkShield/v1", 66, ...)`).
    fn hash_to_scalar_framed(tag: &str, parts: &[&[u8]]) -> Self {
        Self::hash_to_scalar(tag, parts)
    }
    fn is_zero(self) -> bool;
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn square(self) -> Self {
        self.mul(self)
    }
    fn pow_u64(self, mut e: u64) -> Self {
        let mut res = Self::ONE;
        let mut base = self;
        while e > 0 {
            if (e & 1) == 1 {
                res = res.mul(base);
            }
            e >>= 1;
            if e > 0 {
                base = base.square();
            }
        }
        res
    }
    fn inv(self) -> Option<Self>;
    fn to_be_bytes_vec(self) -> Vec<u8>;
    fn from_be_bytes_strict_slice(bytes: &[u8]) -> Option<Self>;
}

/// Curve point in an additive prime-order cyclic group `G`.
pub trait CurvePoint<S: PrimeScalar>: Copy + Clone + Debug + PartialEq + Eq + Sized {
    const IDENTITY: Self;
    const GENERATOR: Self;
    const COMPRESSED_LEN: usize;

    fn is_identity(self) -> bool;
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    /// Branch-reduced point selection: returns `a` if `pick_a` is true, else `b`.
    /// Note: pure-Rust reference implementations (`secp_group`, `p521_group`) use variable-time
    /// field/scalar arithmetic; production `bark` must use `libsecp256k1` for secret operations.
    fn ct_select(a: Self, b: Self, pick_a: bool) -> Self;
    fn smul(self, s: S) -> Self;
    /// Multi-scalar multiplication `sum_i scalars[i] * points[i]`.
    /// Uses 4-bit Pippenger bucket accumulation for `n >= 8` and direct `smul` for smaller inputs.
    fn msm(points: &[Self], scalars: &[S]) -> Self {
        assert_eq!(
            points.len(),
            scalars.len(),
            "CurvePoint::msm: points and scalars length mismatch"
        );
        let n = points.len();
        if n == 0 {
            return Self::IDENTITY;
        }
        if n < 8 {
            let mut acc = Self::IDENTITY;
            for i in 0..n {
                acc = acc.add(points[i].smul(scalars[i]));
            }
            return acc;
        }
        let byte_len = S::BYTE_LEN;
        let mut scalar_bytes = Vec::with_capacity(n * byte_len);
        for s in scalars {
            scalar_bytes.extend_from_slice(&s.to_be_bytes_vec());
        }
        let mut acc = Self::IDENTITY;
        for byte_idx in 0..byte_len {
            for shift in [4u8, 0u8] {
                if !acc.is_identity() {
                    acc = acc.add(acc);
                    acc = acc.add(acc);
                    acc = acc.add(acc);
                    acc = acc.add(acc);
                }
                let mut buckets = [Self::IDENTITY; 15];
                for i in 0..n {
                    let nib = ((scalar_bytes[i * byte_len + byte_idx] >> shift) & 0x0F) as usize;
                    if nib != 0 {
                        buckets[nib - 1] = buckets[nib - 1].add(points[i]);
                    }
                }
                let mut running = Self::IDENTITY;
                let mut window_sum = Self::IDENTITY;
                for b in buckets.iter().rev() {
                    running = running.add(*b);
                    window_sum = window_sum.add(running);
                }
                acc = acc.add(window_sum);
            }
        }
        acc
    }
    fn to_compressed_vec(self) -> Vec<u8>;
    fn from_compressed_slice(bytes: &[u8]) -> Option<Self>;
    fn hash_to_curve(domain: &str, msg: &[u8]) -> Self;
    /// Returns `(x_bytes_be, has_even_y)` for BIP-340-style parity normalization.
    fn to_xonly_parity(self) -> Option<(Vec<u8>, bool)>;
}

/// Unified prime-order cyclic group interface (`Secp256k1Group`, `P521Group`, ...).
pub trait PrimeGroup: Copy + Clone + Debug + 'static {
    const NAME: &'static str;
    type Scalar: PrimeScalar;
    type Point: CurvePoint<Self::Scalar>;
}
