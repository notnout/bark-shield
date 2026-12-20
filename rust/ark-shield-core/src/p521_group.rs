//! Exact NIST P-521 (`secp521r1`, FIPS 186-4 / SEC 2) implementation of [`PrimeGroup`].
//!
//! - Base field prime: `p = 2^521 - 1` (exact Mersenne prime! Fast exact reduction `lo + hi`).
//! - Curve equation: `y^2 = x^3 - 3x + b (mod p)` (`a = -3`).
//! - Prime group order `n` (521-bit) and official FIPS 186-4 generator `(G_x, G_y)`.
//!
//! **Side-channel disclaimer (NOT constant-time):** This pure-Rust reference P-521 field, scalar,
//! and Jacobian point arithmetic is **variable-time** (not side-channel hardened). Production
//! deployments MUST use an audited constant-time backend (or `libsecp256k1` on `secp256k1`) for
//! all secret-key and prover blinding operations!
//!
//! Usable **immediately off-chain** for `WS-Ark` CMZ14 KVAC credentials, range proofs,
//! Anonymous Anti-DoS Tickets, and P-521 Schnorr receipts/adaptors without waiting for any
//! Bitcoin soft fork!

use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use crate::secp_group::{ct_select_limbs, framed_xof_sha256, tagged_hash, zeroize_bytes_volatile};
use rand::RngCore;
use zeroize::Zeroize;

/// 9 little-endian 64-bit limbs (576 bits capacity, holding 521-bit values with top limb `< 512`).
type U576 = [u64; 9];

/// `p = 2^521 - 1`: limbs `0..8` are `u64::MAX`, limb `8` is `0x1FF` (9 bits).
const P521_P: U576 = [
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    0x01FF,
];

/// Official FIPS 186-4 / SEC 2 `P-521` curve parameter `b` (66 bytes big-endian):
/// `0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00`
const P521_B_BE: [u8; 66] = [
    0x00, 0x51, 0x95, 0x3E, 0xB9, 0x61, 0x8E, 0x1C, 0x9A, 0x1F, 0x92, 0x9A, 0x21, 0xA0, 0xB6, 0x85,
    0x40, 0xEE, 0xA2, 0xDA, 0x72, 0x5B, 0x99, 0xB3, 0x15, 0xF3, 0xB8, 0xB4, 0x89, 0x91, 0x8E, 0xF1,
    0x09, 0xE1, 0x56, 0x19, 0x39, 0x51, 0xEC, 0x7E, 0x93, 0x7B, 0x16, 0x52, 0xC0, 0xBD, 0x3B, 0xB1,
    0xBF, 0x07, 0x35, 0x73, 0xDF, 0x88, 0x3D, 0x2C, 0x34, 0xF1, 0xEF, 0x45, 0x1F, 0xD4, 0x6B, 0x50,
    0x3F, 0x00,
];

/// Official FIPS 186-4 / SEC 2 `P-521` generator `G_x` (66 bytes big-endian):
/// `00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66`
const P521_GX_BE: [u8; 66] = [
    0x00, 0xC6, 0x85, 0x8E, 0x06, 0xB7, 0x04, 0x04, 0xE9, 0xCD, 0x9E, 0x3E, 0xCB, 0x66, 0x23, 0x95,
    0xB4, 0x42, 0x9C, 0x64, 0x81, 0x39, 0x05, 0x3F, 0xB5, 0x21, 0xF8, 0x28, 0xAF, 0x60, 0x6B, 0x4D,
    0x3D, 0xBA, 0xA1, 0x4B, 0x5E, 0x77, 0xEF, 0xE7, 0x59, 0x28, 0xFE, 0x1D, 0xC1, 0x27, 0xA2, 0xFF,
    0xA8, 0xDE, 0x33, 0x48, 0xB3, 0xC1, 0x85, 0x6A, 0x42, 0x9B, 0xF9, 0x7E, 0x7E, 0x31, 0xC2, 0xE5,
    0xBD, 0x66,
];

/// Official FIPS 186-4 / SEC 2 `P-521` generator `G_y` (66 bytes big-endian):
/// `011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650`
const P521_GY_BE: [u8; 66] = [
    0x01, 0x18, 0x39, 0x29, 0x6A, 0x78, 0x9A, 0x3B, 0xC0, 0x04, 0x5C, 0x8A, 0x5F, 0xB4, 0x2C, 0x7D,
    0x1B, 0xD9, 0x98, 0xF5, 0x44, 0x49, 0x57, 0x9B, 0x44, 0x68, 0x17, 0xAF, 0xBD, 0x17, 0x27, 0x3E,
    0x66, 0x2C, 0x97, 0xEE, 0x72, 0x99, 0x5E, 0xF4, 0x26, 0x40, 0xC5, 0x50, 0xB9, 0x01, 0x3F, 0xAD,
    0x07, 0x61, 0x35, 0x3C, 0x70, 0x86, 0xA2, 0x72, 0xC2, 0x40, 0x88, 0xBE, 0x94, 0x76, 0x9F, 0xD1,
    0x66, 0x50,
];

/// Official FIPS 186-4 / SEC 2 `P-521` prime group order `n` (66 bytes big-endian):
/// `01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409`
pub const P521_N_BE: [u8; 66] = [
    0x01, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xFF, 0xFA, 0x51, 0x86, 0x87, 0x83, 0xBF, 0x2F, 0x96, 0x6B, 0x7F, 0xCC, 0x01, 0x48, 0xF7, 0x09,
    0xA5, 0xD0, 0x3B, 0xB5, 0xC9, 0xB8, 0x89, 0x9C, 0x47, 0xAE, 0xBB, 0x6F, 0xB7, 0x1E, 0x91, 0x38,
    0x64, 0x09,
];

const fn u576_from_be66(b: &[u8; 66]) -> U576 {
    let mut out = [0u64; 9];
    // 66 bytes = 2 top bytes (limb 8) + 8 * 8 bytes (limbs 7..0)
    out[8] = ((b[0] as u64) << 8) | (b[1] as u64);
    let mut i = 0;
    while i < 8 {
        let off = 2 + (7 - i) * 8;
        out[i] = ((b[off] as u64) << 56)
            | ((b[off + 1] as u64) << 48)
            | ((b[off + 2] as u64) << 40)
            | ((b[off + 3] as u64) << 32)
            | ((b[off + 4] as u64) << 24)
            | ((b[off + 5] as u64) << 16)
            | ((b[off + 6] as u64) << 8)
            | (b[off + 7] as u64);
        i += 1;
    }
    out
}

fn u576_to_be66(a: &U576) -> [u8; 66] {
    let mut out = [0u8; 66];
    out[0] = (a[8] >> 8) as u8;
    out[1] = (a[8] & 0xFF) as u8;
    for i in 0..8 {
        let off = 2 + (7 - i) * 8;
        out[off..off + 8].copy_from_slice(&a[i].to_be_bytes());
    }
    out
}

const P521_N: U576 = u576_from_be66(&P521_N_BE);
const P521_B: Fp521 = Fp521(u576_from_be66(&P521_B_BE));
const P521_GX: Fp521 = Fp521(u576_from_be66(&P521_GX_BE));
const P521_GY: Fp521 = Fp521(u576_from_be66(&P521_GY_BE));

#[inline]
fn cmp_u576(a: &U576, b: &U576) -> core::cmp::Ordering {
    for i in (0..9).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    core::cmp::Ordering::Equal
}

#[inline]
fn add_u576(a: &U576, b: &U576) -> (U576, bool) {
    let mut out = [0u64; 9];
    let mut carry = 0u128;
    for i in 0..9 {
        let s = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = s as u64;
        carry = s >> 64;
    }
    (out, carry != 0)
}

#[inline]
fn sub_u576(a: &U576, b: &U576) -> (U576, bool) {
    let mut out = [0u64; 9];
    let mut borrow = 0u128;
    for i in 0..9 {
        let ai = a[i] as u128;
        let bi = (b[i] as u128) + borrow;
        if ai >= bi {
            out[i] = (ai - bi) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + ai - bi) as u64;
            borrow = 1;
        }
    }
    (out, borrow != 0)
}

fn mul_u576_wide(a: &U576, b: &U576) -> [u64; 18] {
    let mut t = [0u64; 18];
    for i in 0..9 {
        let mut carry = 0u128;
        for j in 0..9 {
            let prod = (a[i] as u128) * (b[j] as u128) + (t[i + j] as u128) + carry;
            t[i + j] = prod as u64;
            carry = prod >> 64;
        }
        t[i + 9] = carry as u64;
    }
    t
}

/// Exact Mersenne reduction mod `p = 2^521 - 1`!
/// Since `2^521 ≡ 1 (mod p)`, split 1042-bit product into `lo = t mod 2^521` and `hi = t >> 521`
/// and sum `lo + hi` (plus at most one final fold)!
#[inline]
fn reduce_mersenne_p521(wide: &[u64; 18]) -> U576 {
    // lo: bits 0..521 (limbs 0..8 plus low 9 bits of limb 8)
    let mut lo = [0u64; 9];
    lo[..8].copy_from_slice(&wide[..8]);
    lo[8] = wide[8] & 0x01FF;

    // hi: bits 521..1042 -> shift right by 521 = 8*64 + 9 bits!
    let mut hi = [0u64; 9];
    for i in 0..9 {
        let low_part = wide[i + 8] >> 9;
        let high_part = if i + 9 < 18 { wide[i + 9] << 55 } else { 0 };
        hi[i] = low_part | high_part;
    }
    // Note: top bit of 1042-bit product is at bit 1041 -> shifted by 521 is bit 520 (fits in 521 bits!)
    let (mut sum, _) = add_u576(&lo, &hi);
    // Carry above bit 521 folds back into bit 0
    let carry_hi = sum[8] >> 9;
    sum[8] &= 0x01FF;
    if carry_hi != 0 {
        let mut c_arr = [0u64; 9];
        c_arr[0] = carry_hi;
        let (s2, _) = add_u576(&sum, &c_arr);
        sum = s2;
        let carry2 = sum[8] >> 9;
        sum[8] &= 0x01FF;
        if carry2 != 0 {
            c_arr[0] = carry2;
            sum = add_u576(&sum, &c_arr).0;
        }
    }
    if cmp_u576(&sum, &P521_P) != core::cmp::Ordering::Less {
        sum = sub_u576(&sum, &P521_P).0;
    }
    sum
}

/// Exact reduction of 1152-bit product mod `P521_N`.
fn reduce_u1152_mod_n(wide: &[u64; 18]) -> U576 {
    // Only top bits up to 1042 can be nonzero for 521-bit operands
    let mut rem = [0u64; 9];
    for bit_idx in (0..1048).rev() {
        let bit = (wide[bit_idx / 64] >> (bit_idx % 64)) & 1;
        let top_carry = rem[8] >> 63;
        for i in (1..9).rev() {
            rem[i] = (rem[i] << 1) | (rem[i - 1] >> 63);
        }
        rem[0] = (rem[0] << 1) | bit;
        if top_carry != 0 || cmp_u576(&rem, &P521_N) != core::cmp::Ordering::Less {
            rem = sub_u576(&rem, &P521_N).0;
        }
    }
    rem
}

// ============================================================================
// Base field Fp521 (mod 2^521 - 1)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fp521(pub U576);

impl Fp521 {
    pub const ZERO: Self = Self([0; 9]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0, 0]);

    pub fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0, 0, 0, 0, 0, 0])
    }

    pub fn from_be66_strict(b: &[u8; 66]) -> Option<Self> {
        let l = u576_from_be66(b);
        if cmp_u576(&l, &P521_P) == core::cmp::Ordering::Less {
            Some(Self(l))
        } else {
            None
        }
    }

    pub fn to_be66(self) -> [u8; 66] {
        u576_to_be66(&self.0)
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.0 == [0; 9]
    }

    #[inline]
    pub fn is_even(self) -> bool {
        (self.0[0] & 1) == 0
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        let (mut s, _) = add_u576(&self.0, &rhs.0);
        if cmp_u576(&s, &P521_P) != core::cmp::Ordering::Less {
            s = sub_u576(&s, &P521_P).0;
        }
        Self(s)
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        let (mut d, borrow) = sub_u576(&self.0, &rhs.0);
        if borrow {
            d = add_u576(&d, &P521_P).0;
        }
        Self(d)
    }

    #[inline]
    pub fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            Self(sub_u576(&P521_P, &self.0).0)
        }
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        Self(reduce_mersenne_p521(&mul_u576_wide(&self.0, &rhs.0)))
    }

    #[inline]
    pub fn square(self) -> Self {
        self.mul(self)
    }

    /// Square root in `Fp521`: since `p = 2^521 - 1 ≡ 3 (mod 4)`, `(p + 1) / 4 = 2^519`,
    /// so `sqrt(x) = x^(2^519)` — literally **519 squarings** (zero extra multiplications!!)!
    pub fn sqrt(self) -> Option<Self> {
        let mut y = self;
        for _ in 0..519 {
            y = y.square();
        }
        if y.square() == self {
            Some(y)
        } else {
            None
        }
    }

    /// Inversion in `Fp521`: `x^(p - 2) = x^(2^521 - 3)` (binary exponentiation over `p - 2`).
    pub fn inv(self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        // p - 2 = 2^521 - 3: bit 1 is 0, bits 0 and 2..520 are 1!
        let mut res = Self::ONE;
        let mut base = self;
        for bit in 0..521 {
            if bit != 1 {
                res = res.mul(base);
            }
            base = base.square();
        }
        Some(res)
    }
}

// ============================================================================
// Scalar field Z / P521_N Z
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct P521Scalar(pub U576);

impl Zeroize for P521Scalar {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl P521Scalar {
    fn from_be66_mod(b: &[u8; 66]) -> Self {
        let mut l = u576_from_be66(b);
        l[8] &= 0x01FF;
        while cmp_u576(&l, &P521_N) != core::cmp::Ordering::Less {
            l = sub_u576(&l, &P521_N).0;
        }
        Self(l)
    }

    /// Full 66-byte (528-bit) wide reduction `int_be(b) mod P521_N`.
    /// Mirrors `ArkPrivacyLean.WideScalarBias.curve_wide_draw_tv_bounds`:
    /// exact total variation distance `∈ (2^-263, 2^-262)` without discarding the top 7 bits.
    pub fn from_be66_wide_mod(b: &[u8; 66]) -> Self {
        let low = u576_from_be66(b);
        let mut wide = [0u64; 18];
        wide[..9].copy_from_slice(&low);
        Self(reduce_u1152_mod_n(&wide))
    }

    /// Length-prefixed, output-length-bound 66-byte XOF hash-to-scalar
    /// (`ArkPrivacyLean.TranscriptFraming.query` + `WideScalarBias.curve_wide_draw_tv_bounds`).
    pub fn hash_to_scalar_framed(label: &str, parts: &[&[u8]]) -> Self {
        let bytes = framed_xof_sha256("BarkShield/v1", 66, label, parts);
        let arr: [u8; 66] = bytes.try_into().expect("framed_xof_sha256 returned 66 bytes");
        Self::from_be66_wide_mod(&arr)
    }
}

impl PrimeScalar for P521Scalar {
    const ZERO: Self = Self([0; 9]);
    const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0, 0]);
    const BYTE_LEN: usize = 66;

    fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0, 0, 0, 0, 0, 0])
    }

    fn random<R: RngCore>(rng: &mut R) -> Self {
        let mut buf = [0u8; 66];
        loop {
            rng.fill_bytes(&mut buf);
            buf[0] &= 0x01; // 521 bits
            let l = u576_from_be66(&buf);
            if cmp_u576(&l, &P521_N) == core::cmp::Ordering::Less && l != [0; 9] {
                zeroize_bytes_volatile(&mut buf);
                return Self(l);
            }
            zeroize_bytes_volatile(&mut buf);
        }
    }

    /// Expand 512+ bits via SHA-256 domain-separated XOF into uniform `P521Scalar`.
    fn hash_to_scalar(tag: &str, parts: &[&[u8]]) -> Self {
        let mut b0 = Vec::with_capacity(parts.len() + 1);
        b0.push(&[0u8][..]);
        b0.extend_from_slice(parts);
        let h0 = tagged_hash(tag, &b0);

        let mut b1 = Vec::with_capacity(parts.len() + 1);
        b1.push(&[1u8][..]);
        b1.extend_from_slice(parts);
        let h1 = tagged_hash(tag, &b1);

        let mut b2 = Vec::with_capacity(parts.len() + 1);
        b2.push(&[2u8][..]);
        b2.extend_from_slice(parts);
        let h2 = tagged_hash(tag, &b2);

        let mut buf = [0u8; 66];
        buf[0] = h2[0] & 0x01;
        buf[1] = h2[1];
        buf[2..34].copy_from_slice(&h0);
        buf[34..66].copy_from_slice(&h1);
        Self::from_be66_mod(&buf)
    }

    fn hash_to_scalar_framed(tag: &str, parts: &[&[u8]]) -> Self {
        Self::hash_to_scalar_framed(tag, parts)
    }

    fn is_zero(self) -> bool {
        self.0 == [0; 9]
    }

    fn add(self, rhs: Self) -> Self {
        let (mut s, carry) = add_u576(&self.0, &rhs.0);
        if carry || cmp_u576(&s, &P521_N) != core::cmp::Ordering::Less {
            s = sub_u576(&s, &P521_N).0;
        }
        Self(s)
    }

    fn sub(self, rhs: Self) -> Self {
        let (mut d, borrow) = sub_u576(&self.0, &rhs.0);
        if borrow {
            d = add_u576(&d, &P521_N).0;
        }
        Self(d)
    }

    fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            Self(sub_u576(&P521_N, &self.0).0)
        }
    }

    fn mul(self, rhs: Self) -> Self {
        Self(reduce_u1152_mod_n(&mul_u576_wide(&self.0, &rhs.0)))
    }

    fn inv(self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        // Fermat `a^(n - 2) mod n`
        let n_minus_2 = sub_u576(&P521_N, &[2, 0, 0, 0, 0, 0, 0, 0, 0]).0;
        let mut res = Self::ONE;
        let mut base = self;
        for limb in &n_minus_2 {
            for bit in 0..64 {
                if (limb >> bit) & 1 == 1 {
                    res = res.mul(base);
                }
                base = base.mul(base);
            }
        }
        Some(res)
    }

    fn to_be_bytes_vec(self) -> Vec<u8> {
        u576_to_be66(&self.0).to_vec()
    }

    fn from_be_bytes_strict_slice(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 66 {
            return None;
        }
        let arr: [u8; 66] = bytes.try_into().ok()?;
        let l = u576_from_be66(&arr);
        if cmp_u576(&l, &P521_N) == core::cmp::Ordering::Less {
            Some(Self(l))
        } else {
            None
        }
    }
}

// ============================================================================
// NIST P-521 Elliptic Curve Point (y^2 = x^3 - 3x + b over Fp521) in Jacobian coords
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub struct P521Point {
    x: Fp521,
    y: Fp521,
    z: Fp521,
}

impl PartialEq for P521Point {
    fn eq(&self, other: &Self) -> bool {
        match (self.to_affine(), other.to_affine()) {
            (None, None) => true,
            (Some((x1, y1)), Some((x2, y2))) => x1 == x2 && y1 == y2,
            _ => false,
        }
    }
}

impl Eq for P521Point {}

impl P521Point {
    pub fn to_affine(self) -> Option<(Fp521, Fp521)> {
        if self.z.is_zero() {
            return None;
        }
        let z_inv = self.z.inv()?;
        let z_inv2 = z_inv.square();
        let z_inv3 = z_inv2.mul(z_inv);
        Some((self.x.mul(z_inv2), self.y.mul(z_inv3)))
    }

    /// Standard `a = -3` Jacobian doubling formula:
    /// `delta = Z1^2`, `gamma = Y1^2`, `beta = X1*gamma`,
    /// `alpha = 3*(X1 - delta)*(X1 + delta)`,
    /// `X3 = alpha^2 - 8*beta`, `Z3 = (Y1 + Z1)^2 - gamma - delta`,
    /// `Y3 = alpha*(4*beta - X3) - 8*gamma^2`.
    pub fn double(self) -> Self {
        if self.is_identity() || self.y.is_zero() {
            return Self::IDENTITY;
        }
        let delta = self.z.square();
        let gamma = self.y.square();
        let beta = self.x.mul(gamma);
        let t1 = self.x.sub(delta).mul(self.x.add(delta));
        let alpha = t1.add(t1).add(t1);
        let beta2 = beta.add(beta);
        let beta4 = beta2.add(beta2);
        let beta8 = beta4.add(beta4);
        let x3 = alpha.square().sub(beta8);
        let z3 = self.y.add(self.z).square().sub(gamma).sub(delta);
        let g2 = gamma.square();
        let g2_2 = g2.add(g2);
        let g2_4 = g2_2.add(g2_2);
        let g2_8 = g2_4.add(g2_4);
        let y3 = alpha.mul(beta4.sub(x3)).sub(g2_8);
        Self { x: x3, y: y3, z: z3 }
    }

    /// Branch-reduced point selection: returns `a` if `pick_a` is true, else `b`
    /// (reference implementation over variable-time P-521 field arithmetic; not hardware-audited CT).
    #[inline]
    pub fn ct_select(a: Self, b: Self, pick_a: bool) -> Self {
        Self {
            x: Fp521(ct_select_limbs(a.x.0, b.x.0, pick_a)),
            y: Fp521(ct_select_limbs(a.y.0, b.y.0, pick_a)),
            z: Fp521(ct_select_limbs(a.z.0, b.z.0, pick_a)),
        }
    }

    pub fn lift_x_even(x_bytes: &[u8; 66]) -> Option<Self> {
        let x = Fp521::from_be66_strict(x_bytes)?;
        let three_x = x.add(x).add(x);
        let rhs = x.square().mul(x).sub(three_x).add(P521_B);
        let mut y = rhs.sqrt()?;
        if !y.is_even() {
            y = y.neg();
        }
        Some(Self { x, y, z: Fp521::ONE })
    }

    /// Packed 66-byte full-point encoding `[y000000x][...]` (`Roasbeef/libp521` pattern,
    /// mirroring `ArkPrivacyLean.WideScalarBias.pack66`):
    /// bit 527 (MSB of byte 0) stores `y` oddness parity, bits 521–526 are `0`, and
    /// bits 0–520 store canonical `x < 2^521 - 1`. Returns `None` for the identity point.
    ///
    /// Eliminates x-only keys and parity accumulators (`g, h, b`) at zero byte overhead.
    pub fn to_packed66(self) -> Option<[u8; 66]> {
        let (x, y) = self.to_affine()?;
        let mut out = x.to_be66();
        debug_assert_eq!(out[0] & 0xFE, 0, "canonical Fp521 x has bits 521..527 clear");
        if !y.is_even() {
            out[0] |= 0x80;
        }
        Some(out)
    }

    /// Strict canonical decoder for packed 66-byte P-521 points `[y000000x][...]`
    /// (mirroring `ArkPrivacyLean.WideScalarBias.unpack66` & `p521_unpack66_rejects_reserved_bits`):
    /// clears ONLY bit 527 (`y`-parity) and enforces `x < P521_P = 2^521 - 1`, automatically
    /// rejecting ANY nonzero reserved bit in bits 521–526 (`bytes[0] & 0x7E != 0`).
    pub fn from_packed66_strict(bytes: &[u8; 66]) -> Option<Self> {
        let y_is_odd = (bytes[0] & 0x80) != 0;
        let mut x_bytes = *bytes;
        x_bytes[0] &= 0x7F; // keep reserved bits 521..526 intact so nonzero values fail `x < P521_P`
        let mut p = Self::lift_x_even(&x_bytes)?;
        if y_is_odd {
            p = p.neg();
        }
        Some(p)
    }
}

impl CurvePoint<P521Scalar> for P521Point {
    const IDENTITY: Self = Self {
        x: Fp521::ZERO,
        y: Fp521::ONE,
        z: Fp521::ZERO,
    };
    const GENERATOR: Self = Self {
        x: P521_GX,
        y: P521_GY,
        z: Fp521::ONE,
    };
    const COMPRESSED_LEN: usize = 67;

    fn is_identity(self) -> bool {
        self.z.is_zero()
    }

    fn neg(self) -> Self {
        if self.is_identity() {
            Self::IDENTITY
        } else {
            Self {
                x: self.x,
                y: self.y.neg(),
                z: self.z,
            }
        }
    }

    fn add(self, rhs: Self) -> Self {
        if self.is_identity() {
            return rhs;
        }
        if rhs.is_identity() {
            return self;
        }
        let z1z1 = self.z.square();
        let z2z2 = rhs.z.square();
        let u1 = self.x.mul(z2z2);
        let u2 = rhs.x.mul(z1z1);
        let s1 = self.y.mul(rhs.z).mul(z2z2);
        let s2 = rhs.y.mul(self.z).mul(z1z1);
        if u1 == u2 {
            if s1 == s2 {
                return self.double();
            } else {
                return Self::IDENTITY;
            }
        }
        let h = u2.sub(u1);
        let r = s2.sub(s1);
        let hh = h.square();
        let hhh = hh.mul(h);
        let u1hh = u1.mul(hh);
        let x3 = r.square().sub(hhh).sub(u1hh.add(u1hh));
        let y3 = r.mul(u1hh.sub(x3)).sub(s1.mul(hhh));
        let z3 = self.z.mul(rhs.z).mul(h);
        Self { x: x3, y: y3, z: z3 }
    }

    fn sub(self, rhs: Self) -> Self {
        self.add(rhs.neg())
    }

    fn ct_select(a: Self, b: Self, pick_a: bool) -> Self {
        P521Point::ct_select(a, b, pick_a)
    }

    fn smul(self, s: P521Scalar) -> Self {
        #[inline]
        fn ct_lookup_16(table: &[P521Point; 16], nib: usize) -> P521Point {
            let mut out = table[0];
            for i in 1..16 {
                out = P521Point::ct_select(table[i], out, i == nib);
            }
            out
        }
        if self.is_identity() {
            return Self::IDENTITY;
        }
        let mut table = [Self::IDENTITY; 16];
        table[0] = self; // dummy non-identity entry used when nib == 0
        table[1] = self;
        for i in 2..16 {
            table[i] = table[i - 1].add(self);
        }
        let mut acc = self;
        let mut started = false;
        let mut bytes = u576_to_be66(&s.0);
        for &byte in &bytes {
            acc = acc.double().double().double().double();
            let hi = (byte >> 4) as usize;
            let sel_hi = ct_lookup_16(&table, hi);
            let sum_hi = acc.add(sel_hi);
            let next_hi = P521Point::ct_select(sum_hi, sel_hi, started);
            let hi_nz = hi != 0;
            acc = P521Point::ct_select(next_hi, acc, hi_nz);
            started |= hi_nz;

            acc = acc.double().double().double().double();
            let lo = (byte & 0x0f) as usize;
            let sel_lo = ct_lookup_16(&table, lo);
            let sum_lo = acc.add(sel_lo);
            let next_lo = P521Point::ct_select(sum_lo, sel_lo, started);
            let lo_nz = lo != 0;
            acc = P521Point::ct_select(next_lo, acc, lo_nz);
            started |= lo_nz;
        }
        zeroize_bytes_volatile(&mut bytes);
        P521Point::ct_select(acc, Self::IDENTITY, started)
    }

    fn to_compressed_vec(self) -> Vec<u8> {
        let mut out = vec![0u8; 67];
        if let Some((x, y)) = self.to_affine() {
            out[0] = if y.is_even() { 0x02 } else { 0x03 };
            out[1..67].copy_from_slice(&x.to_be66());
        }
        out
    }

    fn from_compressed_slice(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 67 {
            return None;
        }
        if bytes.iter().all(|&b| b == 0) {
            return Some(Self::IDENTITY);
        }
        let want_even = match bytes[0] {
            0x02 => true,
            0x03 => false,
            _ => return None,
        };
        let x_bytes: [u8; 66] = bytes[1..67].try_into().ok()?;
        let mut p = Self::lift_x_even(&x_bytes)?;
        if !want_even {
            p = p.neg();
        }
        Some(p)
    }

    fn hash_to_curve(domain: &str, msg: &[u8]) -> Self {
        for counter in 0u32..u32::MAX {
            let ctr = counter.to_be_bytes();
            let h0 = tagged_hash(domain, &[b"0", msg, &ctr]);
            let h1 = tagged_hash(domain, &[b"1", msg, &ctr]);
            let h2 = tagged_hash(domain, &[b"2", msg, &ctr]);
            let mut x_bytes = [0u8; 66];
            x_bytes[0] = h2[0] & 0x01;
            x_bytes[1] = h2[1];
            x_bytes[2..34].copy_from_slice(&h0);
            x_bytes[34..66].copy_from_slice(&h1);
            if let Some(p) = Self::lift_x_even(&x_bytes) {
                if !p.is_identity() {
                    return p;
                }
            }
        }
        unreachable!("hash_to_curve on P-521 succeeds with overwhelming probability")
    }

    fn to_xonly_parity(self) -> Option<(Vec<u8>, bool)> {
        let (x, y) = self.to_affine()?;
        Some((x.to_be66().to_vec(), y.is_even()))
    }
}

/// NIST P-521 (`secp521r1`) `PrimeGroup` marker type.
#[derive(Clone, Copy, Debug)]
pub struct P521Group;

impl PrimeGroup for P521Group {
    const NAME: &'static str = "NIST-P521";
    type Scalar = P521Scalar;
    type Point = P521Point;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn p521_fips186_4_generator_on_curve_and_exact_order() {
        // 1. Check G is on y^2 = x^3 - 3x + b (mod 2^521 - 1)
        let lhs = P521_GY.square();
        let three_x = P521_GX.add(P521_GX).add(P521_GX);
        let rhs = P521_GX.square().mul(P521_GX).sub(three_x).add(P521_B);
        assert_eq!(lhs, rhs, "FIPS 186-4 P-521 generator must satisfy curve equation!");

        // 2. Check (n - 1) * G == -G  <=>  n * G == O (521-bit cryptographic self-check!)
        let n_minus_1 = P521Scalar(sub_u576(&P521_N, &[1, 0, 0, 0, 0, 0, 0, 0, 0]).0);
        assert_eq!(
            P521Point::GENERATOR.smul(n_minus_1),
            P521Point::GENERATOR.neg(),
            "(n - 1)*G must equal -G for exact FIPS 186-4 P-521 order!"
        );
        // 3. Check compression / decompression roundtrip
        let p7 = P521Point::GENERATOR.smul(P521Scalar::from_u64(7));
        let enc = p7.to_compressed_vec();
        assert_eq!(P521Point::from_compressed_slice(&enc), Some(p7));
    }
}
