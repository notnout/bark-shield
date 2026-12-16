//! Exact `secp256k1` field `Fp`, scalar field `Scalar = Z / n Z`, and elliptic curve `Point`
//! with BIP-340 tagged hashing, NUMS hash-to-curve generators, and exact interoperability with
//! `bitcoin::secp256k1` (`libsecp256k1`).
//!
//! **Side-channel disclaimer (NOT constant-time):** This pure-Rust reference field, scalar, and
//! Jacobian point implementation is **variable-time** (field/scalar reductions and Jacobian
//! special-case checks contain data-dependent branches). Production `bark` deployments MUST use
//! `libsecp256k1` (or an audited constant-time implementation) for ALL secret-key, nonce, and
//! blinding-factor operations!
//!
//! Mirrors `ArkPrivacyLean.Group` (`SECP_P`, `SECP_N`, `VALUE_BOUND`, `CyclicGroup`).

use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use bitcoin::hashes::{sha256, Hash, HashEngine};
use bitcoin::secp256k1::{PublicKey, SecretKey, XOnlyPublicKey};
use rand::RngCore;
use zeroize::Zeroize;

/// Exact `secp256k1` base field prime `p = 2^256 - 2^32 - 977` (little-endian 64-bit limbs).
pub const SECP_P_LIMBS: [u64; 4] = [
    0xFFFF_FFFE_FFFF_FC2F,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
];

/// Exact `secp256k1` group order `n` (little-endian 64-bit limbs).
pub const SECP_N_LIMBS: [u64; 4] = [
    0xBFD2_5E8C_D036_4141,
    0xBAAE_DCE6_AF48_A03B,
    0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_FFFF_FFFF,
];

/// `n - 2` (for Fermat inversion `a^(n-2) mod n`).
const SECP_N_MINUS_2: [u64; 4] = [
    0xBFD2_5E8C_D036_413F,
    0xBAAE_DCE6_AF48_A03B,
    0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_FFFF_FFFF,
];

/// `(p + 1) / 4` (for square root in `Fp`, since `p ≡ 3 (mod 4)`).
const SECP_P_PLUS_1_DIV_4: [u64; 4] = [
    0xFFFF_FFFF_BFFF_FF0C,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
    0x3FFF_FFFF_FFFF_FFFF,
];

/// `p - 2` (for Fermat inversion in `Fp`).
const SECP_P_MINUS_2: [u64; 4] = [
    0xFFFF_FFFE_FFFF_FC2D,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
];

/// Exact 51-bit value bound (`2^51 > 21_000_000 * 10^8`), matching `ArkPrivacyLean.Group.VALUE_BOUND`.
pub const VALUE_BITS: usize = 51;
pub const VALUE_BOUND: u64 = 1u64 << VALUE_BITS;
pub const MAX_BTC_SATS: u64 = 21_000_000 * 100_000_000;
pub const MAX_ROUND_ITEMS: usize = 4096;

/// Branch-reduced bitwise conditional selection over fixed-size `u64` limb arrays:
/// returns `a` if `pick_a` is true, else `b`.
/// Note: this reference helper operates alongside variable-time pure-Rust field/scalar arithmetic
/// and does NOT provide audited hardware constant-time guarantees; production `bark` MUST use
/// `libsecp256k1` for secret-key operations.
#[inline(never)]
pub(crate) fn ct_select_limbs<const N: usize>(a: [u64; N], b: [u64; N], pick_a: bool) -> [u64; N] {
    let choice = core::hint::black_box(pick_a as u64);
    let mask = core::hint::black_box(0u64.wrapping_sub(choice));
    let inv_mask = core::hint::black_box(!mask);
    let mut out = [0u64; N];
    for i in 0..N {
        out[i] = (a[i] & mask) | (b[i] & inv_mask);
    }
    out
}

/// Volatility-enforced stack zeroization via `write_volatile` + `SeqCst` compiler fence.
#[inline]
pub(crate) fn zeroize_bytes_volatile(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        // SAFETY: `b` is a valid, aligned, uniquely borrowed mutable reference to a `u8`.
        unsafe {
            core::ptr::write_volatile(b as *mut u8, 0u8);
        }
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Shared domain-indexed binary Merkle root computation (pads to power-of-two with `[0u8; 32]`),
/// passing `(tree_height: u8, parent_node_idx: u32, left, right)` to `parent` so internal nodes
/// cannot collide across levels or sibling positions!
#[cfg(feature = "pq-research")]
pub(crate) fn binary_merkle_root_indexed<F: Fn(u8, u32, &[u8; 32], &[u8; 32]) -> [u8; 32]>(
    leaves: &[[u8; 32]],
    parent: F,
) -> [u8; 32] {
    if leaves.is_empty() {
        return [0u8; 32];
    }
    let size = leaves.len().next_power_of_two();
    let mut level = leaves.to_vec();
    level.resize(size, [0u8; 32]);
    let mut height = 0u8;
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for (node_idx, pair) in level.chunks_exact(2).enumerate() {
            next.push(parent(height, node_idx as u32, &pair[0], &pair[1]));
        }
        level = next;
        height += 1;
    }
    level[0]
}

/// Shared domain-indexed binary Merkle authentication path computation for `idx`.
#[cfg(feature = "pq-research")]
pub(crate) fn binary_merkle_path_indexed<F: Fn(u8, u32, &[u8; 32], &[u8; 32]) -> [u8; 32]>(
    leaves: &[[u8; 32]],
    mut idx: usize,
    parent: F,
) -> Vec<[u8; 32]> {
    let size = leaves.len().next_power_of_two();
    let mut level = leaves.to_vec();
    level.resize(size, [0u8; 32]);
    let mut path = Vec::new();
    let mut height = 0u8;
    while level.len() > 1 {
        path.push(level[idx ^ 1]);
        let mut next = Vec::with_capacity(level.len() / 2);
        for (node_idx, pair) in level.chunks_exact(2).enumerate() {
            next.push(parent(height, node_idx as u32, &pair[0], &pair[1]));
        }
        level = next;
        idx >>= 1;
        height += 1;
    }
    path
}

/// BIP-340 tagged hash: `SHA256(SHA256(tag) || SHA256(tag) || msg)`.
pub fn tagged_hash(tag: &str, parts: &[&[u8]]) -> [u8; 32] {
    let tag_hash = sha256::Hash::hash(tag.as_bytes()).to_byte_array();
    let mut eng = sha256::Hash::engine();
    eng.input(&tag_hash);
    eng.input(&tag_hash);
    for p in parts {
        eng.input(p);
    }
    sha256::Hash::from_engine(eng).to_byte_array()
}

/// Canonical `U64_BE` length-prefixed, output-length-bound XOF over SHA-256,
/// mirroring `ArkPrivacyLean.TranscriptFraming.query` (`query_inj`, `domain_inj`):
///
///   `F(x) = U64_BE(|x|) || x`
///   `Q    = F(protocol_id) || F(label) || U64_BE(out_len) || F(x_1) || ... || F(x_m)`
///   `out  = concat_{ctr=0..} SHA256(U64_BE(ctr) || Q)[..out_len]`
///
/// Binding `U64_BE(out_len)` inside `Q` ensures distinct output lengths (e.g., 32 B vs 66 B
/// vs 98 B) map to strictly disjoint oracle addresses rather than sharing a stream prefix.
pub fn framed_xof_sha256(
    protocol_id: &str,
    out_len: usize,
    label: &str,
    parts: &[&[u8]],
) -> Vec<u8> {
    let mut q = Vec::new();
    let push_frame = |buf: &mut Vec<u8>, bytes: &[u8]| {
        buf.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
        buf.extend_from_slice(bytes);
    };
    push_frame(&mut q, protocol_id.as_bytes());
    push_frame(&mut q, label.as_bytes());
    q.extend_from_slice(&(out_len as u64).to_be_bytes());
    for p in parts {
        push_frame(&mut q, p);
    }
    let mut out = Vec::with_capacity(out_len);
    let mut ctr: u64 = 0;
    while out.len() < out_len {
        let mut eng = sha256::Hash::engine();
        eng.input(&ctr.to_be_bytes());
        eng.input(&q);
        let block = sha256::Hash::from_engine(eng).to_byte_array();
        let take = (out_len - out.len()).min(32);
        out.extend_from_slice(&block[..take]);
        ctr += 1;
    }
    out
}

// ============================================================================
// Low-level 256-bit unsigned limb helpers (little-endian [u64; 4])
// ============================================================================

#[inline]
fn cmp_u256(a: &[u64; 4], b: &[u64; 4]) -> core::cmp::Ordering {
    for i in (0..4).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    core::cmp::Ordering::Equal
}

#[inline]
fn add_u256(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let s = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = s as u64;
        carry = s >> 64;
    }
    (out, carry != 0)
}

#[inline]
fn sub_u256(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut borrow = 0u128;
    for i in 0..4 {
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

#[inline]
fn mul_u256_wide(a: &[u64; 4], b: &[u64; 4]) -> [u64; 8] {
    let mut t = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let prod = (a[i] as u128) * (b[j] as u128) + (t[i + j] as u128) + carry;
            t[i + j] = prod as u64;
            carry = prod >> 64;
        }
        t[i + 4] = carry as u64;
    }
    t
}

fn limbs_from_be_bytes(bytes: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_be_bytes(bytes[24..32].try_into().unwrap()),
        u64::from_be_bytes(bytes[16..24].try_into().unwrap()),
        u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
        u64::from_be_bytes(bytes[0..8].try_into().unwrap()),
    ]
}

fn limbs_to_be_bytes(limbs: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&limbs[3].to_be_bytes());
    out[8..16].copy_from_slice(&limbs[2].to_be_bytes());
    out[16..24].copy_from_slice(&limbs[1].to_be_bytes());
    out[24..32].copy_from_slice(&limbs[0].to_be_bytes());
    out
}

/// Exact 512-bit reduction mod `m` (generic bit-by-bit Barrett-free exact reducer for `n`).
fn reduce_u512_mod(wide: &[u64; 8], m: &[u64; 4]) -> [u64; 4] {
    let mut rem = [0u64; 4];
    for bit_idx in (0..512).rev() {
        let limb = wide[bit_idx / 64];
        let bit = (limb >> (bit_idx % 64)) & 1;
        // rem = (rem << 1) | bit
        let top_carry = rem[3] >> 63;
        rem[3] = (rem[3] << 1) | (rem[2] >> 63);
        rem[2] = (rem[2] << 1) | (rem[1] >> 63);
        rem[1] = (rem[1] << 1) | (rem[0] >> 63);
        rem[0] = (rem[0] << 1) | bit;
        if top_carry != 0 || cmp_u256(&rem, m) != core::cmp::Ordering::Less {
            let (subbed, _) = sub_u256(&rem, m);
            rem = subbed;
        }
    }
    rem
}

/// Fast exact reduction of 512-bit integer mod `p = 2^256 - 2^32 - 977` using `2^256 ≡ 2^32 + 977 (mod p)`.
#[inline]
fn reduce_u512_mod_p(wide: &[u64; 8]) -> [u64; 4] {
    const C: u128 = (1u128 << 32) + 977;
    // First fold: lo + hi * C -> 320-bit (5 limbs)
    let mut acc = [0u64; 5];
    let mut carry = 0u128;
    for i in 0..4 {
        let s = (wide[i] as u128) + (wide[i + 4] as u128) * C + carry;
        acc[i] = s as u64;
        carry = s >> 64;
    }
    acc[4] = carry as u64;
    // Second fold: acc[0..4] + acc[4] * C
    let mut out = [0u64; 4];
    let mut c2 = (acc[4] as u128) * C;
    for i in 0..4 {
        let s = (acc[i] as u128) + c2;
        out[i] = s as u64;
        c2 = s >> 64;
    }
    // c2 is at most 1; fold once more if needed
    if c2 != 0 {
        let mut c3 = c2 * C;
        for i in 0..4 {
            let s = (out[i] as u128) + c3;
            out[i] = s as u64;
            c3 = s >> 64;
        }
    }
    while cmp_u256(&out, &SECP_P_LIMBS) != core::cmp::Ordering::Less {
        let (subbed, _) = sub_u256(&out, &SECP_P_LIMBS);
        out = subbed;
    }
    out
}

// ============================================================================
// Base field Fp (mod SECP_P)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fp(pub [u64; 4]);

impl Fp {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);

    pub fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    pub fn from_be_bytes_strict(bytes: &[u8; 32]) -> Option<Self> {
        let l = limbs_from_be_bytes(bytes);
        if cmp_u256(&l, &SECP_P_LIMBS) == core::cmp::Ordering::Less {
            Some(Self(l))
        } else {
            None
        }
    }

    pub fn to_be_bytes(self) -> [u8; 32] {
        limbs_to_be_bytes(&self.0)
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.0 == [0, 0, 0, 0]
    }

    #[inline]
    pub fn is_even(self) -> bool {
        (self.0[0] & 1) == 0
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        let (mut s, carry) = add_u256(&self.0, &rhs.0);
        if carry || cmp_u256(&s, &SECP_P_LIMBS) != core::cmp::Ordering::Less {
            let (subbed, _) = sub_u256(&s, &SECP_P_LIMBS);
            s = subbed;
        }
        Self(s)
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        let (mut d, borrow) = sub_u256(&self.0, &rhs.0);
        if borrow {
            let (added, _) = add_u256(&d, &SECP_P_LIMBS);
            d = added;
        }
        Self(d)
    }

    #[inline]
    pub fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            let (d, _) = sub_u256(&SECP_P_LIMBS, &self.0);
            Self(d)
        }
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let wide = mul_u256_wide(&self.0, &rhs.0);
        Self(reduce_u512_mod_p(&wide))
    }

    #[inline]
    pub fn square(self) -> Self {
        self.mul(self)
    }

    pub fn pow(self, exp: &[u64; 4]) -> Self {
        let mut res = Self::ONE;
        let mut base = self;
        for limb in exp {
            for bit in 0..64 {
                if (limb >> bit) & 1 == 1 {
                    res = res.mul(base);
                }
                base = base.square();
            }
        }
        res
    }

    pub fn inv(self) -> Option<Self> {
        if self.is_zero() {
            None
        } else {
            Some(self.pow(&SECP_P_MINUS_2))
        }
    }

    /// Square root in `Fp` (returns `Some(y)` with `y^2 == self` if quadratic residue).
    pub fn sqrt(self) -> Option<Self> {
        let y = self.pow(&SECP_P_PLUS_1_DIV_4);
        if y.square() == self {
            Some(y)
        } else {
            None
        }
    }
}

// ============================================================================
// Scalar field Z / SECP_N Z
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Scalar(pub [u64; 4]);

impl Zeroize for Scalar {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl Scalar {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);

    pub fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    pub fn from_be_bytes_mod_order(bytes: &[u8; 32]) -> Self {
        let mut l = limbs_from_be_bytes(bytes);
        while cmp_u256(&l, &SECP_N_LIMBS) != core::cmp::Ordering::Less {
            let (subbed, _) = sub_u256(&l, &SECP_N_LIMBS);
            l = subbed;
        }
        Self(l)
    }

    pub fn from_be_bytes_strict(bytes: &[u8; 32]) -> Option<Self> {
        let l = limbs_from_be_bytes(bytes);
        if cmp_u256(&l, &SECP_N_LIMBS) == core::cmp::Ordering::Less {
            Some(Self(l))
        } else {
            None
        }
    }

    pub fn to_be_bytes(self) -> [u8; 32] {
        limbs_to_be_bytes(&self.0)
    }

    pub fn random<R: RngCore>(rng: &mut R) -> Self {
        let mut buf = [0u8; 32];
        loop {
            rng.fill_bytes(&mut buf);
            if let Some(s) = Self::from_be_bytes_strict(&buf) {
                if !s.is_zero() {
                    zeroize_bytes_volatile(&mut buf);
                    return s;
                }
            }
            zeroize_bytes_volatile(&mut buf);
        }
    }

    pub fn hash_to_scalar(tag: &str, parts: &[&[u8]]) -> Self {
        let digest = tagged_hash(tag, parts);
        Self::from_be_bytes_mod_order(&digest)
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.0 == [0, 0, 0, 0]
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        let (mut s, carry) = add_u256(&self.0, &rhs.0);
        if carry || cmp_u256(&s, &SECP_N_LIMBS) != core::cmp::Ordering::Less {
            let (subbed, _) = sub_u256(&s, &SECP_N_LIMBS);
            s = subbed;
        }
        Self(s)
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        let (mut d, borrow) = sub_u256(&self.0, &rhs.0);
        if borrow {
            let (added, _) = add_u256(&d, &SECP_N_LIMBS);
            d = added;
        }
        Self(d)
    }

    #[inline]
    pub fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            let (d, _) = sub_u256(&SECP_N_LIMBS, &self.0);
            Self(d)
        }
    }

    pub fn mul(self, rhs: Self) -> Self {
        let wide = mul_u256_wide(&self.0, &rhs.0);
        Self(reduce_u512_mod(&wide, &SECP_N_LIMBS))
    }

    pub fn pow(self, exp: &[u64; 4]) -> Self {
        let mut res = Self::ONE;
        let mut base = self;
        for limb in exp {
            for bit in 0..64 {
                if (limb >> bit) & 1 == 1 {
                    res = res.mul(base);
                }
                base = base.mul(base);
            }
        }
        res
    }

    pub fn inv(self) -> Option<Self> {
        if self.is_zero() {
            None
        } else {
            Some(self.pow(&SECP_N_MINUS_2))
        }
    }

    pub fn to_secp_secret_key(self) -> Option<SecretKey> {
        SecretKey::from_slice(&self.to_be_bytes()).ok()
    }

    pub fn from_secp_secret_key(sk: &SecretKey) -> Self {
        Self::from_be_bytes_strict(&sk.secret_bytes()).expect("valid secp256k1 secret key")
    }
}

// ============================================================================
// Elliptic Curve secp256k1 Point (y^2 = x^3 + 7 over Fp) in Jacobian coords
// ============================================================================

/// Standard `secp256k1` generator `G` coordinates.
const SECP_GX: Fp = Fp([
    0x59F2_815B_16F8_1798,
    0x029B_FCDB_2DCE_28D9,
    0x55A0_6295_CE87_0B07,
    0x79BE_667E_F9DC_BBAC,
]);
const SECP_GY: Fp = Fp([
    0x9C47_D08F_FB10_D4B8,
    0xFD17_B448_A685_5419,
    0x5DA4_FBFC_0E11_08A8,
    0x483A_DA77_26A3_C465,
]);

#[derive(Clone, Copy, Debug)]
pub struct Point {
    x: Fp,
    y: Fp,
    z: Fp, // z == 0 represents point at infinity O
}

impl PartialEq for Point {
    fn eq(&self, other: &Self) -> bool {
        match (self.to_affine(), other.to_affine()) {
            (None, None) => true,
            (Some((x1, y1)), Some((x2, y2))) => x1 == x2 && y1 == y2,
            _ => false,
        }
    }
}

impl Eq for Point {}

impl Point {
    pub const IDENTITY: Self = Self {
        x: Fp::ZERO,
        y: Fp::ONE,
        z: Fp::ZERO,
    };

    pub const GENERATOR: Self = Self {
        x: SECP_GX,
        y: SECP_GY,
        z: Fp::ONE,
    };

    #[inline]
    pub fn is_identity(self) -> bool {
        self.z.is_zero()
    }

    pub fn from_affine(x: Fp, y: Fp) -> Option<Self> {
        let lhs = y.square();
        let rhs = x.square().mul(x).add(Fp::from_u64(7));
        if lhs == rhs {
            Some(Self { x, y, z: Fp::ONE })
        } else {
            None
        }
    }

    pub fn to_affine(self) -> Option<(Fp, Fp)> {
        if self.z.is_zero() {
            return None;
        }
        let z_inv = self.z.inv()?;
        let z_inv2 = z_inv.square();
        let z_inv3 = z_inv2.mul(z_inv);
        Some((self.x.mul(z_inv2), self.y.mul(z_inv3)))
    }

    pub fn neg(self) -> Self {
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

    pub fn double(self) -> Self {
        if self.is_identity() || self.y.is_zero() {
            return Self::IDENTITY;
        }
        // Standard a=0 Jacobian doubling formula:
        // A = X1^2, B = Y1^2, C = B^2, D = 2*((X1+B)^2 - A - C) = 4*X1*B, E = 3*A, F = E^2
        // X3 = F - 2*D, Y3 = E*(D - X3) - 8*C, Z3 = 2*Y1*Z1
        let a = self.x.square();
        let b = self.y.square();
        let c = b.square();
        let x1b = self.x.mul(b);
        let d = x1b.add(x1b);
        let d = d.add(d); // 4*X1*B
        let e = a.add(a).add(a); // 3*A
        let f = e.square();
        let x3 = f.sub(d.add(d));
        let c2 = c.add(c);
        let c4 = c2.add(c2);
        let c8 = c4.add(c4);
        let y3 = e.mul(d.sub(x3)).sub(c8);
        let y1z1 = self.y.mul(self.z);
        let z3 = y1z1.add(y1z1);
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    pub fn add(self, rhs: Self) -> Self {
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
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    pub fn sub(self, rhs: Self) -> Self {
        self.add(rhs.neg())
    }

    /// Branch-reduced point selection: returns `a` if `pick_a` is true, else `b`
    /// (reference implementation over variable-time field arithmetic; not hardware-audited CT).
    #[inline]
    pub fn ct_select(a: Self, b: Self, pick_a: bool) -> Self {
        Self {
            x: Fp(ct_select_limbs(a.x.0, b.x.0, pick_a)),
            y: Fp(ct_select_limbs(a.y.0, b.y.0, pick_a)),
            z: Fp(ct_select_limbs(a.z.0, b.z.0, pick_a)),
        }
    }

    /// Linear scan over 16 precomputed multiples (`table[0]` holds `table[1]` dummy to avoid
    /// direct secret-indexed table lookup; note underlying field/Jacobian arithmetic is still
    /// variable-time in this pure-Rust reference crate).
    #[inline]
    fn ct_lookup_16(table: &[Self; 16], nib: usize) -> Self {
        let mut out = table[0];
        for i in 1..16 {
            out = Self::ct_select(table[i], out, i == nib);
        }
        out
    }

    /// Fixed-window 4-bit scalar multiplication `s * self`.
    ///
    /// **WARNING (variable-time reference implementation):** While the high-level 4-bit window loop
    /// avoids secret-indexed table reads and leading-zero short-circuits, the underlying pure-Rust
    /// `Fp`/`Scalar` reductions and Jacobian point additions are **variable-time**. Production
    /// `bark` MUST delegate all secret-key scalar multiplications to `libsecp256k1`!
    pub fn smul(self, s: Scalar) -> Self {
        if self.is_identity() {
            return Self::IDENTITY;
        }
        let mut table = [Self::IDENTITY; 16];
        table[0] = self; // dummy non-identity entry used when nib == 0
        table[1] = self;
        for i in 2..16 {
            table[i] = table[i - 1].add(self);
        }
        // Start with non-identity dummy `acc = self` and track `started` via `ct_select`
        // so leading zero nibbles execute the same fixed high-level double/add schedule.
        let mut acc = self;
        let mut started = false;
        let mut bytes = s.to_be_bytes();
        for &byte in &bytes {
            acc = acc.double().double().double().double();
            let hi = (byte >> 4) as usize;
            let sel_hi = Self::ct_lookup_16(&table, hi);
            let sum_hi = acc.add(sel_hi);
            let next_hi = Self::ct_select(sum_hi, sel_hi, started);
            let hi_nz = hi != 0;
            acc = Self::ct_select(next_hi, acc, hi_nz);
            started |= hi_nz;

            acc = acc.double().double().double().double();
            let lo = (byte & 0x0f) as usize;
            let sel_lo = Self::ct_lookup_16(&table, lo);
            let sum_lo = acc.add(sel_lo);
            let next_lo = Self::ct_select(sum_lo, sel_lo, started);
            let lo_nz = lo != 0;
            acc = Self::ct_select(next_lo, acc, lo_nz);
            started |= lo_nz;
        }
        zeroize_bytes_volatile(&mut bytes);
        Self::ct_select(acc, Self::IDENTITY, started)
    }

    /// Compressed SEC1 encoding (33 bytes). Returns `[0u8; 33]` for identity.
    pub fn to_compressed_bytes(self) -> [u8; 33] {
        let mut out = [0u8; 33];
        if let Some((x, y)) = self.to_affine() {
            out[0] = if y.is_even() { 0x02 } else { 0x03 };
            out[1..33].copy_from_slice(&x.to_be_bytes());
        }
        out
    }

    pub fn from_compressed_bytes(bytes: &[u8; 33]) -> Option<Self> {
        if bytes.iter().all(|&b| b == 0) {
            return Some(Self::IDENTITY);
        }
        let want_even = match bytes[0] {
            0x02 => true,
            0x03 => false,
            _ => return None,
        };
        let mut xb = [0u8; 32];
        xb.copy_from_slice(&bytes[1..33]);
        let x = Fp::from_be_bytes_strict(&xb)?;
        let rhs = x.square().mul(x).add(Fp::from_u64(7));
        let mut y = rhs.sqrt()?;
        if y.is_even() != want_even {
            y = y.neg();
        }
        Some(Self { x, y, z: Fp::ONE })
    }

    /// Returns `(x_bytes, has_even_y)` for BIP-340 x-only normalization.
    pub fn to_xonly_with_parity(self) -> Option<([u8; 32], bool)> {
        let (x, y) = self.to_affine()?;
        Some((x.to_be_bytes(), y.is_even()))
    }

    /// Lift BIP-340 x-only bytes to the curve point with even `y`.
    pub fn lift_x_even(x_bytes: &[u8; 32]) -> Option<Self> {
        let mut comp = [0u8; 33];
        comp[0] = 0x02;
        comp[1..33].copy_from_slice(x_bytes);
        Self::from_compressed_bytes(&comp)
    }

    pub fn to_secp_pk(self) -> Option<PublicKey> {
        if self.is_identity() {
            return None;
        }
        PublicKey::from_slice(&self.to_compressed_bytes()).ok()
    }

    pub fn from_secp_pk(pk: &PublicKey) -> Self {
        Self::from_compressed_bytes(&pk.serialize()).expect("valid secp256k1 pubkey")
    }

    pub fn to_xonly_pk(self) -> Option<XOnlyPublicKey> {
        let (x, _) = self.to_xonly_with_parity()?;
        XOnlyPublicKey::from_slice(&x).ok()
    }

    /// Deterministic NUMS hash-to-curve generator via domain-separated try-and-increment
    /// (zero known discrete-log relation to `G`).
    pub fn hash_to_curve(domain: &str, msg: &[u8]) -> Self {
        for counter in 0u32..u32::MAX {
            let ctr_bytes = counter.to_be_bytes();
            let candidate = tagged_hash(domain, &[msg, &ctr_bytes]);
            if let Some(p) = Self::lift_x_even(&candidate) {
                if !p.is_identity() {
                    return p;
                }
            }
        }
        unreachable!("hash_to_curve finds a valid secp256k1 point with overwhelming probability")
    }
}

/// `secp256k1` implementation of the crypto-agile [`PrimeGroup`] trait.
#[derive(Clone, Copy, Debug)]
pub struct Secp256k1Group;

impl PrimeScalar for Scalar {
    const ZERO: Self = Scalar::ZERO;
    const ONE: Self = Scalar::ONE;
    const BYTE_LEN: usize = 32;

    fn from_u64(v: u64) -> Self {
        Scalar::from_u64(v)
    }

    fn random<R: RngCore>(rng: &mut R) -> Self {
        Scalar::random(rng)
    }

    fn hash_to_scalar(tag: &str, parts: &[&[u8]]) -> Self {
        Scalar::hash_to_scalar(tag, parts)
    }

    fn is_zero(self) -> bool {
        Scalar::is_zero(self)
    }

    fn add(self, rhs: Self) -> Self {
        Scalar::add(self, rhs)
    }

    fn sub(self, rhs: Self) -> Self {
        Scalar::sub(self, rhs)
    }

    fn neg(self) -> Self {
        Scalar::neg(self)
    }

    fn mul(self, rhs: Self) -> Self {
        Scalar::mul(self, rhs)
    }

    fn inv(self) -> Option<Self> {
        Scalar::inv(self)
    }

    fn to_be_bytes_vec(self) -> Vec<u8> {
        self.to_be_bytes().to_vec()
    }

    fn from_be_bytes_strict_slice(bytes: &[u8]) -> Option<Self> {
        let arr: [u8; 32] = bytes.try_into().ok()?;
        Scalar::from_be_bytes_strict(&arr)
    }
}

impl CurvePoint<Scalar> for Point {
    const IDENTITY: Self = Point::IDENTITY;
    const GENERATOR: Self = Point::GENERATOR;
    const COMPRESSED_LEN: usize = 33;

    fn is_identity(self) -> bool {
        Point::is_identity(self)
    }

    fn add(self, rhs: Self) -> Self {
        Point::add(self, rhs)
    }

    fn sub(self, rhs: Self) -> Self {
        Point::sub(self, rhs)
    }

    fn neg(self) -> Self {
        Point::neg(self)
    }

    fn ct_select(a: Self, b: Self, pick_a: bool) -> Self {
        Point::ct_select(a, b, pick_a)
    }

    fn smul(self, s: Scalar) -> Self {
        Point::smul(self, s)
    }

    fn to_compressed_vec(self) -> Vec<u8> {
        self.to_compressed_bytes().to_vec()
    }

    fn from_compressed_slice(bytes: &[u8]) -> Option<Self> {
        let arr: [u8; 33] = bytes.try_into().ok()?;
        Point::from_compressed_bytes(&arr)
    }

    fn hash_to_curve(domain: &str, msg: &[u8]) -> Self {
        Point::hash_to_curve(domain, msg)
    }

    fn to_xonly_parity(self) -> Option<(Vec<u8>, bool)> {
        let (x, even) = self.to_xonly_with_parity()?;
        Some((x.to_vec(), even))
    }
}

impl PrimeGroup for Secp256k1Group {
    const NAME: &'static str = "secp256k1";
    type Scalar = Scalar;
    type Point = Point;
}

#[cfg(test)]
mod tests {
    use super::*;
    use bitcoin::secp256k1::Secp256k1;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    fn secp_group_matches_libsecp256k1_exact() {
        let secp = Secp256k1::new();
        let mut rng = StdRng::seed_from_u64(0xBEEF_CAFE);

        for _ in 0..32 {
            let s1 = Scalar::random(&mut rng);
            let s2 = Scalar::random(&mut rng);
            let sk1 = s1.to_secp_secret_key().unwrap();
            let sk2 = s2.to_secp_secret_key().unwrap();

            let p1 = Point::GENERATOR.smul(s1);
            let p2 = Point::GENERATOR.smul(s2);
            let lib_p1 = PublicKey::from_secret_key(&secp, &sk1);
            let lib_p2 = PublicKey::from_secret_key(&secp, &sk2);

            assert_eq!(p1.to_compressed_bytes(), lib_p1.serialize());
            assert_eq!(p2.to_compressed_bytes(), lib_p2.serialize());

            let p_sum = p1.add(p2);
            let lib_sum = lib_p1.combine(&lib_p2).unwrap();
            assert_eq!(p_sum.to_compressed_bytes(), lib_sum.serialize());
            assert_eq!(p_sum, Point::GENERATOR.smul(s1.add(s2)));

            // Check multiplicative inverse mod n
            let s1_inv = s1.inv().unwrap();
            assert_eq!(s1.mul(s1_inv), Scalar::ONE);
            assert_eq!(p1.smul(s1_inv), Point::GENERATOR);
        }
    }
}
