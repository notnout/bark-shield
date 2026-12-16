//! Ultra-Compact Sparse-Base4 FIPS 180-4 SHA-256 R1CS + LogUp Gadgets over KoalaBear `F_p`.
//!
//! Optimizations (all fitting BOTH 1-in/1-chg AND 2-in/1-chg depth-10 PQ Vouchers inside `log_w = 18`!):
//!   - **Role-specific & algebraically fused SHA-256 rotation tables:**
//!     * `T_sha256_a`: `[b, sp, hi2, hi5, hi6]` (4 extra vars/byte)
//!     * `T_sha256_e`: `[b, sp, hi1, hi3, hi6]` (4 extra vars/byte)
//!     * `T_sha256_w_s1`: `[b, sp, hi2, h13 = hi1 + hi3]` (**3** extra vars/byte via exact `ROTR17+ROTR19` fusion!)
//!     * `T_sha256_w_s0_hi` / `b0`: fuses `h37 = hi3 + hi7` on bytes `1..4` (**3** extra vars/byte!)
//!     * `T_sha256_w_both_hi` / `b0`: fuses BOTH `h13` and `h37` on bytes `1..4` (**4** extra vars/byte!)
//!   - **Compile-time constant IV & padding propagation:** zero witness vars or rotation lookups for
//!     initial IV state words (`a..h`) and constant padding words in `gadget_tagged_hash_short`!
//!   - **Single-block domain-separated FIPS 180-4 compression** (`gadget_sha256_domain_64`) for
//!     fixed 64-byte Merkle internal nodes (`PQ_NODE_IV`) and serial commitments (`PQ_SER_IV`)!

use super::koala::Fp;
use super::r1cs::{ConstraintSystem, LinearComb, LookupTable, Var};
use super::sha::{sha256, sha256_compress, SHA256_IV};

pub type Word32Bytes = [Var; 4]; // Little-endian 4 bytes (`b[0]` = LSB, `b[3]` = MSB)

#[derive(Clone, Copy, Debug)]
pub struct Sha256TableIds {
    pub id_byte: u32,
    pub id_u3: u32,
    pub id_u4: u32,
    pub id_xor8: u32,
    pub id_and8: u32,
    pub id_maj4: u32,
    pub id_sha256_a: u32,
    pub id_sha256_e: u32,
    pub id_w_s0_b0: u32,
    pub id_w_s0_hi: u32,
    pub id_w_s1: u32,
    pub id_w_both_b0: u32,
    pub id_w_both_hi: u32,
}

#[inline]
pub fn sp8_u32(b: u32) -> u32 {
    let mut s = 0u32;
    for bit in 0..8 {
        if ((b >> bit) & 1) == 1 {
            s += 1u32 << (2 * bit);
        }
    }
    s
}

#[inline]
fn sp_hi(b: u32, s: u32) -> u32 {
    sp8_u32(b >> s)
}

#[inline]
fn unpack8_xor(s: u32) -> u32 {
    let mut x = 0u32;
    for bit in 0..8 {
        x |= ((s >> (2 * bit)) & 1) << bit;
    }
    x
}

#[inline]
fn unpack8_and(s: u32) -> u32 {
    let mut m = 0u32;
    for bit in 0..8 {
        let d = (s >> (2 * bit)) & 3;
        debug_assert!(d <= 2);
        m |= ((d >> 1) & 1) << bit;
    }
    m
}

#[inline]
fn unpack4_maj(s: u32) -> u32 {
    let mut m = 0u32;
    for bit in 0..4 {
        let d = (s >> (2 * bit)) & 3;
        m |= ((d >> 1) & 1) << bit;
    }
    m
}

#[inline]
pub fn enforce_byte(cs: &mut ConstraintSystem, id_byte: u32, v: Var) {
    cs.add_lookup(id_byte, vec![LinearComb::var(v)]);
}

#[inline]
pub fn enforce_u3(cs: &mut ConstraintSystem, id_u3: u32, v: Var) {
    cs.add_lookup(id_u3, vec![LinearComb::var(v)]);
}

#[inline]
pub fn enforce_u4(cs: &mut ConstraintSystem, id_u4: u32, v: Var) {
    cs.add_lookup(id_u4, vec![LinearComb::var(v)]);
}

/// Register the compact fused tables (`74,425` rows total) for the PQ Voucher SHA-256 circuit.
pub fn register_sha256_voucher_tables(cs: &mut ConstraintSystem) -> Sha256TableIds {
    let id_byte = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_byte,
        "T_byte",
        (0u32..256).map(|b| vec![Fp::new(b)]).collect(),
    ));

    let id_u3 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_u3,
        "T_u3",
        (0u32..8).map(|c| vec![Fp::new(c)]).collect(),
    ));

    let id_u4 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_u4,
        "T_u4",
        (0u32..16).map(|c| vec![Fp::new(c)]).collect(),
    ));

    let id_xor8 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_xor8,
        "T_xor8",
        (0u32..65536)
            .map(|s| vec![Fp::new(s), Fp::new(unpack8_xor(s))])
            .collect(),
    ));

    let id_and8 = cs.tables.len() as u32;
    let mut and8_rows = Vec::with_capacity(6561);
    for idx in 0u32..6561 {
        let mut tmp = idx;
        let mut s = 0u32;
        let mut a = 0u32;
        for bit in 0..8 {
            let d = tmp % 3;
            tmp /= 3;
            s |= d << (2 * bit);
            if d == 2 {
                a |= 1u32 << bit;
            }
        }
        and8_rows.push(vec![Fp::new(s), Fp::new(a)]);
    }
    cs.add_table(LookupTable::new(id_and8, "T_and8", and8_rows));

    let id_maj4 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_maj4,
        "T_maj4",
        (0u32..256)
            .map(|s| vec![Fp::new(s), Fp::new(unpack4_maj(s))])
            .collect(),
    ));

    // Role `a`: [b, sp, hi2, hi5, hi6]
    let id_sha256_a = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_sha256_a,
        "T_sha256_a",
        (0u32..256)
            .map(|b| {
                vec![
                    Fp::new(b),
                    Fp::new(sp8_u32(b)),
                    Fp::new(sp_hi(b, 2)),
                    Fp::new(sp_hi(b, 5)),
                    Fp::new(sp_hi(b, 6)),
                ]
            })
            .collect(),
    ));

    // Role `e`: [b, sp, hi1, hi3, hi6]
    let id_sha256_e = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_sha256_e,
        "T_sha256_e",
        (0u32..256)
            .map(|b| {
                vec![
                    Fp::new(b),
                    Fp::new(sp8_u32(b)),
                    Fp::new(sp_hi(b, 1)),
                    Fp::new(sp_hi(b, 3)),
                    Fp::new(sp_hi(b, 6)),
                ]
            })
            .collect(),
    ));

    // Role `W` s0-only byte 0: [b, sp, hi2, hi3, hi7]
    let id_w_s0_b0 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_w_s0_b0,
        "T_w_s0_b0",
        (0u32..256)
            .map(|b| {
                vec![
                    Fp::new(b),
                    Fp::new(sp8_u32(b)),
                    Fp::new(sp_hi(b, 2)),
                    Fp::new(sp_hi(b, 3)),
                    Fp::new(sp_hi(b, 7)),
                ]
            })
            .collect(),
    ));

    // Role `W` s0-only bytes 1..4: [b, sp, hi2, h37 = hi3 + hi7] (3 extra vars/byte!)
    let id_w_s0_hi = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_w_s0_hi,
        "T_w_s0_hi",
        (0u32..256)
            .map(|b| {
                vec![
                    Fp::new(b),
                    Fp::new(sp8_u32(b)),
                    Fp::new(sp_hi(b, 2)),
                    Fp::new(sp_hi(b, 3) + sp_hi(b, 7)),
                ]
            })
            .collect(),
    ));

    // Role `W` s1-only all 4 bytes: [b, sp, hi2, h13 = hi1 + hi3] (3 extra vars/byte!)
    let id_w_s1 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_w_s1,
        "T_w_s1",
        (0u32..256)
            .map(|b| {
                vec![
                    Fp::new(b),
                    Fp::new(sp8_u32(b)),
                    Fp::new(sp_hi(b, 2)),
                    Fp::new(sp_hi(b, 1) + sp_hi(b, 3)),
                ]
            })
            .collect(),
    ));

    // Role `W` both byte 0: [b, sp, hi1, hi2, hi3, hi7]
    let id_w_both_b0 = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_w_both_b0,
        "T_w_both_b0",
        (0u32..256)
            .map(|b| {
                vec![
                    Fp::new(b),
                    Fp::new(sp8_u32(b)),
                    Fp::new(sp_hi(b, 1)),
                    Fp::new(sp_hi(b, 2)),
                    Fp::new(sp_hi(b, 3)),
                    Fp::new(sp_hi(b, 7)),
                ]
            })
            .collect(),
    ));

    // Role `W` both bytes 1..4: [b, sp, hi2, h13 = hi1+hi3, h37 = hi3+hi7] (4 extra vars/byte!)
    let id_w_both_hi = cs.tables.len() as u32;
    cs.add_table(LookupTable::new(
        id_w_both_hi,
        "T_w_both_hi",
        (0u32..256)
            .map(|b| {
                vec![
                    Fp::new(b),
                    Fp::new(sp8_u32(b)),
                    Fp::new(sp_hi(b, 2)),
                    Fp::new(sp_hi(b, 1) + sp_hi(b, 3)),
                    Fp::new(sp_hi(b, 3) + sp_hi(b, 7)),
                ]
            })
            .collect(),
    ));

    Sha256TableIds {
        id_byte,
        id_u3,
        id_u4,
        id_xor8,
        id_and8,
        id_maj4,
        id_sha256_a,
        id_sha256_e,
        id_w_s0_b0,
        id_w_s0_hi,
        id_w_s1,
        id_w_both_b0,
        id_w_both_hi,
    }
}

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn rotr_sparse_lcs(sp: &[LinearComb; 4], hi_s: &[LinearComb; 4], r: usize) -> [LinearComb; 4] {
    let q = r / 8;
    let s = r % 8;
    std::array::from_fn(|i| {
        if s == 0 {
            sp[(i + q) % 4].clone()
        } else {
            let mut lc = hi_s[(i + q) % 4].clone();
            let shift_mult = Fp::new(1u32 << (2 * (8 - s)));
            let next_idx = (i + q + 1) % 4;
            lc.add_lc(&sp[next_idx], shift_mult);
            lc.add_lc(&hi_s[next_idx], -Fp::new(65536));
            lc
        }
    })
}

fn unpack_xor8_word(
    cs: &mut ConstraintSystem,
    id_xor8: u32,
    s_lcs: &[LinearComb; 4],
) -> [LinearComb; 4] {
    std::array::from_fn(|i| {
        let s_val = s_lcs[i].eval(&cs.z).0;
        debug_assert!(s_val < 65536, "xor8 sparse sum out of range: {}", s_val);
        let x_var = cs.alloc_witness(Fp::new(unpack8_xor(s_val)));
        cs.add_lookup(id_xor8, vec![s_lcs[i].clone(), LinearComb::var(x_var)]);
        LinearComb::var(x_var)
    })
}

fn unpack_and8_word(
    cs: &mut ConstraintSystem,
    id_and8: u32,
    s_lcs: &[LinearComb; 4],
) -> [Var; 4] {
    std::array::from_fn(|i| {
        let s_val = s_lcs[i].eval(&cs.z).0;
        let a_var = cs.alloc_witness(Fp::new(unpack8_and(s_val)));
        cs.add_lookup(id_and8, vec![s_lcs[i].clone(), LinearComb::var(a_var)]);
        a_var
    })
}

fn unpack_maj4_word(
    cs: &mut ConstraintSystem,
    id_maj4: u32,
    s_lcs: &[LinearComb; 4],
) -> [LinearComb; 4] {
    let inv256 = Fp::new(256).inv();
    std::array::from_fn(|i| {
        let s_val = s_lcs[i].eval(&cs.z).0;
        debug_assert!(s_val < 65536, "maj4 sparse sum out of range: {}", s_val);
        let s_lo_val = s_val & 0xFF;
        let s_hi_val = s_val >> 8;
        let s_lo_v = cs.alloc_witness(Fp::new(s_lo_val));
        let m_lo_v = cs.alloc_witness(Fp::new(unpack4_maj(s_lo_val)));
        let m_hi_v = cs.alloc_witness(Fp::new(unpack4_maj(s_hi_val)));

        cs.add_lookup(id_maj4, vec![LinearComb::var(s_lo_v), LinearComb::var(m_lo_v)]);
        let mut s_hi_lc = LinearComb::zero();
        s_hi_lc.add_lc(&s_lcs[i], inv256);
        s_hi_lc.add_term(s_lo_v, -inv256);
        cs.add_lookup(id_maj4, vec![s_hi_lc, LinearComb::var(m_hi_v)]);

        let mut byte_lc = LinearComb::var(m_lo_v);
        byte_lc.add_term(m_hi_v, Fp::new(16));
        byte_lc
    })
}

fn gadget_ch_sparse_lcs(
    cs: &mut ConstraintSystem,
    id_and8: u32,
    sp_e: &[LinearComb; 4],
    sp_f: &[LinearComb; 4],
    sp_g: &[LinearComb; 4],
) -> [LinearComb; 4] {
    let s_ef: [LinearComb; 4] = std::array::from_fn(|i| {
        let mut lc = sp_e[i].clone();
        lc.add_lc(&sp_f[i], Fp::ONE);
        lc
    });
    let s_neg_eg: [LinearComb; 4] = std::array::from_fn(|i| {
        let mut lc = LinearComb::constant(Fp::new(21845));
        lc.add_lc(&sp_e[i], -Fp::ONE);
        lc.add_lc(&sp_g[i], Fp::ONE);
        lc
    });
    let ef_and = unpack_and8_word(cs, id_and8, &s_ef);
    let neg_eg_and = unpack_and8_word(cs, id_and8, &s_neg_eg);
    std::array::from_fn(|i| {
        let mut lc = LinearComb::var(ef_and[i]);
        lc.add_term(neg_eg_and[i], Fp::ONE);
        lc
    })
}

fn enforce_add_mod32(
    cs: &mut ConstraintSystem,
    id_byte: u32,
    ops: &[&[LinearComb; 4]],
    const_k: u32,
    out_bytes: &Word32Bytes,
) {
    let mut prev_c: Option<Var> = None;
    let mut c_val = 0u64;
    for limb in 0..2usize {
        let b_lo = 2 * limb;
        let b_hi = 2 * limb + 1;
        let k_limb = ((const_k >> (16 * limb)) & 0xFFFF) as u64;

        let mut lhs_val = k_limb + c_val;
        let mut lhs_lc = LinearComb::constant(Fp::new(k_limb as u32));
        if let Some(cv) = prev_c {
            lhs_lc.add_term(cv, Fp::ONE);
        }
        for op in ops {
            let v_lo = op[b_lo].eval(&cs.z).0 as u64;
            let v_hi = op[b_hi].eval(&cs.z).0 as u64;
            lhs_val += v_lo + 256 * v_hi;
            lhs_lc.add_lc(&op[b_lo], Fp::ONE);
            lhs_lc.add_lc(&op[b_hi], Fp::new(256));
        }

        let out_limb_val =
            (cs.z[out_bytes[b_lo]].0 as u64) + 256 * (cs.z[out_bytes[b_hi]].0 as u64);
        assert_eq!(out_limb_val, lhs_val & 0xFFFF, "add_mod32 limb {} mismatch", limb);
        let next_c = lhs_val >> 16;
        assert!(next_c < 256);
        let c_var = cs.alloc_witness(Fp::new(next_c as u32));
        enforce_byte(cs, id_byte, c_var);

        let mut rhs_lc = LinearComb::var(out_bytes[b_lo]);
        rhs_lc.add_term(out_bytes[b_hi], Fp::new(256));
        rhs_lc.add_term(c_var, Fp::new(65536));
        cs.enforce_eq(lhs_lc, rhs_lc);

        prev_c = Some(c_var);
        c_val = next_c;
    }
}

fn word32_to_lcs(w: &Word32Bytes) -> [LinearComb; 4] {
    std::array::from_fn(|i| LinearComb::var(w[i]))
}

pub fn eval_word32(cs: &ConstraintSystem, w: &Word32Bytes) -> u32 {
    let mut out = 0u32;
    for i in 0..4 {
        out |= cs.z[w[i]].0 << (8 * i);
    }
    out
}

fn eval_lcs32(cs: &ConstraintSystem, lcs: &[LinearComb; 4]) -> u32 {
    let mut out = 0u32;
    for i in 0..4 {
        out |= lcs[i].eval(&cs.z).0 << (8 * i);
    }
    out
}

fn const_u32_lcs(val: u32) -> [LinearComb; 4] {
    std::array::from_fn(|k| LinearComb::constant(Fp::new((val >> (8 * k)) & 0xFF)))
}

fn const_u32_sp_lcs(val: u32) -> [LinearComb; 4] {
    std::array::from_fn(|k| LinearComb::constant(Fp::new(sp8_u32((val >> (8 * k)) & 0xFF))))
}

fn const_u32_hi_lcs(val: u32, s: u32) -> [LinearComb; 4] {
    std::array::from_fn(|k| LinearComb::constant(Fp::new(sp_hi((val >> (8 * k)) & 0xFF, s))))
}

#[derive(Clone, Copy)]
enum RegA {
    Const(u32),
    Dyn {
        bytes: Word32Bytes,
        sp: [Var; 4],
        hi2: [Var; 4],
        hi5: [Var; 4],
        hi6: [Var; 4],
    },
    Plain(Word32Bytes),
}

impl RegA {
    fn to_plain(self) -> PlainWord32 {
        match self {
            RegA::Const(v) => PlainWord32::Const(v),
            RegA::Dyn { bytes, .. } | RegA::Plain(bytes) => PlainWord32::Dyn(bytes),
        }
    }
    fn sp_lcs(&self) -> [LinearComb; 4] {
        match *self {
            RegA::Const(v) => const_u32_sp_lcs(v),
            RegA::Dyn { sp, .. } => std::array::from_fn(|k| LinearComb::var(sp[k])),
            RegA::Plain(_) => unreachable!(),
        }
    }
    fn hi2_lcs(&self) -> [LinearComb; 4] {
        match *self {
            RegA::Const(v) => const_u32_hi_lcs(v, 2),
            RegA::Dyn { hi2, .. } => std::array::from_fn(|k| LinearComb::var(hi2[k])),
            RegA::Plain(_) => unreachable!(),
        }
    }
    fn hi5_lcs(&self) -> [LinearComb; 4] {
        match *self {
            RegA::Const(v) => const_u32_hi_lcs(v, 5),
            RegA::Dyn { hi5, .. } => std::array::from_fn(|k| LinearComb::var(hi5[k])),
            RegA::Plain(_) => unreachable!(),
        }
    }
    fn hi6_lcs(&self) -> [LinearComb; 4] {
        match *self {
            RegA::Const(v) => const_u32_hi_lcs(v, 6),
            RegA::Dyn { hi6, .. } => std::array::from_fn(|k| LinearComb::var(hi6[k])),
            RegA::Plain(_) => unreachable!(),
        }
    }
}

#[derive(Clone, Copy)]
enum RegE {
    Const(u32),
    Dyn {
        bytes: Word32Bytes,
        sp: [Var; 4],
        hi1: [Var; 4],
        hi3: [Var; 4],
        hi6: [Var; 4],
    },
    Plain(Word32Bytes),
}

impl RegE {
    fn to_plain(self) -> PlainWord32 {
        match self {
            RegE::Const(v) => PlainWord32::Const(v),
            RegE::Dyn { bytes, .. } | RegE::Plain(bytes) => PlainWord32::Dyn(bytes),
        }
    }
    fn sp_lcs(&self) -> [LinearComb; 4] {
        match *self {
            RegE::Const(v) => const_u32_sp_lcs(v),
            RegE::Dyn { sp, .. } => std::array::from_fn(|k| LinearComb::var(sp[k])),
            RegE::Plain(_) => unreachable!(),
        }
    }
    fn hi1_lcs(&self) -> [LinearComb; 4] {
        match *self {
            RegE::Const(v) => const_u32_hi_lcs(v, 1),
            RegE::Dyn { hi1, .. } => std::array::from_fn(|k| LinearComb::var(hi1[k])),
            RegE::Plain(_) => unreachable!(),
        }
    }
    fn hi3_lcs(&self) -> [LinearComb; 4] {
        match *self {
            RegE::Const(v) => const_u32_hi_lcs(v, 3),
            RegE::Dyn { hi3, .. } => std::array::from_fn(|k| LinearComb::var(hi3[k])),
            RegE::Plain(_) => unreachable!(),
        }
    }
    fn hi6_lcs(&self) -> [LinearComb; 4] {
        match *self {
            RegE::Const(v) => const_u32_hi_lcs(v, 6),
            RegE::Dyn { hi6, .. } => std::array::from_fn(|k| LinearComb::var(hi6[k])),
            RegE::Plain(_) => unreachable!(),
        }
    }
}

#[derive(Clone, Copy)]
enum PlainWord32 {
    Const(u32),
    Dyn(Word32Bytes),
}

impl PlainWord32 {
    fn eval(&self, cs: &ConstraintSystem) -> u32 {
        match *self {
            PlainWord32::Const(v) => v,
            PlainWord32::Dyn(b) => eval_word32(cs, &b),
        }
    }
    fn to_lcs(&self) -> [LinearComb; 4] {
        match *self {
            PlainWord32::Const(v) => const_u32_lcs(v),
            PlainWord32::Dyn(b) => word32_to_lcs(&b),
        }
    }
}

#[derive(Clone, Copy)]
enum WordW {
    Const(u32),
    Plain(Word32Bytes),
    S0Only {
        bytes: Word32Bytes,
        sp: [Var; 4],
        hi2: [Var; 4],
        hi3_0: Var,
        hi7_0: Var,
        h37_hi: [Var; 3],
    },
    S1Only {
        bytes: Word32Bytes,
        sp: [Var; 4],
        hi2: [Var; 4],
        h13: [Var; 4],
    },
    Both {
        bytes: Word32Bytes,
        sp: [Var; 4],
        hi2: [Var; 4],
        hi1_0: Var,
        hi3_0: Var,
        hi7_0: Var,
        h13_hi: [Var; 3],
        h37_hi: [Var; 3],
    },
}

impl WordW {
    fn eval(&self, cs: &ConstraintSystem) -> u32 {
        match *self {
            WordW::Const(v) => v,
            WordW::Plain(b)
            | WordW::S0Only { bytes: b, .. }
            | WordW::S1Only { bytes: b, .. }
            | WordW::Both { bytes: b, .. } => eval_word32(cs, &b),
        }
    }

    fn to_lcs(&self) -> [LinearComb; 4] {
        match *self {
            WordW::Const(v) => const_u32_lcs(v),
            WordW::Plain(b)
            | WordW::S0Only { bytes: b, .. }
            | WordW::S1Only { bytes: b, .. }
            | WordW::Both { bytes: b, .. } => word32_to_lcs(&b),
        }
    }

    /// Compute `s0(W) = ROTR(W, 7) ^ ROTR(W, 18) ^ SHR(W, 3)` using fused `h37 = hi3 + hi7`!
    fn s0_lcs(&self, cs: &mut ConstraintSystem, id_xor8: u32) -> [LinearComb; 4] {
        match *self {
            WordW::Const(v) => {
                let s0 = v.rotate_right(7) ^ v.rotate_right(18) ^ (v >> 3);
                const_u32_lcs(s0)
            }
            WordW::S0Only { sp, hi2, hi3_0, hi7_0, h37_hi, .. }
            | WordW::Both { sp, hi2, hi3_0, hi7_0, h37_hi, .. } => {
                let sp_lc: [LinearComb; 4] = std::array::from_fn(|k| LinearComb::var(sp[k]));
                let hi2_lc: [LinearComb; 4] = std::array::from_fn(|k| LinearComb::var(hi2[k]));
                let r18 = rotr_sparse_lcs(&sp_lc, &hi2_lc, 18);
                let mut sum: [LinearComb; 4] = r18;
                // Exact fused `ROTR(7) + SHR(3)`:
                // k=0: hi7[0] + hi3[0] + 1028*sp[1] - 65536*h37[1]
                sum[0].add_term(hi7_0, Fp::ONE);
                sum[0].add_term(hi3_0, Fp::ONE);
                sum[0].add_term(sp[1], Fp::new(1028));
                sum[0].add_term(h37_hi[0], -Fp::new(65536));
                // k=1: h37[1] + 1028*sp[2] - 65536*h37[2]
                sum[1].add_term(h37_hi[0], Fp::ONE);
                sum[1].add_term(sp[2], Fp::new(1028));
                sum[1].add_term(h37_hi[1], -Fp::new(65536));
                // k=2: h37[2] + 1028*sp[3] - 65536*h37[3]
                sum[2].add_term(h37_hi[1], Fp::ONE);
                sum[2].add_term(sp[3], Fp::new(1028));
                sum[2].add_term(h37_hi[2], -Fp::new(65536));
                // k=3: h37[3] + 4*sp[0] - 65536*hi7[0]
                sum[3].add_term(h37_hi[2], Fp::ONE);
                sum[3].add_term(sp[0], Fp::new(4));
                sum[3].add_term(hi7_0, -Fp::new(65536));
                unpack_xor8_word(cs, id_xor8, &sum)
            }
            _ => unreachable!("s0 called on non-s0 W word"),
        }
    }

    /// Compute `s1(W) = ROTR(W, 17) ^ ROTR(W, 19) ^ SHR(W, 10)` using fused `h13 = hi1 + hi3`!
    fn s1_lcs(&self, cs: &mut ConstraintSystem, id_xor8: u32) -> [LinearComb; 4] {
        match *self {
            WordW::Const(v) => {
                let s1 = v.rotate_right(17) ^ v.rotate_right(19) ^ (v >> 10);
                const_u32_lcs(s1)
            }
            WordW::S1Only { sp, hi2, h13, .. } => {
                let h13_lc: [LinearComb; 4] = std::array::from_fn(|k| LinearComb::var(h13[k]));
                Self::s1_from_fused(cs, id_xor8, sp, hi2, &h13_lc)
            }
            WordW::Both { sp, hi2, hi1_0, hi3_0, h13_hi, .. } => {
                let mut h13_0 = LinearComb::var(hi1_0);
                h13_0.add_term(hi3_0, Fp::ONE);
                let h13_lc = [
                    h13_0,
                    LinearComb::var(h13_hi[0]),
                    LinearComb::var(h13_hi[1]),
                    LinearComb::var(h13_hi[2]),
                ];
                Self::s1_from_fused(cs, id_xor8, sp, hi2, &h13_lc)
            }
            _ => unreachable!("s1 called on non-s1 W word"),
        }
    }

    fn s1_from_fused(
        cs: &mut ConstraintSystem,
        id_xor8: u32,
        sp: [Var; 4],
        hi2: [Var; 4],
        h13_lc: &[LinearComb; 4],
    ) -> [LinearComb; 4] {
        // Exact fused `ROTR(17) + ROTR(19)`:
        // k: h13[(k+2)%4] + 17408*sp[(k+3)%4] - 65536*h13[(k+3)%4]
        let mut sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = h13_lc[(k + 2) % 4].clone();
            lc.add_term(sp[(k + 3) % 4], Fp::new(17408));
            lc.add_lc(&h13_lc[(k + 3) % 4], -Fp::new(65536));
            lc
        });
        // Add `SHR(10)` (`q=1, s=2`, `shift_mult=4096`):
        sum[0].add_term(hi2[1], Fp::ONE);
        sum[0].add_term(sp[2], Fp::new(4096));
        sum[0].add_term(hi2[2], -Fp::new(65536));
        sum[1].add_term(hi2[2], Fp::ONE);
        sum[1].add_term(sp[3], Fp::new(4096));
        sum[1].add_term(hi2[3], -Fp::new(65536));
        sum[2].add_term(hi2[3], Fp::ONE);
        unpack_xor8_word(cs, id_xor8, &sum)
    }
}

fn prepare_sha256_a(cs: &mut ConstraintSystem, id_a: u32, bytes: Word32Bytes) -> RegA {
    let (mut sp, mut hi2, mut hi5, mut hi6) = ([0; 4], [0; 4], [0; 4], [0; 4]);
    for i in 0..4 {
        let b = cs.z[bytes[i]].0;
        sp[i] = cs.alloc_witness(Fp::new(sp8_u32(b)));
        hi2[i] = cs.alloc_witness(Fp::new(sp_hi(b, 2)));
        hi5[i] = cs.alloc_witness(Fp::new(sp_hi(b, 5)));
        hi6[i] = cs.alloc_witness(Fp::new(sp_hi(b, 6)));
        cs.add_lookup(
            id_a,
            vec![
                LinearComb::var(bytes[i]),
                LinearComb::var(sp[i]),
                LinearComb::var(hi2[i]),
                LinearComb::var(hi5[i]),
                LinearComb::var(hi6[i]),
            ],
        );
    }
    RegA::Dyn { bytes, sp, hi2, hi5, hi6 }
}

fn prepare_sha256_e(cs: &mut ConstraintSystem, id_e: u32, bytes: Word32Bytes) -> RegE {
    let (mut sp, mut hi1, mut hi3, mut hi6) = ([0; 4], [0; 4], [0; 4], [0; 4]);
    for i in 0..4 {
        let b = cs.z[bytes[i]].0;
        sp[i] = cs.alloc_witness(Fp::new(sp8_u32(b)));
        hi1[i] = cs.alloc_witness(Fp::new(sp_hi(b, 1)));
        hi3[i] = cs.alloc_witness(Fp::new(sp_hi(b, 3)));
        hi6[i] = cs.alloc_witness(Fp::new(sp_hi(b, 6)));
        cs.add_lookup(
            id_e,
            vec![
                LinearComb::var(bytes[i]),
                LinearComb::var(sp[i]),
                LinearComb::var(hi1[i]),
                LinearComb::var(hi3[i]),
                LinearComb::var(hi6[i]),
            ],
        );
    }
    RegE::Dyn { bytes, sp, hi1, hi3, hi6 }
}

fn prepare_w_role(
    cs: &mut ConstraintSystem,
    tids: Sha256TableIds,
    idx: usize,
    bytes: Word32Bytes,
) -> WordW {
    // Role schedule:
    //   0, 62, 63   -> Plain (never rotated; bytes >= 62 range-checked via T_byte)
    //   1..14       -> S0Only (`W[i-15]` only; never `W[i-2]`!)
    //   14..49      -> Both (`W[i-15]` AND `W[i-2]`)
    //   49..62      -> S1Only (`W[i-2]` only; never `W[i-15]`!)
    if idx == 0 {
        return WordW::Plain(bytes);
    }
    if idx >= 62 {
        for &bv in &bytes {
            enforce_byte(cs, tids.id_byte, bv);
        }
        return WordW::Plain(bytes);
    }
    if idx < 14 {
        let (mut sp, mut hi2, mut h37_hi) = ([0; 4], [0; 4], [0; 3]);
        let b0 = cs.z[bytes[0]].0;
        sp[0] = cs.alloc_witness(Fp::new(sp8_u32(b0)));
        hi2[0] = cs.alloc_witness(Fp::new(sp_hi(b0, 2)));
        let hi3_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 3)));
        let hi7_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 7)));
        cs.add_lookup(
            tids.id_w_s0_b0,
            vec![
                LinearComb::var(bytes[0]),
                LinearComb::var(sp[0]),
                LinearComb::var(hi2[0]),
                LinearComb::var(hi3_0),
                LinearComb::var(hi7_0),
            ],
        );
        for k in 1..4 {
            let b = cs.z[bytes[k]].0;
            sp[k] = cs.alloc_witness(Fp::new(sp8_u32(b)));
            hi2[k] = cs.alloc_witness(Fp::new(sp_hi(b, 2)));
            h37_hi[k - 1] = cs.alloc_witness(Fp::new(sp_hi(b, 3) + sp_hi(b, 7)));
            cs.add_lookup(
                tids.id_w_s0_hi,
                vec![
                    LinearComb::var(bytes[k]),
                    LinearComb::var(sp[k]),
                    LinearComb::var(hi2[k]),
                    LinearComb::var(h37_hi[k - 1]),
                ],
            );
        }
        WordW::S0Only { bytes, sp, hi2, hi3_0, hi7_0, h37_hi }
    } else if idx >= 49 {
        let (mut sp, mut hi2, mut h13) = ([0; 4], [0; 4], [0; 4]);
        for k in 0..4 {
            let b = cs.z[bytes[k]].0;
            sp[k] = cs.alloc_witness(Fp::new(sp8_u32(b)));
            hi2[k] = cs.alloc_witness(Fp::new(sp_hi(b, 2)));
            h13[k] = cs.alloc_witness(Fp::new(sp_hi(b, 1) + sp_hi(b, 3)));
            cs.add_lookup(
                tids.id_w_s1,
                vec![
                    LinearComb::var(bytes[k]),
                    LinearComb::var(sp[k]),
                    LinearComb::var(hi2[k]),
                    LinearComb::var(h13[k]),
                ],
            );
        }
        WordW::S1Only { bytes, sp, hi2, h13 }
    } else {
        let (mut sp, mut hi2, mut h13_hi, mut h37_hi) = ([0; 4], [0; 4], [0; 3], [0; 3]);
        let b0 = cs.z[bytes[0]].0;
        sp[0] = cs.alloc_witness(Fp::new(sp8_u32(b0)));
        let hi1_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 1)));
        hi2[0] = cs.alloc_witness(Fp::new(sp_hi(b0, 2)));
        let hi3_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 3)));
        let hi7_0 = cs.alloc_witness(Fp::new(sp_hi(b0, 7)));
        cs.add_lookup(
            tids.id_w_both_b0,
            vec![
                LinearComb::var(bytes[0]),
                LinearComb::var(sp[0]),
                LinearComb::var(hi1_0),
                LinearComb::var(hi2[0]),
                LinearComb::var(hi3_0),
                LinearComb::var(hi7_0),
            ],
        );
        for k in 1..4 {
            let b = cs.z[bytes[k]].0;
            sp[k] = cs.alloc_witness(Fp::new(sp8_u32(b)));
            hi2[k] = cs.alloc_witness(Fp::new(sp_hi(b, 2)));
            h13_hi[k - 1] = cs.alloc_witness(Fp::new(sp_hi(b, 1) + sp_hi(b, 3)));
            h37_hi[k - 1] = cs.alloc_witness(Fp::new(sp_hi(b, 3) + sp_hi(b, 7)));
            cs.add_lookup(
                tids.id_w_both_hi,
                vec![
                    LinearComb::var(bytes[k]),
                    LinearComb::var(sp[k]),
                    LinearComb::var(hi2[k]),
                    LinearComb::var(h13_hi[k - 1]),
                    LinearComb::var(h37_hi[k - 1]),
                ],
            );
        }
        WordW::Both { bytes, sp, hi2, hi1_0, hi3_0, hi7_0, h13_hi, h37_hi }
    }
}

#[derive(Clone, Copy)]
enum BlockByte {
    Const(u8),
    Dyn(Var),
}

fn gadget_sha256_compress_const_iv(
    cs: &mut ConstraintSystem,
    tids: Sha256TableIds,
    iv: [u32; 8],
    block_be: &[BlockByte; 64],
) -> [Word32Bytes; 8] {
    let mut w_words: Vec<WordW> = Vec::with_capacity(64);
    for i in 0..16usize {
        let chunk = &block_be[4 * i..4 * i + 4];
        if let (
            BlockByte::Const(b3),
            BlockByte::Const(b2),
            BlockByte::Const(b1),
            BlockByte::Const(b0),
        ) = (chunk[0], chunk[1], chunk[2], chunk[3])
        {
            w_words.push(WordW::Const(u32::from_be_bytes([b3, b2, b1, b0])));
        } else {
            let le_bytes: Word32Bytes = std::array::from_fn(|j| match chunk[3 - j] {
                BlockByte::Dyn(v) => v,
                BlockByte::Const(c) => {
                    let v = cs.alloc_witness(Fp::new(c as u32));
                    cs.enforce_eq(LinearComb::var(v), LinearComb::constant(Fp::new(c as u32)));
                    v
                }
            });
            w_words.push(prepare_w_role(cs, tids, i, le_bytes));
        }
    }

    for i in 16..64usize {
        let s0_lc = w_words[i - 15].s0_lcs(cs, tids.id_xor8);
        let s1_lc = w_words[i - 2].s1_lcs(cs, tids.id_xor8);

        let w_val = w_words[i - 16]
            .eval(cs)
            .wrapping_add(eval_lcs32(cs, &s0_lc))
            .wrapping_add(w_words[i - 7].eval(cs))
            .wrapping_add(eval_lcs32(cs, &s1_lc));
        let out_b: Word32Bytes =
            std::array::from_fn(|k| cs.alloc_witness(Fp::new((w_val >> (8 * k)) & 0xFF)));
        let op1 = w_words[i - 16].to_lcs();
        let op3 = w_words[i - 7].to_lcs();
        enforce_add_mod32(cs, tids.id_byte, &[&op1, &s0_lc, &op3, &s1_lc], 0, &out_b);
        w_words.push(prepare_w_role(cs, tids, i, out_b));
    }

    let mut a = RegA::Const(iv[0]);
    let mut b = RegA::Const(iv[1]);
    let mut c = RegA::Const(iv[2]);
    let mut d = PlainWord32::Const(iv[3]);
    let mut e = RegE::Const(iv[4]);
    let mut f = RegE::Const(iv[5]);
    let mut g = RegE::Const(iv[6]);
    let mut h = PlainWord32::Const(iv[7]);

    for i in 0..64usize {
        let e_sp = e.sp_lcs();
        let e6 = rotr_sparse_lcs(&e_sp, &e.hi6_lcs(), 6);
        let e11 = rotr_sparse_lcs(&e_sp, &e.hi3_lcs(), 11);
        let e25 = rotr_sparse_lcs(&e_sp, &e.hi1_lcs(), 25);
        let s1_sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = e6[k].clone();
            lc.add_lc(&e11[k], Fp::ONE);
            lc.add_lc(&e25[k], Fp::ONE);
            lc
        });
        let s1_lc = unpack_xor8_word(cs, tids.id_xor8, &s1_sum);
        let ch_lcs = gadget_ch_sparse_lcs(cs, tids.id_and8, &e_sp, &f.sp_lcs(), &g.sp_lcs());

        let a_sp = a.sp_lcs();
        let a2 = rotr_sparse_lcs(&a_sp, &a.hi2_lcs(), 2);
        let a13 = rotr_sparse_lcs(&a_sp, &a.hi5_lcs(), 13);
        let a22 = rotr_sparse_lcs(&a_sp, &a.hi6_lcs(), 22);
        let s0_sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = a2[k].clone();
            lc.add_lc(&a13[k], Fp::ONE);
            lc.add_lc(&a22[k], Fp::ONE);
            lc
        });
        let s0_lc = unpack_xor8_word(cs, tids.id_xor8, &s0_sum);

        let b_sp = b.sp_lcs();
        let c_sp = c.sp_lcs();
        let maj_sum: [LinearComb; 4] = std::array::from_fn(|k| {
            let mut lc = a_sp[k].clone();
            lc.add_lc(&b_sp[k], Fp::ONE);
            lc.add_lc(&c_sp[k], Fp::ONE);
            lc
        });
        let maj_lc = unpack_maj4_word(cs, tids.id_maj4, &maj_sum);

        let t1_val = h
            .eval(cs)
            .wrapping_add(eval_lcs32(cs, &s1_lc))
            .wrapping_add(eval_lcs32(cs, &ch_lcs))
            .wrapping_add(SHA256_K[i])
            .wrapping_add(w_words[i].eval(cs));
        let e_new_val = d.eval(cs).wrapping_add(t1_val);
        let a_new_val = t1_val
            .wrapping_add(eval_lcs32(cs, &s0_lc))
            .wrapping_add(eval_lcs32(cs, &maj_lc));

        let e_new_b: Word32Bytes =
            std::array::from_fn(|k| cs.alloc_witness(Fp::new((e_new_val >> (8 * k)) & 0xFF)));
        let a_new_b: Word32Bytes =
            std::array::from_fn(|k| cs.alloc_witness(Fp::new((a_new_val >> (8 * k)) & 0xFF)));

        let e_new = if i < 63 {
            prepare_sha256_e(cs, tids.id_sha256_e, e_new_b)
        } else {
            for &bv in &e_new_b {
                enforce_byte(cs, tids.id_byte, bv);
            }
            RegE::Plain(e_new_b)
        };
        let a_new = if i < 63 {
            prepare_sha256_a(cs, tids.id_sha256_a, a_new_b)
        } else {
            for &bv in &a_new_b {
                enforce_byte(cs, tids.id_byte, bv);
            }
            RegA::Plain(a_new_b)
        };

        let d_lc = d.to_lcs();
        let h_lc = h.to_lcs();
        let w_lc = w_words[i].to_lcs();

        enforce_add_mod32(
            cs,
            tids.id_byte,
            &[&d_lc, &h_lc, &s1_lc, &ch_lcs, &w_lc],
            SHA256_K[i],
            &e_new_b,
        );
        enforce_add_mod32(
            cs,
            tids.id_byte,
            &[&h_lc, &s1_lc, &ch_lcs, &w_lc, &s0_lc, &maj_lc],
            SHA256_K[i],
            &a_new_b,
        );

        h = g.to_plain();
        g = f;
        f = e;
        e = e_new;
        d = c.to_plain();
        c = b;
        b = a;
        a = a_new;
    }

    let final_work = [
        a.to_plain(),
        b.to_plain(),
        c.to_plain(),
        d,
        e.to_plain(),
        f.to_plain(),
        g.to_plain(),
        h,
    ];
    std::array::from_fn(|idx| {
        let sum_val = iv[idx].wrapping_add(final_work[idx].eval(cs));
        let out_b: Word32Bytes = std::array::from_fn(|k| {
            let v = cs.alloc_witness(Fp::new((sum_val >> (8 * k)) & 0xFF));
            enforce_byte(cs, tids.id_byte, v);
            v
        });
        let op2 = final_work[idx].to_lcs();
        enforce_add_mod32(cs, tids.id_byte, &[&op2], iv[idx], &out_b);
        out_b
    })
}

pub fn sha256_state_to_be_bytes(st: &[Word32Bytes; 8]) -> [Var; 32] {
    std::array::from_fn(|i| st[i / 4][3 - (i % 4)])
}

/// Precompute the exact BIP-340 tagged-hash midstate `SHA256_compress(IV, H(tag) || H(tag))`.
pub fn bip340_tag_midstate(tag: &str) -> [u32; 8] {
    let th = sha256(tag.as_bytes());
    let mut blk0 = [0u8; 64];
    blk0[0..32].copy_from_slice(&th);
    blk0[32..64].copy_from_slice(&th);
    let mut st = SHA256_IV;
    sha256_compress(&mut st, &blk0);
    st
}

/// Single-block BIP-340 tagged hash for payloads `<= 55` bytes (e.g. 32B nullifier, 40B leaf),
/// propagating constant padding and length words with ZERO witness vars!
pub fn gadget_tagged_hash_short(
    cs: &mut ConstraintSystem,
    tids: Sha256TableIds,
    tag: &str,
    msg: &[Var],
) -> [Var; 32] {
    assert!(msg.len() <= 55);
    let iv = bip340_tag_midstate(tag);
    let total_bits = (64u64 + msg.len() as u64) * 8;
    let len_be = total_bits.to_be_bytes();
    let mut blk = [BlockByte::Const(0); 64];
    for (i, &mv) in msg.iter().enumerate() {
        blk[i] = BlockByte::Dyn(mv);
    }
    blk[msg.len()] = BlockByte::Const(0x80);
    for i in 0..8 {
        blk[56 + i] = BlockByte::Const(len_be[i]);
    }
    let st_out = gadget_sha256_compress_const_iv(cs, tids, iv, &blk);
    sha256_state_to_be_bytes(&st_out)
}

/// Single-block domain-separated FIPS 180-4 compression over exact 64 bytes (`left || right`)
/// using a fixed nothing-up-my-sleeve `domain_iv` (`PQ_SER_IV` or `PQ_NODE_IV`).
pub fn gadget_sha256_domain_64(
    cs: &mut ConstraintSystem,
    tids: Sha256TableIds,
    domain_iv: [u32; 8],
    left: &[Var; 32],
    right: &[Var; 32],
) -> [Var; 32] {
    let mut blk = [BlockByte::Const(0); 64];
    for i in 0..32 {
        blk[i] = BlockByte::Dyn(left[i]);
        blk[32 + i] = BlockByte::Dyn(right[i]);
    }
    let st_out = gadget_sha256_compress_const_iv(cs, tids, domain_iv, &blk);
    sha256_state_to_be_bytes(&st_out)
}
