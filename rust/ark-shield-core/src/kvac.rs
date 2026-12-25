//! Unified Crypto-Agile Hardened Homomorphic Adaptor-KVAC (`HA-KVAC`),
//! parameterized over ANY `G: PrimeGroup` (`Secp256k1Group` and `P521Group`).
//!
//! **Side-channel disclaimer (NOT constant-time):** This pure-Rust reference crate uses
//! variable-time field, scalar, and point arithmetic in `secp_group` / `p521_group`. Production
//! `bark` deployments MUST use an audited constant-time curve backend (`k256` or
//! `secp256k1-zkp` FFI) for all secret-key, issuer-MAC, blinding-factor, and proving operations.
//!
//! One credential engine powers BOTH:
//! - **Locked OAFE credentials** (`lock_point = Some(alpha * Y_batch + beta * G)`): Phase 1,
//!   Phase 2a `OafeReissue` (`1..=16 -> 1..=4` with `AggregatedBulletproof51`), and Phase 2b `ShowDirect`.
//! - **Unlocked credentials** (`lock_point = None`, i.e. `O`): plain CMZ14 `MAC_GGM` specialization
//!   for epoch-scoped Anti-DoS tickets (`AntiDosPresentation`, `314 B` wire) and the optional
//!   zero-`cosignerd` interactive `WsArkCoordinator` mode.
//!
//! Security hardenings enforced unconditionally:
//! 1. **ElGamal re-randomization (`r_iss`)** in `E1_tilde` and `E2_tilde` blocks `e1_tilde` linear inflation.
//! 2. **Issuer-additive nullifier shift (`s_asp != 0`)** (`m2 = nu + s_asp mod q`) blocks sibling subtraction.
//! 3. **Explicit `prove_y_dlog` & 8-eq `HonestIssueProof`** binds global `X3_g / X3_h` and optional
//!    `dlog_G(Y_batch)` without releasing `x3 * Y_batch` separately; `expect_y_dlog = false`
//!    enforces `s_y == 0` and exact `resp.y_pt == expected_lock_point`.
//! 4. **Additive adaptor blinding (`T = z * lock_point + delta * G`)** + Pedersen `C_V` blinding
//!    (`r_v * G`) preserves exact 0-bit post-extraction unlinkability (and reduces cleanly to
//!    plain CMZ14 when `t_pt = None`, `s_delta = 0`).
//! 5. **Fresh `asp_nonce`-derived `merge_weight`** blocks `T'_A + T'_B = O` merge cancellation.
//! 6. **`AggregatedBulletproof51` sole range proof** (`688 B` `m=1`, `754 B` `m=2`, `820 B` `m=4`);
//!    zero legacy AOS51 range proofs and structurally zero Phase-2 `fee_sats`.
//! 7. **Strict input validation & `Drop` zeroization** reject identity points, `user_pk ∈ {H, H_nf}`,
//!    revealed-`m1` `resp_m1 != 0` malleability, out-of-range values `>= VALUE_BOUND`, and `v == O`.

use std::any::{Any, TypeId};
use std::collections::HashSet;
use std::sync::OnceLock;

use rand::RngCore;
use zeroize::Zeroize;

use crate::bulletproof::{AggBpGens, AggregatedBulletproof51};
use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
#[cfg(feature = "p521")]
use crate::p521_group::P521Group;
use crate::secp_group::{Secp256k1Group, VALUE_BOUND};

/// Maximum number of input credentials merged in one `HaReissueRequest`.
pub const MAX_OAFE_REISSUE_INPUTS: usize = 16;

/// Alias for [`MAX_OAFE_REISSUE_INPUTS`].
pub const MAX_KVAC_REISSUE_ITEMS: usize = MAX_OAFE_REISSUE_INPUTS;

/// Maximum number of output credentials created in one `HaReissueRequest` (`AggregatedBulletproof51`).
pub const MAX_OAFE_REISSUE_OUTPUTS: usize = 4;

/// Public NUMS generators for `HA-KVAC` (`G = GENERATOR`, `H`, `H_nf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KvacGens<G: PrimeGroup> {
    pub g: G::Point,
    pub h: G::Point,
    pub h_nf: G::Point,
}

impl<G: PrimeGroup> KvacGens<G> {
    fn derive_uncached() -> Self {
        Self {
            g: G::Point::GENERATOR,
            h: G::Point::hash_to_curve("BarkShield/KVAC/H/v1", b"pedersen-blinding-generator"),
            h_nf: G::Point::hash_to_curve("BarkShield/KVAC/H_nf/v1", b"nullifier-generator"),
        }
    }

    /// Process-cached NUMS generators for `Secp256k1Group` (and `P521Group` when `feature = "p521"`).
    pub fn standard() -> Self {
        static SECP_GENS: OnceLock<KvacGens<Secp256k1Group>> = OnceLock::new();
        #[cfg(feature = "p521")]
        static P521_GENS: OnceLock<KvacGens<P521Group>> = OnceLock::new();

        let tid = TypeId::of::<G>();
        if tid == TypeId::of::<Secp256k1Group>() {
            let g: &'static dyn Any =
                SECP_GENS.get_or_init(KvacGens::<Secp256k1Group>::derive_uncached);
            return *g
                .downcast_ref::<Self>()
                .expect("TypeId matched Secp256k1Group");
        }
        #[cfg(feature = "p521")]
        if tid == TypeId::of::<P521Group>() {
            let g: &'static dyn Any =
                P521_GENS.get_or_init(KvacGens::<P521Group>::derive_uncached);
            return *g.downcast_ref::<Self>().expect("TypeId matched P521Group");
        }
        Self::derive_uncached()
    }
}

/// ElGamal ciphertext encrypting scalar `m` under user ephemeral key `K = k * G`.
#[derive(Clone, Copy, Debug)]
pub struct ElGamalCt<G: PrimeGroup> {
    pub c1: G::Point,
    pub c2: G::Point,
}

impl<G: PrimeGroup> PartialEq for ElGamalCt<G> {
    fn eq(&self, other: &Self) -> bool {
        self.c1 == other.c1 && self.c2 == other.c2
    }
}

impl<G: PrimeGroup> Eq for ElGamalCt<G> {}

impl<G: PrimeGroup> ElGamalCt<G> {
    pub fn encrypt(user_pk: G::Point, m: G::Scalar, r: G::Scalar) -> Self {
        Self {
            c1: G::Point::GENERATOR.smul(r),
            c2: G::Point::GENERATOR.smul(m).add(user_pk.smul(r)),
        }
    }

    pub fn has_identity(&self) -> bool {
        self.c1.is_identity() || self.c2.is_identity()
    }
}

/// Cryptographic key-isolation mode preventing an unlocked plain-CMZ14 credential (`m1 > 0`)
/// from being replayed as a self-unlockable locked `HA-KVAC` credential (`T = delta * G`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum HaKeyMode {
    Locked,
    Unlocked,
}

/// Issuer secret key `(x0, x1, x2, x3, x0_blind)` for unified `HA-KVAC`, zeroized on drop.
#[derive(Clone)]
pub struct HaIssuerSecretKey<G: PrimeGroup> {
    pub x0: G::Scalar,
    pub x1: G::Scalar,
    pub x2: G::Scalar,
    pub x3: G::Scalar,
    pub x0_blind: G::Scalar,
    pub mode: HaKeyMode,
}

impl<G: PrimeGroup> Drop for HaIssuerSecretKey<G> {
    fn drop(&mut self) {
        self.x0.zeroize();
        self.x1.zeroize();
        self.x2.zeroize();
        self.x3.zeroize();
        self.x0_blind.zeroize();
    }
}

/// Issuer public parameters `(C_x0, X1, X2, X3_g, X3_h)`.
#[derive(Clone, Copy, Debug)]
pub struct HaIssuerPublicParams<G: PrimeGroup> {
    pub c_x0: G::Point,
    pub x1_pub: G::Point,
    pub x2_pub: G::Point,
    pub x3_g: G::Point,
    pub x3_h: G::Point,
}

impl<G: PrimeGroup> PartialEq for HaIssuerPublicParams<G> {
    fn eq(&self, other: &Self) -> bool {
        self.c_x0 == other.c_x0
            && self.x1_pub == other.x1_pub
            && self.x2_pub == other.x2_pub
            && self.x3_g == other.x3_g
            && self.x3_h == other.x3_h
    }
}

impl<G: PrimeGroup> Eq for HaIssuerPublicParams<G> {}

impl<G: PrimeGroup> HaIssuerPublicParams<G> {
    pub fn to_bytes_vec(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(G::Point::COMPRESSED_LEN * 5);
        out.extend_from_slice(&self.c_x0.to_compressed_vec());
        out.extend_from_slice(&self.x1_pub.to_compressed_vec());
        out.extend_from_slice(&self.x2_pub.to_compressed_vec());
        out.extend_from_slice(&self.x3_g.to_compressed_vec());
        out.extend_from_slice(&self.x3_h.to_compressed_vec());
        out
    }

    pub fn has_identity(&self) -> bool {
        self.c_x0.is_identity()
            || self.x1_pub.is_identity()
            || self.x2_pub.is_identity()
            || self.x3_g.is_identity()
            || self.x3_h.is_identity()
    }
}

impl<G: PrimeGroup> HaIssuerSecretKey<G> {
    /// Sample a locked-mode issuer secret key (for OAFE rounds; refuses unlocked issuance/verify).
    pub fn random_locked<R: RngCore>(rng: &mut R) -> Self {
        Self {
            x0: G::Scalar::random(rng),
            x1: G::Scalar::random(rng),
            x2: G::Scalar::random(rng),
            x3: G::Scalar::random(rng),
            x0_blind: G::Scalar::random(rng),
            mode: HaKeyMode::Locked,
        }
    }

    /// Sample an unlocked-mode issuer secret key (for Anti-DoS / interactive `WsArkCoordinator`).
    pub fn random_unlocked<R: RngCore>(rng: &mut R) -> Self {
        Self {
            x0: G::Scalar::random(rng),
            x1: G::Scalar::random(rng),
            x2: G::Scalar::random(rng),
            x3: G::Scalar::random(rng),
            x0_blind: G::Scalar::random(rng),
            mode: HaKeyMode::Unlocked,
        }
    }

    /// Default unlocked-mode key constructor (call [`Self::random_locked`] for OAFE value keys).
    pub fn random<R: RngCore>(rng: &mut R) -> Self {
        Self::random_unlocked(rng)
    }

    pub fn public_params(&self, gens: &KvacGens<G>) -> HaIssuerPublicParams<G> {
        HaIssuerPublicParams {
            c_x0: gens.g.smul(self.x0).add(gens.h.smul(self.x0_blind)),
            x1_pub: gens.h.smul(self.x1),
            x2_pub: gens.h.smul(self.x2),
            x3_g: gens.g.smul(self.x3),
            x3_h: gens.h.smul(self.x3),
        }
    }
}

/// Client blinded issuance request `(K_u, ct1(m1), ct2(nu))` + NIZK proof of knowledge.
#[derive(Clone, Debug)]
pub struct HaBlindIssueRequest<G: PrimeGroup> {
    pub user_pk: G::Point,
    pub ct1: ElGamalCt<G>,
    pub ct2: ElGamalCt<G>,
    pub revealed_m1: Option<G::Scalar>,
    pub challenge: G::Scalar,
    pub resp_k: G::Scalar,
    pub resp_m1: G::Scalar,
    pub resp_nu: G::Scalar,
    pub resp_r1: G::Scalar,
    pub resp_r2: G::Scalar,
}

impl<G: PrimeGroup> PartialEq for HaBlindIssueRequest<G> {
    fn eq(&self, other: &Self) -> bool {
        self.user_pk == other.user_pk
            && self.ct1 == other.ct1
            && self.ct2 == other.ct2
            && self.revealed_m1 == other.revealed_m1
            && self.challenge == other.challenge
            && self.resp_k == other.resp_k
            && self.resp_m1 == other.resp_m1
            && self.resp_nu == other.resp_nu
            && self.resp_r1 == other.resp_r1
            && self.resp_r2 == other.resp_r2
    }
}

impl<G: PrimeGroup> Eq for HaBlindIssueRequest<G> {}

/// Secret user state held between `ha_create_blind_issue_request` and `ha_user_verify_and_unblind`.
pub struct HaBlindIssueUserState<G: PrimeGroup> {
    pub k: G::Scalar,
    pub m1: G::Scalar,
    pub nu: G::Scalar,
}

impl<G: PrimeGroup> Drop for HaBlindIssueUserState<G> {
    fn drop(&mut self) {
        self.k.zeroize();
        self.m1.zeroize();
        self.nu.zeroize();
    }
}

/// Issuer hardened response carrying `r_iss` re-randomized ElGamal ciphertexts,
/// issuer-additive nullifier shift `s_asp`, optional lock point `y_pt` (`None` = unlocked `O`),
/// explicit `prove_y_dlog` flag, and 8-eq `HonestIssueProof` (`BarkShield/OAFE/HonestIssue/v2`).
#[derive(Clone, Debug)]
pub struct HaBlindIssueResponse<G: PrimeGroup> {
    pub u: G::Point,
    pub y_pt: Option<G::Point>,
    pub s_asp: G::Scalar,
    pub prove_y_dlog: bool,
    pub p_cx0: G::Point,
    pub p_x1: G::Point,
    pub p_x2: G::Point,
    pub e1_tilde: G::Point,
    pub e2_tilde: G::Point,
    pub chal: G::Scalar,
    pub s_b: G::Scalar,
    pub s_bx0: G::Scalar,
    pub s_bx1: G::Scalar,
    pub s_bx2: G::Scalar,
    pub s_bx0_blind: G::Scalar,
    pub s_x3: G::Scalar,
    pub s_r_iss: G::Scalar,
    pub s_y: G::Scalar,
}

impl<G: PrimeGroup> PartialEq for HaBlindIssueResponse<G> {
    fn eq(&self, other: &Self) -> bool {
        self.u == other.u
            && self.y_pt == other.y_pt
            && self.s_asp == other.s_asp
            && self.prove_y_dlog == other.prove_y_dlog
            && self.p_cx0 == other.p_cx0
            && self.p_x1 == other.p_x1
            && self.p_x2 == other.p_x2
            && self.e1_tilde == other.e1_tilde
            && self.e2_tilde == other.e2_tilde
            && self.chal == other.chal
            && self.s_b == other.s_b
            && self.s_bx0 == other.s_bx0
            && self.s_bx1 == other.s_bx1
            && self.s_bx2 == other.s_bx2
            && self.s_bx0_blind == other.s_bx0_blind
            && self.s_x3 == other.s_x3
            && self.s_r_iss == other.s_r_iss
            && self.s_y == other.s_y
    }
}

impl<G: PrimeGroup> Eq for HaBlindIssueResponse<G> {}

/// Unblinded unified `HA-KVAC` credential held by the user, tracking the affine map
/// `lock_point = alpha * Y_batch + beta * G` (`lock_point = IDENTITY` for unlocked / 0-sat dummy).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HaCredential<G: PrimeGroup> {
    pub m1: u64,
    pub m2: G::Scalar,
    pub u: G::Point,
    pub v: G::Point,
    pub lock_point: G::Point,
    pub alpha: G::Scalar,
    pub beta: G::Scalar,
    pub root_batch_id: Option<[u8; 32]>,
}

impl<G: PrimeGroup> Drop for HaCredential<G> {
    fn drop(&mut self) {
        self.m2.zeroize();
        self.alpha.zeroize();
        self.beta.zeroize();
    }
}

impl<G: PrimeGroup> HaCredential<G> {
    /// Compute the adaptor unlocking secret `t = alpha * y_batch + beta (mod q)`.
    pub fn unlock_secret(&self, y_batch: G::Scalar) -> G::Scalar {
        self.alpha.mul(y_batch).add(self.beta)
    }

    pub fn is_unlocked(&self) -> bool {
        self.lock_point.is_identity()
    }

    pub fn is_dummy(&self) -> bool {
        self.m1 == 0 && self.lock_point.is_identity()
    }
}

/// Deterministic per-output context string shared across reissue build, verify, and unblind.
pub fn ha_reissue_output_ctx(ctx: &[u8], out_idx: usize) -> Vec<u8> {
    [ctx, b"out", &(out_idx as u32).to_be_bytes()].concat()
}

#[allow(clippy::too_many_arguments)]
fn blind_req_challenge<G: PrimeGroup>(
    gens: &KvacGens<G>,
    ctx: &[u8],
    revealed_m1: Option<G::Scalar>,
    user_pk: G::Point,
    ct1: ElGamalCt<G>,
    ct2: ElGamalCt<G>,
    a_pk: G::Point,
    a_11: G::Point,
    a_12: G::Point,
    a_21: G::Point,
    a_22: G::Point,
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (ctx.len() as u32).to_be_bytes();
    let rev_flag = [if revealed_m1.is_some() { 1u8 } else { 0u8 }];
    let rev_bytes = revealed_m1
        .map(|m| m.to_be_bytes_vec())
        .unwrap_or_else(|| vec![0u8; G::Scalar::BYTE_LEN]);
    G::Scalar::hash_to_scalar(
        "BarkShield/OAFE/BlindReq/v1",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            ctx,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &rev_flag,
            &rev_bytes,
            &user_pk.to_compressed_vec(),
            &ct1.c1.to_compressed_vec(),
            &ct1.c2.to_compressed_vec(),
            &ct2.c1.to_compressed_vec(),
            &ct2.c2.to_compressed_vec(),
            &a_pk.to_compressed_vec(),
            &a_11.to_compressed_vec(),
            &a_12.to_compressed_vec(),
            &a_21.to_compressed_vec(),
            &a_22.to_compressed_vec(),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn honest_issue_challenge<G: PrimeGroup>(
    gens: &KvacGens<G>,
    ctx: &[u8],
    pp: &HaIssuerPublicParams<G>,
    req: &HaBlindIssueRequest<G>,
    s_asp: G::Scalar,
    prove_y_dlog: bool,
    u: G::Point,
    y_pt: Option<G::Point>,
    p_cx0: G::Point,
    p_x1: G::Point,
    p_x2: G::Point,
    e1_tilde: G::Point,
    e2_tilde: G::Point,
    t_u: G::Point,
    t_y: G::Point,
    t_b_cx0: G::Point,
    t_b_x1: G::Point,
    t_b_x2: G::Point,
    t_cx0: G::Point,
    t_x1: G::Point,
    t_x2: G::Point,
    t_x3_g: G::Point,
    t_x3_h: G::Point,
    t_e1: G::Point,
    t_e2: G::Point,
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (ctx.len() as u32).to_be_bytes();
    let pp_bytes = pp.to_bytes_vec();
    let prove_y_flag = [if prove_y_dlog { 1u8 } else { 0u8 }];
    let locked_flag = [if y_pt.is_some() { 1u8 } else { 0u8 }];
    let y_bytes = y_pt.map(|p| p.to_compressed_vec()).unwrap_or_default();
    let t_y_bytes = if prove_y_dlog {
        t_y.to_compressed_vec()
    } else {
        vec![0u8; G::Point::COMPRESSED_LEN]
    };
    G::Scalar::hash_to_scalar(
        "BarkShield/OAFE/HonestIssue/v2",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            ctx,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &pp_bytes,
            &req.user_pk.to_compressed_vec(),
            &req.ct1.c1.to_compressed_vec(),
            &req.ct1.c2.to_compressed_vec(),
            &req.ct2.c1.to_compressed_vec(),
            &req.ct2.c2.to_compressed_vec(),
            &s_asp.to_be_bytes_vec(),
            &prove_y_flag,
            &u.to_compressed_vec(),
            &locked_flag,
            &y_bytes,
            &p_cx0.to_compressed_vec(),
            &p_x1.to_compressed_vec(),
            &p_x2.to_compressed_vec(),
            &e1_tilde.to_compressed_vec(),
            &e2_tilde.to_compressed_vec(),
            &t_u.to_compressed_vec(),
            &t_y_bytes,
            &t_b_cx0.to_compressed_vec(),
            &t_b_x1.to_compressed_vec(),
            &t_b_x2.to_compressed_vec(),
            &t_cx0.to_compressed_vec(),
            &t_x1.to_compressed_vec(),
            &t_x2.to_compressed_vec(),
            &t_x3_g.to_compressed_vec(),
            &t_x3_h.to_compressed_vec(),
            &t_e1.to_compressed_vec(),
            &t_e2.to_compressed_vec(),
        ],
    )
}

/// Bundle returned by [`ha_create_blind_issue_request`]: `(req, user_state, r1)`.
pub type BlindIssueRequestBundle<G> = (
    HaBlindIssueRequest<G>,
    HaBlindIssueUserState<G>,
    <G as PrimeGroup>::Scalar,
);

/// Create a blinded `HA-KVAC` issuance request, returning `(req, user_state, r1)`.
/// Caller MUST zeroize `r1` after constructing any `ct1`-to-Pedersen binding proof.
pub fn ha_create_blind_issue_request<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    m1_sats: u64,
    reveal_m1: bool,
    ctx: &[u8],
) -> Result<BlindIssueRequestBundle<G>, &'static str> {
    if m1_sats >= VALUE_BOUND {
        return Err("m1_sats exceeds 51-bit VALUE_BOUND");
    }
    let gens = KvacGens::<G>::standard();
    let m1 = G::Scalar::from_u64(m1_sats);
    let nu = G::Scalar::random(rng);
    let k = G::Scalar::random(rng);
    let user_pk = gens.g.smul(k);
    let r1 = G::Scalar::random(rng);
    let mut r2 = G::Scalar::random(rng);
    let ct1 = ElGamalCt::<G>::encrypt(user_pk, m1, r1);
    let ct2 = ElGamalCt::<G>::encrypt(user_pk, nu, r2);
    let revealed_m1 = if reveal_m1 { Some(m1) } else { None };

    let mut wk = G::Scalar::random(rng);
    let mut wm1 = if reveal_m1 {
        G::Scalar::ZERO
    } else {
        G::Scalar::random(rng)
    };
    let mut wnu = G::Scalar::random(rng);
    let mut wr1 = G::Scalar::random(rng);
    let mut wr2 = G::Scalar::random(rng);

    let a_pk = gens.g.smul(wk);
    let a_11 = gens.g.smul(wr1);
    let a_12 = if reveal_m1 {
        user_pk.smul(wr1)
    } else {
        gens.g.smul(wm1).add(user_pk.smul(wr1))
    };
    let a_21 = gens.g.smul(wr2);
    let a_22 = gens.g.smul(wnu).add(user_pk.smul(wr2));

    let challenge = blind_req_challenge(
        &gens,
        ctx,
        revealed_m1,
        user_pk,
        ct1,
        ct2,
        a_pk,
        a_11,
        a_12,
        a_21,
        a_22,
    );

    let req = HaBlindIssueRequest {
        user_pk,
        ct1,
        ct2,
        revealed_m1,
        challenge,
        resp_k: wk.add(challenge.mul(k)),
        resp_m1: if reveal_m1 {
            G::Scalar::ZERO
        } else {
            wm1.add(challenge.mul(m1))
        },
        resp_nu: wnu.add(challenge.mul(nu)),
        resp_r1: wr1.add(challenge.mul(r1)),
        resp_r2: wr2.add(challenge.mul(r2)),
    };

    r2.zeroize();
    wk.zeroize();
    wm1.zeroize();
    wnu.zeroize();
    wr1.zeroize();
    wr2.zeroize();

    Ok((req, HaBlindIssueUserState { k, m1, nu }, r1))
}

/// Strictly verify a `HaBlindIssueRequest`.
pub fn ha_verify_blind_issue_request<G: PrimeGroup>(
    req: &HaBlindIssueRequest<G>,
    ctx: &[u8],
) -> bool {
    let gens = KvacGens::<G>::standard();
    if req.user_pk.is_identity()
        || req.user_pk == gens.h
        || req.user_pk == gens.h_nf
        || req.ct1.has_identity()
        || req.ct2.has_identity()
    {
        return false;
    }
    if req.revealed_m1.is_some() && !req.resp_m1.is_zero() {
        return false;
    }
    let c = req.challenge;
    let a_pk = gens.g.smul(req.resp_k).sub(req.user_pk.smul(c));
    let a_11 = gens.g.smul(req.resp_r1).sub(req.ct1.c1.smul(c));
    let a_12 = match req.revealed_m1 {
        Some(m1) => req
            .user_pk
            .smul(req.resp_r1)
            .sub(req.ct1.c2.sub(gens.g.smul(m1)).smul(c)),
        None => gens
            .g
            .smul(req.resp_m1)
            .add(req.user_pk.smul(req.resp_r1))
            .sub(req.ct1.c2.smul(c)),
    };
    let a_21 = gens.g.smul(req.resp_r2).sub(req.ct2.c1.smul(c));
    let a_22 = gens
        .g
        .smul(req.resp_nu)
        .add(req.user_pk.smul(req.resp_r2))
        .sub(req.ct2.c2.smul(c));

    let expected = blind_req_challenge(
        &gens,
        ctx,
        req.revealed_m1,
        req.user_pk,
        req.ct1,
        req.ct2,
        a_pk,
        a_11,
        a_12,
        a_21,
        a_22,
    );
    expected == c
}

/// Issue a hardened `HA-KVAC` credential:
/// - `lock_point = Some(Y)` + `prove_y_dlog = Some(y)`: OAFE Phase 1 (binds `Y = y*G`).
/// - `lock_point = Some(T_comb)` + `prove_y_dlog = None`: OAFE Phase 2a reissue (`s_y = 0`).
/// - `lock_point = None` + `prove_y_dlog = None`: unlocked plain-CMZ14 specialization (Anti-DoS / interactive mode).
pub fn ha_issuer_blind_issue<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    sk: &HaIssuerSecretKey<G>,
    req: &HaBlindIssueRequest<G>,
    lock_point: Option<G::Point>,
    prove_y_dlog: Option<G::Scalar>,
    ctx: &[u8],
) -> Result<HaBlindIssueResponse<G>, &'static str> {
    match (lock_point, prove_y_dlog) {
        (None, Some(_)) => {
            return Err("cannot prove dlog of unlocked (None) lock_point");
        }
        (Some(_), _) if sk.mode != HaKeyMode::Locked => {
            return Err("locked HA-KVAC issuance requires HaKeyMode::Locked secret key");
        }
        (None, None) if sk.mode != HaKeyMode::Unlocked => {
            return Err("unlocked HA-KVAC issuance requires HaKeyMode::Unlocked secret key");
        }
        (Some(lp), _) if lp.is_identity() => {
            return Err("HA-KVAC lock_point cannot be identity");
        }
        (Some(lp), Some(y)) => {
            if y.is_zero() || G::Point::GENERATOR.smul(y) != lp {
                return Err("lock_point does not match nonzero y secret");
            }
        }
        (Some(_), None) | (None, None) => {}
    }
    if !ha_verify_blind_issue_request(req, ctx) {
        return Err("invalid HA-KVAC blind issue request");
    }
    let gens = KvacGens::<G>::standard();
    let pp = sk.public_params(&gens);
    if pp.has_identity() {
        return Err("issuer public params contain identity");
    }

    let mut b = G::Scalar::random(rng);
    let mut r_iss = G::Scalar::random(rng);
    let mut s_asp = G::Scalar::random(rng);
    if s_asp.is_zero() {
        s_asp = G::Scalar::ONE;
    }

    let mut bx0 = b.mul(sk.x0);
    let mut bx1 = b.mul(sk.x1);
    let mut bx2 = b.mul(sk.x2);
    let mut bx0_blind = b.mul(sk.x0_blind);

    let u = gens.g.smul(b);
    let p_cx0 = pp.c_x0.smul(b);
    let p_x1 = pp.x1_pub.smul(b);
    let p_x2 = pp.x2_pub.smul(b);

    let e1_tilde = gens
        .g
        .smul(r_iss)
        .add(req.ct1.c1.smul(bx1))
        .add(req.ct2.c1.smul(bx2));
    let mut e2_tilde = req
        .user_pk
        .smul(r_iss)
        .add(gens.g.smul(bx0))
        .add(req.ct1.c2.smul(bx1))
        .add(req.ct2.c2.add(gens.g.smul(s_asp)).smul(bx2));
    if let Some(lp) = lock_point {
        e2_tilde = e2_tilde.add(lp.smul(sk.x3));
    }

    if u.is_identity()
        || p_cx0.is_identity()
        || p_x1.is_identity()
        || p_x2.is_identity()
        || e1_tilde.is_identity()
        || e2_tilde.is_identity()
    {
        b.zeroize();
        r_iss.zeroize();
        s_asp.zeroize();
        bx0.zeroize();
        bx1.zeroize();
        bx2.zeroize();
        bx0_blind.zeroize();
        return Err("degenerate identity point in HA-KVAC issuance response");
    }

    let has_y = prove_y_dlog.is_some();
    let mut wb = G::Scalar::random(rng);
    let mut w_bx0 = G::Scalar::random(rng);
    let mut w_bx1 = G::Scalar::random(rng);
    let mut w_bx2 = G::Scalar::random(rng);
    let mut w_bx0b = G::Scalar::random(rng);
    let mut w_x3 = G::Scalar::random(rng);
    let mut w_riss = G::Scalar::random(rng);
    let mut w_y = if has_y {
        G::Scalar::random(rng)
    } else {
        G::Scalar::ZERO
    };

    let t_u = gens.g.smul(wb);
    let t_y = if has_y {
        gens.g.smul(w_y)
    } else {
        G::Point::IDENTITY
    };
    let t_b_cx0 = pp.c_x0.smul(wb);
    let t_b_x1 = pp.x1_pub.smul(wb);
    let t_b_x2 = pp.x2_pub.smul(wb);

    let t_cx0 = gens.g.smul(w_bx0).add(gens.h.smul(w_bx0b));
    let t_x1 = gens.h.smul(w_bx1);
    let t_x2 = gens.h.smul(w_bx2);
    let t_x3_g = gens.g.smul(w_x3);
    let t_x3_h = gens.h.smul(w_x3);
    let t_e1 = gens
        .g
        .smul(w_riss)
        .add(req.ct1.c1.smul(w_bx1))
        .add(req.ct2.c1.smul(w_bx2));
    let mut t_e2 = req
        .user_pk
        .smul(w_riss)
        .add(gens.g.smul(w_bx0))
        .add(req.ct1.c2.smul(w_bx1))
        .add(req.ct2.c2.add(gens.g.smul(s_asp)).smul(w_bx2));
    if let Some(lp) = lock_point {
        t_e2 = t_e2.add(lp.smul(w_x3));
    }

    let chal = honest_issue_challenge(
        &gens, ctx, &pp, req, s_asp, has_y, u, lock_point, p_cx0, p_x1, p_x2, e1_tilde, e2_tilde,
        t_u, t_y, t_b_cx0, t_b_x1, t_b_x2, t_cx0, t_x1, t_x2, t_x3_g, t_x3_h, t_e1, t_e2,
    );

    let s_y = match prove_y_dlog {
        Some(y) => w_y.add(chal.mul(y)),
        None => G::Scalar::ZERO,
    };

    let resp = HaBlindIssueResponse {
        u,
        y_pt: lock_point,
        s_asp,
        prove_y_dlog: has_y,
        p_cx0,
        p_x1,
        p_x2,
        e1_tilde,
        e2_tilde,
        chal,
        s_b: wb.add(chal.mul(b)),
        s_bx0: w_bx0.add(chal.mul(bx0)),
        s_bx1: w_bx1.add(chal.mul(bx1)),
        s_bx2: w_bx2.add(chal.mul(bx2)),
        s_bx0_blind: w_bx0b.add(chal.mul(bx0_blind)),
        s_x3: w_x3.add(chal.mul(sk.x3)),
        s_r_iss: w_riss.add(chal.mul(r_iss)),
        s_y,
    };

    b.zeroize();
    r_iss.zeroize();
    s_asp.zeroize();
    bx0.zeroize();
    bx1.zeroize();
    bx2.zeroize();
    bx0_blind.zeroize();
    wb.zeroize();
    w_bx0.zeroize();
    w_bx1.zeroize();
    w_bx2.zeroize();
    w_bx0b.zeroize();
    w_x3.zeroize();
    w_riss.zeroize();
    w_y.zeroize();

    Ok(resp)
}

/// Convenience wrapper issuing an unlocked credential (`lock_point = None`, `prove_y_dlog = None`).
pub fn ha_issuer_blind_issue_unlocked<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    sk: &HaIssuerSecretKey<G>,
    req: &HaBlindIssueRequest<G>,
    ctx: &[u8],
) -> Result<HaBlindIssueResponse<G>, &'static str> {
    ha_issuer_blind_issue(rng, sk, req, None, None, ctx)
}

/// Verify the issuer's 8-equation `HonestIssueProof`, enforce lock-point binding, and unblind.
///
/// - When `expect_y_dlog == true` (OAFE Phase 1): requires `resp.y_pt == Some(Y)` (non-identity),
///   and checks `Y == exp` if `expected_lock_point == Some(exp)`.
/// - When `expect_y_dlog == false`: requires `resp.s_y == 0` AND `resp.y_pt == expected_lock_point`
///   (`Some(t_comb)` for OAFE Phase 2a, `None` for unlocked Anti-DoS / interactive mode).
#[allow(clippy::too_many_arguments)]
pub fn ha_user_verify_and_unblind<G: PrimeGroup>(
    pp: &HaIssuerPublicParams<G>,
    req: &HaBlindIssueRequest<G>,
    resp: &HaBlindIssueResponse<G>,
    user_state: &HaBlindIssueUserState<G>,
    m1_sats: u64,
    expect_y_dlog: bool,
    expected_lock_point: Option<G::Point>,
    alpha: G::Scalar,
    beta: G::Scalar,
    root_batch_id: Option<[u8; 32]>,
    ctx: &[u8],
) -> Result<HaCredential<G>, &'static str> {
    let gens = KvacGens::<G>::standard();
    if m1_sats >= VALUE_BOUND {
        return Err("m1_sats exceeds 51-bit VALUE_BOUND");
    }
    if G::Scalar::from_u64(m1_sats) != user_state.m1 {
        return Err("m1_sats does not match user_state.m1");
    }
    if req.user_pk != gens.g.smul(user_state.k) {
        return Err("req.user_pk does not match user_state.k");
    }
    if pp.has_identity() {
        return Err("issuer pp contains identity");
    }
    if resp.prove_y_dlog != expect_y_dlog {
        return Err("HA-KVAC prove_y_dlog mode mismatch");
    }
    if resp.s_asp.is_zero() {
        return Err("HA-KVAC issuer s_asp cannot be zero");
    }
    if resp.u.is_identity()
        || resp.p_cx0.is_identity()
        || resp.p_x1.is_identity()
        || resp.p_x2.is_identity()
        || resp.e1_tilde.is_identity()
        || resp.e2_tilde.is_identity()
    {
        return Err("issuer response contains identity");
    }
    if let Some(y_pt) = resp.y_pt {
        if y_pt.is_identity() {
            return Err("issuer response y_pt cannot be identity");
        }
    }
    if expect_y_dlog {
        let Some(y_pt) = resp.y_pt else {
            return Err("Phase-1 response missing Y_batch");
        };
        if let Some(exp) = expected_lock_point {
            if y_pt != exp {
                return Err("Phase-1 response Y_batch mismatch");
            }
        }
    } else {
        if !resp.s_y.is_zero() {
            return Err("non-dlog response must have s_y == 0");
        }
        if resp.y_pt != expected_lock_point {
            return Err("response lock_point substitution rejected");
        }
    }

    let c = resp.chal;
    let t_u = gens.g.smul(resp.s_b).sub(resp.u.smul(c));
    let t_y = match (expect_y_dlog, resp.y_pt) {
        (true, Some(y_pt)) => gens.g.smul(resp.s_y).sub(y_pt.smul(c)),
        _ => G::Point::IDENTITY,
    };
    let t_b_cx0 = pp.c_x0.smul(resp.s_b).sub(resp.p_cx0.smul(c));
    let t_b_x1 = pp.x1_pub.smul(resp.s_b).sub(resp.p_x1.smul(c));
    let t_b_x2 = pp.x2_pub.smul(resp.s_b).sub(resp.p_x2.smul(c));

    let t_cx0 = gens
        .g
        .smul(resp.s_bx0)
        .add(gens.h.smul(resp.s_bx0_blind))
        .sub(resp.p_cx0.smul(c));
    let t_x1 = gens.h.smul(resp.s_bx1).sub(resp.p_x1.smul(c));
    let t_x2 = gens.h.smul(resp.s_bx2).sub(resp.p_x2.smul(c));
    let t_x3_g = gens.g.smul(resp.s_x3).sub(pp.x3_g.smul(c));
    let t_x3_h = gens.h.smul(resp.s_x3).sub(pp.x3_h.smul(c));

    let t_e1 = gens
        .g
        .smul(resp.s_r_iss)
        .add(req.ct1.c1.smul(resp.s_bx1))
        .add(req.ct2.c1.smul(resp.s_bx2))
        .sub(resp.e1_tilde.smul(c));
    let mut t_e2 = req
        .user_pk
        .smul(resp.s_r_iss)
        .add(gens.g.smul(resp.s_bx0))
        .add(req.ct1.c2.smul(resp.s_bx1))
        .add(req.ct2.c2.add(gens.g.smul(resp.s_asp)).smul(resp.s_bx2))
        .sub(resp.e2_tilde.smul(c));
    if let Some(y_pt) = resp.y_pt {
        t_e2 = t_e2.add(y_pt.smul(resp.s_x3));
    }

    let expected = honest_issue_challenge(
        &gens,
        ctx,
        pp,
        req,
        resp.s_asp,
        resp.prove_y_dlog,
        resp.u,
        resp.y_pt,
        resp.p_cx0,
        resp.p_x1,
        resp.p_x2,
        resp.e1_tilde,
        resp.e2_tilde,
        t_u,
        t_y,
        t_b_cx0,
        t_b_x1,
        t_b_x2,
        t_cx0,
        t_x1,
        t_x2,
        t_x3_g,
        t_x3_h,
        t_e1,
        t_e2,
    );
    if expected != c {
        return Err("HA-KVAC HonestIssueProof failed");
    }

    let v = resp.e2_tilde.sub(resp.e1_tilde.smul(user_state.k));
    if v.is_identity() {
        return Err("unblinded HA-KVAC credential V cannot be identity");
    }
    let m2 = user_state.nu.add(resp.s_asp);
    if m2.is_zero() {
        return Err("derived HA-KVAC credential m2 cannot be zero");
    }
    Ok(HaCredential {
        m1: m1_sats,
        m2,
        u: resp.u,
        v,
        lock_point: resp.y_pt.unwrap_or(G::Point::IDENTITY),
        alpha,
        beta,
        root_batch_id,
    })
}

/// Convenience wrapper verifying and unblinding an unlocked credential (`lock_point = None`).
pub fn ha_user_verify_and_unblind_unlocked<G: PrimeGroup>(
    pp: &HaIssuerPublicParams<G>,
    req: &HaBlindIssueRequest<G>,
    resp: &HaBlindIssueResponse<G>,
    user_state: &HaBlindIssueUserState<G>,
    m1_sats: u64,
    ctx: &[u8],
) -> Result<HaCredential<G>, &'static str> {
    ha_user_verify_and_unblind(
        pp,
        req,
        resp,
        user_state,
        m1_sats,
        false,
        None,
        G::Scalar::ZERO,
        G::Scalar::ZERO,
        None,
        ctx,
    )
}

/// Direct `Show` presentation (`reveal_m1 = true`), supporting both locked (`t_pt = Some(T)`,
/// OAFE Phase 2b) and unlocked (`t_pt = None`, `s_delta = 0`, Anti-DoS) credentials.
#[derive(Clone, Debug)]
pub struct HaShowDirect<G: PrimeGroup> {
    pub m1_sats: u64,
    pub u_p: G::Point,
    pub c_m2: G::Point,
    pub nullifier: G::Point,
    pub c_v: G::Point,
    pub t_pt: Option<G::Point>,
    pub chal: G::Scalar,
    pub s_m2: G::Scalar,
    pub s_z2: G::Scalar,
    pub s_delta: G::Scalar,
    pub s_rv: G::Scalar,
}

impl<G: PrimeGroup> PartialEq for HaShowDirect<G> {
    fn eq(&self, other: &Self) -> bool {
        self.m1_sats == other.m1_sats
            && self.u_p == other.u_p
            && self.c_m2 == other.c_m2
            && self.nullifier == other.nullifier
            && self.c_v == other.c_v
            && self.t_pt == other.t_pt
            && self.chal == other.chal
            && self.s_m2 == other.s_m2
            && self.s_z2 == other.s_z2
            && self.s_delta == other.s_delta
            && self.s_rv == other.s_rv
    }
}

impl<G: PrimeGroup> Eq for HaShowDirect<G> {}

#[allow(clippy::too_many_arguments)]
fn show_direct_challenge<G: PrimeGroup>(
    gens: &KvacGens<G>,
    pp: &HaIssuerPublicParams<G>,
    ctx: &[u8],
    m1_sats: u64,
    u_p: G::Point,
    c_m2: G::Point,
    nf: G::Point,
    c_v: G::Point,
    t_pt: Option<G::Point>,
    a_z: G::Point,
    a_cm2: G::Point,
    a_nf: G::Point,
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (ctx.len() as u32).to_be_bytes();
    let pp_bytes = pp.to_bytes_vec();
    let locked_flag = [if t_pt.is_some() { 1u8 } else { 0u8 }];
    let t_bytes = t_pt.map(|p| p.to_compressed_vec()).unwrap_or_default();
    G::Scalar::hash_to_scalar(
        "BarkShield/OAFE/ShowDirect/v2",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            ctx,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &gens.h_nf.to_compressed_vec(),
            &pp_bytes,
            &m1_sats.to_be_bytes(),
            &u_p.to_compressed_vec(),
            &c_m2.to_compressed_vec(),
            &nf.to_compressed_vec(),
            &c_v.to_compressed_vec(),
            &locked_flag,
            &t_bytes,
            &a_z.to_compressed_vec(),
            &a_cm2.to_compressed_vec(),
            &a_nf.to_compressed_vec(),
        ],
    )
}

/// Bundle returned by [`ha_build_show_direct`]: `(proof, alpha_out, beta_out)`.
pub type ShowDirectBundle<G> = (
    HaShowDirect<G>,
    <G as PrimeGroup>::Scalar,
    <G as PrimeGroup>::Scalar,
);

/// Build a locked Phase-2b direct anonymous output registration proof, returning
/// `(proof, alpha_out, beta_out)` where `proof.t_pt = Some(alpha_out * Y_batch + beta_out * G)`.
pub fn ha_build_show_direct<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    pp: &HaIssuerPublicParams<G>,
    cred: &HaCredential<G>,
    ctx: &[u8],
) -> Result<ShowDirectBundle<G>, &'static str> {
    if cred.is_dummy() || cred.m1 == 0 || cred.m1 >= VALUE_BOUND {
        return Err("invalid credential amount for ShowDirect");
    }
    if cred.lock_point.is_identity() || pp.has_identity() {
        return Err("identity lock_point or issuer pp in ShowDirect");
    }
    let gens = KvacGens::<G>::standard();
    let mut z = G::Scalar::random(rng);
    let mut delta = G::Scalar::random(rng);
    let mut z2 = G::Scalar::random(rng);
    let mut r_v = G::Scalar::random(rng);

    let u_p = cred.u.smul(z);
    let v_p = cred.v.smul(z);
    let t_pt = cred.lock_point.smul(z).add(gens.g.smul(delta));
    let c_m2 = u_p.smul(cred.m2).add(gens.h.smul(z2));
    let nf = gens.h_nf.smul(cred.m2);
    let c_v = v_p.add(gens.g.smul(r_v));

    if u_p.is_identity()
        || t_pt.is_identity()
        || c_m2.is_identity()
        || nf.is_identity()
        || c_v.is_identity()
    {
        z.zeroize();
        delta.zeroize();
        z2.zeroize();
        r_v.zeroize();
        return Err("degenerate identity point in ShowDirect");
    }

    let mut wm2 = G::Scalar::random(rng);
    let mut wz2 = G::Scalar::random(rng);
    let mut wdelta = G::Scalar::random(rng);
    let mut wrv = G::Scalar::random(rng);

    let a_z = pp
        .x2_pub
        .smul(wz2)
        .add(pp.x3_g.smul(wdelta))
        .sub(gens.g.smul(wrv));
    let a_cm2 = u_p.smul(wm2).add(gens.h.smul(wz2));
    let a_nf = gens.h_nf.smul(wm2);

    let chal = show_direct_challenge(
        &gens,
        pp,
        ctx,
        cred.m1,
        u_p,
        c_m2,
        nf,
        c_v,
        Some(t_pt),
        a_z,
        a_cm2,
        a_nf,
    );

    let alpha_out = z.mul(cred.alpha);
    let beta_out = z.mul(cred.beta).add(delta);

    let proof = HaShowDirect {
        m1_sats: cred.m1,
        u_p,
        c_m2,
        nullifier: nf,
        c_v,
        t_pt: Some(t_pt),
        chal,
        s_m2: wm2.add(chal.mul(cred.m2)),
        s_z2: wz2.add(chal.mul(z2)),
        s_delta: wdelta.add(chal.mul(delta)),
        s_rv: wrv.add(chal.mul(r_v)),
    };

    z.zeroize();
    delta.zeroize();
    z2.zeroize();
    r_v.zeroize();
    wm2.zeroize();
    wz2.zeroize();
    wdelta.zeroize();
    wrv.zeroize();

    Ok((proof, alpha_out, beta_out))
}

/// Build an unlocked direct `Show` proof (`t_pt = None`, `s_delta = 0`) for epoch-scoped
/// Anti-DoS tickets or unlocked plain-CMZ14 credentials.
pub fn ha_build_show_unlocked<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    pp: &HaIssuerPublicParams<G>,
    cred: &HaCredential<G>,
    ctx: &[u8],
) -> Result<HaShowDirect<G>, &'static str> {
    if !cred.is_unlocked() {
        return Err("ha_build_show_unlocked requires an unlocked credential (lock_point = O)");
    }
    if cred.m1 >= VALUE_BOUND || pp.has_identity() {
        return Err("invalid credential amount or issuer pp in unlocked ShowDirect");
    }
    let gens = KvacGens::<G>::standard();
    let mut z = G::Scalar::random(rng);
    let mut z2 = G::Scalar::random(rng);
    let mut r_v = G::Scalar::random(rng);

    let u_p = cred.u.smul(z);
    let v_p = cred.v.smul(z);
    let c_m2 = u_p.smul(cred.m2).add(gens.h.smul(z2));
    let nf = gens.h_nf.smul(cred.m2);
    let c_v = v_p.add(gens.g.smul(r_v));

    if u_p.is_identity() || c_m2.is_identity() || nf.is_identity() || c_v.is_identity() {
        z.zeroize();
        z2.zeroize();
        r_v.zeroize();
        return Err("degenerate identity point in unlocked ShowDirect");
    }

    let mut wm2 = G::Scalar::random(rng);
    let mut wz2 = G::Scalar::random(rng);
    let mut wrv = G::Scalar::random(rng);

    let a_z = pp.x2_pub.smul(wz2).sub(gens.g.smul(wrv));
    let a_cm2 = u_p.smul(wm2).add(gens.h.smul(wz2));
    let a_nf = gens.h_nf.smul(wm2);

    let chal = show_direct_challenge(
        &gens, pp, ctx, cred.m1, u_p, c_m2, nf, c_v, None, a_z, a_cm2, a_nf,
    );

    let proof = HaShowDirect {
        m1_sats: cred.m1,
        u_p,
        c_m2,
        nullifier: nf,
        c_v,
        t_pt: None,
        chal,
        s_m2: wm2.add(chal.mul(cred.m2)),
        s_z2: wz2.add(chal.mul(z2)),
        s_delta: G::Scalar::ZERO,
        s_rv: wrv.add(chal.mul(r_v)),
    };

    z.zeroize();
    z2.zeroize();
    r_v.zeroize();
    wm2.zeroize();
    wz2.zeroize();
    wrv.zeroize();

    Ok(proof)
}

/// Verify a direct `Show` proof, enforcing exact lock-mode & key-mode isolation (`expect_locked`).
pub fn ha_verify_show_direct<G: PrimeGroup>(
    sk: &HaIssuerSecretKey<G>,
    proof: &HaShowDirect<G>,
    expect_locked: bool,
    ctx: &[u8],
) -> bool {
    let expected_key_mode = if expect_locked {
        HaKeyMode::Locked
    } else {
        HaKeyMode::Unlocked
    };
    if sk.mode != expected_key_mode {
        return false;
    }
    if proof.m1_sats >= VALUE_BOUND {
        return false;
    }
    if proof.u_p.is_identity()
        || proof.c_m2.is_identity()
        || proof.nullifier.is_identity()
        || proof.c_v.is_identity()
    {
        return false;
    }
    match (expect_locked, proof.t_pt) {
        (true, Some(t_pt)) => {
            if proof.m1_sats == 0 || t_pt.is_identity() {
                return false;
            }
        }
        (false, None) => {
            if !proof.s_delta.is_zero() {
                return false;
            }
        }
        _ => return false,
    }
    let gens = KvacGens::<G>::standard();
    let pp = sk.public_params(&gens);
    let m1 = G::Scalar::from_u64(proof.m1_sats);

    let mut z_asp = proof
        .u_p
        .smul(sk.x0.add(sk.x1.mul(m1)))
        .add(proof.c_m2.smul(sk.x2))
        .sub(proof.c_v);
    if let Some(t_pt) = proof.t_pt {
        z_asp = z_asp.add(t_pt.smul(sk.x3));
    }

    let c = proof.chal;
    let mut a_z = pp
        .x2_pub
        .smul(proof.s_z2)
        .sub(gens.g.smul(proof.s_rv))
        .sub(z_asp.smul(c));
    if proof.t_pt.is_some() {
        a_z = a_z.add(pp.x3_g.smul(proof.s_delta));
    }
    let a_cm2 = proof
        .u_p
        .smul(proof.s_m2)
        .add(gens.h.smul(proof.s_z2))
        .sub(proof.c_m2.smul(c));
    let a_nf = gens.h_nf.smul(proof.s_m2).sub(proof.nullifier.smul(c));

    let expected = show_direct_challenge(
        &gens,
        &pp,
        ctx,
        proof.m1_sats,
        proof.u_p,
        proof.c_m2,
        proof.nullifier,
        proof.c_v,
        proof.t_pt,
        a_z,
        a_cm2,
        a_nf,
    );
    expected == c
}

/// Hidden `Show` presentation of one input credential inside `HaReissueRequest` (5-eq Sigma proof).
#[derive(Clone, Debug)]
pub struct HaShowHidden<G: PrimeGroup> {
    pub u_p: G::Point,
    pub c_m1: G::Point,
    pub c_m2: G::Point,
    pub nullifier: G::Point,
    pub c_v: G::Point,
    pub ped_val: G::Point,
    pub t_pt: Option<G::Point>,
    pub chal: G::Scalar,
    pub s_m1: G::Scalar,
    pub s_m2: G::Scalar,
    pub s_z1: G::Scalar,
    pub s_z2: G::Scalar,
    pub s_delta: G::Scalar,
    pub s_rv: G::Scalar,
    pub s_rho: G::Scalar,
}

impl<G: PrimeGroup> PartialEq for HaShowHidden<G> {
    fn eq(&self, other: &Self) -> bool {
        self.u_p == other.u_p
            && self.c_m1 == other.c_m1
            && self.c_m2 == other.c_m2
            && self.nullifier == other.nullifier
            && self.c_v == other.c_v
            && self.ped_val == other.ped_val
            && self.t_pt == other.t_pt
            && self.chal == other.chal
            && self.s_m1 == other.s_m1
            && self.s_m2 == other.s_m2
            && self.s_z1 == other.s_z1
            && self.s_z2 == other.s_z2
            && self.s_delta == other.s_delta
            && self.s_rv == other.s_rv
            && self.s_rho == other.s_rho
    }
}

impl<G: PrimeGroup> Eq for HaShowHidden<G> {}

#[allow(clippy::too_many_arguments)]
fn show_hidden_challenge<G: PrimeGroup>(
    gens: &KvacGens<G>,
    pp: &HaIssuerPublicParams<G>,
    ctx: &[u8],
    u_p: G::Point,
    c_m1: G::Point,
    c_m2: G::Point,
    nf: G::Point,
    c_v: G::Point,
    ped_val: G::Point,
    t_pt: Option<G::Point>,
    a_z: G::Point,
    a_cm1: G::Point,
    a_cm2: G::Point,
    a_nf: G::Point,
    a_ped: G::Point,
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (ctx.len() as u32).to_be_bytes();
    let pp_bytes = pp.to_bytes_vec();
    let locked_flag = [if t_pt.is_some() { 1u8 } else { 0u8 }];
    let t_bytes = t_pt.map(|p| p.to_compressed_vec()).unwrap_or_default();
    G::Scalar::hash_to_scalar(
        "BarkShield/OAFE/ShowHidden/v2",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            ctx,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &gens.h_nf.to_compressed_vec(),
            &pp_bytes,
            &u_p.to_compressed_vec(),
            &c_m1.to_compressed_vec(),
            &c_m2.to_compressed_vec(),
            &nf.to_compressed_vec(),
            &c_v.to_compressed_vec(),
            &ped_val.to_compressed_vec(),
            &locked_flag,
            &t_bytes,
            &a_z.to_compressed_vec(),
            &a_cm1.to_compressed_vec(),
            &a_cm2.to_compressed_vec(),
            &a_nf.to_compressed_vec(),
            &a_ped.to_compressed_vec(),
        ],
    )
}

/// Unified private reissue request: `1..=16` hidden inputs -> `0..=4` hidden outputs +
/// `public_out_sats` (structurally zero `fee_sats`), with `AggregatedBulletproof51<G>`,
/// Pedersen balance equality proof, and `ct1`-to-Pedersen DLog bind.
#[derive(Clone, Debug)]
pub struct HaReissueRequest<G: PrimeGroup> {
    pub asp_nonce: [u8; 32],
    pub public_out_sats: u64,
    pub inputs: Vec<HaShowHidden<G>>,
    pub out_commitments: Vec<G::Point>,
    pub out_requests: Vec<HaBlindIssueRequest<G>>,
    pub out_bind_chals: Vec<G::Scalar>,
    pub out_bind_resps: Vec<G::Scalar>,
    pub range_proof: Option<AggregatedBulletproof51<G>>,
    pub bal_chal: G::Scalar,
    pub bal_resp: G::Scalar,
}

/// Backwards-compatible alias for OAFE callers.
pub type OafeReissueRequest<G> = HaReissueRequest<G>;

impl<G: PrimeGroup> PartialEq for HaReissueRequest<G> {
    fn eq(&self, other: &Self) -> bool {
        self.asp_nonce == other.asp_nonce
            && self.public_out_sats == other.public_out_sats
            && self.inputs == other.inputs
            && self.out_commitments == other.out_commitments
            && self.out_requests == other.out_requests
            && self.out_bind_chals == other.out_bind_chals
            && self.out_bind_resps == other.out_bind_resps
            && self.range_proof == other.range_proof
            && self.bal_chal == other.bal_chal
            && self.bal_resp == other.bal_resp
    }
}

impl<G: PrimeGroup> Eq for HaReissueRequest<G> {}

/// Derive anti-cancellation random challenge weight `c_a` for merged input `idx`.
pub fn merge_weight<G: PrimeGroup>(
    asp_nonce: &[u8; 32],
    idx: usize,
    t_pts: &[G::Point],
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let idx_be = (idx as u32).to_be_bytes();
    let len_be = (t_pts.len() as u32).to_be_bytes();
    let mut pt_bytes: Vec<Vec<u8>> = Vec::with_capacity(t_pts.len());
    for t in t_pts {
        pt_bytes.push(t.to_compressed_vec());
    }
    let mut refs: Vec<&[u8]> = Vec::with_capacity(5 + t_pts.len());
    refs.push(&name_len);
    refs.push(G::NAME.as_bytes());
    refs.push(asp_nonce);
    refs.push(&idx_be);
    refs.push(&len_be);
    for b in &pt_bytes {
        refs.push(b.as_slice());
    }
    let w = G::Scalar::hash_to_scalar("BarkShield/OAFE/MergeWeight/v1", &refs);
    if w.is_zero() {
        G::Scalar::ONE
    } else {
        w
    }
}

/// Enforce `OAFE-Single-Root-Forfeit`: all nonzero credentials merged together MUST share
/// the exact same Phase-1 `root_batch_id`. (0-sat dummy credentials carry `lock_point = O`
/// and may pad any reissue.)
pub fn check_single_root_batch<G: PrimeGroup>(
    creds: &[&HaCredential<G>],
) -> Result<Option<[u8; 32]>, &'static str> {
    let mut root: Option<[u8; 32]> = None;
    for c in creds {
        if c.is_dummy() {
            continue;
        }
        match (root, c.root_batch_id) {
            (None, Some(id)) => root = Some(id),
            (Some(r), Some(id)) if r == id => {}
            (Some(_), Some(_)) => {
                return Err("OAFE-Single-Root-Forfeit violation: merging distinct Phase-1 batches")
            }
            (_, None) => return Err("nonzero credential missing root_batch_id"),
        }
    }
    Ok(root)
}

/// User state returned by `ha_build_reissue_request`, including mandatory `expected_t_comb`.
pub struct OafeReissueUserState<G: PrimeGroup> {
    pub out_states: Vec<HaBlindIssueUserState<G>>,
    pub out_amounts: Vec<u64>,
    pub expected_t_comb: G::Point,
    pub combined_alpha: G::Scalar,
    pub combined_beta: G::Scalar,
    pub root_batch_id: Option<[u8; 32]>,
}

impl<G: PrimeGroup> Drop for OafeReissueUserState<G> {
    fn drop(&mut self) {
        self.combined_alpha.zeroize();
        self.combined_beta.zeroize();
    }
}

#[allow(clippy::too_many_arguments)]
fn ct1_ped_bind_challenge<G: PrimeGroup>(
    out_ctx: &[u8],
    gens: &KvacGens<G>,
    user_pk: G::Point,
    ped: G::Point,
    ct1: ElGamalCt<G>,
    diff_pt: G::Point,
    a_bind: G::Point,
    a_c1: G::Point,
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (out_ctx.len() as u32).to_be_bytes();
    G::Scalar::hash_to_scalar(
        "BarkShield/OAFE/Reissue/Ct1PedBind/v1",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            out_ctx,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &user_pk.to_compressed_vec(),
            &ped.to_compressed_vec(),
            &ct1.c1.to_compressed_vec(),
            &ct1.c2.to_compressed_vec(),
            &diff_pt.to_compressed_vec(),
            &a_bind.to_compressed_vec(),
            &a_c1.to_compressed_vec(),
        ],
    )
}

fn reissue_bal_challenge<G: PrimeGroup>(
    ctx: &[u8],
    asp_nonce: &[u8; 32],
    public_out_sats: u64,
    gens: &KvacGens<G>,
    delta_ped: G::Point,
    t_bal: G::Point,
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (ctx.len() as u32).to_be_bytes();
    G::Scalar::hash_to_scalar(
        "BarkShield/OAFE/Reissue/Bal/v2",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            ctx,
            asp_nonce,
            &public_out_sats.to_be_bytes(),
            &gens.h.to_compressed_vec(),
            &delta_ped.to_compressed_vec(),
            &t_bal.to_compressed_vec(),
        ],
    )
}

type HiddenInputsBuild<G> = (
    Vec<HaShowHidden<G>>,
    <G as PrimeGroup>::Scalar,
    Vec<<G as PrimeGroup>::Point>,
    Vec<<G as PrimeGroup>::Scalar>,
    Vec<<G as PrimeGroup>::Scalar>,
);

fn build_hidden_inputs<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    pp: &HaIssuerPublicParams<G>,
    in_creds: &[&HaCredential<G>],
    locked: bool,
    ctx: &[u8],
) -> Result<HiddenInputsBuild<G>, &'static str> {
    let mut inputs = Vec::with_capacity(in_creds.len());
    let mut sum_rho_in = G::Scalar::ZERO;
    let mut t_pts = Vec::with_capacity(in_creds.len());
    let mut alphas_p: Vec<G::Scalar> = Vec::with_capacity(in_creds.len());
    let mut betas_p: Vec<G::Scalar> = Vec::with_capacity(in_creds.len());

    for (idx, cred) in in_creds.iter().enumerate() {
        let mut z = G::Scalar::random(rng);
        let mut delta = if locked {
            G::Scalar::random(rng)
        } else {
            G::Scalar::ZERO
        };
        let mut z1 = G::Scalar::random(rng);
        let mut z2 = G::Scalar::random(rng);
        let mut r_v = G::Scalar::random(rng);
        let mut rho = G::Scalar::random(rng);
        sum_rho_in = sum_rho_in.add(rho);

        let u_p = cred.u.smul(z);
        let v_p = cred.v.smul(z);
        let t_opt = if locked {
            Some(cred.lock_point.smul(z).add(gens.g.smul(delta)))
        } else {
            None
        };
        let m1_sc = G::Scalar::from_u64(cred.m1);
        let c_m1 = u_p.smul(m1_sc).add(gens.h.smul(z1));
        let c_m2 = u_p.smul(cred.m2).add(gens.h.smul(z2));
        let nf = gens.h_nf.smul(cred.m2);
        let c_v = v_p.add(gens.g.smul(r_v));
        let ped_val = gens.g.smul(m1_sc).add(gens.h.smul(rho));

        let bad_t = t_opt.map(|p| p.is_identity()).unwrap_or(false);
        if u_p.is_identity()
            || c_m1.is_identity()
            || c_m2.is_identity()
            || nf.is_identity()
            || c_v.is_identity()
            || ped_val.is_identity()
            || bad_t
        {
            z.zeroize();
            delta.zeroize();
            z1.zeroize();
            z2.zeroize();
            r_v.zeroize();
            rho.zeroize();
            sum_rho_in.zeroize();
            for s in &mut alphas_p {
                s.zeroize();
            }
            for s in &mut betas_p {
                s.zeroize();
            }
            return Err("degenerate identity point in HA-KVAC reissue input");
        }

        let mut wm1 = G::Scalar::random(rng);
        let mut wm2 = G::Scalar::random(rng);
        let mut wz1 = G::Scalar::random(rng);
        let mut wz2 = G::Scalar::random(rng);
        let mut wdelta = if locked {
            G::Scalar::random(rng)
        } else {
            G::Scalar::ZERO
        };
        let mut wrv = G::Scalar::random(rng);
        let mut wrho = G::Scalar::random(rng);

        let mut a_z = pp
            .x1_pub
            .smul(wz1)
            .add(pp.x2_pub.smul(wz2))
            .sub(gens.g.smul(wrv));
        if locked {
            a_z = a_z.add(pp.x3_g.smul(wdelta));
        }
        let a_cm1 = u_p.smul(wm1).add(gens.h.smul(wz1));
        let a_cm2 = u_p.smul(wm2).add(gens.h.smul(wz2));
        let a_nf = gens.h_nf.smul(wm2);
        let a_ped = gens.g.smul(wm1).add(gens.h.smul(wrho));

        let in_ctx = [ctx, &(idx as u32).to_be_bytes()].concat();
        let chal = show_hidden_challenge(
            gens, pp, &in_ctx, u_p, c_m1, c_m2, nf, c_v, ped_val, t_opt, a_z, a_cm1, a_cm2, a_nf,
            a_ped,
        );

        inputs.push(HaShowHidden {
            u_p,
            c_m1,
            c_m2,
            nullifier: nf,
            c_v,
            ped_val,
            t_pt: t_opt,
            chal,
            s_m1: wm1.add(chal.mul(m1_sc)),
            s_m2: wm2.add(chal.mul(cred.m2)),
            s_z1: wz1.add(chal.mul(z1)),
            s_z2: wz2.add(chal.mul(z2)),
            s_delta: if locked {
                wdelta.add(chal.mul(delta))
            } else {
                G::Scalar::ZERO
            },
            s_rv: wrv.add(chal.mul(r_v)),
            s_rho: wrho.add(chal.mul(rho)),
        });

        if let Some(t) = t_opt {
            t_pts.push(t);
            alphas_p.push(z.mul(cred.alpha));
            betas_p.push(z.mul(cred.beta).add(delta));
        }

        z.zeroize();
        delta.zeroize();
        z1.zeroize();
        z2.zeroize();
        r_v.zeroize();
        rho.zeroize();
        wm1.zeroize();
        wm2.zeroize();
        wz1.zeroize();
        wz2.zeroize();
        wdelta.zeroize();
        wrv.zeroize();
        wrho.zeroize();
    }

    Ok((inputs, sum_rho_in, t_pts, alphas_p, betas_p))
}

#[allow(clippy::type_complexity, clippy::too_many_arguments)]
fn build_outputs_and_balance<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    asp_nonce: [u8; 32],
    inputs: &[HaShowHidden<G>],
    mut sum_rho_in: G::Scalar,
    out_amounts: &[u64],
    public_out_sats: u64,
    ctx: &[u8],
) -> Result<(HaReissueRequest<G>, Vec<HaBlindIssueUserState<G>>), &'static str> {
    let mut out_requests = Vec::with_capacity(out_amounts.len());
    let mut out_states = Vec::with_capacity(out_amounts.len());
    let mut out_vals_and_blinds: Vec<(u64, G::Scalar)> = Vec::with_capacity(out_amounts.len());
    let mut out_bind_chals = Vec::with_capacity(out_amounts.len());
    let mut out_bind_resps = Vec::with_capacity(out_amounts.len());
    let mut sum_rho_out = G::Scalar::ZERO;

    for (j, &amt) in out_amounts.iter().enumerate() {
        let out_ctx = ha_reissue_output_ctx(ctx, j);
        let (req, st, mut r1) = ha_create_blind_issue_request::<G, _>(rng, amt, false, &out_ctx)?;
        let ped = gens.g.smul(G::Scalar::from_u64(amt)).add(gens.h.smul(r1));
        if ped.is_identity() {
            r1.zeroize();
            sum_rho_in.zeroize();
            sum_rho_out.zeroize();
            for (_, b) in &mut out_vals_and_blinds {
                b.zeroize();
            }
            return Err("degenerate identity output commitment in HA-KVAC reissue");
        }
        let diff_base = gens.h.sub(req.user_pk);
        if diff_base.is_identity() {
            r1.zeroize();
            sum_rho_in.zeroize();
            sum_rho_out.zeroize();
            for (_, b) in &mut out_vals_and_blinds {
                b.zeroize();
            }
            return Err("HA-KVAC reissue output user_pk cannot equal H");
        }
        let diff_pt = ped.sub(req.ct1.c2);
        let mut w_bind = G::Scalar::random(rng);
        let a_bind = diff_base.smul(w_bind);
        let a_c1 = gens.g.smul(w_bind);
        let b_chal = ct1_ped_bind_challenge(
            &out_ctx,
            gens,
            req.user_pk,
            ped,
            req.ct1,
            diff_pt,
            a_bind,
            a_c1,
        );
        let b_resp = w_bind.add(b_chal.mul(r1));
        w_bind.zeroize();

        out_requests.push(req);
        out_states.push(st);
        out_vals_and_blinds.push((amt, r1));
        out_bind_chals.push(b_chal);
        out_bind_resps.push(b_resp);
        sum_rho_out = sum_rho_out.add(r1);
        r1.zeroize();
    }

    let (out_commitments, range_proof) = if out_vals_and_blinds.is_empty() {
        (Vec::new(), None)
    } else {
        let agg_gens = AggBpGens::<G>::cached_or_generate();
        let bp_res = AggregatedBulletproof51::<G>::prove(
            rng,
            &agg_gens,
            &gens.g,
            &gens.h,
            &out_vals_and_blinds,
            ctx,
        );
        for (_, b) in &mut out_vals_and_blinds {
            b.zeroize();
        }
        let (cs, rp) = bp_res?;
        (cs, Some(rp))
    };

    let mut delta_ped = G::Point::IDENTITY;
    for inp in inputs {
        delta_ped = delta_ped.add(inp.ped_val);
    }
    for &c in &out_commitments {
        delta_ped = delta_ped.sub(c);
    }
    if public_out_sats > 0 {
        delta_ped = delta_ped.sub(gens.g.smul(G::Scalar::from_u64(public_out_sats)));
    }
    let mut d_rho = sum_rho_in.sub(sum_rho_out);
    let mut w_bal = G::Scalar::random(rng);
    let t_bal = gens.h.smul(w_bal);
    let bal_chal = reissue_bal_challenge(ctx, &asp_nonce, public_out_sats, gens, delta_ped, t_bal);
    let bal_resp = w_bal.add(bal_chal.mul(d_rho));
    sum_rho_in.zeroize();
    sum_rho_out.zeroize();
    d_rho.zeroize();
    w_bal.zeroize();

    Ok((
        HaReissueRequest {
            asp_nonce,
            public_out_sats,
            inputs: inputs.to_vec(),
            out_commitments,
            out_requests,
            out_bind_chals,
            out_bind_resps,
            range_proof,
            bal_chal,
            bal_resp,
        },
        out_states,
    ))
}

/// Build a locked Phase-2a `OafeReissueRequest` splitting/merging `1..=16` input credentials
/// into `1..=4` hidden outputs (`public_out_sats = 0`).
pub fn ha_build_reissue_request<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    pp: &HaIssuerPublicParams<G>,
    asp_nonce: [u8; 32],
    in_creds: &[&HaCredential<G>],
    out_amounts: &[u64],
    ctx: &[u8],
) -> Result<(HaReissueRequest<G>, OafeReissueUserState<G>), &'static str> {
    if pp.has_identity() {
        return Err("issuer pp contains identity");
    }
    let root_batch_id = check_single_root_batch(in_creds)?;
    if in_creds.is_empty() || in_creds.len() > MAX_OAFE_REISSUE_INPUTS {
        return Err("OafeReissue requires 1..=16 inputs");
    }
    if out_amounts.is_empty() || out_amounts.len() > MAX_OAFE_REISSUE_OUTPUTS {
        return Err("OafeReissue requires 1..=4 outputs");
    }
    let mut sum_in: u128 = 0;
    for c in in_creds {
        if c.m1 >= VALUE_BOUND {
            return Err("reissue input exceeds 51-bit VALUE_BOUND");
        }
        sum_in = sum_in
            .checked_add(c.m1 as u128)
            .ok_or("reissue input sum overflow")?;
    }
    let mut sum_out: u128 = 0;
    for &amt in out_amounts {
        if amt >= VALUE_BOUND {
            return Err("reissue output exceeds 51-bit VALUE_BOUND");
        }
        sum_out = sum_out
            .checked_add(amt as u128)
            .ok_or("reissue output sum overflow")?;
    }
    if sum_in != sum_out {
        return Err("reissue value mismatch");
    }

    let gens = KvacGens::<G>::standard();
    let (inputs, sum_rho_in, t_pts, mut alphas_p, mut betas_p) =
        build_hidden_inputs(rng, &gens, pp, in_creds, true, ctx)?;

    let mut expected_t_comb = G::Point::IDENTITY;
    let mut combined_alpha = G::Scalar::ZERO;
    let mut combined_beta = G::Scalar::ZERO;
    for idx in 0..in_creds.len() {
        let w = merge_weight::<G>(&asp_nonce, idx, &t_pts);
        expected_t_comb = expected_t_comb.add(t_pts[idx].smul(w));
        combined_alpha = combined_alpha.add(w.mul(alphas_p[idx]));
        combined_beta = combined_beta.add(w.mul(betas_p[idx]));
    }
    for s in &mut alphas_p {
        s.zeroize();
    }
    for s in &mut betas_p {
        s.zeroize();
    }
    if expected_t_comb.is_identity() {
        let mut s = sum_rho_in;
        s.zeroize();
        combined_alpha.zeroize();
        combined_beta.zeroize();
        return Err("merged lock point cancelled to identity");
    }

    let (req, out_states) =
        build_outputs_and_balance(rng, &gens, asp_nonce, &inputs, sum_rho_in, out_amounts, 0, ctx)?;

    Ok((
        req,
        OafeReissueUserState {
            out_states,
            out_amounts: out_amounts.to_vec(),
            expected_t_comb,
            combined_alpha,
            combined_beta,
            root_batch_id,
        },
    ))
}

/// Build an unlocked `HaReissueRequest` (`1..=16` unlocked inputs -> `0..=4` hidden outputs +
/// `public_out_sats`, `asp_nonce = [0; 32]`, `t_pt = None`) for plain-CMZ14 / `WsArkCoordinator`.
pub fn ha_build_reissue_request_unlocked<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    pp: &HaIssuerPublicParams<G>,
    in_creds: &[&HaCredential<G>],
    out_amounts: &[u64],
    public_out_sats: u64,
    ctx: &[u8],
) -> Result<(HaReissueRequest<G>, Vec<HaBlindIssueUserState<G>>), &'static str> {
    if pp.has_identity() {
        return Err("issuer pp contains identity");
    }
    if in_creds.is_empty() || in_creds.len() > MAX_OAFE_REISSUE_INPUTS {
        return Err("unlocked reissue requires 1..=16 inputs");
    }
    if out_amounts.len() > MAX_OAFE_REISSUE_OUTPUTS {
        return Err("unlocked reissue requires 0..=4 outputs");
    }
    if public_out_sats >= VALUE_BOUND {
        return Err("public_out_sats exceeds 51-bit VALUE_BOUND");
    }
    let mut sum_in: u128 = 0;
    for c in in_creds {
        if !c.is_unlocked() {
            return Err("unlocked reissue input must have lock_point = O");
        }
        if c.m1 >= VALUE_BOUND {
            return Err("reissue input exceeds 51-bit VALUE_BOUND");
        }
        sum_in = sum_in
            .checked_add(c.m1 as u128)
            .ok_or("reissue input sum overflow")?;
    }
    let mut sum_out: u128 = public_out_sats as u128;
    for &amt in out_amounts {
        if amt >= VALUE_BOUND {
            return Err("reissue output exceeds 51-bit VALUE_BOUND");
        }
        sum_out = sum_out
            .checked_add(amt as u128)
            .ok_or("reissue output sum overflow")?;
    }
    if sum_in != sum_out {
        return Err("unlocked reissue value mismatch");
    }

    let gens = KvacGens::<G>::standard();
    let (inputs, sum_rho_in, _, _, _) =
        build_hidden_inputs(rng, &gens, pp, in_creds, false, ctx)?;
    build_outputs_and_balance(
        rng,
        &gens,
        [0u8; 32],
        &inputs,
        sum_rho_in,
        out_amounts,
        public_out_sats,
        ctx,
    )
}

type ReissueVerified<G> = (Vec<Vec<u8>>, Vec<<G as PrimeGroup>::Point>);

fn verify_reissue_common<G: PrimeGroup>(
    gens: &KvacGens<G>,
    pp: &HaIssuerPublicParams<G>,
    sk: &HaIssuerSecretKey<G>,
    req: &HaReissueRequest<G>,
    locked: bool,
    ctx: &[u8],
) -> Result<ReissueVerified<G>, &'static str> {
    if pp.has_identity() {
        return Err("issuer pp contains identity");
    }
    if req.public_out_sats >= VALUE_BOUND {
        return Err("reissue public_out_sats exceeds 51-bit VALUE_BOUND");
    }
    if req.inputs.is_empty()
        || req.inputs.len() > MAX_OAFE_REISSUE_INPUTS
        || req.out_commitments.len() > MAX_OAFE_REISSUE_OUTPUTS
        || req.out_requests.len() != req.out_commitments.len()
        || req.out_bind_chals.len() != req.out_commitments.len()
        || req.out_bind_resps.len() != req.out_commitments.len()
    {
        return Err("invalid HaReissue arity");
    }
    let expected_mode = if locked {
        HaKeyMode::Locked
    } else {
        HaKeyMode::Unlocked
    };
    if sk.mode != expected_mode {
        return Err("HA-KVAC reissue key mode mismatch");
    }
    if locked {
        if req.public_out_sats != 0 {
            return Err("locked OafeReissue requires public_out_sats == 0");
        }
        if req.out_commitments.is_empty() {
            return Err("locked OafeReissue requires at least 1 output");
        }
        if req.asp_nonce == [0u8; 32] {
            return Err("locked OafeReissue requires nonzero asp_nonce");
        }
    } else {
        if req.asp_nonce != [0u8; 32] {
            return Err("unlocked HaReissue requires zero asp_nonce");
        }
        if req.public_out_sats == 0 && req.out_commitments.is_empty() {
            return Err("unlocked HaReissue requires public_out_sats > 0 or >= 1 output");
        }
    }
    if req.range_proof.is_some() != !req.out_commitments.is_empty() {
        return Err("HaReissue range_proof presence must match !out_commitments.is_empty()");
    }

    let mut nfs: Vec<Vec<u8>> = Vec::with_capacity(req.inputs.len());
    let mut t_pts: Vec<G::Point> = Vec::with_capacity(if locked { req.inputs.len() } else { 0 });
    for (idx, inp) in req.inputs.iter().enumerate() {
        if inp.u_p.is_identity()
            || inp.c_m1.is_identity()
            || inp.c_m2.is_identity()
            || inp.nullifier.is_identity()
            || inp.c_v.is_identity()
            || inp.ped_val.is_identity()
        {
            return Err("reissue input contains identity");
        }
        match (locked, inp.t_pt) {
            (true, Some(t_pt)) if !t_pt.is_identity() => {}
            (false, None) if inp.s_delta.is_zero() => {}
            _ => return Err("reissue input lock mode mismatch or degenerate t_pt/s_delta"),
        }

        let mut z_asp = inp
            .u_p
            .smul(sk.x0)
            .add(inp.c_m1.smul(sk.x1))
            .add(inp.c_m2.smul(sk.x2))
            .sub(inp.c_v);
        if let Some(t_pt) = inp.t_pt {
            z_asp = z_asp.add(t_pt.smul(sk.x3));
        }
        let c = inp.chal;
        let mut a_z = pp
            .x1_pub
            .smul(inp.s_z1)
            .add(pp.x2_pub.smul(inp.s_z2))
            .sub(gens.g.smul(inp.s_rv))
            .sub(z_asp.smul(c));
        if inp.t_pt.is_some() {
            a_z = a_z.add(pp.x3_g.smul(inp.s_delta));
        }
        let a_cm1 = inp
            .u_p
            .smul(inp.s_m1)
            .add(gens.h.smul(inp.s_z1))
            .sub(inp.c_m1.smul(c));
        let a_cm2 = inp
            .u_p
            .smul(inp.s_m2)
            .add(gens.h.smul(inp.s_z2))
            .sub(inp.c_m2.smul(c));
        let a_nf = gens.h_nf.smul(inp.s_m2).sub(inp.nullifier.smul(c));
        let a_ped = gens
            .g
            .smul(inp.s_m1)
            .add(gens.h.smul(inp.s_rho))
            .sub(inp.ped_val.smul(c));

        let in_ctx = [ctx, &(idx as u32).to_be_bytes()].concat();
        let expected = show_hidden_challenge(
            gens,
            pp,
            &in_ctx,
            inp.u_p,
            inp.c_m1,
            inp.c_m2,
            inp.nullifier,
            inp.c_v,
            inp.ped_val,
            inp.t_pt,
            a_z,
            a_cm1,
            a_cm2,
            a_nf,
            a_ped,
        );
        if expected != c {
            return Err("invalid ShowHidden proof in HaReissue");
        }
        let nf_bytes = inp.nullifier.to_compressed_vec();
        if nfs.contains(&nf_bytes) {
            return Err("duplicate nullifier inside same HaReissue");
        }
        nfs.push(nf_bytes);
        if let Some(t_pt) = inp.t_pt {
            t_pts.push(t_pt);
        }
    }

    if let Some(rp) = &req.range_proof {
        let agg_gens = AggBpGens::<G>::cached_or_generate();
        if !rp.verify(&agg_gens, &gens.g, &gens.h, &req.out_commitments, ctx) {
            return Err("invalid AggregatedBulletproof51 in HaReissue");
        }
    }

    let mut delta_ped = G::Point::IDENTITY;
    for inp in &req.inputs {
        delta_ped = delta_ped.add(inp.ped_val);
    }
    for &c in &req.out_commitments {
        delta_ped = delta_ped.sub(c);
    }
    if req.public_out_sats > 0 {
        delta_ped = delta_ped.sub(gens.g.smul(G::Scalar::from_u64(req.public_out_sats)));
    }
    let t_bal = gens.h.smul(req.bal_resp).sub(delta_ped.smul(req.bal_chal));
    let expected_bal = reissue_bal_challenge(
        ctx,
        &req.asp_nonce,
        req.public_out_sats,
        gens,
        delta_ped,
        t_bal,
    );
    if expected_bal != req.bal_chal {
        return Err("invalid Pedersen balance proof in HaReissue");
    }

    for (j, out_req) in req.out_requests.iter().enumerate() {
        let out_ctx = ha_reissue_output_ctx(ctx, j);
        if out_req.revealed_m1.is_some() {
            return Err("HaReissue output request must not reveal m1");
        }
        let ped = req.out_commitments[j];
        if ped.is_identity() {
            return Err("HaReissue output commitment cannot be identity");
        }
        let diff_base = gens.h.sub(out_req.user_pk);
        if diff_base.is_identity() {
            return Err("HaReissue output user_pk cannot equal H");
        }
        let diff_pt = ped.sub(out_req.ct1.c2);
        let b_chal = req.out_bind_chals[j];
        let b_resp = req.out_bind_resps[j];
        let a_bind = diff_base.smul(b_resp).sub(diff_pt.smul(b_chal));
        let a_c1 = gens.g.smul(b_resp).sub(out_req.ct1.c1.smul(b_chal));
        let exp_b = ct1_ped_bind_challenge(
            &out_ctx,
            gens,
            out_req.user_pk,
            ped,
            out_req.ct1,
            diff_pt,
            a_bind,
            a_c1,
        );
        if exp_b != b_chal {
            return Err("invalid ct1-to-Pedersen binding proof in HaReissue");
        }
        if !ha_verify_blind_issue_request(out_req, &out_ctx) {
            return Err("invalid output HaBlindIssueRequest in HaReissue");
        }
    }

    Ok((nfs, t_pts))
}

/// Result returned by [`ha_process_reissue`]: `(responses, compressed_nullifiers)`.
pub type ReissueResult<G> = (Vec<HaBlindIssueResponse<G>>, Vec<Vec<u8>>);

/// Verify a locked Phase-2a `OafeReissueRequest` and issue one fresh locked `HaBlindIssueResponse<G>`
/// per output bound to `T'_comb = sum_a c_a * T'_a`. Returns `(responses, compressed_nullifiers)`.
pub fn ha_process_reissue<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    sk: &HaIssuerSecretKey<G>,
    expected_asp_nonce: &[u8; 32],
    req: &HaReissueRequest<G>,
    ctx: &[u8],
) -> Result<ReissueResult<G>, &'static str> {
    if &req.asp_nonce != expected_asp_nonce {
        return Err("stale or unexpected asp_nonce");
    }
    let gens = KvacGens::<G>::standard();
    let pp = sk.public_params(&gens);
    let (nfs, t_pts) = verify_reissue_common(&gens, &pp, sk, req, true, ctx)?;

    let mut t_comb = G::Point::IDENTITY;
    for (idx, &t) in t_pts.iter().enumerate() {
        let w = merge_weight::<G>(&req.asp_nonce, idx, &t_pts);
        t_comb = t_comb.add(t.smul(w));
    }
    if t_comb.is_identity() {
        return Err("merged lock point cancelled to identity");
    }

    let mut resps = Vec::with_capacity(req.out_requests.len());
    for (j, out_req) in req.out_requests.iter().enumerate() {
        let out_ctx = ha_reissue_output_ctx(ctx, j);
        let resp = ha_issuer_blind_issue(rng, sk, out_req, Some(t_comb), None, &out_ctx)?;
        resps.push(resp);
    }
    Ok((resps, nfs))
}

/// Verify an unlocked `HaReissueRequest` without issuing responses; returns unique compressed nullifiers.
pub fn ha_verify_reissue_unlocked<G: PrimeGroup>(
    sk: &HaIssuerSecretKey<G>,
    req: &HaReissueRequest<G>,
    ctx: &[u8],
) -> Result<Vec<Vec<u8>>, &'static str> {
    let gens = KvacGens::<G>::standard();
    let pp = sk.public_params(&gens);
    let (nfs, _) = verify_reissue_common(&gens, &pp, sk, req, false, ctx)?;
    Ok(nfs)
}

/// Verify an unlocked `HaReissueRequest` and issue fresh unlocked `HaBlindIssueResponse<G>`s.
pub fn ha_process_reissue_unlocked<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    sk: &HaIssuerSecretKey<G>,
    req: &HaReissueRequest<G>,
    ctx: &[u8],
) -> Result<ReissueResult<G>, &'static str> {
    let nfs = ha_verify_reissue_unlocked(sk, req, ctx)?;
    let mut resps = Vec::with_capacity(req.out_requests.len());
    for (j, out_req) in req.out_requests.iter().enumerate() {
        let out_ctx = ha_reissue_output_ctx(ctx, j);
        let resp = ha_issuer_blind_issue_unlocked(rng, sk, out_req, &out_ctx)?;
        resps.push(resp);
    }
    Ok((resps, nfs))
}

// ============================================================================
// Anonymous Inbound-LN Anti-DoS Tickets (Unlocked `HA-KVAC`, `314 B` Wire)
// ============================================================================

/// Epoch-scoped anonymous Anti-DoS ticket powered by unlocked `HA-KVAC` (`t_pt = None`, `s_delta = 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AntiDosPresentation<G: PrimeGroup> {
    pub epoch_expiry: u64,
    pub payment_hash: [u8; 32],
    pub show: HaShowDirect<G>,
}

impl<G: PrimeGroup> AntiDosPresentation<G> {
    pub fn context(payment_hash: &[u8; 32], epoch_expiry: u64) -> Vec<u8> {
        let mut ctx = b"BarkShield/LN/AntiDoS/v1".to_vec();
        ctx.extend_from_slice(payment_hash);
        ctx.extend_from_slice(&epoch_expiry.to_be_bytes());
        ctx
    }

    pub fn build<R: RngCore>(
        rng: &mut R,
        pp: &HaIssuerPublicParams<G>,
        ticket_cred: &HaCredential<G>,
        epoch_expiry: u64,
        payment_hash: [u8; 32],
    ) -> Result<Self, &'static str> {
        if ticket_cred.m1 != epoch_expiry {
            return Err("anti-DoS ticket credential epoch mismatch");
        }
        let ctx = Self::context(&payment_hash, epoch_expiry);
        let show = ha_build_show_unlocked(rng, pp, ticket_cred, &ctx)?;
        Ok(Self {
            epoch_expiry,
            payment_hash,
            show,
        })
    }

    pub fn verify(
        &self,
        sk: &HaIssuerSecretKey<G>,
        current_epoch: u64,
        spent_nullifiers: &mut HashSet<Vec<u8>>,
    ) -> Result<(), &'static str> {
        if self.epoch_expiry < current_epoch {
            return Err("anti-DoS ticket expired");
        }
        if self.show.t_pt.is_some() || !self.show.s_delta.is_zero() {
            return Err("anti-DoS ticket must use unlocked ShowDirect (t_pt = None, s_delta = 0)");
        }
        if self.show.m1_sats != self.epoch_expiry {
            return Err("anti-DoS ticket epoch mismatch");
        }
        let nf_bytes = self.show.nullifier.to_compressed_vec();
        if spent_nullifiers.contains(&nf_bytes) {
            return Err("anti-DoS ticket nullifier already spent (double-spend rejected)");
        }
        let ctx = Self::context(&self.payment_hash, self.epoch_expiry);
        if !ha_verify_show_direct(sk, &self.show, false, &ctx) {
            return Err("invalid HA-KVAC anti-DoS ticket proof");
        }
        spent_nullifiers.insert(nf_bytes);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    fn test_unlocked_antidos_and_reissue<G: PrimeGroup>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let gens = KvacGens::<G>::standard();
        let sk = HaIssuerSecretKey::<G>::random(&mut rng);
        let pp = sk.public_params(&gens);

        // 1. Fresh `r_iss` blocks e1_tilde inflation / replay determinism
        let ctx = b"unified-r-iss-check";
        let (req, st, mut r1) =
            ha_create_blind_issue_request::<G, _>(&mut rng, 100_000, true, ctx).unwrap();
        r1.zeroize();
        let resp1 = ha_issuer_blind_issue_unlocked(&mut rng, &sk, &req, ctx).unwrap();
        let resp2 = ha_issuer_blind_issue_unlocked(&mut rng, &sk, &req, ctx).unwrap();
        assert_ne!(resp1.e1_tilde, resp2.e1_tilde);
        assert_ne!(resp1.e2_tilde, resp2.e2_tilde);
        assert_ne!(resp1.s_r_iss, resp2.s_r_iss);
        assert_ne!(resp1.s_asp, resp2.s_asp);
        assert!(resp1.y_pt.is_none() && resp1.s_y.is_zero() && !resp1.prove_y_dlog);

        // Tampered s_r_iss rejected
        let mut bad = resp1.clone();
        bad.s_r_iss = bad.s_r_iss.add(G::Scalar::ONE);
        assert!(ha_user_verify_and_unblind_unlocked(&pp, &req, &bad, &st, 100_000, ctx).is_err());

        // Unlocked credential unblind & reissue (100k -> 40k hidden + 60k public)
        let cred =
            ha_user_verify_and_unblind_unlocked(&pp, &req, &resp1, &st, 100_000, ctx).unwrap();
        assert!(cred.is_unlocked());
        let (re_req, out_sts) =
            ha_build_reissue_request_unlocked(&mut rng, &pp, &[&cred], &[40_000], 60_000, b"re")
                .unwrap();
        let (re_resps, nfs) =
            ha_process_reissue_unlocked(&mut rng, &sk, &re_req, b"re").unwrap();
        assert_eq!(re_resps.len(), 1);
        assert_eq!(nfs.len(), 1);
        let out_ctx = ha_reissue_output_ctx(b"re", 0);
        let chg_cred = ha_user_verify_and_unblind_unlocked(
            &pp,
            &re_req.out_requests[0],
            &re_resps[0],
            &out_sts[0],
            40_000,
            &out_ctx,
        )
        .unwrap();
        assert_eq!(chg_cred.m1, 40_000);

        // 2. Unlocked Anti-DoS ticket + replay rejection
        let (ad_req, ad_st, mut ad_r1) =
            ha_create_blind_issue_request::<G, _>(&mut rng, 42, true, b"ad").unwrap();
        ad_r1.zeroize();
        let ad_resp = ha_issuer_blind_issue_unlocked(&mut rng, &sk, &ad_req, b"ad").unwrap();
        let ad_cred =
            ha_user_verify_and_unblind_unlocked(&pp, &ad_req, &ad_resp, &ad_st, 42, b"ad").unwrap();
        let pres =
            AntiDosPresentation::build(&mut rng, &pp, &ad_cred, 42, [0x77; 32]).unwrap();
        let mut spent = HashSet::new();
        pres.verify(&sk, 42, &mut spent).unwrap();
        assert!(pres.verify(&sk, 42, &mut spent).is_err());
        assert!(pres.verify(&sk, 43, &mut HashSet::new()).is_err());
    }

    #[test]
    fn unified_ha_kvac_unlocked_secp256k1() {
        test_unlocked_antidos_and_reissue::<Secp256k1Group>(0xCA11_0001);
    }

    #[cfg(feature = "p521")]
    #[test]
    fn unified_ha_kvac_unlocked_p521() {
        test_unlocked_antidos_and_reissue::<P521Group>(0xCA11_0521);
    }
}
