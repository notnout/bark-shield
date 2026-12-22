//! Crypto-agile CMZ14 / WabiSabi Keyed-Verification Anonymous Credentials (`MAC_GGM`),
//! parameterized over ANY `G: PrimeGroup`!
//!
//! **Side-channel disclaimer (NOT constant-time):** This pure-Rust reference crate uses
//! variable-time field, scalar, and point arithmetic in `secp_group` / `p521_group`. Production
//! `bark` deployments MUST use `libsecp256k1` (or an audited constant-time curve backend) for all
//! secret-key, issuer-MAC, blinding-factor, and credential-proving operations!
//!
//! Compiles and executes identically on:
//!   - `Secp256k1Group` (compact Bitcoin mainnet default today), AND
//!   - `P521Group` (NIST P-521 off-chain PQ-hardened larger curve immediately).
//!
//! Includes:
//!   1. **Issuer Honest-Issuance NIZK** (defeats ASP rogue-key tagging; strong Fiat–Shamir binding
//!      generators, issuer params, and full ElGamal request ciphertexts!)
//!   2. **ElGamal Blind Issuance (`issuer_blind_issue` / `user_verify_and_unblind`)**
//!   3. **Re-Randomized `Show` NIZK (`build_show_presentation` / `verify_show_presentation`)**
//!   4. **51-Bit Range Proofs (`RangeProof51`, `BulletproofRange51`, `AggregatedBulletproof51`)**
//!   5. **WabiSabi N-to-M Value Conservation (`ValueReissueProof<G>`)**
//!   6. **Anonymous Inbound-LN Anti-DoS Tickets (`AntiDosPresentation<G>`)**

use std::any::{Any, TypeId};
use std::collections::HashSet;
use std::sync::OnceLock;

use rand::RngCore;
use zeroize::Zeroize;

use crate::bulletproof::{AggBpGens, AggregatedBulletproof51, BpGens, BulletproofRange51, BP_MAX_AGG_M};
use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
#[cfg(feature = "p521")]
use crate::p521_group::P521Group;
use crate::secp_group::{Secp256k1Group, VALUE_BITS, VALUE_BOUND};

/// Strict upper bound on inputs/outputs in a single `ValueReissueProof`
/// (enforces Lean 4 `mod_q_balance_implies_exact_nat_balance` non-wraparound bound + kills verifier DoS!).
pub const MAX_KVAC_REISSUE_ITEMS: usize = 16;

/// Public NUMS generators for CMZ14 KVAC (`G = GENERATOR`, `H`, `H_nf`).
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
            let g: &'static dyn Any = SECP_GENS.get_or_init(KvacGens::<Secp256k1Group>::derive_uncached);
            return *g.downcast_ref::<Self>().expect("TypeId matched Secp256k1Group");
        }
        #[cfg(feature = "p521")]
        if tid == TypeId::of::<P521Group>() {
            let g: &'static dyn Any = P521_GENS.get_or_init(KvacGens::<P521Group>::derive_uncached);
            return *g.downcast_ref::<Self>().expect("TypeId matched P521Group");
        }
        Self::derive_uncached()
    }
}

/// Issuer secret key `(x0, x1, x2, x0_blind)` for 2-attribute CMZ14 `MAC_GGM`.
#[derive(Clone)]
pub struct IssuerSecretKey<G: PrimeGroup> {
    pub x0: G::Scalar,
    pub x1: G::Scalar,
    pub x2: G::Scalar,
    pub x0_blind: G::Scalar,
}

impl<G: PrimeGroup> Drop for IssuerSecretKey<G> {
    fn drop(&mut self) {
        self.x0.zeroize();
        self.x1.zeroize();
        self.x2.zeroize();
        self.x0_blind.zeroize();
    }
}

/// Issuer public parameters `(C_x0, X1, X2)` published inside `RoundParams`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IssuerPublicParams<G: PrimeGroup> {
    pub c_x0: G::Point,
    pub x1_pub: G::Point,
    pub x2_pub: G::Point,
}

impl<G: PrimeGroup> IssuerPublicParams<G> {
    pub fn to_bytes_vec(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(G::Point::COMPRESSED_LEN * 3);
        out.extend_from_slice(&self.c_x0.to_compressed_vec());
        out.extend_from_slice(&self.x1_pub.to_compressed_vec());
        out.extend_from_slice(&self.x2_pub.to_compressed_vec());
        out
    }

    pub fn has_identity(&self) -> bool {
        self.c_x0.is_identity() || self.x1_pub.is_identity() || self.x2_pub.is_identity()
    }
}

impl<G: PrimeGroup> IssuerSecretKey<G> {
    pub fn random<R: RngCore>(rng: &mut R) -> Self {
        Self {
            x0: G::Scalar::random(rng),
            x1: G::Scalar::random(rng),
            x2: G::Scalar::random(rng),
            x0_blind: G::Scalar::random(rng),
        }
    }

    pub fn public_params(&self, gens: &KvacGens<G>) -> IssuerPublicParams<G> {
        IssuerPublicParams {
            c_x0: gens.g.smul(self.x0).add(gens.h.smul(self.x0_blind)),
            x1_pub: gens.h.smul(self.x1),
            x2_pub: gens.h.smul(self.x2),
        }
    }
}

/// ElGamal ciphertext encrypting scalar `m` under user ephemeral key `K = k * G`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ElGamalCt<G: PrimeGroup> {
    pub c1: G::Point,
    pub c2: G::Point,
}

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

#[derive(Clone, Debug)]
pub struct BlindIssueRequest<G: PrimeGroup> {
    pub user_pk: G::Point,
    pub ct1: ElGamalCt<G>,
    pub ct2: ElGamalCt<G>,
    pub revealed_m1: Option<G::Scalar>,
    pub challenge: G::Scalar,
    pub resp_k: G::Scalar,
    pub resp_m1: G::Scalar,
    pub resp_m2: G::Scalar,
    pub resp_r1: G::Scalar,
    pub resp_r2: G::Scalar,
}

pub struct BlindIssueUserState<G: PrimeGroup> {
    pub k: G::Scalar,
    pub m1: G::Scalar,
    pub m2: G::Scalar,
}

impl<G: PrimeGroup> Drop for BlindIssueUserState<G> {
    fn drop(&mut self) {
        self.k.zeroize();
        self.m1.zeroize();
        self.m2.zeroize();
    }
}

#[derive(Clone, Debug)]
pub struct BlindIssueResponse<G: PrimeGroup> {
    pub u: G::Point,
    pub e1_tilde: G::Point,
    pub e2_tilde: G::Point,
    pub p_cx0: G::Point,
    pub p_x1: G::Point,
    pub p_x2: G::Point,
    pub chal: G::Scalar,
    pub s_b: G::Scalar,
    pub s_bx0: G::Scalar,
    pub s_bx1: G::Scalar,
    pub s_bx2: G::Scalar,
    pub s_bx0_blind: G::Scalar,
    pub s_r_iss: G::Scalar,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Credential<G: PrimeGroup> {
    pub m1: G::Scalar,
    pub m2: G::Scalar,
    pub u: G::Point,
    pub u_prime: G::Point,
}

impl<G: PrimeGroup> Drop for Credential<G> {
    fn drop(&mut self) {
        self.m1.zeroize();
        self.m2.zeroize();
    }
}

#[derive(Clone, Debug)]
pub struct ShowPresentation<G: PrimeGroup> {
    pub u_bar: G::Point,
    pub c_m1: G::Point,
    pub c_m2: G::Point,
    pub c_u_prime: G::Point,
    pub nullifier: G::Point,
    pub pedersen_val: G::Point,
    pub revealed_m1: Option<G::Scalar>,
    pub chal: G::Scalar,
    pub s_m1: G::Scalar,
    pub s_m2: G::Scalar,
    pub s_z1: G::Scalar,
    pub s_z2: G::Scalar,
    pub s_r: G::Scalar,
    pub s_rho: G::Scalar,
}

impl<G: PrimeGroup> ShowPresentation<G> {
    pub fn serialized_size_bytes(&self) -> usize {
        6 * G::Point::COMPRESSED_LEN
            + 7 * G::Scalar::BYTE_LEN
            + 1
            + if self.revealed_m1.is_some() {
                G::Scalar::BYTE_LEN
            } else {
                0
            }
    }
}

// ============================================================================
// Strong Length-Prefixed Fiat–Shamir Transcripts (Binding All Public Parameters)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn blind_req_challenge<G: PrimeGroup>(
    gens: &KvacGens<G>,
    context: &[u8],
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
    let rev_bytes = revealed_m1
        .map(|x| x.to_be_bytes_vec())
        .unwrap_or_else(|| vec![0u8; G::Scalar::BYTE_LEN]);
    let rev_flag = [if revealed_m1.is_some() { 1u8 } else { 0u8 }];
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (context.len() as u32).to_be_bytes();
    G::Scalar::hash_to_scalar(
        "BarkShield/KVAC/BlindReq/v2",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            context,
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
    context: &[u8],
    pp: &IssuerPublicParams<G>,
    req: &BlindIssueRequest<G>,
    u: G::Point,
    p_cx0: G::Point,
    p_x1: G::Point,
    p_x2: G::Point,
    e1_tilde: G::Point,
    e2_tilde: G::Point,
    t_u: G::Point,
    t_b_cx0: G::Point,
    t_b_x1: G::Point,
    t_b_x2: G::Point,
    t_cx0: G::Point,
    t_x1: G::Point,
    t_x2: G::Point,
    t_e1: G::Point,
    t_e2: G::Point,
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (context.len() as u32).to_be_bytes();
    G::Scalar::hash_to_scalar(
        "BarkShield/KVAC/HonestIssue/v3",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            context,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &pp.to_bytes_vec(),
            &req.user_pk.to_compressed_vec(),
            &req.ct1.c1.to_compressed_vec(),
            &req.ct1.c2.to_compressed_vec(),
            &req.ct2.c1.to_compressed_vec(),
            &req.ct2.c2.to_compressed_vec(),
            &u.to_compressed_vec(),
            &p_cx0.to_compressed_vec(),
            &p_x1.to_compressed_vec(),
            &p_x2.to_compressed_vec(),
            &e1_tilde.to_compressed_vec(),
            &e2_tilde.to_compressed_vec(),
            &t_u.to_compressed_vec(),
            &t_b_cx0.to_compressed_vec(),
            &t_b_x1.to_compressed_vec(),
            &t_b_x2.to_compressed_vec(),
            &t_cx0.to_compressed_vec(),
            &t_x1.to_compressed_vec(),
            &t_x2.to_compressed_vec(),
            &t_e1.to_compressed_vec(),
            &t_e2.to_compressed_vec(),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn show_challenge<G: PrimeGroup>(
    gens: &KvacGens<G>,
    context: &[u8],
    pp: &IssuerPublicParams<G>,
    revealed_m1: Option<G::Scalar>,
    u_bar: G::Point,
    c_m1: G::Point,
    c_m2: G::Point,
    c_u_prime: G::Point,
    nullifier: G::Point,
    pedersen_val: G::Point,
    a_v: G::Point,
    a_cm1: G::Point,
    a_cm2: G::Point,
    a_nf: G::Point,
    a_ped: G::Point,
) -> G::Scalar {
    let rev_bytes = revealed_m1
        .map(|x| x.to_be_bytes_vec())
        .unwrap_or_else(|| vec![0u8; G::Scalar::BYTE_LEN]);
    let rev_flag = [if revealed_m1.is_some() { 1u8 } else { 0u8 }];
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (context.len() as u32).to_be_bytes();
    G::Scalar::hash_to_scalar(
        "BarkShield/KVAC/Show/v2",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            context,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &gens.h_nf.to_compressed_vec(),
            &pp.to_bytes_vec(),
            &rev_flag,
            &rev_bytes,
            &u_bar.to_compressed_vec(),
            &c_m1.to_compressed_vec(),
            &c_m2.to_compressed_vec(),
            &c_u_prime.to_compressed_vec(),
            &nullifier.to_compressed_vec(),
            &pedersen_val.to_compressed_vec(),
            &a_v.to_compressed_vec(),
            &a_cm1.to_compressed_vec(),
            &a_cm2.to_compressed_vec(),
            &a_nf.to_compressed_vec(),
            &a_ped.to_compressed_vec(),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn out_eq_challenge<G: PrimeGroup>(
    gens: &KvacGens<G>,
    range_ctx: &[u8],
    user_pk: G::Point,
    ct1: ElGamalCt<G>,
    pedersen_out: G::Point,
    t_c1: G::Point,
    t_c2: G::Point,
    t_ped: G::Point,
) -> G::Scalar {
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (range_ctx.len() as u32).to_be_bytes();
    G::Scalar::hash_to_scalar(
        "BarkShield/KVAC/OutEq/v2",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            range_ctx,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &user_pk.to_compressed_vec(),
            &ct1.c1.to_compressed_vec(),
            &ct1.c2.to_compressed_vec(),
            &pedersen_out.to_compressed_vec(),
            &t_c1.to_compressed_vec(),
            &t_c2.to_compressed_vec(),
            &t_ped.to_compressed_vec(),
        ],
    )
}

/// Hardened balance transcript binding generators, length-prefixed group/context, ALL input
/// nullifiers, input Pedersen commitments, output Pedersen commitments, and public amounts.
#[allow(clippy::too_many_arguments)]
fn balance_challenge<G: PrimeGroup>(
    gens: &KvacGens<G>,
    context: &[u8],
    inputs: &[ShowPresentation<G>],
    outputs: &[NewCredOutputProof<G>],
    public_out_sats: u64,
    fee_sats: u64,
    delta_p: G::Point,
    t_bal: G::Point,
) -> G::Scalar {
    let mut binding = Vec::with_capacity(
        (inputs.len() * 2 + outputs.len()) * G::Point::COMPRESSED_LEN + 16,
    );
    binding.extend_from_slice(&(inputs.len() as u32).to_be_bytes());
    for inp in inputs {
        binding.extend_from_slice(&inp.nullifier.to_compressed_vec());
        binding.extend_from_slice(&inp.pedersen_val.to_compressed_vec());
    }
    binding.extend_from_slice(&(outputs.len() as u32).to_be_bytes());
    for out in outputs {
        binding.extend_from_slice(&out.pedersen_out.to_compressed_vec());
    }
    let name_len = (G::NAME.len() as u32).to_be_bytes();
    let ctx_len = (context.len() as u32).to_be_bytes();
    G::Scalar::hash_to_scalar(
        "BarkShield/KVAC/Balance/v3",
        &[
            &name_len,
            G::NAME.as_bytes(),
            &ctx_len,
            context,
            &gens.g.to_compressed_vec(),
            &gens.h.to_compressed_vec(),
            &binding,
            &public_out_sats.to_be_bytes(),
            &fee_sats.to_be_bytes(),
            &delta_p.to_compressed_vec(),
            &t_bal.to_compressed_vec(),
        ],
    )
}

fn create_blind_issue_request_with_r1<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    m1: G::Scalar,
    m2: G::Scalar,
    reveal_m1: bool,
    context: &[u8],
) -> (BlindIssueRequest<G>, BlindIssueUserState<G>, G::Scalar) {
    let k = G::Scalar::random(rng);
    let user_pk = G::Point::GENERATOR.smul(k);
    let r1 = G::Scalar::random(rng);
    let mut r2 = G::Scalar::random(rng);
    let ct1 = ElGamalCt::<G>::encrypt(user_pk, m1, r1);
    let ct2 = ElGamalCt::<G>::encrypt(user_pk, m2, r2);
    let revealed_m1 = if reveal_m1 { Some(m1) } else { None };

    let mut wk = G::Scalar::random(rng);
    let mut wm1 = if reveal_m1 { G::Scalar::ZERO } else { G::Scalar::random(rng) };
    let mut wm2 = G::Scalar::random(rng);
    let mut wr1 = G::Scalar::random(rng);
    let mut wr2 = G::Scalar::random(rng);

    let a_pk = G::Point::GENERATOR.smul(wk);
    let a_11 = G::Point::GENERATOR.smul(wr1);
    let a_12 = if reveal_m1 {
        user_pk.smul(wr1)
    } else {
        G::Point::GENERATOR.smul(wm1).add(user_pk.smul(wr1))
    };
    let a_21 = G::Point::GENERATOR.smul(wr2);
    let a_22 = G::Point::GENERATOR.smul(wm2).add(user_pk.smul(wr2));

    let challenge = blind_req_challenge::<G>(
        gens,
        context,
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

    let req = BlindIssueRequest {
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
        resp_m2: wm2.add(challenge.mul(m2)),
        resp_r1: wr1.add(challenge.mul(r1)),
        resp_r2: wr2.add(challenge.mul(r2)),
    };

    r2.zeroize();
    wk.zeroize();
    wm1.zeroize();
    wm2.zeroize();
    wr1.zeroize();
    wr2.zeroize();

    (req, BlindIssueUserState { k, m1, m2 }, r1)
}

pub fn create_blind_issue_request<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    m1: G::Scalar,
    m2: G::Scalar,
    reveal_m1: bool,
    context: &[u8],
) -> (BlindIssueRequest<G>, BlindIssueUserState<G>) {
    let gens = KvacGens::<G>::standard();
    let (req, st, mut r1) =
        create_blind_issue_request_with_r1::<G, _>(rng, &gens, m1, m2, reveal_m1, context);
    r1.zeroize();
    (req, st)
}

pub fn verify_blind_issue_request<G: PrimeGroup>(
    req: &BlindIssueRequest<G>,
    context: &[u8],
) -> bool {
    let gens = KvacGens::<G>::standard();
    verify_blind_issue_request_with_gens(&gens, req, context)
}

fn verify_blind_issue_request_with_gens<G: PrimeGroup>(
    gens: &KvacGens<G>,
    req: &BlindIssueRequest<G>,
    context: &[u8],
) -> bool {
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
    let a_pk = G::Point::GENERATOR.smul(req.resp_k).sub(req.user_pk.smul(c));
    let a_11 = G::Point::GENERATOR.smul(req.resp_r1).sub(req.ct1.c1.smul(c));
    let a_12 = if let Some(m1) = req.revealed_m1 {
        let target = req.ct1.c2.sub(G::Point::GENERATOR.smul(m1));
        req.user_pk.smul(req.resp_r1).sub(target.smul(c))
    } else {
        G::Point::GENERATOR
            .smul(req.resp_m1)
            .add(req.user_pk.smul(req.resp_r1))
            .sub(req.ct1.c2.smul(c))
    };
    let a_21 = G::Point::GENERATOR.smul(req.resp_r2).sub(req.ct2.c1.smul(c));
    let a_22 = G::Point::GENERATOR
        .smul(req.resp_m2)
        .add(req.user_pk.smul(req.resp_r2))
        .sub(req.ct2.c2.smul(c));

    let expected = blind_req_challenge::<G>(
        gens,
        context,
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

pub fn issuer_blind_issue<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    sk: &IssuerSecretKey<G>,
    req: &BlindIssueRequest<G>,
    context: &[u8],
) -> Result<BlindIssueResponse<G>, &'static str> {
    if !verify_blind_issue_request_with_gens(gens, req, context) {
        return Err("invalid blind issue request proof");
    }
    let pp = sk.public_params(gens);
    let mut b = G::Scalar::random(rng);
    let mut r_iss = G::Scalar::random(rng);

    let mut bx0 = b.mul(sk.x0);
    let mut bx1 = b.mul(sk.x1);
    let mut bx2 = b.mul(sk.x2);
    let mut bx0_blind = b.mul(sk.x0_blind);

    let u = gens.g.smul(b);
    let p_cx0 = pp.c_x0.smul(b);
    let p_x1 = pp.x1_pub.smul(b);
    let p_x2 = pp.x2_pub.smul(b);

    // Fresh issuer ElGamal re-randomization `(r_iss * G, r_iss * user_pk)` prevents
    // leaking `(r1 * x1 + r2 * x2) * U` unblinded to a malicious user holding `(r1, r2)`.
    let e1_tilde = gens
        .g
        .smul(r_iss)
        .add(req.ct1.c1.smul(bx1))
        .add(req.ct2.c1.smul(bx2));
    let e2_tilde = req
        .user_pk
        .smul(r_iss)
        .add(gens.g.smul(bx0))
        .add(req.ct1.c2.smul(bx1))
        .add(req.ct2.c2.smul(bx2));

    if u.is_identity()
        || p_cx0.is_identity()
        || p_x1.is_identity()
        || p_x2.is_identity()
        || e1_tilde.is_identity()
        || e2_tilde.is_identity()
    {
        b.zeroize();
        r_iss.zeroize();
        bx0.zeroize();
        bx1.zeroize();
        bx2.zeroize();
        bx0_blind.zeroize();
        return Err("degenerate identity point in blind issue response");
    }

    let mut wb = G::Scalar::random(rng);
    let mut w_bx0 = G::Scalar::random(rng);
    let mut w_bx1 = G::Scalar::random(rng);
    let mut w_bx2 = G::Scalar::random(rng);
    let mut w_bx0b = G::Scalar::random(rng);
    let mut w_r_iss = G::Scalar::random(rng);

    let t_u = gens.g.smul(wb);
    let t_b_cx0 = pp.c_x0.smul(wb);
    let t_b_x1 = pp.x1_pub.smul(wb);
    let t_b_x2 = pp.x2_pub.smul(wb);

    let t_cx0 = gens.g.smul(w_bx0).add(gens.h.smul(w_bx0b));
    let t_x1 = gens.h.smul(w_bx1);
    let t_x2 = gens.h.smul(w_bx2);
    let t_e1 = gens
        .g
        .smul(w_r_iss)
        .add(req.ct1.c1.smul(w_bx1))
        .add(req.ct2.c1.smul(w_bx2));
    let t_e2 = req
        .user_pk
        .smul(w_r_iss)
        .add(gens.g.smul(w_bx0))
        .add(req.ct1.c2.smul(w_bx1))
        .add(req.ct2.c2.smul(w_bx2));

    let chal = honest_issue_challenge::<G>(
        gens, context, &pp, req, u, p_cx0, p_x1, p_x2, e1_tilde, e2_tilde, t_u, t_b_cx0, t_b_x1,
        t_b_x2, t_cx0, t_x1, t_x2, t_e1, t_e2,
    );

    let resp = BlindIssueResponse {
        u,
        e1_tilde,
        e2_tilde,
        p_cx0,
        p_x1,
        p_x2,
        chal,
        s_b: wb.add(chal.mul(b)),
        s_bx0: w_bx0.add(chal.mul(bx0)),
        s_bx1: w_bx1.add(chal.mul(bx1)),
        s_bx2: w_bx2.add(chal.mul(bx2)),
        s_bx0_blind: w_bx0b.add(chal.mul(bx0_blind)),
        s_r_iss: w_r_iss.add(chal.mul(r_iss)),
    };

    // Zeroize all ephemeral issuer witness scalars before returning.
    b.zeroize();
    r_iss.zeroize();
    bx0.zeroize();
    bx1.zeroize();
    bx2.zeroize();
    bx0_blind.zeroize();
    wb.zeroize();
    w_bx0.zeroize();
    w_bx1.zeroize();
    w_bx2.zeroize();
    w_bx0b.zeroize();
    w_r_iss.zeroize();

    Ok(resp)
}

pub fn user_verify_and_unblind<G: PrimeGroup>(
    gens: &KvacGens<G>,
    pp: &IssuerPublicParams<G>,
    req: &BlindIssueRequest<G>,
    resp: &BlindIssueResponse<G>,
    user_state: &BlindIssueUserState<G>,
    context: &[u8],
) -> Result<Credential<G>, &'static str> {
    if pp.has_identity() {
        return Err("issuer public parameters contain identity point");
    }
    if req.user_pk.is_identity() || req.ct1.has_identity() || req.ct2.has_identity() {
        return Err("blind issue request contains identity point");
    }
    if resp.u.is_identity()
        || resp.p_cx0.is_identity()
        || resp.p_x1.is_identity()
        || resp.p_x2.is_identity()
        || resp.e1_tilde.is_identity()
        || resp.e2_tilde.is_identity()
    {
        return Err("issuer sent identity point in blind issue response");
    }

    let c = resp.chal;
    let t_u = gens.g.smul(resp.s_b).sub(resp.u.smul(c));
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
    let t_e1 = gens
        .g
        .smul(resp.s_r_iss)
        .add(req.ct1.c1.smul(resp.s_bx1))
        .add(req.ct2.c1.smul(resp.s_bx2))
        .sub(resp.e1_tilde.smul(c));
    let t_e2 = req
        .user_pk
        .smul(resp.s_r_iss)
        .add(gens.g.smul(resp.s_bx0))
        .add(req.ct1.c2.smul(resp.s_bx1))
        .add(req.ct2.c2.smul(resp.s_bx2))
        .sub(resp.e2_tilde.smul(c));

    let expected = honest_issue_challenge::<G>(
        gens,
        context,
        pp,
        req,
        resp.u,
        resp.p_cx0,
        resp.p_x1,
        resp.p_x2,
        resp.e1_tilde,
        resp.e2_tilde,
        t_u,
        t_b_cx0,
        t_b_x1,
        t_b_x2,
        t_cx0,
        t_x1,
        t_x2,
        t_e1,
        t_e2,
    );
    if expected != c {
        return Err("issuer honest-issuance proof failed (possible rogue-key tagging!)");
    }

    let u_prime = resp.e2_tilde.sub(resp.e1_tilde.smul(user_state.k));
    if u_prime.is_identity() {
        return Err("degenerate unblinded MAC");
    }
    Ok(Credential {
        m1: user_state.m1,
        m2: user_state.m2,
        u: resp.u,
        u_prime,
    })
}

pub fn build_show_presentation<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    pp: &IssuerPublicParams<G>,
    cred: &Credential<G>,
    reveal_m1: bool,
    rho_override: Option<G::Scalar>,
    context: &[u8],
) -> (ShowPresentation<G>, G::Scalar) {
    let mut t = G::Scalar::random(rng);
    let u_bar = cred.u.smul(t);
    let u_bar_prime = cred.u_prime.smul(t);

    let mut z1 = G::Scalar::random(rng);
    let mut z2 = G::Scalar::random(rng);
    let mut r = G::Scalar::random(rng);
    let rho = rho_override.unwrap_or_else(|| G::Scalar::random(rng));

    let c_m1 = u_bar.smul(cred.m1).add(gens.h.smul(z1));
    let c_m2 = u_bar.smul(cred.m2).add(gens.h.smul(z2));
    let c_u_prime = u_bar_prime.add(gens.g.smul(r));
    let nullifier = gens.h_nf.smul(cred.m2);
    let pedersen_val = gens.g.smul(cred.m1).add(gens.h.smul(rho));
    let revealed_m1 = if reveal_m1 { Some(cred.m1) } else { None };

    let mut wm1 = if reveal_m1 {
        G::Scalar::ZERO
    } else {
        G::Scalar::random(rng)
    };
    let mut wm2 = G::Scalar::random(rng);
    let mut wz1 = G::Scalar::random(rng);
    let mut wz2 = G::Scalar::random(rng);
    let mut wr = G::Scalar::random(rng);
    let mut wrho = G::Scalar::random(rng);

    let a_v = pp
        .x1_pub
        .smul(wz1)
        .add(pp.x2_pub.smul(wz2))
        .sub(gens.g.smul(wr));
    let a_cm1 = if reveal_m1 {
        gens.h.smul(wz1)
    } else {
        u_bar.smul(wm1).add(gens.h.smul(wz1))
    };
    let a_cm2 = u_bar.smul(wm2).add(gens.h.smul(wz2));
    let a_nf = gens.h_nf.smul(wm2);
    let a_ped = if reveal_m1 {
        gens.h.smul(wrho)
    } else {
        gens.g.smul(wm1).add(gens.h.smul(wrho))
    };

    let chal = show_challenge::<G>(
        gens,
        context,
        pp,
        revealed_m1,
        u_bar,
        c_m1,
        c_m2,
        c_u_prime,
        nullifier,
        pedersen_val,
        a_v,
        a_cm1,
        a_cm2,
        a_nf,
        a_ped,
    );

    let pres = ShowPresentation {
        u_bar,
        c_m1,
        c_m2,
        c_u_prime,
        nullifier,
        pedersen_val,
        revealed_m1,
        chal,
        s_m1: if reveal_m1 {
            G::Scalar::ZERO
        } else {
            wm1.add(chal.mul(cred.m1))
        },
        s_m2: wm2.add(chal.mul(cred.m2)),
        s_z1: wz1.add(chal.mul(z1)),
        s_z2: wz2.add(chal.mul(z2)),
        s_r: wr.add(chal.mul(r)),
        s_rho: wrho.add(chal.mul(rho)),
    };

    t.zeroize();
    z1.zeroize();
    z2.zeroize();
    r.zeroize();
    wm1.zeroize();
    wm2.zeroize();
    wz1.zeroize();
    wz2.zeroize();
    wr.zeroize();
    wrho.zeroize();

    (pres, rho)
}

pub fn verify_show_presentation<G: PrimeGroup>(
    gens: &KvacGens<G>,
    sk: &IssuerSecretKey<G>,
    pres: &ShowPresentation<G>,
    context: &[u8],
) -> bool {
    if pres.u_bar.is_identity()
        || pres.c_m1.is_identity()
        || pres.c_m2.is_identity()
        || pres.c_u_prime.is_identity()
        || pres.nullifier.is_identity()
        || pres.pedersen_val.is_identity()
    {
        return false;
    }
    if pres.revealed_m1.is_some() && !pres.s_m1.is_zero() {
        return false;
    }
    let pp = sk.public_params(gens);
    let c = pres.chal;

    let v_check = pres
        .u_bar
        .smul(sk.x0)
        .add(pres.c_m1.smul(sk.x1))
        .add(pres.c_m2.smul(sk.x2))
        .sub(pres.c_u_prime);

    let a_v = pp
        .x1_pub
        .smul(pres.s_z1)
        .add(pp.x2_pub.smul(pres.s_z2))
        .sub(gens.g.smul(pres.s_r))
        .sub(v_check.smul(c));

    let (a_cm1, a_ped) = if let Some(m1) = pres.revealed_m1 {
        let cm1_adj = pres.c_m1.sub(pres.u_bar.smul(m1));
        let ped_adj = pres.pedersen_val.sub(gens.g.smul(m1));
        (
            gens.h.smul(pres.s_z1).sub(cm1_adj.smul(c)),
            gens.h.smul(pres.s_rho).sub(ped_adj.smul(c)),
        )
    } else {
        (
            pres.u_bar
                .smul(pres.s_m1)
                .add(gens.h.smul(pres.s_z1))
                .sub(pres.c_m1.smul(c)),
            gens.g
                .smul(pres.s_m1)
                .add(gens.h.smul(pres.s_rho))
                .sub(pres.pedersen_val.smul(c)),
        )
    };
    let a_cm2 = pres
        .u_bar
        .smul(pres.s_m2)
        .add(gens.h.smul(pres.s_z2))
        .sub(pres.c_m2.smul(c));
    let a_nf = gens.h_nf.smul(pres.s_m2).sub(pres.nullifier.smul(c));

    let expected = show_challenge::<G>(
        gens,
        context,
        &pp,
        pres.revealed_m1,
        pres.u_bar,
        pres.c_m1,
        pres.c_m2,
        pres.c_u_prime,
        pres.nullifier,
        pres.pedersen_val,
        a_v,
        a_cm1,
        a_cm2,
        a_nf,
        a_ped,
    );
    expected == c
}

// ============================================================================
// 51-Bit AOS 2-Branch Ring Range Proof (generic over ANY `G: PrimeGroup`!)
// ============================================================================

#[derive(Clone, Debug)]
pub struct BitOrProof<G: PrimeGroup> {
    pub c_bit: G::Point,
    pub e0: G::Scalar,
    pub s0: G::Scalar,
    pub s1: G::Scalar,
}

#[derive(Clone, Debug)]
pub struct RangeProof51<G: PrimeGroup> {
    pub bits: Vec<BitOrProof<G>>,
}

impl<G: PrimeGroup> RangeProof51<G> {
    pub fn prove<R: RngCore>(
        rng: &mut R,
        gens: &KvacGens<G>,
        value: u64,
        rho: G::Scalar,
        context: &[u8],
    ) -> Result<(G::Point, Self), &'static str> {
        if value >= VALUE_BOUND {
            return Err("value exceeds 51-bit range bound");
        }
        let mut rhos = Vec::with_capacity(VALUE_BITS);
        let mut rho_sum = G::Scalar::ZERO;
        for _ in 0..(VALUE_BITS - 1) {
            let ri = G::Scalar::random(rng);
            rho_sum = rho_sum.add(ri);
            rhos.push(ri);
        }
        rhos.push(rho.sub(rho_sum));
        rho_sum.zeroize();

        let mut bits = Vec::with_capacity(VALUE_BITS);
        let mut full_commit = G::Point::IDENTITY;
        let name_len = (G::NAME.len() as u32).to_be_bytes();
        let ctx_len = (context.len() as u32).to_be_bytes();
        let g_enc = gens.g.to_compressed_vec();
        let h_enc = gens.h.to_compressed_vec();

        for i in 0..VALUE_BITS {
            let bit_is_one = ((value >> i) & 1) == 1;
            let weight_g = gens.g.smul(G::Scalar::from_u64(1u64 << i));
            let c_bit = if bit_is_one {
                weight_g.add(gens.h.smul(rhos[i]))
            } else {
                gens.h.smul(rhos[i])
            };
            full_commit = full_commit.add(c_bit);

            let p0 = c_bit;
            let p1 = c_bit.sub(weight_g);
            let idx_bytes = (i as u32).to_be_bytes();
            let c_bytes = c_bit.to_compressed_vec();

            let (e0, s0, s1) = if !bit_is_one {
                let mut w0 = G::Scalar::random(rng);
                let a0 = gens.h.smul(w0);
                let e1 = G::Scalar::hash_to_scalar(
                    "BarkShield/Range51/AOS/v2/0",
                    &[
                        &name_len,
                        G::NAME.as_bytes(),
                        &ctx_len,
                        context,
                        &g_enc,
                        &h_enc,
                        &idx_bytes,
                        &c_bytes,
                        &a0.to_compressed_vec(),
                    ],
                );
                let s1 = G::Scalar::random(rng);
                let a1 = gens.h.smul(s1).sub(p1.smul(e1));
                let e0 = G::Scalar::hash_to_scalar(
                    "BarkShield/Range51/AOS/v2/1",
                    &[
                        &name_len,
                        G::NAME.as_bytes(),
                        &ctx_len,
                        context,
                        &g_enc,
                        &h_enc,
                        &idx_bytes,
                        &c_bytes,
                        &a1.to_compressed_vec(),
                    ],
                );
                let s0 = w0.add(e0.mul(rhos[i]));
                w0.zeroize();
                (e0, s0, s1)
            } else {
                let mut w1 = G::Scalar::random(rng);
                let a1 = gens.h.smul(w1);
                let e0 = G::Scalar::hash_to_scalar(
                    "BarkShield/Range51/AOS/v2/1",
                    &[
                        &name_len,
                        G::NAME.as_bytes(),
                        &ctx_len,
                        context,
                        &g_enc,
                        &h_enc,
                        &idx_bytes,
                        &c_bytes,
                        &a1.to_compressed_vec(),
                    ],
                );
                let s0 = G::Scalar::random(rng);
                let a0 = gens.h.smul(s0).sub(p0.smul(e0));
                let e1 = G::Scalar::hash_to_scalar(
                    "BarkShield/Range51/AOS/v2/0",
                    &[
                        &name_len,
                        G::NAME.as_bytes(),
                        &ctx_len,
                        context,
                        &g_enc,
                        &h_enc,
                        &idx_bytes,
                        &c_bytes,
                        &a0.to_compressed_vec(),
                    ],
                );
                let s1 = w1.add(e1.mul(rhos[i]));
                w1.zeroize();
                (e0, s0, s1)
            };

            bits.push(BitOrProof { c_bit, e0, s0, s1 });
        }
        for r in &mut rhos {
            r.zeroize();
        }

        debug_assert_eq!(
            full_commit,
            gens.g
                .smul(G::Scalar::from_u64(value))
                .add(gens.h.smul(rho))
        );
        Ok((full_commit, Self { bits }))
    }

    pub fn verify(&self, gens: &KvacGens<G>, commit: G::Point, context: &[u8]) -> bool {
        if self.bits.len() != VALUE_BITS {
            return false;
        }
        let name_len = (G::NAME.len() as u32).to_be_bytes();
        let ctx_len = (context.len() as u32).to_be_bytes();
        let g_enc = gens.g.to_compressed_vec();
        let h_enc = gens.h.to_compressed_vec();
        let mut sum = G::Point::IDENTITY;
        for (i, bp) in self.bits.iter().enumerate() {
            if bp.c_bit.is_identity() {
                return false;
            }
            sum = sum.add(bp.c_bit);
            let weight_g = gens.g.smul(G::Scalar::from_u64(1u64 << i));
            let p0 = bp.c_bit;
            let p1 = bp.c_bit.sub(weight_g);
            let idx_bytes = (i as u32).to_be_bytes();
            let c_bytes = bp.c_bit.to_compressed_vec();

            let a0 = gens.h.smul(bp.s0).sub(p0.smul(bp.e0));
            let e1 = G::Scalar::hash_to_scalar(
                "BarkShield/Range51/AOS/v2/0",
                &[
                    &name_len,
                    G::NAME.as_bytes(),
                    &ctx_len,
                    context,
                    &g_enc,
                    &h_enc,
                    &idx_bytes,
                    &c_bytes,
                    &a0.to_compressed_vec(),
                ],
            );
            let a1 = gens.h.smul(bp.s1).sub(p1.smul(e1));
            let e0_check = G::Scalar::hash_to_scalar(
                "BarkShield/Range51/AOS/v2/1",
                &[
                    &name_len,
                    G::NAME.as_bytes(),
                    &ctx_len,
                    context,
                    &g_enc,
                    &h_enc,
                    &idx_bytes,
                    &c_bytes,
                    &a1.to_compressed_vec(),
                ],
            );
            if e0_check != bp.e0 {
                return false;
            }
        }
        sum == commit
    }

    pub fn serialized_size_bytes(&self) -> usize {
        self.bits.len() * (G::Point::COMPRESSED_LEN + 3 * G::Scalar::BYTE_LEN)
    }
}

// ============================================================================
// WabiSabi N-to-M KVAC Split/Merge Reissuance + Anonymous Inbound-LN Anti-DoS
// ============================================================================

/// Selects the 51-bit range-proof construction attached to hidden outputs in `ValueReissueProof`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeProofMode {
    Aos51,
    Bulletproof51,
    AggregatedBulletproof51,
}

#[derive(Clone, Debug)]
pub struct NewCredOutputProof<G: PrimeGroup> {
    pub issue_req: BlindIssueRequest<G>,
    pub pedersen_out: G::Point,
    pub range_proof: RangeProof51<G>,
    pub bulletproof: Option<BulletproofRange51<G>>,
    pub eq_chal: G::Scalar,
    pub eq_s_m1: G::Scalar,
    pub eq_s_r1: G::Scalar,
    pub eq_s_rho: G::Scalar,
}

#[derive(Clone, Debug)]
pub struct ValueReissueProof<G: PrimeGroup> {
    pub inputs: Vec<ShowPresentation<G>>,
    pub outputs: Vec<NewCredOutputProof<G>>,
    pub agg_bulletproof: Option<AggregatedBulletproof51<G>>,
    pub public_out_sats: u64,
    pub fee_sats: u64,
    pub bal_chal: G::Scalar,
    pub bal_s_rho: G::Scalar,
}

impl<G: PrimeGroup> ValueReissueProof<G> {
    /// Detect the homogeneous range-proof mode of `self` (enforcing strict single-mode exclusivity).
    /// Returns `Ok(None)` if `self.outputs.is_empty()` and `agg_bulletproof.is_none()`.
    pub fn detected_range_proof_mode(&self) -> Result<Option<RangeProofMode>, &'static str> {
        if self.outputs.is_empty() {
            if self.agg_bulletproof.is_some() {
                return Err("agg_bulletproof present with zero hidden outputs");
            }
            return Ok(None);
        }
        if self.agg_bulletproof.is_some() {
            for out in &self.outputs {
                if !out.range_proof.bits.is_empty() || out.bulletproof.is_some() {
                    return Err(
                        "ambiguous dual range proof: agg_bulletproof cannot coexist with per-output range proofs",
                    );
                }
            }
            return Ok(Some(RangeProofMode::AggregatedBulletproof51));
        }
        let mut saw_aos = false;
        let mut saw_bp = false;
        for out in &self.outputs {
            match (&out.bulletproof, out.range_proof.bits.is_empty()) {
                (Some(_), true) => saw_bp = true,
                (None, false) => saw_aos = true,
                (Some(_), false) => {
                    return Err(
                        "ambiguous dual range proof: both bulletproof and AOS bits present",
                    );
                }
                (None, true) => {
                    return Err("missing range proof on hidden output");
                }
            }
        }
        if saw_aos && saw_bp {
            return Err("mixed AOS51 and Bulletproof51 range proofs inside single ValueReissueProof");
        }
        if saw_bp {
            Ok(Some(RangeProofMode::Bulletproof51))
        } else {
            Ok(Some(RangeProofMode::Aos51))
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub fn prove_value_reissue<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    pp: &IssuerPublicParams<G>,
    input_creds: &[Credential<G>],
    new_hidden_outputs: &[(u64, G::Scalar)],
    public_out_sats: u64,
    fee_sats: u64,
    context: &[u8],
) -> Result<(ValueReissueProof<G>, Vec<BlindIssueUserState<G>>), &'static str> {
    prove_value_reissue_with_mode(
        rng,
        gens,
        pp,
        input_creds,
        new_hidden_outputs,
        public_out_sats,
        fee_sats,
        context,
        RangeProofMode::Aos51,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prove_value_reissue_compact<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    pp: &IssuerPublicParams<G>,
    input_creds: &[Credential<G>],
    new_hidden_outputs: &[(u64, G::Scalar)],
    public_out_sats: u64,
    fee_sats: u64,
    context: &[u8],
) -> Result<(ValueReissueProof<G>, Vec<BlindIssueUserState<G>>), &'static str> {
    prove_value_reissue_with_mode(
        rng,
        gens,
        pp,
        input_creds,
        new_hidden_outputs,
        public_out_sats,
        fee_sats,
        context,
        RangeProofMode::Bulletproof51,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prove_value_reissue_aggregated<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    pp: &IssuerPublicParams<G>,
    input_creds: &[Credential<G>],
    new_hidden_outputs: &[(u64, G::Scalar)],
    public_out_sats: u64,
    fee_sats: u64,
    context: &[u8],
) -> Result<(ValueReissueProof<G>, Vec<BlindIssueUserState<G>>), &'static str> {
    prove_value_reissue_with_mode(
        rng,
        gens,
        pp,
        input_creds,
        new_hidden_outputs,
        public_out_sats,
        fee_sats,
        context,
        RangeProofMode::AggregatedBulletproof51,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn prove_value_reissue_with_mode<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    gens: &KvacGens<G>,
    pp: &IssuerPublicParams<G>,
    input_creds: &[Credential<G>],
    new_hidden_outputs: &[(u64, G::Scalar)],
    public_out_sats: u64,
    fee_sats: u64,
    context: &[u8],
    mode: RangeProofMode,
) -> Result<(ValueReissueProof<G>, Vec<BlindIssueUserState<G>>), &'static str> {
    if input_creds.is_empty() || input_creds.len() > MAX_KVAC_REISSUE_ITEMS {
        return Err("input credentials count must be in 1..=MAX_KVAC_REISSUE_ITEMS");
    }
    if new_hidden_outputs.len() > MAX_KVAC_REISSUE_ITEMS {
        return Err("hidden outputs count exceeds MAX_KVAC_REISSUE_ITEMS");
    }
    if mode == RangeProofMode::AggregatedBulletproof51 && new_hidden_outputs.len() > BP_MAX_AGG_M {
        return Err("AggregatedBulletproof51 supports at most 4 hidden outputs per proof");
    }

    let bp_gens = if mode == RangeProofMode::Bulletproof51 && !new_hidden_outputs.is_empty() {
        Some(BpGens::<G>::cached_or_generate())
    } else {
        None
    };

    let mut inputs = Vec::with_capacity(input_creds.len());
    let mut rho_in_sum = G::Scalar::ZERO;
    for cred in input_creds {
        let (pres, mut rho_in) =
            build_show_presentation(rng, gens, pp, cred, false, None, context);
        rho_in_sum = rho_in_sum.add(rho_in);
        rho_in.zeroize();
        inputs.push(pres);
    }

    let mut outputs = Vec::with_capacity(new_hidden_outputs.len());
    let mut states = Vec::with_capacity(new_hidden_outputs.len());
    let mut rho_out_sum = G::Scalar::ZERO;

    // Pre-generate all output blinding factors so AggregatedBulletproof51 can prove them in ONE shot.
    let mut out_rhos: Vec<G::Scalar> = Vec::with_capacity(new_hidden_outputs.len());
    for &(amt, _) in new_hidden_outputs {
        if amt >= VALUE_BOUND {
            for r in &mut out_rhos {
                r.zeroize();
            }
            rho_in_sum.zeroize();
            return Err("output amount exceeds 51-bit bound");
        }
        let rho_out = G::Scalar::random(rng);
        rho_out_sum = rho_out_sum.add(rho_out);
        out_rhos.push(rho_out);
    }

    let (agg_commits, agg_bulletproof) =
        if mode == RangeProofMode::AggregatedBulletproof51 && !new_hidden_outputs.is_empty() {
            let agg_gens = AggBpGens::<G>::cached_or_generate();
            let vbs: Vec<(u64, G::Scalar)> = new_hidden_outputs
                .iter()
                .zip(out_rhos.iter())
                .map(|(&(amt, _), &rho)| (amt, rho))
                .collect();
            let (commits, agg_bp) = AggregatedBulletproof51::prove(
                rng, &agg_gens, &gens.g, &gens.h, &vbs, context,
            )?;
            (Some(commits), Some(agg_bp))
        } else {
            (None, None)
        };

    for (idx, &(amt, serial)) in new_hidden_outputs.iter().enumerate() {
        let m1 = G::Scalar::from_u64(amt);
        let (issue_req, user_st, mut r1) =
            create_blind_issue_request_with_r1::<G, _>(rng, gens, m1, serial, false, context);
        let user_pk = issue_req.user_pk;
        let ct1 = issue_req.ct1;

        let rho_out = out_rhos[idx];
        let mut range_ctx = context.to_vec();
        range_ctx.extend_from_slice(&(idx as u32).to_be_bytes());
        let (pedersen_out, range_proof, bulletproof) = match mode {
            RangeProofMode::Aos51 => {
                let (ped, rp) = RangeProof51::prove(rng, gens, amt, rho_out, &range_ctx)?;
                (ped, rp, None)
            }
            RangeProofMode::Bulletproof51 => {
                let bg = bp_gens
                    .as_deref()
                    .ok_or("bp_gens uninitialized for Bulletproof51 mode")?;
                let (ped, bp) = BulletproofRange51::prove(
                    rng, bg, &gens.g, &gens.h, amt, rho_out, &range_ctx,
                )?;
                (ped, RangeProof51 { bits: Vec::new() }, Some(bp))
            }
            RangeProofMode::AggregatedBulletproof51 => {
                let ped = agg_commits
                    .as_ref()
                    .and_then(|v| v.get(idx))
                    .copied()
                    .ok_or("missing aggregated commitment")?;
                (ped, RangeProof51 { bits: Vec::new() }, None)
            }
        };

        let mut em1 = G::Scalar::random(rng);
        let mut er1 = G::Scalar::random(rng);
        let mut erho = G::Scalar::random(rng);
        let t_c1 = gens.g.smul(er1);
        let t_c2 = gens.g.smul(em1).add(user_pk.smul(er1));
        let t_ped = gens.g.smul(em1).add(gens.h.smul(erho));
        let eq_chal = out_eq_challenge::<G>(
            gens,
            &range_ctx,
            user_pk,
            ct1,
            pedersen_out,
            t_c1,
            t_c2,
            t_ped,
        );
        let eq_s_m1 = em1.add(eq_chal.mul(m1));
        let eq_s_r1 = er1.add(eq_chal.mul(r1));
        let eq_s_rho = erho.add(eq_chal.mul(rho_out));
        r1.zeroize();
        em1.zeroize();
        er1.zeroize();
        erho.zeroize();

        outputs.push(NewCredOutputProof {
            issue_req,
            pedersen_out,
            range_proof,
            bulletproof,
            eq_chal,
            eq_s_m1,
            eq_s_r1,
            eq_s_rho,
        });
        states.push(user_st);
    }
    for r in &mut out_rhos {
        r.zeroize();
    }

    let mut delta_rho = rho_in_sum.sub(rho_out_sum);
    rho_in_sum.zeroize();
    rho_out_sum.zeroize();

    let mut sum_in_p = G::Point::IDENTITY;
    for inp in &inputs {
        sum_in_p = sum_in_p.add(inp.pedersen_val);
    }
    let mut sum_out_p = G::Point::IDENTITY;
    for out in &outputs {
        sum_out_p = sum_out_p.add(out.pedersen_out);
    }
    let pub_total = public_out_sats
        .checked_add(fee_sats)
        .ok_or("public_out + fee overflow")?;
    let delta_p = sum_in_p
        .sub(sum_out_p)
        .sub(gens.g.smul(G::Scalar::from_u64(pub_total)));

    let mut w_rho = G::Scalar::random(rng);
    let t_bal = gens.h.smul(w_rho);
    let bal_chal = balance_challenge::<G>(
        gens,
        context,
        &inputs,
        &outputs,
        public_out_sats,
        fee_sats,
        delta_p,
        t_bal,
    );
    let bal_s_rho = w_rho.add(bal_chal.mul(delta_rho));
    w_rho.zeroize();
    delta_rho.zeroize();

    Ok((
        ValueReissueProof {
            inputs,
            outputs,
            agg_bulletproof,
            public_out_sats,
            fee_sats,
            bal_chal,
            bal_s_rho,
        },
        states,
    ))
}

pub fn verify_value_reissue<G: PrimeGroup>(
    gens: &KvacGens<G>,
    sk: &IssuerSecretKey<G>,
    proof: &ValueReissueProof<G>,
    context: &[u8],
) -> Result<(), &'static str> {
    if proof.inputs.is_empty() || proof.inputs.len() > MAX_KVAC_REISSUE_ITEMS {
        return Err("reissue input count must be in 1..=MAX_KVAC_REISSUE_ITEMS");
    }
    if proof.outputs.len() > MAX_KVAC_REISSUE_ITEMS {
        return Err("reissue output count exceeds MAX_KVAC_REISSUE_ITEMS");
    }
    if proof.public_out_sats >= VALUE_BOUND || proof.fee_sats >= VALUE_BOUND {
        return Err("public output or fee exceeds 51-bit bound");
    }
    // Enforce strict single-mode exclusivity before doing curve work!
    let mode_opt = proof.detected_range_proof_mode()?;

    let mut seen_nfs = HashSet::with_capacity(proof.inputs.len());
    let mut sum_in_p = G::Point::IDENTITY;
    for inp in &proof.inputs {
        if inp.revealed_m1.is_some() {
            return Err("hidden value input must not reveal m1");
        }
        let nf_bytes = inp.nullifier.to_compressed_vec();
        if !seen_nfs.insert(nf_bytes) {
            return Err("duplicate nullifier inside ValueReissueProof (double-count attack!)");
        }
        if !verify_show_presentation(gens, sk, inp, context) {
            return Err("invalid CMZ14 KVAC input presentation");
        }
        sum_in_p = sum_in_p.add(inp.pedersen_val);
    }

    let mut bp_gens_opt = None;
    let mut sum_out_p = G::Point::IDENTITY;
    let mut pedersen_outs = Vec::with_capacity(proof.outputs.len());

    for (idx, out) in proof.outputs.iter().enumerate() {
        if out.issue_req.revealed_m1.is_some() {
            return Err("hidden reissue output must not reveal m1");
        }
        if out.pedersen_out.is_identity() {
            return Err("identity Pedersen output commitment");
        }
        if !verify_blind_issue_request_with_gens(gens, &out.issue_req, context) {
            return Err("invalid output blind issue request");
        }
        let mut range_ctx = context.to_vec();
        range_ctx.extend_from_slice(&(idx as u32).to_be_bytes());
        match mode_opt {
            Some(RangeProofMode::AggregatedBulletproof51) => {
                // Exclusivity already guaranteed; aggregated verification runs once below.
            }
            Some(RangeProofMode::Bulletproof51) => {
                let bp = out
                    .bulletproof
                    .as_ref()
                    .ok_or("missing BulletproofRange51")?;
                let bp_gens = bp_gens_opt.get_or_insert_with(BpGens::<G>::cached_or_generate);
                if !bp.verify(bp_gens, &gens.g, &gens.h, out.pedersen_out, &range_ctx) {
                    return Err(
                        "invalid 51-bit bulletproof range proof (possible negative-sat wraparound!)",
                    );
                }
            }
            Some(RangeProofMode::Aos51) => {
                if !out.range_proof.verify(gens, out.pedersen_out, &range_ctx) {
                    return Err(
                        "invalid 51-bit range proof (possible negative-sat wraparound!)",
                    );
                }
            }
            None => unreachable!("outputs is non-empty so mode_opt must be Some"),
        }

        let c = out.eq_chal;
        let t_c1 = gens.g.smul(out.eq_s_r1).sub(out.issue_req.ct1.c1.smul(c));
        let t_c2 = gens
            .g
            .smul(out.eq_s_m1)
            .add(out.issue_req.user_pk.smul(out.eq_s_r1))
            .sub(out.issue_req.ct1.c2.smul(c));
        let t_ped = gens
            .g
            .smul(out.eq_s_m1)
            .add(gens.h.smul(out.eq_s_rho))
            .sub(out.pedersen_out.smul(c));
        let expected = out_eq_challenge::<G>(
            gens,
            &range_ctx,
            out.issue_req.user_pk,
            out.issue_req.ct1,
            out.pedersen_out,
            t_c1,
            t_c2,
            t_ped,
        );
        if expected != c {
            return Err("ElGamal-to-Pedersen m1 equality proof failed");
        }
        pedersen_outs.push(out.pedersen_out);
        sum_out_p = sum_out_p.add(out.pedersen_out);
    }

    if let Some(agg_bp) = &proof.agg_bulletproof {
        let agg_gens = AggBpGens::<G>::cached_or_generate();
        if !agg_bp.verify(&agg_gens, &gens.g, &gens.h, &pedersen_outs, context) {
            return Err("invalid aggregated 51-bit bulletproof range proof");
        }
    }

    let pub_total = proof
        .public_out_sats
        .checked_add(proof.fee_sats)
        .ok_or("public_out + fee overflow")?;
    let delta_p = sum_in_p
        .sub(sum_out_p)
        .sub(gens.g.smul(G::Scalar::from_u64(pub_total)));
    let t_bal = gens
        .h
        .smul(proof.bal_s_rho)
        .sub(delta_p.smul(proof.bal_chal));
    let expected_bal = balance_challenge::<G>(
        gens,
        context,
        &proof.inputs,
        &proof.outputs,
        proof.public_out_sats,
        proof.fee_sats,
        delta_p,
        t_bal,
    );
    if expected_bal != proof.bal_chal {
        return Err("Pedersen value balance conservation check failed");
    }
    Ok(())
}

// ============================================================================
// Single-Use Anonymous Inbound-LN Anti-DoS Tickets (Generic over `G: PrimeGroup`)
// ============================================================================

#[derive(Clone, Debug)]
pub struct AntiDosPresentation<G: PrimeGroup> {
    pub epoch_expiry: u64,
    pub payment_hash: [u8; 32],
    pub show: ShowPresentation<G>,
}

impl<G: PrimeGroup> AntiDosPresentation<G> {
    pub fn build<R: RngCore>(
        rng: &mut R,
        gens: &KvacGens<G>,
        pp: &IssuerPublicParams<G>,
        ticket_cred: &Credential<G>,
        epoch_expiry: u64,
        payment_hash: [u8; 32],
    ) -> Self {
        let mut ctx = b"BarkShield/LN/AntiDoS/v1".to_vec();
        ctx.extend_from_slice(&payment_hash);
        ctx.extend_from_slice(&epoch_expiry.to_be_bytes());
        let (show, mut rho) =
            build_show_presentation(rng, gens, pp, ticket_cred, true, None, &ctx);
        rho.zeroize();
        Self {
            epoch_expiry,
            payment_hash,
            show,
        }
    }

    pub fn verify(
        &self,
        gens: &KvacGens<G>,
        sk: &IssuerSecretKey<G>,
        current_epoch: u64,
        spent_nullifiers: &mut HashSet<Vec<u8>>,
    ) -> Result<(), &'static str> {
        if self.epoch_expiry < current_epoch {
            return Err("anti-DoS ticket expired");
        }
        if self.show.revealed_m1 != Some(G::Scalar::from_u64(self.epoch_expiry)) {
            return Err("anti-DoS ticket epoch mismatch");
        }
        let nf_bytes = self.show.nullifier.to_compressed_vec();
        if spent_nullifiers.contains(&nf_bytes) {
            return Err("anti-DoS ticket nullifier already spent (double-spend rejected)");
        }
        let mut ctx = b"BarkShield/LN/AntiDoS/v1".to_vec();
        ctx.extend_from_slice(&self.payment_hash);
        ctx.extend_from_slice(&self.epoch_expiry.to_be_bytes());
        if !verify_show_presentation(gens, sk, &self.show, &ctx) {
            return Err("invalid CMZ14 KVAC anti-DoS ticket proof");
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

    #[test]
    fn r_iss_blocks_e1_tilde_inflation_and_r_iss_zero_counterexample() {
        let mut rng = StdRng::seed_from_u64(0x52_15_50_00_00_00_00_01);
        let gens = KvacGens::<Secp256k1Group>::standard();
        let sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
        let pp = sk.public_params(&gens);
        let ctx = b"kvac-unit-r-iss-check";

        let m1 = <Secp256k1Group as PrimeGroup>::Scalar::from_u64(100_000);
        let m2 = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let k = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let user_pk = <Secp256k1Group as PrimeGroup>::Point::GENERATOR.smul(k);
        let r1 = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let r2 = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let ct1 = ElGamalCt::<Secp256k1Group>::encrypt(user_pk, m1, r1);
        let ct2 = ElGamalCt::<Secp256k1Group>::encrypt(user_pk, m2, r2);
        let wk = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let wm1 = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let wm2 = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let wr1 = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let wr2 = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let challenge = blind_req_challenge::<Secp256k1Group>(
            &gens,
            ctx,
            None,
            user_pk,
            ct1,
            ct2,
            <Secp256k1Group as PrimeGroup>::Point::GENERATOR.smul(wk),
            <Secp256k1Group as PrimeGroup>::Point::GENERATOR.smul(wr1),
            <Secp256k1Group as PrimeGroup>::Point::GENERATOR
                .smul(wm1)
                .add(user_pk.smul(wr1)),
            <Secp256k1Group as PrimeGroup>::Point::GENERATOR.smul(wr2),
            <Secp256k1Group as PrimeGroup>::Point::GENERATOR
                .smul(wm2)
                .add(user_pk.smul(wr2)),
        );
        let req = BlindIssueRequest {
            user_pk,
            ct1,
            ct2,
            revealed_m1: None,
            challenge,
            resp_k: wk.add(challenge.mul(k)),
            resp_m1: wm1.add(challenge.mul(m1)),
            resp_m2: wm2.add(challenge.mul(m2)),
            resp_r1: wr1.add(challenge.mul(r1)),
            resp_r2: wr2.add(challenge.mul(r2)),
        };
        let st = BlindIssueUserState { k, m1, m2 };

        // Counterexample: without r_iss (r_iss = 0), e1_tilde enables linear inflation on the SAME request.
        let b = <Secp256k1Group as PrimeGroup>::Scalar::random(&mut rng);
        let u0 = gens.g.smul(b);
        let e1_no_riss = ct1.c1.smul(b.mul(sk.x1)).add(ct2.c1.smul(b.mul(sk.x2)));
        let e2_no_riss = gens
            .g
            .smul(b.mul(sk.x0))
            .add(ct1.c2.smul(b.mul(sk.x1)))
            .add(ct2.c2.smul(b.mul(sk.x2)));
        let u_prime0 = e2_no_riss.sub(e1_no_riss.smul(k));
        let lam = <Secp256k1Group as PrimeGroup>::Scalar::from_u64(42);
        let forged_no_riss = Credential {
            m1: m1.add(lam.mul(r1)),
            m2: m2.add(lam.mul(r2)),
            u: u0,
            u_prime: u_prime0.add(e1_no_riss.smul(lam)),
        };
        let (p_no_riss, _) =
            build_show_presentation(&mut rng, &gens, &pp, &forged_no_riss, false, None, ctx);
        assert!(
            verify_show_presentation(&gens, &sk, &p_no_riss, ctx),
            "sanity check: missing r_iss enables linear e1_tilde forgery"
        );

        // With patched issuer_blind_issue, fresh r_iss prevents the same forgery.
        let resp = issuer_blind_issue(&mut rng, &gens, &sk, &req, ctx).expect("issue");
        let cred = user_verify_and_unblind(&gens, &pp, &req, &resp, &st, ctx).expect("unblind");
        let forged_patched = Credential {
            m1: m1.add(lam.mul(r1)),
            m2: m2.add(lam.mul(r2)),
            u: cred.u,
            u_prime: cred.u_prime.add(resp.e1_tilde.smul(lam)),
        };
        let (p_patched, _) =
            build_show_presentation(&mut rng, &gens, &pp, &forged_patched, false, None, ctx);
        assert!(
            !verify_show_presentation(&gens, &sk, &p_patched, ctx),
            "patched issuer_blind_issue must reject e1_tilde inflation"
        );

        // Also verify tamper on s_r_iss is rejected.
        let mut bad = resp;
        bad.s_r_iss = bad.s_r_iss.add(<Secp256k1Group as PrimeGroup>::Scalar::ONE);
        assert!(user_verify_and_unblind(&gens, &pp, &req, &bad, &st, ctx).is_err());

        // Reject degenerate user_pk == H or H_nf.
        let mut h_req = req;
        h_req.user_pk = gens.h;
        assert!(!verify_blind_issue_request_with_gens(&gens, &h_req, ctx));
        h_req.user_pk = gens.h_nf;
        assert!(!verify_blind_issue_request_with_gens(&gens, &h_req, ctx));
    }
}
