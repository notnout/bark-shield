//! BIP-340 / BIP-327 MuSig2 Taproot Adaptor Signatures & Non-Custodial 3-Leaf Zero-Hash
//! `PtlcVtxoPolicy` (AMHL / A2L Ark↔Lightning Bridge), verified directly against REAL
//! `libsecp256k1` (`bitcoin::secp256k1::Secp256k1::verify_schnorr`) and
//! `bitcoin::taproot::TaprootBuilder`.
//!
//! Mirrors `ArkPrivacyLean.PtlcBridge` symbol-for-symbol (including exact even-y parity
//! negation `b ∈ {+1, -1}`, BIP-327 `NonceAgg` infinity handling, general `ApplyTweak`
//! `(gacc, tacc)` tracking, BIP-340 / BIP-327 hedged nonces, and split multi-party
//! adaptor signing).

use bitcoin::hashes::Hash;
use bitcoin::opcodes::all::{OP_CHECKSIG, OP_CLTV, OP_CSV, OP_DROP};
use bitcoin::script::Builder as ScriptBuilder;
use bitcoin::secp256k1::{schnorr, Message, Secp256k1, XOnlyPublicKey};
use bitcoin::sighash::{Prevouts, SighashCache, TapSighashType};
use bitcoin::taproot::{LeafVersion, TaprootBuilder, TaprootSpendInfo};
use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness};
use rand::RngCore;
use zeroize::Zeroize;

use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use crate::secp_group::{tagged_hash, Point, Scalar};

/// BIP-327 MuSig2 2-nonce public pair `(R1, R2)` (defeats Drijvers/Wagner concurrent attacks!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MuSig2PubNonce {
    pub r1: Point,
    pub r2: Point,
}

/// BIP-327 aggregated 2-nonce pair `(R_agg1, R_agg2)`.
///
/// Per BIP-327 `NonceAgg`, either `r1` or `r2` MAY be `Point::IDENTITY` (serialized as
/// `[0u8; 33]` inside `MuSig/noncecoef`), eliminating last-signer cancellation DoS!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MuSig2AggNonce {
    pub r1: Point,
    pub r2: Point,
}

impl MuSig2AggNonce {
    /// Compute the effective BIP-327 aggregated nonce `R_eff = r1 + b * r2`.
    ///
    /// Per BIP-327 `GetSessionValues`, if `r1 + b * r2 == IDENTITY`, returns `Point::GENERATOR`
    /// (`R = G`) instead of failing!
    pub fn effective_nonce(&self, b: Scalar) -> Point {
        let r = self.r1.add(self.r2.smul(b));
        if r.is_identity() {
            Point::GENERATOR
        } else {
            r
        }
    }

    /// Encode `r1` and `r2` as 33-byte SEC1 compressed encodings (`[0u8; 33]` for `IDENTITY`).
    pub fn to_compressed_pair(&self) -> ([u8; 33], [u8; 33]) {
        let r1_bytes = if self.r1.is_identity() {
            [0u8; 33]
        } else {
            self.r1.to_compressed_bytes()
        };
        let r2_bytes = if self.r2.is_identity() {
            [0u8; 33]
        } else {
            self.r2.to_compressed_bytes()
        };
        (r1_bytes, r2_bytes)
    }
}

impl MuSig2PubNonce {
    pub fn validate(&self) -> Result<(), &'static str> {
        if self.r1.is_identity() || self.r2.is_identity() {
            return Err("MuSig2 public nonce component cannot be identity");
        }
        Ok(())
    }

    /// BIP-327 `NonceAgg`: sums all public nonces into [`MuSig2AggNonce`].
    ///
    /// NEVER fails on cancellation (`r1_agg == IDENTITY` or `r2_agg == IDENTITY` is valid per
    /// BIP-327 and handled cleanly by [`musig2_nonce_coef`] and [`MuSig2AggNonce::effective_nonce`]).
    pub fn aggregate_bip327(nonces: &[MuSig2PubNonce]) -> MuSig2AggNonce {
        let mut r1_agg = Point::IDENTITY;
        let mut r2_agg = Point::IDENTITY;
        for n in nonces {
            r1_agg = r1_agg.add(n.r1);
            r2_agg = r2_agg.add(n.r2);
        }
        MuSig2AggNonce {
            r1: r1_agg,
            r2: r2_agg,
        }
    }

    /// Validated BIP-327 nonce aggregation: rejects empty nonce lists and any individual
    /// identity nonce component, while permitting aggregated infinity per BIP-327 `NonceAgg`.
    pub fn aggregate(nonces: &[Self]) -> Result<MuSig2AggNonce, &'static str> {
        if nonces.is_empty() {
            return Err("empty MuSig2 nonce list");
        }
        for n in nonces {
            n.validate()?;
        }
        Ok(Self::aggregate_bip327(nonces))
    }
}

/// BIP-327 MuSig2 secret nonce pair `(k1, k2)`, strictly zeroized on drop.
pub struct MuSig2SecNonce {
    pub k1: Scalar,
    pub k2: Scalar,
}

impl MuSig2SecNonce {
    pub fn random<R: RngCore>(rng: &mut R) -> (Self, MuSig2PubNonce) {
        let k1 = Scalar::random(rng);
        let k2 = Scalar::random(rng);
        let pub_n = MuSig2PubNonce {
            r1: Point::GENERATOR.smul(k1),
            r2: Point::GENERATOR.smul(k2),
        };
        (Self { k1, k2 }, pub_n)
    }

    /// BIP-327 `NonceGen` hedged deterministic nonce generation using `"MuSig/aux"` and
    /// `"MuSig/nonce"`, protecting against biased or partially predictable RNGs!
    pub fn generate_hedged<R: RngCore>(
        rng: &mut R,
        sk: Scalar,
        pk: Point,
        agg_pk_x: Option<&[u8; 32]>,
        msg: Option<&[u8]>,
    ) -> (Self, MuSig2PubNonce) {
        let pk_bytes = pk.to_compressed_bytes();
        let mut sk_bytes = sk.to_be_bytes();
        loop {
            let mut rand_in = [0u8; 32];
            rng.fill_bytes(&mut rand_in);
            let mut aux_hash = tagged_hash("MuSig/aux", &[&rand_in]);
            let mut rand_hedged = [0u8; 32];
            for i in 0..32 {
                rand_hedged[i] = sk_bytes[i] ^ aux_hash[i];
            }

            let mut buf = Vec::with_capacity(
                32 + 1 + 33 + 1 + 32 + 1 + 8 + msg.map_or(0, |m| m.len()) + 4 + 1,
            );
            buf.extend_from_slice(&rand_hedged);
            buf.push(33u8);
            buf.extend_from_slice(&pk_bytes);
            match agg_pk_x {
                Some(qx) => {
                    buf.push(32u8);
                    buf.extend_from_slice(qx);
                }
                None => buf.push(0u8),
            }
            match msg {
                Some(m) => {
                    buf.push(1u8);
                    buf.extend_from_slice(&(m.len() as u64).to_be_bytes());
                    buf.extend_from_slice(m);
                }
                None => buf.push(0u8),
            }
            buf.extend_from_slice(&0u32.to_be_bytes()); // extra_in len = 0

            let k1 = Scalar::hash_to_scalar("MuSig/nonce", &[&buf, &[0u8]]);
            let k2 = Scalar::hash_to_scalar("MuSig/nonce", &[&buf, &[1u8]]);

            rand_in.zeroize();
            aux_hash.zeroize();
            rand_hedged.zeroize();
            buf.zeroize();

            if !k1.is_zero() && !k2.is_zero() {
                sk_bytes.zeroize();
                let pub_n = MuSig2PubNonce {
                    r1: Point::GENERATOR.smul(k1),
                    r2: Point::GENERATOR.smul(k2),
                };
                return (Self { k1, k2 }, pub_n);
            }
        }
    }

    /// Combine secret nonces into effective nonce `k_eff = k1 + b_coef * k2` and zeroize `self`.
    pub fn consume_effective(mut self, b_coef: Scalar) -> Scalar {
        let eff = self.k1.add(b_coef.mul(self.k2));
        self.zeroize();
        eff
    }
}

impl Zeroize for MuSig2SecNonce {
    fn zeroize(&mut self) {
        self.k1.zeroize();
        self.k2.zeroize();
    }
}

impl Drop for MuSig2SecNonce {
    fn drop(&mut self) {
        self.zeroize();
    }
}

/// BIP-327 nonce binding coefficient `b = H_{MuSig/noncecoef}(cbytes_ext(R_1) || cbytes_ext(R_2) || Q_x || msg)`.
///
/// Encodes `Point::IDENTITY` as `[0u8; 33]` and accepts arbitrary-length `msg: &[u8]`.
pub fn musig2_nonce_coef(
    agg: &MuSig2AggNonce,
    agg_pk_x: &[u8; 32],
    msg: &[u8],
) -> Scalar {
    let (r1_bytes, r2_bytes) = agg.to_compressed_pair();
    Scalar::hash_to_scalar(
        "MuSig/noncecoef",
        &[&r1_bytes, &r2_bytes, agg_pk_x, msg],
    )
}

/// Compute BIP-327 `(b_coef, R_eff)` from an aggregated nonce, x-only key, and arbitrary message.
///
/// Never fails on cancellation: if `r1 + b * r2 == IDENTITY`, returns `R_eff = Point::GENERATOR`.
pub fn musig2_effective_nonce(
    agg: &MuSig2AggNonce,
    agg_pk_x: &[u8; 32],
    msg: &[u8],
) -> (Scalar, Point) {
    let b_coef = musig2_nonce_coef(agg, agg_pk_x, msg);
    let r_eff = agg.effective_nonce(b_coef);
    (b_coef, r_eff)
}

/// Domain-separated MuSig2 **adaptor** nonce binding coefficient
/// `b = H_{BarkShield/MuSig2Adaptor/noncecoef/v1}(cbytes_ext(R_1) || cbytes_ext(R_2) || cbytes_ext(T) || Q_x || msg)`.
///
/// Binds the adaptor point `T` into `b` BEFORE computing `R' = R_1 + b * R_2`, defeating
/// concurrent ROS / Wagner adaptive-`T` forgery attacks on multi-party MuSig2 adaptor signing
/// while preserving 100% BIP-340 L1 consensus compatibility (`s * G == R_comb_even + e * Q_even`).
pub fn musig2_adaptor_nonce_coef(
    agg: &MuSig2AggNonce,
    agg_pk_x: &[u8; 32],
    t_point: Point,
    msg: &[u8],
) -> Scalar {
    let (r1_bytes, r2_bytes) = agg.to_compressed_pair();
    let t_bytes = if t_point.is_identity() {
        [0u8; 33]
    } else {
        t_point.to_compressed_bytes()
    };
    Scalar::hash_to_scalar(
        "BarkShield/MuSig2Adaptor/noncecoef/v1",
        &[&r1_bytes, &r2_bytes, &t_bytes, agg_pk_x, msg],
    )
}

/// Compute adaptor-bound MuSig2 `(b_coef, R')` with `T` committed in `b_coef`.
pub fn musig2_adaptor_effective_nonce(
    agg: &MuSig2AggNonce,
    agg_pk_x: &[u8; 32],
    t_point: Point,
    msg: &[u8],
) -> (Scalar, Point) {
    let b_coef = musig2_adaptor_nonce_coef(agg, agg_pk_x, t_point, msg);
    let r_eff = agg.effective_nonce(b_coef);
    (b_coef, r_eff)
}

/// Fallible canonical single-signer BIP-340 Schnorr signature using **BIP-340 hedged deterministic
/// nonces** (`"BIP0340/aux"` and `"BIP0340/nonce"`), zeroizing all ephemeral secret material before
/// return. Rejects `d == 0` cleanly without panicking.
pub fn try_sign_bip340<R: RngCore>(
    rng: &mut R,
    d: Scalar,
    msg: &[u8; 32],
) -> Result<schnorr::Signature, &'static str> {
    let (mut d_even, _q_even, q_x, _) = normalize_even_y(d)?;
    let mut d_bytes = d_even.to_be_bytes();
    let mut k = loop {
        let mut aux_rand = [0u8; 32];
        rng.fill_bytes(&mut aux_rand);
        let mut aux_hash = tagged_hash("BIP0340/aux", &[&aux_rand]);
        let mut t = [0u8; 32];
        for i in 0..32 {
            t[i] = d_bytes[i] ^ aux_hash[i];
        }
        let mut rand_bytes = tagged_hash("BIP0340/nonce", &[&t, &q_x, msg]);
        let cand = Scalar::from_be_bytes_mod_order(&rand_bytes);
        aux_rand.zeroize();
        aux_hash.zeroize();
        t.zeroize();
        rand_bytes.zeroize();
        if !cand.is_zero() {
            break cand;
        }
    };
    d_bytes.zeroize();

    let r = Point::GENERATOR.smul(k);
    let (r_x, even) = r
        .to_xonly_with_parity()
        .ok_or("non-zero BIP-340 nonce produced identity")?;
    let b = Parity::from_is_even(even);
    let e = bip340_challenge(&r_x, &q_x, msg);
    let s = b.apply_scalar(k).add(e.mul(d_even));
    k.zeroize();
    d_even.zeroize();
    let mut sig_bytes = [0u8; 64];
    sig_bytes[0..32].copy_from_slice(&r_x);
    sig_bytes[32..64].copy_from_slice(&s.to_be_bytes());
    schnorr::Signature::from_slice(&sig_bytes).map_err(|_| "invalid 64-byte BIP-340 signature")
}

/// Canonical single-signer BIP-340 Schnorr signature using **BIP-340 hedged deterministic nonces**
/// (`"BIP0340/aux"` and `"BIP0340/nonce"`), zeroizing all ephemeral secret material before return.
pub fn sign_bip340<R: RngCore>(rng: &mut R, d: Scalar, msg: &[u8; 32]) -> schnorr::Signature {
    try_sign_bip340(rng, d, msg).expect("valid non-zero BIP-340 signing key")
}

/// Clean architectural layering between ECC Adaptor PTLCs and pure-hash PQ HTLCs!
/// Mirrors `ArkPrivacyLean.Pq.LockMode`: core `WS-Ark` + Anonymous Anti-DoS + Quarantine
/// privacy guarantees hold cleanly in BOTH modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockMode {
    /// Schnorr / P-521 linear adaptor PTLCs (hop-to-hop lock decorrelation via AMHL/A2L).
    PtlcAdaptor,
    /// Pure-SHA-256 HTLCs + SHRINCS/P2MR (post-quantum mode without linear adaptors).
    PureHashHtlc,
}

/// Generic Schnorr adaptor pre-signature over ANY [`PrimeGroup`] (supports `secp256k1` & `P-521`!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenericAdaptorPreSig<G: PrimeGroup> {
    pub r_prime: G::Point,
    pub s_tilde: G::Scalar,
    pub parity: Parity,
    pub r_x: Vec<u8>,
}

/// Length-prefixed domain-separated challenge for generic [`PrimeGroup`] Schnorr adaptors.
pub fn generic_adaptor_challenge<G: PrimeGroup>(
    r_x: &[u8],
    q_x: &[u8],
    msg: &[u8; 32],
) -> G::Scalar {
    let name = G::NAME.as_bytes();
    let name_len = (name.len() as u32).to_be_bytes();
    let rx_len = (r_x.len() as u32).to_be_bytes();
    let qx_len = (q_x.len() as u32).to_be_bytes();
    let msg_len = (msg.len() as u32).to_be_bytes();
    G::Scalar::hash_to_scalar(
        "BarkShield/Adaptor/Challenge/v2",
        &[
            &name_len, name, &rx_len, r_x, &qx_len, q_x, &msg_len, msg,
        ],
    )
}

pub fn generic_adaptor_pre_sign<G: PrimeGroup, R: RngCore>(
    rng: &mut R,
    d: G::Scalar,
    t_point: G::Point,
    msg: &[u8; 32],
) -> Result<(GenericAdaptorPreSig<G>, Vec<u8>), &'static str> {
    if t_point.is_identity() {
        return Err("adaptor point cannot be identity");
    }
    let q = G::Point::GENERATOR.smul(d);
    let (q_x, q_even) = q.to_xonly_parity().ok_or("zero key")?;
    let mut d_even = if q_even { d } else { d.neg() };
    loop {
        let mut k = G::Scalar::random(rng);
        let r_prime = G::Point::GENERATOR.smul(k);
        let r_comb = r_prime.add(t_point);
        if let Some((r_x, r_even)) = r_comb.to_xonly_parity() {
            let parity = Parity::from_is_even(r_even);
            let mut k_eff = if r_even { k } else { k.neg() };
            let e = generic_adaptor_challenge::<G>(&r_x, &q_x, msg);
            let s_tilde = k_eff.add(e.mul(d_even));
            k.zeroize();
            k_eff.zeroize();
            d_even.zeroize();
            return Ok((
                GenericAdaptorPreSig {
                    r_prime,
                    s_tilde,
                    parity,
                    r_x,
                },
                q_x,
            ));
        }
        k.zeroize();
    }
}

/// Verify a generic [`PrimeGroup`] adaptor pre-signature WITHOUT knowing `t`
/// (`s_tilde * G == b * R' + e * Q_even`).
///
/// Derives `(q_x, is_even)` directly from `q_even.to_xonly_parity()` and strictly rejects
/// identity points, odd-y `q_even`, identity `t_point`, or parity/`r_x` mismatches.
pub fn generic_adaptor_verify_pre_sig<G: PrimeGroup>(
    q_even: G::Point,
    t_point: G::Point,
    msg: &[u8; 32],
    ps: &GenericAdaptorPreSig<G>,
) -> bool {
    if q_even.is_identity() || t_point.is_identity() || ps.r_prime.is_identity() {
        return false;
    }
    let Some((q_x, q_is_even)) = q_even.to_xonly_parity() else {
        return false;
    };
    if !q_is_even {
        return false;
    }
    let r_comb = ps.r_prime.add(t_point);
    let Some((r_x, r_even)) = r_comb.to_xonly_parity() else {
        return false;
    };
    if r_x != ps.r_x || Parity::from_is_even(r_even) != ps.parity {
        return false;
    }
    let e = generic_adaptor_challenge::<G>(&r_x, &q_x, msg);
    let lhs = G::Point::GENERATOR.smul(ps.s_tilde);
    let b_r_prime = match ps.parity {
        Parity::Even => ps.r_prime,
        Parity::Odd => ps.r_prime.neg(),
    };
    let rhs = b_r_prime.add(q_even.smul(e));
    lhs == rhs
}

pub fn generic_adaptor_complete<G: PrimeGroup>(
    ps: &GenericAdaptorPreSig<G>,
    t_secret: G::Scalar,
) -> (Vec<u8>, G::Scalar) {
    let t_eff = match ps.parity {
        Parity::Even => t_secret,
        Parity::Odd => t_secret.neg(),
    };
    (ps.r_x.clone(), ps.s_tilde.add(t_eff))
}

/// Verify a completed generic [`PrimeGroup`] Schnorr adaptor signature.
///
/// Derives `(q_x, is_even)` directly from `q_even.to_xonly_parity()` and rejects identity or
/// odd-y `q_even` so callers cannot desynchronize the public key point from the hashed `q_x`.
pub fn generic_adaptor_verify<G: PrimeGroup>(
    q_even: G::Point,
    msg: &[u8; 32],
    r_x: &[u8],
    s: G::Scalar,
) -> bool {
    if q_even.is_identity() || s.is_zero() {
        return false;
    }
    let Some((q_x, is_even)) = q_even.to_xonly_parity() else {
        return false;
    };
    if !is_even {
        return false;
    }
    let e = generic_adaptor_challenge::<G>(r_x, &q_x, msg);
    let r_check = G::Point::GENERATOR.smul(s).sub(q_even.smul(e));
    matches!(r_check.to_xonly_parity(), Some((rx, true)) if rx == r_x)
}

// ============================================================================
// Parity-Free Packed66 NIST P-521 Adaptor Signatures (`Roasbeef/libp521` pattern)
// ============================================================================
//
// Mirrors `ArkPrivacyLean.WideScalarBias.p521_packed_adaptor_complete_and_extract`:
// Because packed 66-byte P-521 points `[y000000x][...]` encode full `y`-parity at zero
// byte overhead, P-521 adaptor signing, verification, completion, and witness extraction
// require ZERO `to_xonly_parity()` calls, ZERO `d_even`/`k_eff` negations, and ZERO
// `Parity` sign accumulators!

/// Parity-free packed66 NIST P-521 adaptor pre-signature (`R'`, `C(R' + T)`, `s_tilde`).
#[cfg(feature = "p521")]
#[derive(Clone, Debug)]
pub struct P521PackedAdaptorPreSig {
    pub r_prime_packed66: [u8; 66],
    pub r_comb_packed66: [u8; 66],
    pub s_tilde: crate::p521_group::P521Scalar,
}

#[cfg(feature = "p521")]
fn p521_packed_adaptor_challenge(
    r_comb_packed66: &[u8; 66],
    pk_packed66: &[u8; 66],
    msg: &[u8; 32],
) -> crate::p521_group::P521Scalar {
    crate::p521_group::P521Scalar::hash_to_scalar_framed(
        "BarkShield/P521Adaptor/Packed66/v1",
        &[r_comb_packed66, pk_packed66, msg],
    )
}

/// Parity-free packed66 P-521 adaptor pre-signing: ZERO x-only key or nonce negation!
#[cfg(feature = "p521")]
pub fn p521_packed_adaptor_pre_sign<R: RngCore>(
    rng: &mut R,
    d: crate::p521_group::P521Scalar,
    t_point: crate::p521_group::P521Point,
    msg: &[u8; 32],
) -> Result<(P521PackedAdaptorPreSig, [u8; 66]), &'static str> {
    use crate::p521_group::{P521Point, P521Scalar};
    if d.is_zero() {
        return Err("zero secret key");
    }
    if t_point.is_identity() {
        return Err("adaptor point cannot be identity");
    }
    let pk = P521Point::GENERATOR.smul(d);
    let pk_packed66 = pk.to_packed66().ok_or("zero key")?;
    loop {
        let mut k = P521Scalar::random(rng);
        let r_prime = P521Point::GENERATOR.smul(k);
        let r_comb = r_prime.add(t_point);
        if let (Some(r_prime_packed66), Some(r_comb_packed66)) =
            (r_prime.to_packed66(), r_comb.to_packed66())
        {
            let e = p521_packed_adaptor_challenge(&r_comb_packed66, &pk_packed66, msg);
            let s_tilde = k.add(e.mul(d));
            k.zeroize();
            return Ok((
                P521PackedAdaptorPreSig {
                    r_prime_packed66,
                    r_comb_packed66,
                    s_tilde,
                },
                pk_packed66,
            ));
        }
        k.zeroize();
    }
}

/// Verify a parity-free packed66 P-521 adaptor pre-signature WITHOUT knowing `t`:
/// strictly decodes packed66 `pk` and `R'`, checks `C(R' + T) == r_comb_packed66`,
/// and verifies `s_tilde * G == R' + e * P` (zero parity branches!).
#[cfg(feature = "p521")]
pub fn p521_packed_adaptor_verify_pre_sig(
    pk_packed66: &[u8; 66],
    t_point: crate::p521_group::P521Point,
    msg: &[u8; 32],
    ps: &P521PackedAdaptorPreSig,
) -> bool {
    use crate::p521_group::P521Point;
    if t_point.is_identity() {
        return false;
    }
    let Some(pk) = P521Point::from_packed66_strict(pk_packed66) else {
        return false;
    };
    let Some(r_prime) = P521Point::from_packed66_strict(&ps.r_prime_packed66) else {
        return false;
    };
    let Some(r_comb_expected) = r_prime.add(t_point).to_packed66() else {
        return false;
    };
    if r_comb_expected != ps.r_comb_packed66 {
        return false;
    }
    let e = p521_packed_adaptor_challenge(&ps.r_comb_packed66, pk_packed66, msg);
    P521Point::GENERATOR.smul(ps.s_tilde) == r_prime.add(pk.smul(e))
}

/// Complete a parity-free packed66 P-521 adaptor signature: `sig = C(R' + T) || S(s_tilde + t)` (132 B).
#[cfg(feature = "p521")]
pub fn p521_packed_adaptor_complete(
    ps: &P521PackedAdaptorPreSig,
    t_secret: crate::p521_group::P521Scalar,
) -> [u8; 132] {
    let s = ps.s_tilde.add(t_secret);
    let mut out = [0u8; 132];
    out[0..66].copy_from_slice(&ps.r_comb_packed66);
    out[66..132].copy_from_slice(&s.to_be_bytes_vec());
    out
}

/// Verify a completed 132-byte packed66 P-521 adaptor signature (`s * G == R_comb + e * P`),
/// enforcing packed66 reserved-bit canonicality and strict `0 < s < P521_N`.
#[cfg(feature = "p521")]
pub fn p521_packed_adaptor_verify(
    pk_packed66: &[u8; 66],
    msg: &[u8; 32],
    sig: &[u8; 132],
) -> bool {
    use crate::p521_group::{P521Point, P521Scalar};
    let Some(pk) = P521Point::from_packed66_strict(pk_packed66) else {
        return false;
    };
    let r_arr: [u8; 66] = sig[0..66].try_into().unwrap();
    let Some(r_comb) = P521Point::from_packed66_strict(&r_arr) else {
        return false;
    };
    let Some(s) = P521Scalar::from_be_bytes_strict_slice(&sig[66..132]) else {
        return false;
    };
    if s.is_zero() {
        return false;
    }
    let e = p521_packed_adaptor_challenge(&r_arr, pk_packed66, msg);
    P521Point::GENERATOR.smul(s) == r_comb.add(pk.smul(e))
}

/// Exact parity-free witness extraction: `t = s - s_tilde (mod P521_N)`.
#[cfg(feature = "p521")]
pub fn p521_packed_adaptor_extract(
    ps: &P521PackedAdaptorPreSig,
    sig: &[u8; 132],
) -> Option<crate::p521_group::P521Scalar> {
    use crate::p521_group::P521Scalar;
    if sig[0..66] != ps.r_comb_packed66 {
        return None;
    }
    let s = P521Scalar::from_be_bytes_strict_slice(&sig[66..132])?;
    Some(s.sub(ps.s_tilde))
}

pub fn generic_adaptor_extract<G: PrimeGroup>(
    ps: &GenericAdaptorPreSig<G>,
    s: G::Scalar,
) -> G::Scalar {
    let diff = s.sub(ps.s_tilde);
    match ps.parity {
        Parity::Even => diff,
        Parity::Odd => diff.neg(),
    }
}

/// BIP-340 y-parity sign of `R = R' + T` (matching `ArkPrivacyLean.Ptlc.Parity`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parity {
    Even,
    Odd,
}

impl Parity {
    pub fn from_is_even(even: bool) -> Self {
        if even {
            Self::Even
        } else {
            Self::Odd
        }
    }

    pub fn to_scalar(self) -> Scalar {
        match self {
            Self::Even => Scalar::ONE,
            Self::Odd => Scalar::ONE.neg(),
        }
    }

    pub fn apply_scalar(self, s: Scalar) -> Scalar {
        match self {
            Self::Even => s,
            Self::Odd => s.neg(),
        }
    }

    pub fn apply_point(self, p: Point) -> Point {
        match self {
            Self::Even => p,
            Self::Odd => p.neg(),
        }
    }
}

/// BIP-340 challenge `e = H_BIP0340/challenge(R_x || Q_x || msg) mod n`.
pub fn bip340_challenge(r_x: &[u8; 32], q_x: &[u8; 32], msg: &[u8; 32]) -> Scalar {
    Scalar::hash_to_scalar("BIP0340/challenge", &[r_x, q_x, msg])
}

/// Normalize secret key `d` and point `Q = d*G` so `Q` has even `y`.
/// Returns `Err` cleanly if `d == 0` instead of panicking.
pub fn normalize_even_y(d: Scalar) -> Result<(Scalar, Point, [u8; 32], Parity), &'static str> {
    if d.is_zero() {
        return Err("secret key scalar cannot be zero");
    }
    let q = Point::GENERATOR.smul(d);
    let (qx, even) = q
        .to_xonly_with_parity()
        .ok_or("secret key produced identity point")?;
    let parity = Parity::from_is_even(even);
    Ok((parity.apply_scalar(d), parity.apply_point(q), qx, parity))
}

/// Single-signer BIP-340 Schnorr adaptor pre-signature `(R', s_tilde, parity, r_x)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdaptorPreSig {
    pub r_prime: Point,
    pub s_tilde: Scalar,
    pub parity: Parity,
    pub r_x: [u8; 32],
}

/// Pre-sign `msg` under key `d` locked to adaptor point `t_point = t * G`.
/// Zeroizes ephemeral nonce `k` and normalized secret key `d_even` before returning.
pub fn adaptor_pre_sign<R: RngCore>(
    rng: &mut R,
    d: Scalar,
    t_point: Point,
    msg: &[u8; 32],
) -> Result<AdaptorPreSig, &'static str> {
    if t_point.is_identity() {
        return Err("adaptor point cannot be identity");
    }
    if d.is_zero() {
        return Err("signing secret key cannot be zero");
    }
    let (mut d_even, _q_even, q_x, _) = normalize_even_y(d)?;
    loop {
        let mut k = Scalar::random(rng);
        let r_prime = Point::GENERATOR.smul(k);
        let r_comb = r_prime.add(t_point);
        if let Some((r_x, even)) = r_comb.to_xonly_with_parity() {
            let parity = Parity::from_is_even(even);
            let e = bip340_challenge(&r_x, &q_x, msg);
            let mut k_eff = parity.apply_scalar(k);
            let s_tilde = k_eff.add(e.mul(d_even));
            k.zeroize();
            k_eff.zeroize();
            d_even.zeroize();
            return Ok(AdaptorPreSig {
                r_prime,
                s_tilde,
                parity,
                r_x,
            });
        }
        k.zeroize();
    }
}

/// Verify an adaptor pre-signature WITHOUT knowing `t` (`s_tilde*G == b*R' + e*Q_even`).
/// Strictly rejects `t_point == IDENTITY` (which would turn a pre-sig into a live spendable sig!).
pub fn adaptor_verify_pre_sig(
    q_x: &[u8; 32],
    t_point: Point,
    msg: &[u8; 32],
    ps: &AdaptorPreSig,
) -> bool {
    if t_point.is_identity() || ps.r_prime.is_identity() {
        return false;
    }
    let Some(q_even) = Point::lift_x_even(q_x) else {
        return false;
    };
    let r_comb = ps.r_prime.add(t_point);
    let Some((r_x, even)) = r_comb.to_xonly_with_parity() else {
        return false;
    };
    if r_x != ps.r_x || Parity::from_is_even(even) != ps.parity {
        return false;
    }
    let e = bip340_challenge(&r_x, q_x, msg);
    let lhs = Point::GENERATOR.smul(ps.s_tilde);
    let rhs = ps.parity.apply_point(ps.r_prime).add(q_even.smul(e));
    lhs == rhs
}

/// Complete a BIP-340 signature using adaptor secret `t` (`s = s_tilde + b*t`).
/// Returns a standard 64-byte consensus-valid BIP-340 Schnorr signature!
pub fn adaptor_complete(ps: &AdaptorPreSig, t_secret: Scalar) -> schnorr::Signature {
    let s = ps.s_tilde.add(ps.parity.apply_scalar(t_secret));
    let mut sig_bytes = [0u8; 64];
    sig_bytes[0..32].copy_from_slice(&ps.r_x);
    sig_bytes[32..64].copy_from_slice(&s.to_be_bytes());
    schnorr::Signature::from_slice(&sig_bytes).expect("valid 64-byte BIP-340 signature")
}

/// Extract the adaptor secret `t = b * (s - s_tilde)` from a published BIP-340 signature!
pub fn adaptor_extract(ps: &AdaptorPreSig, sig: &schnorr::Signature) -> Result<Scalar, &'static str> {
    let bytes = sig.as_ref();
    if bytes[0..32] != ps.r_x {
        return Err("signature R_x does not match pre-signature");
    }
    let mut s_bytes = [0u8; 32];
    s_bytes.copy_from_slice(&bytes[32..64]);
    let s = Scalar::from_be_bytes_strict(&s_bytes).ok_or("signature scalar out of range")?;
    Ok(ps.parity.apply_scalar(s.sub(ps.s_tilde)))
}

// ============================================================================
// Full BIP-327 KeyAgg, KeySort, General ApplyTweak & Split Multi-Party Adaptors
// ============================================================================

/// Deterministic BIP-327 key aggregation context with full `(gacc, tacc)` tweak tracking.
///
/// Invariant: `agg_point == gacc * (sum_i coeffs[i] * keys[i]) + tacc * G`.
#[derive(Clone, Debug)]
pub struct KeyAggContext {
    pub keys: Vec<Point>,
    pub coeffs: Vec<Scalar>,
    pub agg_point: Point,
    pub agg_xonly: [u8; 32],
    pub g_agg: Parity,
    /// BIP-327 accumulated negation factor (`±1 mod n`).
    pub gacc: Scalar,
    /// BIP-327 accumulated additive tweak scalar (`mod n`).
    pub tacc: Scalar,
}

impl KeyAggContext {
    /// BIP-327 `KeySort`: lexicographically sort compressed 33-byte public keys.
    pub fn sort_keys(mut keys: Vec<Point>) -> Vec<Point> {
        keys.sort_by_key(|p| p.to_compressed_bytes());
        keys
    }

    pub fn aggregate(keys: Vec<Point>) -> Result<Self, &'static str> {
        if keys.is_empty() {
            return Err("empty key set");
        }
        let keys = Self::sort_keys(keys);
        let mut l_bytes = Vec::with_capacity(keys.len() * 33);
        for p in &keys {
            if p.is_identity() {
                return Err("identity key in KeyAgg");
            }
            l_bytes.extend_from_slice(&p.to_compressed_bytes());
        }
        let l_hash = tagged_hash("KeyAgg list", &[&l_bytes]);

        // Second distinct key gets coefficient 1 per BIP-327 optimization
        let second_distinct = keys.iter().find(|&&p| p != keys[0]).copied();
        let mut coeffs = Vec::with_capacity(keys.len());
        let mut agg = Point::IDENTITY;
        for &p in &keys {
            let a = if Some(p) == second_distinct {
                Scalar::ONE
            } else {
                Scalar::hash_to_scalar("KeyAgg coefficient", &[&l_hash, &p.to_compressed_bytes()])
            };
            agg = agg.add(p.smul(a));
            coeffs.push(a);
        }
        let (agg_xonly, even) = agg
            .to_xonly_with_parity()
            .ok_or("aggregated key is identity")?;
        Ok(Self {
            keys,
            coeffs,
            agg_point: agg,
            agg_xonly,
            g_agg: Parity::from_is_even(even),
            gacc: Scalar::ONE,
            tacc: Scalar::ZERO,
        })
    }

    /// Strict BIP-327 key aggregation requiring all keys to be non-identity, pairwise distinct,
    /// and pairwise x-only distinct (prevents duplicate-key coefficient aliasing and opposite-key
    /// `P` / `-P` BIP-340 x-only key collisions across distinct signers!).
    pub fn aggregate_unique(keys: Vec<Point>) -> Result<Self, &'static str> {
        let ctx = Self::aggregate(keys)?;
        let mut xonlies: Vec<[u8; 32]> = Vec::with_capacity(ctx.keys.len());
        for w in ctx.keys.windows(2) {
            if w[0] == w[1] {
                return Err("duplicate public key in unique KeyAgg set");
            }
        }
        for &p in &ctx.keys {
            let (x, _) = p
                .to_xonly_with_parity()
                .ok_or("identity key in unique KeyAgg set")?;
            xonlies.push(x);
        }
        xonlies.sort_unstable();
        for w in xonlies.windows(2) {
            if w[0] == w[1] {
                return Err(
                    "negated/opposite public keys sharing x-only coordinate in unique KeyAgg set",
                );
            }
        }
        Ok(ctx)
    }

    pub fn coeff_for(&self, pk: Point) -> Option<Scalar> {
        self.keys
            .iter()
            .position(|&p| p == pk)
            .map(|i| self.coeffs[i])
    }

    /// BIP-327 `ApplyTweak`: apply an arbitrary plain (`is_xonly = false`, e.g. BIP-32) or
    /// x-only (`is_xonly = true`, e.g. BIP-341 Taproot) scalar tweak, tracking `(gacc, tacc)`.
    pub fn apply_tweak(&self, tweak: Scalar, is_xonly: bool) -> Result<Self, &'static str> {
        let g_step = if is_xonly && self.g_agg == Parity::Odd {
            Scalar::ONE.neg()
        } else {
            Scalar::ONE
        };
        let base = if is_xonly {
            self.g_agg.apply_point(self.agg_point)
        } else {
            self.agg_point
        };
        let q = base.add(Point::GENERATOR.smul(tweak));
        let (agg_xonly, even) = q
            .to_xonly_with_parity()
            .ok_or("tweaked aggregated key is identity")?;
        Ok(Self {
            keys: self.keys.clone(),
            coeffs: self.coeffs.clone(),
            agg_point: q,
            agg_xonly,
            g_agg: Parity::from_is_even(even),
            gacc: g_step.mul(self.gacc),
            tacc: tweak.add(g_step.mul(self.tacc)),
        })
    }

    /// Effective signer key sign `g_eff = parity(agg_point) * gacc` for BIP-340 signing.
    pub fn effective_key_sign(&self) -> Scalar {
        self.g_agg.to_scalar().mul(self.gacc)
    }

    /// Effective BIP-340 normalized tweak scalar `parity(agg_point) * tacc` added in `PartialSigAgg`.
    pub fn effective_tweak(&self) -> Scalar {
        self.g_agg.apply_scalar(self.tacc)
    }

    /// Apply optional BIP-341 Taproot x-only tweak (`is_xonly = true`), returning
    /// `(Q_even, Q_x, g_out)`.
    pub fn taproot_tweaked(
        &self,
        tweak: Option<Scalar>,
    ) -> Result<(Point, [u8; 32], Parity), &'static str> {
        let tweaked = match tweak {
            Some(tw) => self.apply_tweak(tw, true)?,
            None => self.clone(),
        };
        Ok((
            tweaked.g_agg.apply_point(tweaked.agg_point),
            tweaked.agg_xonly,
            tweaked.g_agg,
        ))
    }
}

/// Split multi-party BIP-327 MuSig2 adaptor partial signer.
///
/// Each participant (e.g. Payer or Gateway) invokes this **locally** with only their own
/// `sec_nonce` and `secret_key` — secrets are NEVER shared across parties!
pub fn adaptor_partial_sign(
    sec_nonce: MuSig2SecNonce,
    secret_key: Scalar,
    ctx: &KeyAggContext,
    agg_nonce: &MuSig2AggNonce,
    t_point: Point,
    msg: &[u8; 32],
) -> Result<Scalar, &'static str> {
    if t_point.is_identity() {
        return Err("adaptor point cannot be identity");
    }
    if secret_key.is_zero() {
        return Err("signer secret key cannot be zero");
    }
    let pk = Point::GENERATOR.smul(secret_key);
    let a_i = ctx
        .coeff_for(pk)
        .ok_or("signer public key missing from KeyAggContext")?;

    let (b_coef, r_prime) = musig2_adaptor_effective_nonce(agg_nonce, &ctx.agg_xonly, t_point, msg);
    let raw_r_eff = agg_nonce.r1.add(agg_nonce.r2.smul(b_coef));
    if raw_r_eff.is_identity() {
        return Err("aggregated MuSig2 adaptor nonce cancelled to identity");
    }
    let r_comb = r_prime.add(t_point);
    let (r_x, even) = r_comb
        .to_xonly_with_parity()
        .ok_or("degenerate combined adaptor nonce")?;
    let parity = Parity::from_is_even(even);
    let e = bip340_challenge(&r_x, &ctx.agg_xonly, msg);
    let g_eff = ctx.effective_key_sign();

    let mut k_eff = sec_nonce.consume_effective(b_coef);
    let partial = parity
        .apply_scalar(k_eff)
        .add(e.mul(g_eff.mul(a_i).mul(secret_key)));
    k_eff.zeroize();
    Ok(partial)
}

/// Verify one participant's split BIP-327 MuSig2 adaptor partial signature WITHOUT knowing
/// either their secret key or the adaptor secret `t`.
pub fn adaptor_partial_verify(
    partial_sig: Scalar,
    pub_nonce: &MuSig2PubNonce,
    signer_pk: Point,
    ctx: &KeyAggContext,
    agg_nonce: &MuSig2AggNonce,
    t_point: Point,
    msg: &[u8; 32],
) -> bool {
    if t_point.is_identity() || pub_nonce.validate().is_err() || signer_pk.is_identity() {
        return false;
    }
    let Some(a_i) = ctx.coeff_for(signer_pk) else {
        return false;
    };
    let (b_coef, r_prime) = musig2_adaptor_effective_nonce(agg_nonce, &ctx.agg_xonly, t_point, msg);
    let raw_r_eff = agg_nonce.r1.add(agg_nonce.r2.smul(b_coef));
    if raw_r_eff.is_identity() {
        return false;
    }
    let r_comb = r_prime.add(t_point);
    let Some((r_x, even)) = r_comb.to_xonly_with_parity() else {
        return false;
    };
    let parity = Parity::from_is_even(even);
    let e = bip340_challenge(&r_x, &ctx.agg_xonly, msg);
    let g_eff = ctx.effective_key_sign();

    let r_i_eff = pub_nonce.r1.add(pub_nonce.r2.smul(b_coef));
    let lhs = Point::GENERATOR.smul(partial_sig);
    let rhs = parity
        .apply_point(r_i_eff)
        .add(signer_pk.smul(e.mul(g_eff.mul(a_i))));
    lhs == rhs
}

/// Aggregate verified split multi-party MuSig2 adaptor partial signatures + accumulated tweak
/// into a complete verifiable [`AdaptorPreSig`].
pub fn adaptor_partial_agg(
    partial_sigs: &[Scalar],
    ctx: &KeyAggContext,
    agg_nonce: &MuSig2AggNonce,
    t_point: Point,
    msg: &[u8; 32],
) -> Result<AdaptorPreSig, &'static str> {
    if t_point.is_identity() {
        return Err("adaptor point cannot be identity");
    }
    if partial_sigs.len() != ctx.keys.len() {
        return Err("partial signature count does not match KeyAggContext key count");
    }
    let (b_coef, r_prime) =
        musig2_adaptor_effective_nonce(agg_nonce, &ctx.agg_xonly, t_point, msg);
    let raw_r_eff = agg_nonce.r1.add(agg_nonce.r2.smul(b_coef));
    if raw_r_eff.is_identity() {
        return Err("aggregated MuSig2 adaptor nonce cancelled to identity");
    }
    let r_comb = r_prime.add(t_point);
    let (r_x, even) = r_comb
        .to_xonly_with_parity()
        .ok_or("degenerate combined adaptor nonce")?;
    let parity = Parity::from_is_even(even);
    let e = bip340_challenge(&r_x, &ctx.agg_xonly, msg);

    let mut s_tilde = Scalar::ZERO;
    for &ps in partial_sigs {
        s_tilde = s_tilde.add(ps);
    }
    s_tilde = s_tilde.add(e.mul(ctx.effective_tweak()));

    let pre_sig = AdaptorPreSig {
        r_prime,
        s_tilde,
        parity,
        r_x,
    };
    if !adaptor_verify_pre_sig(&ctx.agg_xonly, t_point, msg, &pre_sig) {
        return Err("aggregated adaptor pre-signature failed verification");
    }
    Ok(pre_sig)
}

/// Convenience local simulation of a 2-of-2 **BIP-327 2-Nonce MuSig2** Taproot adaptor signing
/// session built strictly on top of [`adaptor_partial_sign`], [`adaptor_partial_verify`], and
/// [`adaptor_partial_agg`]!
pub fn musig2_taproot_adaptor_roundtrip<R: RngCore>(
    rng: &mut R,
    d_alice: Scalar,
    d_gateway: Scalar,
    tap_tweak: Option<Scalar>,
    t_point: Point,
    msg: &[u8; 32],
) -> Result<(AdaptorPreSig, [u8; 32]), &'static str> {
    if t_point.is_identity() {
        return Err("adaptor point cannot be identity");
    }
    let p_alice = Point::GENERATOR.smul(d_alice);
    let p_gw = Point::GENERATOR.smul(d_gateway);
    let base_ctx = KeyAggContext::aggregate_unique(vec![p_alice, p_gw])?;
    let ctx = match tap_tweak {
        Some(tw) => base_ctx.apply_tweak(tw, true)?,
        None => base_ctx,
    };

    let (sec1, pub1) =
        MuSig2SecNonce::generate_hedged(rng, d_alice, p_alice, Some(&ctx.agg_xonly), Some(msg));
    let (sec2, pub2) =
        MuSig2SecNonce::generate_hedged(rng, d_gateway, p_gw, Some(&ctx.agg_xonly), Some(msg));
    let agg_nonce = MuSig2PubNonce::aggregate_bip327(&[pub1, pub2]);

    let s1 = adaptor_partial_sign(sec1, d_alice, &ctx, &agg_nonce, t_point, msg)?;
    let s2 = adaptor_partial_sign(sec2, d_gateway, &ctx, &agg_nonce, t_point, msg)?;
    if !adaptor_partial_verify(s1, &pub1, p_alice, &ctx, &agg_nonce, t_point, msg)
        || !adaptor_partial_verify(s2, &pub2, p_gw, &ctx, &agg_nonce, t_point, msg)
    {
        return Err("split adaptor partial verification failed");
    }
    let pre_sig = adaptor_partial_agg(&[s1, s2], &ctx, &agg_nonce, t_point, msg)?;
    Ok((pre_sig, ctx.agg_xonly))
}

// ============================================================================
// Non-Custodial 3-Leaf Zero-Hash Taproot `PtlcVtxoPolicy` (ZERO Hash Opcodes!)
// ============================================================================

/// Non-custodial 3-leaf Zero-Hash Taproot PTLC VTXO policy between Payer (`alice_pk`),
/// a 3rd-party Swap Gateway (`gateway_pk`), and Ark Server (`server_pk`).
///
/// Taproot tree (ZERO `OP_SHA256` / `OP_HASH256` / `OP_HASH160` anywhere on-chain,
/// ZERO unguarded `MuSig2(gateway, server)` theft backdoor, and exact `bark` `HtlcVtxoPolicy (0x0c)`
/// post-expiry refund safety!):
/// - **Internal Keypath**: `MuSig2(payer, gateway, server)` (3-of-3 cooperative off-chain PTLC
///   settlement — neither gateway+server nor payer+server can steal unilaterally!)
/// - **Leaf 1** (depth 1, `40 B`, ZERO `OP_CSV`):
///   `<expiry_height> OP_CLTV OP_DROP <xonly(MuSig2(payer, server))> OP_CHECKSIG`
///   Matches `bark`'s `HtlcVtxoPolicy (0x0c)` refund semantics so after `expiry_height`, `captaind`
///   can immediately sweep/forfeit on L1 (`confHeight + 0`) to safely honor off-chain expired PTLC
///   refunds without Gateway stealing via Leaf 3 (`CSV(claim_exit_delta)`).
/// - **Leaf 2** (depth 2):
///   `<expiry_height> OP_CLTV OP_DROP <exit_delta> OP_CSV OP_DROP <xonly(payer)> OP_CHECKSIG`
///   (payer unilateral emergency refund after expiry + CSV)
/// - **Leaf 3** (depth 2):
///   `<claim_exit_delta> OP_CSV OP_DROP <xonly(MuSig2(payer, gateway))> OP_CHECKSIG`
///   (gateway unilateral adaptor emergency claim using BIP-340 adaptor signature on `T_ark`,
///   spending to Gateway + `0 sat` BIP-433 P2A ephemeral anchor for guaranteed CPFP fee-bumping!)
///
/// **Critical 3-of-3 Keypath Safety Rule:**
/// `captaind` MUST NOT grant an off-chain Leaf-1 expired refund if it co-signed a `0-CSV` 3-of-3
/// keypath adaptor claim without Gateway's revocation. Standard non-custodial `PtlcVtxoPolicy`
/// therefore uses online cooperative 3-of-3 keypath settlement + Leaf-3 2-of-2 adaptor fallback
/// (where `0-CSV` Leaf-1 safely protects `captaind` after `expiry_height`).
#[derive(Clone, Debug)]
pub struct PtlcVtxoPolicy {
    pub alice_pk: Point,
    pub gateway_pk: Point,
    pub server_pk: Point,
    pub expiry_height: u32,
    pub exit_delta: u16,
    pub claim_exit_delta: u16,
}

/// Bitcoin BIP-65 / consensus locktime block-height ceiling (`nLockTime < 500_000_000` is height).
pub const BITCOIN_LOCKTIME_HEIGHT_LIMIT: u32 = 500_000_000;

/// Minimum non-custodial L1 confirmation/claim margin in blocks (`12` blocks ≈ 2 hours).
pub const MIN_CLAIM_WINDOW: u16 = 12;

impl PtlcVtxoPolicy {
    /// Exact number of Tapscript leaves in the non-custodial PTLC policy tree.
    pub const NUM_LEAVES: usize = 3;

    /// Validate that all three participant keys are non-identity, pairwise x-only distinct,
    /// and cannot cancel in MuSig2 aggregation, AND enforce strict non-custodial timelock margins:
    /// - `claim_exit_delta >= MIN_CLAIM_WINDOW` (`12` blocks),
    /// - `exit_delta >= claim_exit_delta + MIN_CLAIM_WINDOW` (sufficient L1 reaction window),
    /// - `claim_exit_delta + MIN_CLAIM_WINDOW < expiry_height < 500_000_000` (block height, not UNIX timestamp).
    pub fn validate(&self) -> Result<(), &'static str> {
        let keys = [self.alice_pk, self.gateway_pk, self.server_pk];
        for &p in &keys {
            if p.is_identity() {
                return Err("PTLC policy key cannot be identity");
            }
        }
        KeyAggContext::aggregate_unique(vec![self.alice_pk, self.gateway_pk])?;
        KeyAggContext::aggregate_unique(vec![self.alice_pk, self.server_pk])?;
        KeyAggContext::aggregate_unique(vec![self.alice_pk, self.gateway_pk, self.server_pk])?;
        if self.expiry_height == 0 {
            return Err("PTLC CLTV expiry_height must be non-zero");
        }
        if self.expiry_height >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return Err("PTLC CLTV expiry_height must be a block height (< 500_000_000)");
        }
        if self.claim_exit_delta < MIN_CLAIM_WINDOW {
            return Err("PTLC claim_exit_delta must be >= MIN_CLAIM_WINDOW (12 blocks)");
        }
        if (self.exit_delta as u32) < (self.claim_exit_delta as u32) + (MIN_CLAIM_WINDOW as u32) {
            return Err("PTLC exit_delta must be >= claim_exit_delta + MIN_CLAIM_WINDOW (12 blocks)");
        }
        if self.expiry_height <= (self.claim_exit_delta as u32) + (MIN_CLAIM_WINDOW as u32) {
            return Err(
                "PTLC expiry_height must be strictly greater than claim_exit_delta + MIN_CLAIM_WINDOW",
            );
        }
        Ok(())
    }

    /// Validate `self` against the enclosing Ark batch round `batch_expiry_height`, enforcing
    /// `batch_expiry_height > expiry_height + exit_delta` so the Ark batch never expires before
    /// the PTLC's unilateral refund window completes!
    pub fn validate_with_batch_expiry(&self, batch_expiry_height: u32) -> Result<(), &'static str> {
        self.validate()?;
        if batch_expiry_height >= BITCOIN_LOCKTIME_HEIGHT_LIMIT {
            return Err("Ark batch_expiry_height must be a block height (< 500_000_000)");
        }
        if (batch_expiry_height as u64) <= (self.expiry_height as u64) + (self.exit_delta as u64) {
            return Err("Ark batch_expiry_height must exceed PTLC expiry_height + exit_delta");
        }
        Ok(())
    }

    /// Maximum safe outgoing Lightning PTLC CLTV expiry height for the Swap Gateway, enforcing
    /// `ln_cltv + tree_confirm_margin + claim_exit_delta <= expiry_height` so the Gateway always
    /// has enough blocks to confirm its VTXO branch and claim Leaf 3 before Alice's Leaf 1 refund
    /// unlocks. Returns `None` if `self` is invalid or `tree_confirm_margin + claim_exit_delta >= expiry_height`.
    pub fn gateway_safe_ln_cltv_max(&self, tree_confirm_margin: u32) -> Option<u32> {
        self.validate().ok()?;
        let margin = tree_confirm_margin.checked_add(self.claim_exit_delta as u32)?;
        let max_cltv = self.expiry_height.checked_sub(margin)?;
        if max_cltv == 0 {
            return None;
        }
        Some(max_cltv)
    }

    /// Construct the complete BIP-341 Tapscript witness stack `[sig[64], leaf3_script, control_block]`
    /// for spending Leaf 3 (`<claim_exit_delta> OP_CSV OP_DROP <MuSig2(payer, gateway)> OP_CHECKSIG`),
    /// self-verifying the control-block Merkle commitment back to `taproot_spend_info().output_key()`.
    pub fn build_leaf3_tapscript_witness(
        &self,
        sig: &schnorr::Signature,
    ) -> Result<Vec<Vec<u8>>, &'static str> {
        let info = self.taproot_spend_info()?;
        let (leaf3_script, _) = self.leaf3_adaptor_emergency_claim_script()?;
        let cb = info
            .control_block(&(leaf3_script.clone(), LeafVersion::TapScript))
            .ok_or("missing Leaf-3 Taproot control block")?;
        let secp = Secp256k1::verification_only();
        if !cb.verify_taproot_commitment(
            &secp,
            info.output_key().to_x_only_public_key(),
            &leaf3_script,
        ) {
            return Err("Leaf-3 control block failed Taproot Merkle commitment verification");
        }
        Ok(vec![
            sig.as_ref().to_vec(),
            leaf3_script.into_bytes(),
            cb.serialize(),
        ])
    }

    /// Leaf 1 (`40 B`, ZERO `OP_CSV`):
    /// `<expiry_height> OP_CLTV OP_DROP <xonly(MuSig2(payer, server))> OP_CHECKSIG`.
    ///
    /// Matches `bark`'s `HtlcVtxoPolicy (0x0c)` refund semantics so after `expiry_height`, `captaind`
    /// can immediately sweep/forfeit on L1 (`confHeight + 0`) to safely honor off-chain expired
    /// PTLC refunds without Gateway stealing via Leaf 3 (`CSV(claim_exit_delta)`).
    pub fn leaf1_cosign_refund_script(&self) -> Result<ScriptBuf, &'static str> {
        self.validate()?;
        let agg = KeyAggContext::aggregate_unique(vec![self.alice_pk, self.server_pk])?;
        let xonly = XOnlyPublicKey::from_slice(&agg.agg_xonly).map_err(|_| "bad xonly pubkey")?;
        Ok(ScriptBuilder::new()
            .push_int(self.expiry_height as i64)
            .push_opcode(OP_CLTV)
            .push_opcode(OP_DROP)
            .push_x_only_key(&xonly)
            .push_opcode(OP_CHECKSIG)
            .into_script())
    }

    /// Leaf 2: `<expiry_height> OP_CLTV OP_DROP <exit_delta> OP_CSV OP_DROP <xonly(payer)> OP_CHECKSIG`.
    pub fn leaf2_emergency_refund_script(&self) -> Result<ScriptBuf, &'static str> {
        self.validate()?;
        let xonly = self.alice_pk.to_xonly_pk().ok_or("invalid payer pubkey")?;
        Ok(ScriptBuilder::new()
            .push_int(self.expiry_height as i64)
            .push_opcode(OP_CLTV)
            .push_opcode(OP_DROP)
            .push_int(self.exit_delta as i64)
            .push_opcode(OP_CSV)
            .push_opcode(OP_DROP)
            .push_x_only_key(&xonly)
            .push_opcode(OP_CHECKSIG)
            .into_script())
    }

    /// Leaf 3: `<claim_exit_delta> OP_CSV OP_DROP <xonly(MuSig2(payer, gateway))> OP_CHECKSIG`
    /// — spent unilaterally by the gateway using the BIP-340 adaptor signature on `T_ark`!
    pub fn leaf3_adaptor_emergency_claim_script(
        &self,
    ) -> Result<(ScriptBuf, KeyAggContext), &'static str> {
        self.validate()?;
        let agg = KeyAggContext::aggregate_unique(vec![self.alice_pk, self.gateway_pk])?;
        let xonly = XOnlyPublicKey::from_slice(&agg.agg_xonly).map_err(|_| "bad xonly pubkey")?;
        let script = ScriptBuilder::new()
            .push_int(self.claim_exit_delta as i64)
            .push_opcode(OP_CSV)
            .push_opcode(OP_DROP)
            .push_x_only_key(&xonly)
            .push_opcode(OP_CHECKSIG)
            .into_script();
        Ok((script, agg))
    }

    /// Return all 3 canonical Tapscript leaves of the non-custodial PTLC policy.
    pub fn all_leaf_scripts(&self) -> Result<[ScriptBuf; Self::NUM_LEAVES], &'static str> {
        let l1 = self.leaf1_cosign_refund_script()?;
        let l2 = self.leaf2_emergency_refund_script()?;
        let (l3, _) = self.leaf3_adaptor_emergency_claim_script()?;
        Ok([l1, l2, l3])
    }

    /// Finalize real BIP-341 3-leaf `TaprootSpendInfo` using `rust-bitcoin`
    /// (internal key = 3-of-3 `MuSig2(payer, gateway, server)`, depths `[1, 2, 2]`).
    pub fn taproot_spend_info(&self) -> Result<TaprootSpendInfo, &'static str> {
        self.validate()?;
        let secp = Secp256k1::new();
        let internal_agg =
            KeyAggContext::aggregate_unique(vec![self.alice_pk, self.gateway_pk, self.server_pk])?;
        let internal_xonly = XOnlyPublicKey::from_slice(&internal_agg.agg_xonly)
            .map_err(|_| "bad internal xonly pubkey")?;
        let leaf1 = self.leaf1_cosign_refund_script()?;
        let leaf2 = self.leaf2_emergency_refund_script()?;
        let (leaf3, _) = self.leaf3_adaptor_emergency_claim_script()?;
        TaprootBuilder::new()
            .add_leaf(1, leaf1)
            .map_err(|_| "taproot builder leaf1 error")?
            .add_leaf(2, leaf2)
            .map_err(|_| "taproot builder leaf2 error")?
            .add_leaf(2, leaf3)
            .map_err(|_| "taproot builder leaf3 error")?
            .finalize(&secp, internal_xonly)
            .map_err(|_| "taproot builder finalize error")
    }

    pub fn txout(&self, amount_sats: u64) -> Result<TxOut, &'static str> {
        let info = self.taproot_spend_info()?;
        Ok(TxOut {
            value: Amount::from_sat(amount_sats),
            script_pubkey: ScriptBuf::new_p2tr_tweaked(info.output_key()),
        })
    }

    /// Build a real Bitcoin TRUC v3 unilateral adaptor-claim transaction spending Leaf 3
    /// (with output `[1]` = `0 sat` BIP-433 P2A ephemeral anchor `OP_1 0x4e73` for guaranteed
    /// CPFP fee-bumping during fee spikes!) and compute its exact BIP-341 Tapscript sighash!
    ///
    /// Enforces:
    /// - `amount_sats >= gateway_dest.minimal_non_dust().to_sat().max(P2TR_DUST_SAT)` so `output[0]`
    ///   is strictly non-dust for `gateway_dest`'s actual script type (preventing 2-dust-output
    ///   ephemeral-dust violations on e.g. P2PKH outputs!), and
    /// - exact signed Leaf-3 Tapscript transaction `vsize <= MAX_TRUC_V3_CHILD_VBYTES` (`1,000 vB`).
    pub fn build_adaptor_claim_tx(
        &self,
        prev_outpoint: OutPoint,
        amount_sats: u64,
        gateway_dest: ScriptBuf,
    ) -> Result<(Transaction, [u8; 32], ScriptBuf), &'static str> {
        let min_non_dust = gateway_dest
            .minimal_non_dust()
            .to_sat()
            .max(crate::ws_ark::P2TR_DUST_SAT);
        if amount_sats < min_non_dust {
            return Err("PTLC Leaf-3 adaptor claim amount below gateway_dest non-dust threshold");
        }
        let info = self.taproot_spend_info()?;
        let prev_txout = TxOut {
            value: Amount::from_sat(amount_sats),
            script_pubkey: ScriptBuf::new_p2tr_tweaked(info.output_key()),
        };
        let (leaf3_script, _) = self.leaf3_adaptor_emergency_claim_script()?;
        let cb = info
            .control_block(&(leaf3_script.clone(), LeafVersion::TapScript))
            .ok_or("missing Leaf-3 Taproot control block")?;
        let tx = Transaction {
            version: bitcoin::transaction::Version(3),
            lock_time: bitcoin::absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: prev_outpoint,
                script_sig: ScriptBuf::new(),
                sequence: Sequence::from_height(self.claim_exit_delta),
                witness: Witness::new(),
            }],
            output: vec![
                TxOut {
                    value: Amount::from_sat(amount_sats),
                    script_pubkey: gateway_dest,
                },
                TxOut {
                    value: Amount::ZERO,
                    script_pubkey: crate::ws_ark::p2a_fee_anchor_script(),
                },
            ],
        };
        let mut signed_est = tx.clone();
        let cb_bytes = cb.serialize();
        signed_est.input[0].witness = Witness::from_slice(&[
            &[0u8; 64][..],
            leaf3_script.as_bytes(),
            cb_bytes.as_slice(),
        ]);
        if signed_est.vsize() > crate::ws_ark::MAX_TRUC_V3_CHILD_VBYTES {
            return Err(
                "estimated signed PTLC Leaf-3 adaptor claim tx exceeds BIP-431 1,000 vB TRUC child limit",
            );
        }
        let leaf_hash =
            bitcoin::taproot::TapLeafHash::from_script(&leaf3_script, LeafVersion::TapScript);
        let mut cache = SighashCache::new(&tx);
        let sighash = cache
            .taproot_script_spend_signature_hash(
                0,
                &Prevouts::All(&[prev_txout]),
                leaf_hash,
                TapSighashType::Default,
            )
            .map_err(|_| "tapscript sighash computation failed")?;
        Ok((tx, sighash.to_byte_array(), leaf3_script))
    }

    /// Batch-expiry-checked wrapper around [`Self::build_adaptor_claim_tx`] calling
    /// [`Self::validate_with_batch_expiry`] first.
    pub fn build_adaptor_claim_tx_checked(
        &self,
        prev_outpoint: OutPoint,
        amount_sats: u64,
        gateway_dest: ScriptBuf,
        batch_expiry_height: u32,
    ) -> Result<(Transaction, [u8; 32], ScriptBuf), &'static str> {
        self.validate_with_batch_expiry(batch_expiry_height)?;
        self.build_adaptor_claim_tx(prev_outpoint, amount_sats, gateway_dest)
    }

    /// Derive the Taproot-tweaked 3-of-3 `MuSig2(payer, gateway, server)` [`KeyAggContext`]
    /// committed as the external P2TR output key of `self`.
    pub fn tweaked_3of3_key_agg_context(&self) -> Result<KeyAggContext, &'static str> {
        let info = self.taproot_spend_info()?;
        let internal_agg =
            KeyAggContext::aggregate_unique(vec![self.alice_pk, self.gateway_pk, self.server_pk])?;
        let tap_tweak = Scalar::from_be_bytes_strict(&info.tap_tweak().to_byte_array())
            .ok_or("invalid Taproot tweak scalar")?;
        let tweaked_ctx = internal_agg.apply_tweak(tap_tweak, true)?;
        if tweaked_ctx.agg_xonly != info.output_key().to_x_only_public_key().serialize() {
            return Err("tweaked 3-of-3 KeyAgg x-only mismatch against TaprootSpendInfo");
        }
        Ok(tweaked_ctx)
    }

    /// Build a real Bitcoin TRUC v3 cooperative off-chain 3-of-3 **Taproot keypath** claim
    /// transaction spending the `MuSig2(payer, gateway, server)` output key directly into:
    /// - output `[0]`: an explicit Ark `PubkeyVtxoPolicy(gateway, server, self.exit_delta)` VTXO
    ///   (so it constructs a genuine CPFP-able Ark VTXO child tx, NOT a bare L1-only P2TR output!),
    /// - output `[1]`: a `0 sat` BIP-433 P2A ephemeral anchor (`OP_1 0x4e73`, `Amount::ZERO`),
    /// returning `(tx, taproot_key_spend_sighash, tweaked_3of3_ctx)`.
    ///
    /// Enforces `amount_sats >= P2TR_DUST_SAT (330)` so `output[0]` is non-dust and the tx has at
    /// most 1 dust output (the `0 sat` P2A ephemeral anchor) with `fee == 0 sat` under Bitcoin Core v29+.
    ///
    /// **CRITICAL SAFETY RULE:**
    /// `captaind` MUST NOT grant an off-chain Leaf-1 expired refund if it co-signed a `0-CSV`
    /// 3-of-3 keypath claim without Gateway's explicit revocation (enforced by [`PtlcRefundGuard`]).
    pub fn build_3of3_keypath_claim_tx(
        &self,
        prev_outpoint: OutPoint,
        amount_sats: u64,
    ) -> Result<(Transaction, [u8; 32], KeyAggContext), &'static str> {
        if amount_sats < crate::ws_ark::P2TR_DUST_SAT {
            return Err("PTLC 3-of-3 keypath claim amount below P2TR dust threshold (330 sat)");
        }
        let info = self.taproot_spend_info()?;
        let prev_txout = TxOut {
            value: Amount::from_sat(amount_sats),
            script_pubkey: ScriptBuf::new_p2tr_tweaked(info.output_key()),
        };
        let tweaked_ctx = self.tweaked_3of3_key_agg_context()?;
        let (gateway_vtxo_txout, _, _, _) = crate::ws_ark::pubkey_vtxo_txout_checked(
            self.gateway_pk,
            self.server_pk,
            self.exit_delta,
            amount_sats,
        )?;

        let tx = Transaction {
            version: bitcoin::transaction::Version(3),
            lock_time: bitcoin::absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: prev_outpoint,
                script_sig: ScriptBuf::new(),
                sequence: Sequence::ZERO,
                witness: Witness::new(),
            }],
            output: vec![
                gateway_vtxo_txout,
                TxOut {
                    value: Amount::ZERO,
                    script_pubkey: crate::ws_ark::p2a_fee_anchor_script(),
                },
            ],
        };
        let mut cache = SighashCache::new(&tx);
        let sighash = cache
            .taproot_key_spend_signature_hash(
                0,
                &Prevouts::All(&[prev_txout]),
                TapSighashType::Default,
            )
            .map_err(|_| "taproot keypath sighash computation failed")?;
        Ok((tx, sighash.to_byte_array(), tweaked_ctx))
    }

    /// Batch-expiry-checked wrapper around [`Self::build_3of3_keypath_claim_tx`] calling
    /// [`Self::validate_with_batch_expiry`] first.
    pub fn build_3of3_keypath_claim_tx_checked(
        &self,
        prev_outpoint: OutPoint,
        amount_sats: u64,
        batch_expiry_height: u32,
    ) -> Result<(Transaction, [u8; 32], KeyAggContext), &'static str> {
        self.validate_with_batch_expiry(batch_expiry_height)?;
        self.build_3of3_keypath_claim_tx(prev_outpoint, amount_sats)
    }
}

/// Server-side (`captaind`) state guard preventing off-chain Leaf-1 expired refund races whenever
/// a `0-CSV` 3-of-3 Taproot keypath adaptor claim was pre-signed without Gateway's revocation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PtlcRefundGuard {
    pub keypath_3of3_presigned: bool,
    pub gateway_revoked: bool,
}

impl PtlcRefundGuard {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn mark_keypath_3of3_presigned(&mut self) {
        self.keypath_3of3_presigned = true;
    }

    pub fn mark_gateway_revoked(&mut self) {
        self.gateway_revoked = true;
    }

    /// Refuse off-chain Leaf-1 refunds whenever `keypath_3of3_presigned && !gateway_revoked`.
    pub fn check_offchain_leaf1_refund_allowed(&self) -> Result<(), &'static str> {
        if self.keypath_3of3_presigned && !self.gateway_revoked {
            return Err(
                "REFUSED: off-chain Leaf-1 refund forbidden while unrevoked 0-CSV 3-of-3 keypath adaptor pre-signature is live",
            );
        }
        Ok(())
    }
}

/// Genuine interactive 3-party split signer for the 3-of-3 Taproot keypath adaptor claim
/// (`MuSig2(payer, gateway, server)` tweaked with the 3-leaf Merkle root).
///
/// Each participant (Payer, Gateway, Server) runs this **locally** with ONLY their own
/// `signer_secret` and their own hedged `sec_nonce` (from `MuSig2SecNonce::generate_hedged`) —
/// secret keys are NEVER pooled in a trusted dealer!
///
/// **CRITICAL SAFETY RULE:**
/// `captaind` MUST NOT grant an off-chain Leaf-1 expired refund if it co-signed a `0-CSV` 3-of-3
/// keypath claim without Gateway's revocation; standard non-custodial `PtlcVtxoPolicy` therefore
/// uses online cooperative 3-of-3 keypath settlement + Leaf-3 2-of-2 adaptor fallback!
pub fn pre_sign_3of3_keypath_adaptor_partial(
    policy: &PtlcVtxoPolicy,
    sec_nonce: MuSig2SecNonce,
    signer_secret: Scalar,
    agg_nonce: &MuSig2AggNonce,
    t_point: Point,
    sighash: &[u8; 32],
) -> Result<Scalar, &'static str> {
    if signer_secret.is_zero() {
        return Err("3-of-3 keypath signer secret key cannot be zero");
    }
    let pk = Point::GENERATOR.smul(signer_secret);
    if pk != policy.alice_pk && pk != policy.gateway_pk && pk != policy.server_pk {
        return Err("signer secret does not correspond to any PtlcVtxoPolicy participant");
    }
    let tweaked_ctx = policy.tweaked_3of3_key_agg_context()?;
    adaptor_partial_sign(
        sec_nonce,
        signer_secret,
        &tweaked_ctx,
        agg_nonce,
        t_point,
        sighash,
    )
}

/// Verify ONE participant's 3-of-3 Taproot keypath adaptor partial signature WITHOUT knowing
/// any party's secret key or the adaptor secret `t_ark`.
pub fn verify_3of3_keypath_adaptor_partial(
    policy: &PtlcVtxoPolicy,
    partial_sig: Scalar,
    pub_nonce: &MuSig2PubNonce,
    signer_pk: Point,
    agg_nonce: &MuSig2AggNonce,
    t_point: Point,
    sighash: &[u8; 32],
) -> bool {
    if signer_pk != policy.alice_pk
        && signer_pk != policy.gateway_pk
        && signer_pk != policy.server_pk
    {
        return false;
    }
    let Ok(tweaked_ctx) = policy.tweaked_3of3_key_agg_context() else {
        return false;
    };
    adaptor_partial_verify(
        partial_sig,
        pub_nonce,
        signer_pk,
        &tweaked_ctx,
        agg_nonce,
        t_point,
        sighash,
    )
}

/// Aggregate the 3 verified participant partial signatures (Payer, Gateway, Server) + Taproot
/// tweak into a complete verifiable 3-of-3 keypath [`AdaptorPreSig`], returning `(pre_sig, output_xonly)`.
pub fn aggregate_3of3_keypath_adaptor_presig(
    policy: &PtlcVtxoPolicy,
    partial_sigs: &[Scalar; 3],
    agg_nonce: &MuSig2AggNonce,
    t_point: Point,
    sighash: &[u8; 32],
) -> Result<(AdaptorPreSig, [u8; 32]), &'static str> {
    let tweaked_ctx = policy.tweaked_3of3_key_agg_context()?;
    let pre_sig = adaptor_partial_agg(partial_sigs, &tweaked_ctx, agg_nonce, t_point, sighash)?;
    Ok((pre_sig, tweaked_ctx.agg_xonly))
}

/// Verify a pre-signed 3-of-3 Taproot keypath adaptor claim WITHOUT knowing `t_ark`.
pub fn verify_3of3_keypath_adaptor_claim(
    policy: &PtlcVtxoPolicy,
    sighash: &[u8; 32],
    t_point: Point,
    pre_sig: &AdaptorPreSig,
) -> bool {
    let Ok(info) = policy.taproot_spend_info() else {
        return false;
    };
    let output_xonly = info.output_key().to_x_only_public_key().serialize();
    adaptor_verify_pre_sig(&output_xonly, t_point, sighash, pre_sig)
}

/// Complete the pre-signed off-chain 3-of-3 keypath claim **alone** once `t_ark` is learned from
/// the settled Lightning PTLC (zero payer interaction!).
///
/// Independently recomputes the exact BIP-341 Taproot keypath sighash from
/// `(tx, amount_sats, policy_spk)` (NEVER trusting a caller-supplied sighash!), verifies the
/// final 64-byte BIP-340 signature directly against `libsecp256k1`, attaches the Taproot keypath
/// witness, and verifies the signed tx satisfies BIP-431 `<= 1,000 vB`!
pub fn complete_3of3_keypath_adaptor_claim(
    policy: &PtlcVtxoPolicy,
    mut tx: Transaction,
    amount_sats: u64,
    t_secret: Scalar,
    pre_sig: &AdaptorPreSig,
) -> Result<(Transaction, schnorr::Signature, [u8; 32]), &'static str> {
    if t_secret.is_zero() {
        return Err("adaptor secret cannot be zero");
    }
    if amount_sats < crate::ws_ark::P2TR_DUST_SAT {
        return Err("PTLC 3-of-3 keypath claim amount below P2TR dust threshold (330 sat)");
    }
    if tx.version != bitcoin::transaction::Version(3) {
        return Err("3-of-3 keypath claim transaction must be TRUC v3");
    }
    if tx.input.len() != 1 {
        return Err("3-of-3 keypath claim transaction must have exactly 1 input");
    }
    if !tx.input[0].script_sig.is_empty() {
        return Err("3-of-3 keypath claim transaction must have empty script_sig");
    }
    let info = policy.taproot_spend_info()?;
    let output_xonly = info.output_key().to_x_only_public_key().serialize();
    let prev_txout = TxOut {
        value: Amount::from_sat(amount_sats),
        script_pubkey: ScriptBuf::new_p2tr_tweaked(info.output_key()),
    };
    let recomputed_sighash = {
        let mut cache = SighashCache::new(&tx);
        cache
            .taproot_key_spend_signature_hash(
                0,
                &Prevouts::All(&[prev_txout]),
                TapSighashType::Default,
            )
            .map_err(|_| "taproot keypath sighash recomputation failed")?
            .to_byte_array()
    };
    let sig = adaptor_complete(pre_sig, t_secret);
    if !verify_bip340_with_libsecp256k1(&output_xonly, &recomputed_sighash, &sig) {
        return Err("completed 3-of-3 keypath BIP-340 signature failed libsecp256k1 verification");
    }
    tx.input[0].witness = Witness::from_slice(&[sig.as_ref()]);
    if tx.vsize() > crate::ws_ark::MAX_TRUC_V3_CHILD_VBYTES {
        return Err("signed 3-of-3 keypath claim tx exceeds BIP-431 1,000 vB TRUC child limit");
    }
    Ok((tx, sig, output_xonly))
}

/// AMHL / A2L hop re-randomization: blind lock point `T_ark` with uniform `y` -> `T_ln = T_ark + y*G`.
pub fn amhl_blind_point(t_ark: Point, y: Scalar) -> Point {
    t_ark.add(Point::GENERATOR.smul(y))
}

/// AMHL / A2L witness unblinding: given settled LN witness `t_ln`, recover Ark witness `t_ark = t_ln - y`.
pub fn amhl_unblind_secret(t_ln: Scalar, y: Scalar) -> Scalar {
    t_ln.sub(y)
}

/// Verify a BIP-340 signature directly using REAL `libsecp256k1` (`bitcoin::secp256k1`).
pub fn verify_bip340_with_libsecp256k1(
    q_x: &[u8; 32],
    msg: &[u8; 32],
    sig: &schnorr::Signature,
) -> bool {
    let secp = Secp256k1::verification_only();
    let Ok(xonly) = XOnlyPublicKey::from_slice(q_x) else {
        return false;
    };
    let msg = Message::from_digest(*msg);
    secp.verify_schnorr(sig, &msg, &xonly).is_ok()
}
