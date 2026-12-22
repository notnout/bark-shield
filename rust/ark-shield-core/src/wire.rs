//! Strict Canonical Versioned Binary Wire Codecs (`BSHW` v1) for `ark-shield-core`.
//!
//! Security guarantees:
//! - Every top-level wire payload begins with `WIRE_MAGIC` (`b"BSHW"`) + `WIRE_VERSION` (`1u8`).
//! - Strict upper bounds (`MAX_WIRE_BYTES = 1 MiB`, `MAX_WIRE_VEC_LEN = 4096`) and checked
//!   remaining-length guards prevent OOM allocations and integer-overflow panics on hostile inputs.
//! - `WireReader::ensure_eof()` rejects any trailing bytes after decoding.
//! - Non-identity curve point slots strictly reject the compressed all-zero `IDENTITY` encoding.
//! - Scalar fields strictly reject non-canonical encodings `>= q`.
//! - `NewCredOutputProof<G>` encodes a mandatory 1-byte range-proof mode tag
//!   (`0x01 = Aos51`, `0x02 = Bulletproof51`), enforcing strict mutual exclusion on decode.
//! - Zero external serialization crates; zero panics on arbitrary `&[u8]`.

use bitcoin::hashes::Hash;
use bitcoin::secp256k1::schnorr;
use bitcoin::{OutPoint, Txid};

use crate::bulletproof::{AggregatedBulletproof51, BulletproofRange51};
#[cfg(feature = "pq-research")]
use crate::cred_backend::{PqAntiDosSpendProof, PqVoucherSpendProof, PqVoucherStarkStatement};
use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use crate::kvac::{
    AntiDosPresentation, BitOrProof, BlindIssueRequest, BlindIssueResponse, ElGamalCt,
    IssuerPublicParams, NewCredOutputProof, RangeProof51, RangeProofMode, ShowPresentation,
    ValueReissueProof, MAX_KVAC_REISSUE_ITEMS,
};
use crate::ptlc::{
    AdaptorPreSig, GenericAdaptorPreSig, LockMode, MuSig2AggNonce, MuSig2PubNonce, Parity,
    PtlcVtxoPolicy,
};
use crate::secp_group::{tagged_hash, Point, Scalar, MAX_ROUND_ITEMS, VALUE_BITS};
use crate::wallet_policy::{EphemeralMailbox, VtxoTaint, WalletVtxo};
use crate::ws_ark::{
    AnonOutputSpec, EquivocationFraudProof, OutputInclusionReceipt, Phase1InputRegistration,
    RoundParams, MAX_ANTIDOS_TICKETS_PER_INPUT,
};

/// Canonical Bark-Shield Wire framing magic (`"BSHW"`).
pub const WIRE_MAGIC: [u8; 4] = *b"BSHW";
/// Canonical Bark-Shield Wire format version (`1`).
pub const WIRE_VERSION: u8 = 1;
/// Hard ceiling on decoded vector element counts to prevent allocation DoS.
pub const MAX_WIRE_VEC_LEN: usize =
    ark_shield_verified_core::wire_framing::MAX_WIRE_VEC_LEN as usize;
/// Hard ceiling on total canonical wire message length (`1 MiB`).
pub const MAX_WIRE_BYTES: usize =
    ark_shield_verified_core::wire_framing::MAX_WIRE_BYTES as usize;

/// 1-byte mode tag for `NewCredOutputProof`: 51-bit AOS 2-branch ring range proof.
pub const RANGE_MODE_AOS51: u8 = 0x01;
/// 1-byte mode tag for `NewCredOutputProof`: 64-slot / exact 51-bit IPA Bulletproof.
pub const RANGE_MODE_BULLETPROOF51: u8 = 0x02;
/// 1-byte mode tag for `NewCredOutputProof`: range proof hoisted to `ValueReissueProof::agg_bulletproof`.
pub const RANGE_MODE_AGGREGATED_EXTERNAL: u8 = 0x03;

/// Canonical 1-byte tags for `RoundParams::signer_scheme`.
pub const SIGNER_SCHEME_BIP340: u8 = 1;
pub const SIGNER_SCHEME_P521: u8 = 2;
pub const SIGNER_SCHEME_SHRINCS: u8 = 3;

/// Convert a `ReceiptSigner::scheme_id()` string to its canonical 1-byte wire tag.
pub fn signer_scheme_to_tag(scheme: &str) -> Result<u8, &'static str> {
    match scheme {
        "BIP340-secp256k1" => Ok(SIGNER_SCHEME_BIP340),
        "NIST-P521" => Ok(SIGNER_SCHEME_P521),
        "SHRINCS-SHA256-WOTS+C" => Ok(SIGNER_SCHEME_SHRINCS),
        _ => Err("unknown signer_scheme identifier"),
    }
}

/// Convert a canonical 1-byte wire tag back into its static `ReceiptSigner::scheme_id()`.
pub fn signer_scheme_from_tag(tag: u8) -> Result<&'static str, &'static str> {
    match tag {
        SIGNER_SCHEME_BIP340 => Ok("BIP340-secp256k1"),
        SIGNER_SCHEME_P521 => Ok("NIST-P521"),
        SIGNER_SCHEME_SHRINCS => Ok("SHRINCS-SHA256-WOTS+C"),
        _ => Err("unknown signer_scheme wire tag"),
    }
}

/// Canonical big-endian wire serializer.
#[derive(Clone, Debug, Default)]
pub struct WireWriter {
    buf: Vec<u8>,
}

impl WireWriter {
    pub fn new() -> Self {
        Self { buf: Vec::new() }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
        }
    }

    /// Create a writer pre-populated with the `WIRE_MAGIC || WIRE_VERSION` framing header.
    pub fn new_framed() -> Self {
        let mut w = Self::with_capacity(64);
        w.write_fixed(&WIRE_MAGIC);
        w.write_u8(WIRE_VERSION);
        w
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.buf
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.buf
    }

    pub fn len(&self) -> usize {
        self.buf.len()
    }

    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    pub fn write_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub fn write_bool(&mut self, v: bool) {
        self.buf.push(u8::from(v));
    }

    pub fn write_u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_be_bytes());
    }

    pub fn write_u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_be_bytes());
    }

    pub fn write_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_be_bytes());
    }

    pub fn write_fixed<const N: usize>(&mut self, bytes: &[u8; N]) {
        self.buf.extend_from_slice(bytes);
    }

    pub fn write_raw_slice(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    pub fn write_vec_len(&mut self, len: usize) {
        let len_u32 = u32::try_from(len).unwrap_or(u32::MAX);
        self.write_u32(len_u32);
    }

    pub fn write_bytes(&mut self, bytes: &[u8]) {
        self.write_vec_len(bytes.len());
        self.buf.extend_from_slice(bytes);
    }

    pub fn write_string(&mut self, s: &str) {
        self.write_bytes(s.as_bytes());
    }

    pub fn write_point<G: PrimeGroup>(&mut self, p: G::Point) {
        let enc = p.to_compressed_vec();
        debug_assert_eq!(enc.len(), G::Point::COMPRESSED_LEN);
        self.buf.extend_from_slice(&enc);
    }

    pub fn write_secp_point(&mut self, p: Point) {
        self.buf.extend_from_slice(&p.to_compressed_bytes());
    }

    pub fn write_scalar<G: PrimeGroup>(&mut self, s: G::Scalar) {
        let enc = s.to_be_bytes_vec();
        debug_assert_eq!(enc.len(), G::Scalar::BYTE_LEN);
        self.buf.extend_from_slice(&enc);
    }

    pub fn write_secp_scalar(&mut self, s: Scalar) {
        self.buf.extend_from_slice(&s.to_be_bytes());
    }

    pub fn write_opt_scalar<G: PrimeGroup>(&mut self, opt: Option<G::Scalar>) {
        match opt {
            None => self.write_u8(0),
            Some(s) => {
                self.write_u8(1);
                self.write_scalar::<G>(s);
            }
        }
    }
}

/// Strict bounds-checked zero-panic binary wire reader.
#[derive(Clone, Copy, Debug)]
pub struct WireReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    /// Construct a raw reader enforcing `bytes.len() <= MAX_WIRE_BYTES`.
    pub fn new(bytes: &'a [u8]) -> Result<Self, &'static str> {
        if bytes.len() > MAX_WIRE_BYTES {
            return Err("wire payload exceeds MAX_WIRE_BYTES");
        }
        Ok(Self { buf: bytes, pos: 0 })
    }

    /// Construct a framed reader verifying `WIRE_MAGIC` (`b"BSHW"`) and `WIRE_VERSION` (`1`)
    /// via `ark_shield_verified_core::wire_framing::check_bshw_header`.
    pub fn new_framed(bytes: &'a [u8]) -> Result<Self, &'static str> {
        let pos = ark_shield_verified_core::wire_framing::check_bshw_header(bytes)?;
        Ok(Self { buf: bytes, pos })
    }

    pub fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    /// Reject any unconsumed trailing bytes.
    pub fn ensure_eof(&self) -> Result<(), &'static str> {
        if self.pos != self.buf.len() {
            return Err("trailing bytes after canonical wire payload");
        }
        Ok(())
    }

    pub fn read_slice(&mut self, len: usize) -> Result<&'a [u8], &'static str> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or("wire offset overflow")?;
        if end > self.buf.len() {
            return Err("unexpected EOF in wire payload");
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    pub fn read_fixed<const N: usize>(&mut self) -> Result<[u8; N], &'static str> {
        let slice = self.read_slice(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        Ok(out)
    }

    pub fn read_u8(&mut self) -> Result<u8, &'static str> {
        let b = self.read_fixed::<1>()?;
        Ok(b[0])
    }

    pub fn read_bool(&mut self) -> Result<bool, &'static str> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("non-canonical boolean byte"),
        }
    }

    pub fn read_u16(&mut self) -> Result<u16, &'static str> {
        Ok(u16::from_be_bytes(self.read_fixed::<2>()?))
    }

    pub fn read_u32(&mut self) -> Result<u32, &'static str> {
        Ok(u32::from_be_bytes(self.read_fixed::<4>()?))
    }

    pub fn read_u64(&mut self) -> Result<u64, &'static str> {
        Ok(u64::from_be_bytes(self.read_fixed::<8>()?))
    }

    /// Read a length prefix bounded by `MAX_WIRE_VEC_LEN`.
    pub fn read_vec_len(&mut self) -> Result<usize, &'static str> {
        self.read_vec_len_max(MAX_WIRE_VEC_LEN)
    }

    /// Read a length prefix bounded by `min(max_len, MAX_WIRE_VEC_LEN)` and remaining bytes
    /// via `ark_shield_verified_core::wire_framing::checked_vec_len`.
    pub fn read_vec_len_max(&mut self, max_len: usize) -> Result<usize, &'static str> {
        let count = self.read_u32()?;
        let len = ark_shield_verified_core::wire_framing::checked_vec_len(
            count,
            1,
            self.remaining() as u64,
        )?;
        let cap = max_len.min(MAX_WIRE_VEC_LEN);
        if len > cap {
            return Err("wire vector length exceeds maximum bound");
        }
        Ok(len)
    }

    /// Read length-prefixed byte vector bounded by `MAX_WIRE_BYTES` and remaining input length.
    pub fn read_bytes(&mut self) -> Result<Vec<u8>, &'static str> {
        self.read_bytes_max(MAX_WIRE_BYTES)
    }

    /// Read length-prefixed byte vector bounded by `min(max_len, MAX_WIRE_BYTES)` and remaining bytes.
    pub fn read_bytes_max(&mut self, max_len: usize) -> Result<Vec<u8>, &'static str> {
        let len = self.read_u32()? as usize;
        let cap = max_len.min(MAX_WIRE_BYTES);
        if len > cap {
            return Err("wire byte slice length exceeds maximum bound");
        }
        if len > self.remaining() {
            return Err("truncated wire byte slice");
        }
        Ok(self.read_slice(len)?.to_vec())
    }

    pub fn read_string(&mut self) -> Result<String, &'static str> {
        let bytes = self.read_bytes_max(MAX_WIRE_VEC_LEN)?;
        String::from_utf8(bytes).map_err(|_| "invalid UTF-8 string in wire payload")
    }

    /// Decode a compressed curve point and strictly REJECT the identity point (`O`).
    pub fn read_point_nonzero<G: PrimeGroup>(&mut self) -> Result<G::Point, &'static str> {
        let raw = self.read_slice(G::Point::COMPRESSED_LEN)?;
        let p = G::Point::from_compressed_slice(raw)
            .ok_or("invalid compressed curve point encoding")?;
        if p.is_identity() {
            return Err("identity point rejected in non-identity wire slot");
        }
        Ok(p)
    }

    /// Decode a compressed `secp256k1` curve point and strictly REJECT the identity point (`O`).
    pub fn read_secp_point_nonzero(&mut self) -> Result<Point, &'static str> {
        let raw = self.read_fixed::<33>()?;
        let p = Point::from_compressed_bytes(&raw)
            .ok_or("invalid compressed secp256k1 point encoding")?;
        if p.is_identity() {
            return Err("identity secp256k1 point rejected in non-identity wire slot");
        }
        Ok(p)
    }

    /// Decode a canonical prime-group scalar (`0 <= s < q`).
    pub fn read_scalar<G: PrimeGroup>(&mut self) -> Result<G::Scalar, &'static str> {
        let raw = self.read_slice(G::Scalar::BYTE_LEN)?;
        G::Scalar::from_be_bytes_strict_slice(raw).ok_or("non-canonical scalar (>= group order)")
    }

    /// Decode a canonical `secp256k1` scalar (`0 <= s < n`).
    pub fn read_secp_scalar(&mut self) -> Result<Scalar, &'static str> {
        let raw = self.read_fixed::<32>()?;
        Scalar::from_be_bytes_strict(&raw).ok_or("non-canonical secp256k1 scalar (>= n)")
    }

    /// Decode an optional canonical scalar (`0x00 = None`, `0x01 + scalar = Some`).
    pub fn read_opt_scalar<G: PrimeGroup>(&mut self) -> Result<Option<G::Scalar>, &'static str> {
        match self.read_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.read_scalar::<G>()?)),
            _ => Err("invalid optional scalar tag"),
        }
    }
}

/// Trait for strict canonical versioned binary serialization (`BSHW` v1).
pub trait CanonicalWire: Sized {
    /// Encode unframed object body into `w` (used for nested composition).
    fn encode_body(&self, w: &mut WireWriter);

    /// Decode unframed object body from `r` (used for nested composition).
    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str>;

    /// Encode a complete framed `BSHW` v1 wire payload.
    fn to_wire_bytes(&self) -> Vec<u8> {
        let mut w = WireWriter::new_framed();
        self.encode_body(&mut w);
        w.into_bytes()
    }

    /// Decode and strictly validate a complete framed `BSHW` v1 wire payload (rejects trailing bytes).
    fn from_wire_bytes(bytes: &[u8]) -> Result<Self, &'static str> {
        let mut r = WireReader::new_framed(bytes)?;
        let val = Self::decode_body(&mut r)?;
        r.ensure_eof()?;
        Ok(val)
    }
}

/// Convenience helper: encode any [`CanonicalWire`] value into framed `BSHW` v1 bytes.
pub fn encode_wire<T: CanonicalWire>(value: &T) -> Vec<u8> {
    value.to_wire_bytes()
}

/// Convenience helper: decode any [`CanonicalWire`] value from framed `BSHW` v1 bytes.
pub fn decode_wire<T: CanonicalWire>(bytes: &[u8]) -> Result<T, &'static str> {
    T::from_wire_bytes(bytes)
}

// ============================================================================
// Primitive / Helper Codecs (Parity, LockMode, OutPoint, Schnorr Signature)
// ============================================================================

impl CanonicalWire for Parity {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u8(match self {
            Parity::Even => 0,
            Parity::Odd => 1,
        });
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        match r.read_u8()? {
            0 => Ok(Parity::Even),
            1 => Ok(Parity::Odd),
            _ => Err("invalid Parity tag"),
        }
    }
}

impl CanonicalWire for LockMode {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u8(match self {
            LockMode::PtlcAdaptor => 1,
            LockMode::PureHashHtlc => 2,
        });
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        match r.read_u8()? {
            1 => Ok(LockMode::PtlcAdaptor),
            2 => Ok(LockMode::PureHashHtlc),
            _ => Err("invalid LockMode tag"),
        }
    }
}

impl CanonicalWire for RangeProofMode {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u8(match self {
            RangeProofMode::Aos51 => 1,
            RangeProofMode::Bulletproof51 => 2,
            RangeProofMode::AggregatedBulletproof51 => 3,
        });
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        match r.read_u8()? {
            1 => Ok(RangeProofMode::Aos51),
            2 => Ok(RangeProofMode::Bulletproof51),
            3 => Ok(RangeProofMode::AggregatedBulletproof51),
            _ => Err("invalid RangeProofMode tag"),
        }
    }
}

fn write_outpoint(w: &mut WireWriter, op: &OutPoint) {
    w.write_fixed(&op.txid.to_byte_array());
    w.write_u32(op.vout);
}

fn read_outpoint(r: &mut WireReader<'_>) -> Result<OutPoint, &'static str> {
    let txid_bytes = r.read_fixed::<32>()?;
    let vout = r.read_u32()?;
    Ok(OutPoint::new(Txid::from_byte_array(txid_bytes), vout))
}

fn write_bip340_sig(w: &mut WireWriter, sig: &schnorr::Signature) {
    w.write_raw_slice(sig.as_ref());
}

fn read_bip340_sig(r: &mut WireReader<'_>) -> Result<schnorr::Signature, &'static str> {
    let raw = r.read_fixed::<64>()?;
    let r_x: [u8; 32] = raw[0..32].try_into().map_err(|_| "bad sig slice")?;
    let s_b: [u8; 32] = raw[32..64].try_into().map_err(|_| "bad sig slice")?;
    if Point::lift_x_even(&r_x).is_none() {
        return Err("non-canonical BIP-340 signature R_x");
    }
    if Scalar::from_be_bytes_strict(&s_b).is_none() {
        return Err("non-canonical BIP-340 signature scalar s");
    }
    schnorr::Signature::from_slice(&raw).map_err(|_| "invalid BIP-340 schnorr signature")
}

// ============================================================================
// CMZ14 KVAC & Range Proof Codecs (Generic over `G: PrimeGroup`)
// ============================================================================

impl<G: PrimeGroup> CanonicalWire for IssuerPublicParams<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_point::<G>(self.c_x0);
        w.write_point::<G>(self.x1_pub);
        w.write_point::<G>(self.x2_pub);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            c_x0: r.read_point_nonzero::<G>()?,
            x1_pub: r.read_point_nonzero::<G>()?,
            x2_pub: r.read_point_nonzero::<G>()?,
        })
    }
}

impl<G: PrimeGroup> CanonicalWire for ElGamalCt<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_point::<G>(self.c1);
        w.write_point::<G>(self.c2);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            c1: r.read_point_nonzero::<G>()?,
            c2: r.read_point_nonzero::<G>()?,
        })
    }
}

impl<G: PrimeGroup> CanonicalWire for BlindIssueRequest<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_point::<G>(self.user_pk);
        self.ct1.encode_body(w);
        self.ct2.encode_body(w);
        w.write_opt_scalar::<G>(self.revealed_m1);
        w.write_scalar::<G>(self.challenge);
        w.write_scalar::<G>(self.resp_k);
        w.write_scalar::<G>(self.resp_m1);
        w.write_scalar::<G>(self.resp_m2);
        w.write_scalar::<G>(self.resp_r1);
        w.write_scalar::<G>(self.resp_r2);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            user_pk: r.read_point_nonzero::<G>()?,
            ct1: ElGamalCt::<G>::decode_body(r)?,
            ct2: ElGamalCt::<G>::decode_body(r)?,
            revealed_m1: r.read_opt_scalar::<G>()?,
            challenge: r.read_scalar::<G>()?,
            resp_k: r.read_scalar::<G>()?,
            resp_m1: r.read_scalar::<G>()?,
            resp_m2: r.read_scalar::<G>()?,
            resp_r1: r.read_scalar::<G>()?,
            resp_r2: r.read_scalar::<G>()?,
        })
    }
}

impl<G: PrimeGroup> CanonicalWire for BlindIssueResponse<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_point::<G>(self.u);
        w.write_point::<G>(self.e1_tilde);
        w.write_point::<G>(self.e2_tilde);
        w.write_point::<G>(self.p_cx0);
        w.write_point::<G>(self.p_x1);
        w.write_point::<G>(self.p_x2);
        w.write_scalar::<G>(self.chal);
        w.write_scalar::<G>(self.s_b);
        w.write_scalar::<G>(self.s_bx0);
        w.write_scalar::<G>(self.s_bx1);
        w.write_scalar::<G>(self.s_bx2);
        w.write_scalar::<G>(self.s_bx0_blind);
        w.write_scalar::<G>(self.s_r_iss);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            u: r.read_point_nonzero::<G>()?,
            e1_tilde: r.read_point_nonzero::<G>()?,
            e2_tilde: r.read_point_nonzero::<G>()?,
            p_cx0: r.read_point_nonzero::<G>()?,
            p_x1: r.read_point_nonzero::<G>()?,
            p_x2: r.read_point_nonzero::<G>()?,
            chal: r.read_scalar::<G>()?,
            s_b: r.read_scalar::<G>()?,
            s_bx0: r.read_scalar::<G>()?,
            s_bx1: r.read_scalar::<G>()?,
            s_bx2: r.read_scalar::<G>()?,
            s_bx0_blind: r.read_scalar::<G>()?,
            s_r_iss: r.read_scalar::<G>()?,
        })
    }
}

impl<G: PrimeGroup> CanonicalWire for ShowPresentation<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_point::<G>(self.u_bar);
        w.write_point::<G>(self.c_m1);
        w.write_point::<G>(self.c_m2);
        w.write_point::<G>(self.c_u_prime);
        w.write_point::<G>(self.nullifier);
        w.write_point::<G>(self.pedersen_val);
        w.write_opt_scalar::<G>(self.revealed_m1);
        w.write_scalar::<G>(self.chal);
        w.write_scalar::<G>(self.s_m1);
        w.write_scalar::<G>(self.s_m2);
        w.write_scalar::<G>(self.s_z1);
        w.write_scalar::<G>(self.s_z2);
        w.write_scalar::<G>(self.s_r);
        w.write_scalar::<G>(self.s_rho);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            u_bar: r.read_point_nonzero::<G>()?,
            c_m1: r.read_point_nonzero::<G>()?,
            c_m2: r.read_point_nonzero::<G>()?,
            c_u_prime: r.read_point_nonzero::<G>()?,
            nullifier: r.read_point_nonzero::<G>()?,
            pedersen_val: r.read_point_nonzero::<G>()?,
            revealed_m1: r.read_opt_scalar::<G>()?,
            chal: r.read_scalar::<G>()?,
            s_m1: r.read_scalar::<G>()?,
            s_m2: r.read_scalar::<G>()?,
            s_z1: r.read_scalar::<G>()?,
            s_z2: r.read_scalar::<G>()?,
            s_r: r.read_scalar::<G>()?,
            s_rho: r.read_scalar::<G>()?,
        })
    }
}

impl<G: PrimeGroup> CanonicalWire for RangeProof51<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_vec_len(self.bits.len());
        for bp in &self.bits {
            w.write_point::<G>(bp.c_bit);
            w.write_scalar::<G>(bp.e0);
            w.write_scalar::<G>(bp.s0);
            w.write_scalar::<G>(bp.s1);
        }
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let len = r.read_vec_len_max(VALUE_BITS)?;
        if len != VALUE_BITS {
            return Err("RangeProof51 must contain exactly 51 bit proofs");
        }
        let mut bits = Vec::with_capacity(VALUE_BITS);
        for _ in 0..VALUE_BITS {
            bits.push(BitOrProof {
                c_bit: r.read_point_nonzero::<G>()?,
                e0: r.read_scalar::<G>()?,
                s0: r.read_scalar::<G>()?,
                s1: r.read_scalar::<G>()?,
            });
        }
        Ok(Self { bits })
    }
}

impl<G: PrimeGroup> CanonicalWire for BulletproofRange51<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_raw_slice(&self.to_bytes());
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let raw = r.read_slice(Self::WIRE_BYTES)?;
        Self::from_bytes(raw)
    }
}

impl<G: PrimeGroup> CanonicalWire for AggregatedBulletproof51<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_bytes(&self.to_bytes());
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let raw = r.read_bytes_max(Self::MAX_WIRE_BYTES)?;
        Self::from_bytes(&raw)
    }
}

impl<G: PrimeGroup> CanonicalWire for NewCredOutputProof<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        self.issue_req.encode_body(w);
        w.write_point::<G>(self.pedersen_out);
        match (&self.bulletproof, self.range_proof.bits.is_empty()) {
            (Some(bp), true) => {
                w.write_u8(RANGE_MODE_BULLETPROOF51);
                bp.encode_body(w);
            }
            (None, false) => {
                w.write_u8(RANGE_MODE_AOS51);
                self.range_proof.encode_body(w);
            }
            (None, true) => {
                w.write_u8(RANGE_MODE_AGGREGATED_EXTERNAL);
            }
            (Some(_), false) => {
                // Ambiguous dual range proof: emit reserved invalid tag so decode strictly rejects.
                w.write_u8(0xFF);
            }
        }
        w.write_scalar::<G>(self.eq_chal);
        w.write_scalar::<G>(self.eq_s_m1);
        w.write_scalar::<G>(self.eq_s_r1);
        w.write_scalar::<G>(self.eq_s_rho);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let issue_req = BlindIssueRequest::<G>::decode_body(r)?;
        let pedersen_out = r.read_point_nonzero::<G>()?;
        let mode = r.read_u8()?;
        let (range_proof, bulletproof) = match mode {
            RANGE_MODE_AOS51 => (RangeProof51::<G>::decode_body(r)?, None),
            RANGE_MODE_BULLETPROOF51 => (
                RangeProof51 { bits: Vec::new() },
                Some(BulletproofRange51::<G>::decode_body(r)?),
            ),
            RANGE_MODE_AGGREGATED_EXTERNAL => (RangeProof51 { bits: Vec::new() }, None),
            _ => return Err("invalid NewCredOutputProof range-proof mode tag"),
        };
        Ok(Self {
            issue_req,
            pedersen_out,
            range_proof,
            bulletproof,
            eq_chal: r.read_scalar::<G>()?,
            eq_s_m1: r.read_scalar::<G>()?,
            eq_s_r1: r.read_scalar::<G>()?,
            eq_s_rho: r.read_scalar::<G>()?,
        })
    }
}

impl<G: PrimeGroup> CanonicalWire for ValueReissueProof<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_vec_len(self.inputs.len());
        for inp in &self.inputs {
            inp.encode_body(w);
        }
        w.write_vec_len(self.outputs.len());
        for out in &self.outputs {
            out.encode_body(w);
        }
        match &self.agg_bulletproof {
            None => w.write_u8(0),
            Some(agg) => {
                w.write_u8(1);
                agg.encode_body(w);
            }
        }
        w.write_u64(self.public_out_sats);
        w.write_u64(self.fee_sats);
        w.write_scalar::<G>(self.bal_chal);
        w.write_scalar::<G>(self.bal_s_rho);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let n_in = r.read_vec_len_max(MAX_KVAC_REISSUE_ITEMS)?;
        if n_in == 0 {
            return Err("ValueReissueProof must contain at least 1 input");
        }
        let mut inputs = Vec::with_capacity(n_in);
        for _ in 0..n_in {
            inputs.push(ShowPresentation::<G>::decode_body(r)?);
        }
        let n_out = r.read_vec_len_max(MAX_KVAC_REISSUE_ITEMS)?;
        let mut outputs = Vec::with_capacity(n_out);
        for _ in 0..n_out {
            outputs.push(NewCredOutputProof::<G>::decode_body(r)?);
        }
        let agg_bulletproof = match r.read_u8()? {
            0 => None,
            1 => Some(AggregatedBulletproof51::<G>::decode_body(r)?),
            _ => return Err("invalid ValueReissueProof agg_bulletproof presence tag"),
        };
        let proof = Self {
            inputs,
            outputs,
            agg_bulletproof,
            public_out_sats: r.read_u64()?,
            fee_sats: r.read_u64()?,
            bal_chal: r.read_scalar::<G>()?,
            bal_s_rho: r.read_scalar::<G>()?,
        };
        // Enforce strict single-mode exclusivity on wire decode!
        proof.detected_range_proof_mode()?;
        if let Some(agg) = &proof.agg_bulletproof {
            if proof.outputs.is_empty()
                || proof.outputs.len() > 4
                || agg.m != proof.outputs.len().next_power_of_two()
            {
                return Err("agg_bulletproof multiplicity mismatch against output count");
            }
        }
        Ok(proof)
    }
}

impl<G: PrimeGroup> CanonicalWire for AntiDosPresentation<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u64(self.epoch_expiry);
        w.write_fixed(&self.payment_hash);
        self.show.encode_body(w);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            epoch_expiry: r.read_u64()?,
            payment_hash: r.read_fixed::<32>()?,
            show: ShowPresentation::<G>::decode_body(r)?,
        })
    }
}

// ============================================================================
// WS-Ark Round, Receipt, Registration & Fraud Proof Codecs
// ============================================================================

impl<G: PrimeGroup> CanonicalWire for RoundParams<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u64(self.round_id);
        w.write_u32(self.attempt_seq);
        w.write_u64(self.epoch);
        w.write_u64(self.antidos_epoch);
        w.write_u64(self.fee_per_input_sat);
        w.write_u64(self.ppm_per_1000_blocks);
        w.write_u32(self.expiry_height);
        w.write_u16(self.vtxo_exit_delta);
        w.write_u8(self.wakeup_prefix_bits);
        w.write_u64(self.min_anon_set as u64);
        self.lock_mode.encode_body(w);
        self.range_proof_mode.encode_body(w);
        self.kvac_params.encode_body(w);
        self.antidos_kvac_params.encode_body(w);
        w.write_u8(signer_scheme_to_tag(self.signer_scheme).unwrap_or(0));
        w.write_bytes(&self.asp_receipt_pk);
        w.write_bytes(&self.asp_sig);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let round_id = r.read_u64()?;
        let attempt_seq = r.read_u32()?;
        let epoch = r.read_u64()?;
        let antidos_epoch = r.read_u64()?;
        let fee_per_input_sat = r.read_u64()?;
        let ppm_per_1000_blocks = r.read_u64()?;
        let expiry_height = r.read_u32()?;
        let vtxo_exit_delta = r.read_u16()?;
        if vtxo_exit_delta == 0 {
            return Err("RoundParams vtxo_exit_delta must be non-zero");
        }
        let wakeup_prefix_bits = r.read_u8()?;
        if !matches!(wakeup_prefix_bits, 6 | 8 | 10 | 12) {
            return Err("RoundParams wakeup_prefix_bits must be one of {6, 8, 10, 12}");
        }
        let min_anon_set_u64 = r.read_u64()?;
        if min_anon_set_u64 > MAX_ROUND_ITEMS as u64 {
            return Err("RoundParams min_anon_set exceeds MAX_ROUND_ITEMS");
        }
        let lock_mode = LockMode::decode_body(r)?;
        let range_proof_mode = RangeProofMode::decode_body(r)?;
        let kvac_params = IssuerPublicParams::<G>::decode_body(r)?;
        let antidos_kvac_params = IssuerPublicParams::<G>::decode_body(r)?;
        let signer_scheme = signer_scheme_from_tag(r.read_u8()?)?;
        let asp_receipt_pk = r.read_bytes_max(MAX_WIRE_VEC_LEN)?;
        if asp_receipt_pk.is_empty() {
            return Err("RoundParams asp_receipt_pk cannot be empty");
        }
        let asp_sig = r.read_bytes_max(MAX_WIRE_VEC_LEN)?;
        Ok(Self {
            round_id,
            attempt_seq,
            epoch,
            antidos_epoch,
            fee_per_input_sat,
            ppm_per_1000_blocks,
            expiry_height,
            vtxo_exit_delta,
            wakeup_prefix_bits,
            min_anon_set: min_anon_set_u64 as usize,
            lock_mode,
            range_proof_mode,
            kvac_params,
            antidos_kvac_params,
            signer_scheme,
            asp_receipt_pk,
            asp_sig,
        })
    }
}

impl<G: PrimeGroup> CanonicalWire for Phase1InputRegistration<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_fixed(&self.vtxo_id);
        write_outpoint(w, &self.prev_outpoint);
        w.write_u64(self.amount_sat);
        w.write_u16(self.input_exit_delta);
        w.write_u32(self.remaining_blocks);
        w.write_secp_point(self.owner_pk);
        w.write_secp_point(self.cosigner_pk);
        write_bip340_sig(w, &self.ownership_sig);
        self.value_cred_req.encode_body(w);
        w.write_vec_len(self.anti_dos_reqs.len());
        for req in &self.anti_dos_reqs {
            req.encode_body(w);
        }
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let vtxo_id = r.read_fixed::<32>()?;
        let prev_outpoint = read_outpoint(r)?;
        let amount_sat = r.read_u64()?;
        let input_exit_delta = r.read_u16()?;
        if input_exit_delta == 0 {
            return Err("Phase1InputRegistration input_exit_delta must be non-zero");
        }
        let remaining_blocks = r.read_u32()?;
        let owner_pk = r.read_secp_point_nonzero()?;
        let cosigner_pk = r.read_secp_point_nonzero()?;
        let ownership_sig = read_bip340_sig(r)?;
        let value_cred_req = BlindIssueRequest::<G>::decode_body(r)?;
        let n_ad = r.read_vec_len()?;
        if n_ad > MAX_ANTIDOS_TICKETS_PER_INPUT {
            return Err("wire: anti_dos_reqs exceeds MAX_ANTIDOS_TICKETS_PER_INPUT");
        }
        let mut anti_dos_reqs = Vec::with_capacity(n_ad);
        for _ in 0..n_ad {
            anti_dos_reqs.push(BlindIssueRequest::<G>::decode_body(r)?);
        }
        Ok(Self {
            vtxo_id,
            prev_outpoint,
            amount_sat,
            input_exit_delta,
            remaining_blocks,
            owner_pk,
            cosigner_pk,
            ownership_sig,
            value_cred_req,
            anti_dos_reqs,
        })
    }
}

impl CanonicalWire for AnonOutputSpec {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_secp_point(self.output_pubkey);
        w.write_u64(self.amount_sat);
        w.write_secp_point(self.ephemeral_pk);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            output_pubkey: r.read_secp_point_nonzero()?,
            amount_sat: r.read_u64()?,
            ephemeral_pk: r.read_secp_point_nonzero()?,
        })
    }
}

impl CanonicalWire for OutputInclusionReceipt {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u64(self.round_id);
        w.write_u32(self.attempt_seq);
        self.output.encode_body(w);
        w.write_bytes(&self.idempotency_nf);
        w.write_bytes(&self.asp_sig);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let round_id = r.read_u64()?;
        let attempt_seq = r.read_u32()?;
        let output = AnonOutputSpec::decode_body(r)?;
        let idempotency_nf = r.read_bytes_max(128)?;
        if idempotency_nf.is_empty() {
            return Err("OutputInclusionReceipt idempotency_nf cannot be empty");
        }
        let asp_sig = r.read_bytes_max(MAX_WIRE_VEC_LEN)?;
        Ok(Self {
            round_id,
            attempt_seq,
            output,
            idempotency_nf,
            asp_sig,
        })
    }
}

impl CanonicalWire for EquivocationFraudProof {
    fn encode_body(&self, w: &mut WireWriter) {
        self.receipt.encode_body(w);
        w.write_u64(self.proposal_round_id);
        w.write_u32(self.proposal_attempt_seq);
        w.write_fixed(&self.proposal_tx_round_txid.to_byte_array());
        w.write_fixed(&self.proposal_vtxo_tree_root_txid.to_byte_array());
        w.write_vec_len(self.proposal_outputs.len());
        for out in &self.proposal_outputs {
            out.encode_body(w);
        }
        w.write_bytes(&self.proposal_asp_sig);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let receipt = OutputInclusionReceipt::decode_body(r)?;
        let proposal_round_id = r.read_u64()?;
        let proposal_attempt_seq = r.read_u32()?;
        let proposal_tx_round_txid = Txid::from_byte_array(r.read_fixed::<32>()?);
        let proposal_vtxo_tree_root_txid = Txid::from_byte_array(r.read_fixed::<32>()?);
        let n_out = r.read_vec_len()?;
        let mut proposal_outputs = Vec::with_capacity(n_out.min(256));
        for _ in 0..n_out {
            proposal_outputs.push(AnonOutputSpec::decode_body(r)?);
        }
        let proposal_asp_sig = r.read_bytes_max(MAX_WIRE_VEC_LEN)?;
        Ok(Self {
            receipt,
            proposal_round_id,
            proposal_attempt_seq,
            proposal_tx_round_txid,
            proposal_vtxo_tree_root_txid,
            proposal_outputs,
            proposal_asp_sig,
        })
    }
}

// ============================================================================
// MuSig2, PTLC Taproot Policy & Adaptor Pre-Signature Codecs
// ============================================================================

impl CanonicalWire for MuSig2PubNonce {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_secp_point(self.r1);
        w.write_secp_point(self.r2);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let nonce = Self {
            r1: r.read_secp_point_nonzero()?,
            r2: r.read_secp_point_nonzero()?,
        };
        nonce.validate()?;
        Ok(nonce)
    }
}

impl CanonicalWire for MuSig2AggNonce {
    fn encode_body(&self, w: &mut WireWriter) {
        let (r1_b, r2_b) = self.to_compressed_pair();
        w.write_fixed(&r1_b);
        w.write_fixed(&r2_b);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let r1_b = r.read_fixed::<33>()?;
        let r2_b = r.read_fixed::<33>()?;
        let r1 = Point::from_compressed_bytes(&r1_b)
            .ok_or("invalid compressed secp256k1 point in MuSig2AggNonce.r1")?;
        let r2 = Point::from_compressed_bytes(&r2_b)
            .ok_or("invalid compressed secp256k1 point in MuSig2AggNonce.r2")?;
        Ok(Self { r1, r2 })
    }
}

impl CanonicalWire for PtlcVtxoPolicy {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_secp_point(self.alice_pk);
        w.write_secp_point(self.gateway_pk);
        w.write_secp_point(self.server_pk);
        w.write_u32(self.expiry_height);
        w.write_u16(self.exit_delta);
        w.write_u16(self.claim_exit_delta);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let policy = Self {
            alice_pk: r.read_secp_point_nonzero()?,
            gateway_pk: r.read_secp_point_nonzero()?,
            server_pk: r.read_secp_point_nonzero()?,
            expiry_height: r.read_u32()?,
            exit_delta: r.read_u16()?,
            claim_exit_delta: r.read_u16()?,
        };
        policy.validate()?;
        Ok(policy)
    }
}

impl CanonicalWire for AdaptorPreSig {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_secp_point(self.r_prime);
        w.write_secp_scalar(self.s_tilde);
        self.parity.encode_body(w);
        w.write_fixed(&self.r_x);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let r_prime = r.read_secp_point_nonzero()?;
        let s_tilde = r.read_secp_scalar()?;
        let parity = Parity::decode_body(r)?;
        let r_x = r.read_fixed::<32>()?;
        if Point::lift_x_even(&r_x).is_none() {
            return Err("invalid AdaptorPreSig x-only coordinate r_x");
        }
        Ok(Self {
            r_prime,
            s_tilde,
            parity,
            r_x,
        })
    }
}

impl<G: PrimeGroup> CanonicalWire for GenericAdaptorPreSig<G> {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_point::<G>(self.r_prime);
        w.write_scalar::<G>(self.s_tilde);
        self.parity.encode_body(w);
        w.write_bytes(&self.r_x);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let r_prime = r.read_point_nonzero::<G>()?;
        let s_tilde = r.read_scalar::<G>()?;
        let parity = Parity::decode_body(r)?;
        let expected_x_len = G::Point::COMPRESSED_LEN.saturating_sub(1);
        let r_x = r.read_bytes_max(expected_x_len)?;
        if r_x.len() != expected_x_len {
            return Err("GenericAdaptorPreSig r_x has wrong byte length for group");
        }
        Ok(Self {
            r_prime,
            s_tilde,
            parity,
            r_x,
        })
    }
}

// ============================================================================
// Post-Quantum WHIR-STARK Voucher Statement & Spend Proof Codecs
// ============================================================================

#[cfg(feature = "pq-research")]
impl CanonicalWire for PqVoucherStarkStatement {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_fixed(&self.merkle_root);
        w.write_vec_len(self.nullifiers.len());
        for nf in &self.nullifiers {
            w.write_fixed(nf);
        }
        w.write_u64(self.public_out_sat);
        w.write_u64(self.fee_sat);
        w.write_vec_len(self.change_leaf_commits.len());
        for cm in &self.change_leaf_commits {
            w.write_fixed(cm);
        }
        w.write_fixed(&self.context_digest);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let merkle_root = r.read_fixed::<32>()?;
        let n_nf = r.read_vec_len()?;
        let mut nullifiers = Vec::with_capacity(n_nf.min(64));
        for _ in 0..n_nf {
            nullifiers.push(r.read_fixed::<32>()?);
        }
        let public_out_sat = r.read_u64()?;
        let fee_sat = r.read_u64()?;
        let n_chg = r.read_vec_len()?;
        let mut change_leaf_commits = Vec::with_capacity(n_chg.min(64));
        for _ in 0..n_chg {
            change_leaf_commits.push(r.read_fixed::<32>()?);
        }
        let context_digest = r.read_fixed::<32>()?;
        Ok(Self {
            merkle_root,
            nullifiers,
            public_out_sat,
            fee_sat,
            change_leaf_commits,
            context_digest,
        })
    }
}

#[cfg(feature = "pq-research")]
impl CanonicalWire for PqVoucherSpendProof {
    fn encode_body(&self, w: &mut WireWriter) {
        self.stmt.encode_body(w);
        w.write_bytes(&self.stark_proof_bytes);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            stmt: PqVoucherStarkStatement::decode_body(r)?,
            stark_proof_bytes: r.read_bytes()?,
        })
    }
}

#[cfg(feature = "pq-research")]
impl CanonicalWire for PqAntiDosSpendProof {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u64(self.epoch_expiry);
        w.write_fixed(&self.payment_hash);
        self.stmt.encode_body(w);
        w.write_bytes(&self.stark_proof_bytes);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            epoch_expiry: r.read_u64()?,
            payment_hash: r.read_fixed::<32>()?,
            stmt: PqVoucherStarkStatement::decode_body(r)?,
            stark_proof_bytes: r.read_bytes()?,
        })
    }
}

// ============================================================================
// Wallet Policy & Ephemeral Mailbox Codecs
// ============================================================================

impl CanonicalWire for VtxoTaint {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u8(match self {
            VtxoTaint::PreMix => 0,
            VtxoTaint::Clean => 1,
            VtxoTaint::Quarantined => 2,
        });
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        match r.read_u8()? {
            0 => Ok(VtxoTaint::PreMix),
            1 => Ok(VtxoTaint::Clean),
            2 => Ok(VtxoTaint::Quarantined),
            _ => Err("invalid VtxoTaint tag"),
        }
    }
}

impl CanonicalWire for WalletVtxo {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_fixed(&self.id);
        w.write_u64(self.amount_sat);
        w.write_secp_point(self.pubkey);
        self.taint.encode_body(w);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        Ok(Self {
            id: r.read_fixed::<32>()?,
            amount_sat: r.read_u64()?,
            pubkey: r.read_secp_point_nonzero()?,
            taint: VtxoTaint::decode_body(r)?,
        })
    }
}

impl CanonicalWire for EphemeralMailbox {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_secp_point(self.mailbox_pubkey);
        w.write_u16(self.wakeup_bucket_12bit);
        w.write_u8(self.wakeup_prefix_bits);
        w.write_u16(self.wakeup_bucket);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        let mailbox_pubkey = r.read_secp_point_nonzero()?;
        let wakeup_bucket_12bit = r.read_u16()?;
        let wakeup_prefix_bits = r.read_u8()?;
        let wakeup_bucket = r.read_u16()?;
        if wakeup_bucket_12bit >= 4096 {
            return Err("EphemeralMailbox wakeup_bucket_12bit out of 12-bit range");
        }
        if !matches!(wakeup_prefix_bits, 6 | 8 | 10 | 12) {
            return Err("EphemeralMailbox wakeup_prefix_bits must be one of {6, 8, 10, 12}");
        }
        let h = tagged_hash(
            "BarkShield/WakeupBucket/v1",
            &[&mailbox_pubkey.to_compressed_bytes()],
        );
        let raw16 = u16::from_be_bytes([h[0], h[1]]);
        let expected_bucket_12 = raw16 >> 4;
        if wakeup_bucket_12bit != expected_bucket_12 {
            return Err("EphemeralMailbox wakeup bucket does not match mailbox_pubkey");
        }
        let expected_adaptive = raw16 >> (16 - wakeup_prefix_bits);
        if wakeup_bucket != expected_adaptive {
            return Err("EphemeralMailbox adaptive wakeup_bucket does not match mailbox_pubkey/prefix_bits");
        }
        Ok(Self {
            mailbox_pubkey,
            wakeup_bucket_12bit,
            wakeup_prefix_bits,
            wakeup_bucket,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    use rand::rngs::StdRng;
    use rand::SeedableRng;

    use crate::bulletproof::{AggBpGens, BpGens};
    use crate::kvac::{
        create_blind_issue_request, issuer_blind_issue, prove_value_reissue,
        prove_value_reissue_aggregated, prove_value_reissue_compact, user_verify_and_unblind,
        verify_value_reissue, IssuerSecretKey, KvacGens,
    };
    #[cfg(feature = "p521")]
    use crate::p521_group::P521Group;
    use crate::ptlc::{
        adaptor_pre_sign, generic_adaptor_pre_sign, sign_bip340, MuSig2SecNonce,
    };
    use crate::secp_group::Secp256k1Group;
    #[cfg(feature = "p521")]
    use crate::signer::P521SchnorrSigner;
    #[cfg(feature = "pq-research")]
    use crate::signer::ShrincsHashSigner;
    use crate::signer::{Bip340SchnorrSigner, ReceiptSigner};
    use crate::ws_ark::{proposal_digest, WsArkCoordinator};

    fn roundtrip_group_kvac_and_round<G: PrimeGroup, S: ReceiptSigner>(
        seed: u64,
        signer: S,
    ) {
        let mut rng = StdRng::seed_from_u64(seed);
        let gens = KvacGens::<G>::standard();
        let sk = IssuerSecretKey::<G>::random(&mut rng);
        let pp = sk.public_params(&gens);

        // 1. IssuerPublicParams
        let pp_wire = pp.to_wire_bytes();
        let pp_dec = IssuerPublicParams::<G>::from_wire_bytes(&pp_wire).expect("pp decode");
        assert_eq!(pp.c_x0, pp_dec.c_x0);
        assert_eq!(pp.x1_pub, pp_dec.x1_pub);
        assert_eq!(pp.x2_pub, pp_dec.x2_pub);

        // 2. ElGamalCt
        let user_pk = G::Point::GENERATOR.smul(G::Scalar::random(&mut rng));
        let ct = ElGamalCt::<G>::encrypt(user_pk, G::Scalar::from_u64(77_777), G::Scalar::random(&mut rng));
        let ct_wire = ct.to_wire_bytes();
        let ct_dec = ElGamalCt::<G>::from_wire_bytes(&ct_wire).unwrap();
        assert_eq!(ct_dec.c1, ct.c1);
        assert_eq!(ct_dec.c2, ct.c2);

        // 3. BlindIssueRequest & BlindIssueResponse
        let ctx = b"wire-test-ctx";
        let serial = G::Scalar::random(&mut rng);
        let (req, st) = create_blind_issue_request::<G, _>(&mut rng, G::Scalar::from_u64(100_000), serial, true, ctx);
        let req_wire = req.to_wire_bytes();
        let req_dec = BlindIssueRequest::<G>::from_wire_bytes(&req_wire).expect("req decode");
        assert_eq!(req_dec.to_wire_bytes(), req_wire);

        let resp = issuer_blind_issue(&mut rng, &gens, &sk, &req_dec, ctx).expect("issue");
        let resp_wire = resp.to_wire_bytes();
        let resp_dec = BlindIssueResponse::<G>::from_wire_bytes(&resp_wire).expect("resp decode");
        assert_eq!(resp_dec.to_wire_bytes(), resp_wire);

        let cred = user_verify_and_unblind(&gens, &pp, &req_dec, &resp_dec, &st, ctx).expect("unblind");

        // 4. RangeProof51 & BulletproofRange51
        let rho = G::Scalar::random(&mut rng);
        let (ped_aos, rp) = RangeProof51::<G>::prove(&mut rng, &gens, 42_000, rho, b"rp").unwrap();
        let rp_wire = rp.to_wire_bytes();
        let rp_dec = RangeProof51::<G>::from_wire_bytes(&rp_wire).expect("rp decode");
        assert!(rp_dec.verify(&gens, ped_aos, b"rp"));

        let bp_gens = BpGens::<G>::cached_or_generate();
        let (ped_bp, bp) =
            BulletproofRange51::<G>::prove(&mut rng, &bp_gens, &gens.g, &gens.h, 42_000, rho, b"bp")
                .unwrap();
        let bp_wire = bp.to_wire_bytes();
        assert_eq!(bp_wire.len(), 5 + BulletproofRange51::<G>::WIRE_BYTES);
        let bp_dec = BulletproofRange51::<G>::from_wire_bytes(&bp_wire).expect("bp decode");
        assert_eq!(bp_dec, bp);
        assert!(bp_dec.verify(&bp_gens, &gens.g, &gens.h, ped_bp, b"bp"));

        // 5. ValueReissueProof (BOTH Aos51 AND Bulletproof51 modes!) + NewCredOutputProof + ShowPresentation
        let chg_serial1 = G::Scalar::random(&mut rng);
        let (reissue_aos, _) = prove_value_reissue(
            &mut rng,
            &gens,
            &pp,
            &[cred.clone()],
            &[(40_000, chg_serial1)],
            59_000,
            1_000,
            b"reissue-aos",
        )
        .unwrap();
        let aos_wire = reissue_aos.to_wire_bytes();
        let aos_dec = ValueReissueProof::<G>::from_wire_bytes(&aos_wire).expect("aos decode");
        assert!(aos_dec.outputs[0].bulletproof.is_none());
        assert_eq!(aos_dec.outputs[0].range_proof.bits.len(), VALUE_BITS);
        verify_value_reissue(&gens, &sk, &aos_dec, b"reissue-aos").expect("aos verify");

        // Standalone ShowPresentation and NewCredOutputProof roundtrips
        let show_wire = reissue_aos.inputs[0].to_wire_bytes();
        let show_dec = ShowPresentation::<G>::from_wire_bytes(&show_wire).expect("show decode");
        assert_eq!(show_dec.to_wire_bytes(), show_wire);
        let out_wire = reissue_aos.outputs[0].to_wire_bytes();
        let out_dec = NewCredOutputProof::<G>::from_wire_bytes(&out_wire).expect("out decode");
        assert_eq!(out_dec.to_wire_bytes(), out_wire);

        let chg_serial2 = G::Scalar::random(&mut rng);
        let (reissue_bp, _) = prove_value_reissue_compact(
            &mut rng,
            &gens,
            &pp,
            &[cred.clone()],
            &[(40_000, chg_serial2)],
            59_000,
            1_000,
            b"reissue-bp",
        )
        .unwrap();
        let bp_reissue_wire = reissue_bp.to_wire_bytes();
        assert!(bp_reissue_wire.len() < aos_wire.len());
        let bp_reissue_dec =
            ValueReissueProof::<G>::from_wire_bytes(&bp_reissue_wire).expect("bp reissue decode");
        assert!(bp_reissue_dec.outputs[0].bulletproof.is_some());
        assert!(bp_reissue_dec.outputs[0].range_proof.bits.is_empty());
        assert!(bp_reissue_dec.agg_bulletproof.is_none());
        verify_value_reissue(&gens, &sk, &bp_reissue_dec, b"reissue-bp").expect("bp verify");

        // 5b. AggregatedBulletproof51 ValueReissueProof roundtrip (2 hidden outputs in ONE proof!)
        let agg_gens = AggBpGens::<G>::cached_or_generate();
        let chg_s3a = G::Scalar::random(&mut rng);
        let chg_s3b = G::Scalar::random(&mut rng);
        let (reissue_agg, _) = prove_value_reissue_aggregated(
            &mut rng,
            &gens,
            &pp,
            &[cred],
            &[(20_000, chg_s3a), (20_000, chg_s3b)],
            59_000,
            1_000,
            b"reissue-agg",
        )
        .unwrap();
        let agg_reissue_wire = reissue_agg.to_wire_bytes();
        let agg_reissue_dec =
            ValueReissueProof::<G>::from_wire_bytes(&agg_reissue_wire).expect("agg reissue decode");
        assert!(agg_reissue_dec.agg_bulletproof.is_some());
        for o in &agg_reissue_dec.outputs {
            assert!(o.bulletproof.is_none());
            assert!(o.range_proof.bits.is_empty());
        }
        verify_value_reissue(&gens, &sk, &agg_reissue_dec, b"reissue-agg").expect("agg verify");
        let agg_bp_standalone = agg_reissue_dec.agg_bulletproof.as_ref().unwrap();
        let agg_bp_wire = agg_bp_standalone.to_wire_bytes();
        let agg_bp_dec = AggregatedBulletproof51::<G>::from_wire_bytes(&agg_bp_wire).unwrap();
        assert_eq!(agg_bp_dec, *agg_bp_standalone);
        assert!(agg_bp_dec.verify(
            &agg_gens,
            &gens.g,
            &gens.h,
            &[
                agg_reissue_dec.outputs[0].pedersen_out,
                agg_reissue_dec.outputs[1].pedersen_out,
            ],
            b"reissue-agg",
        ));

        // 6. AntiDosPresentation
        let ad_serial = G::Scalar::random(&mut rng);
        let (ad_req, ad_st) = create_blind_issue_request::<G, _>(
            &mut rng,
            G::Scalar::from_u64(500),
            ad_serial,
            true,
            b"ad-issue",
        );
        let ad_resp = issuer_blind_issue(&mut rng, &gens, &sk, &ad_req, b"ad-issue").unwrap();
        let ad_cred = user_verify_and_unblind(&gens, &pp, &ad_req, &ad_resp, &ad_st, b"ad-issue").unwrap();
        let ad_pres = AntiDosPresentation::build(&mut rng, &gens, &pp, &ad_cred, 500, [0x42; 32]);
        let ad_wire = ad_pres.to_wire_bytes();
        let ad_dec = AntiDosPresentation::<G>::from_wire_bytes(&ad_wire).expect("antidos decode");
        let mut spent = HashSet::new();
        ad_dec.verify(&gens, &sk, 499, &mut spent).expect("antidos verify");

        // 7. GenericAdaptorPreSig
        let d = G::Scalar::random(&mut rng);
        let t_pt = G::Point::GENERATOR.smul(G::Scalar::random(&mut rng));
        let (gaps, _) = generic_adaptor_pre_sign::<G, _>(&mut rng, d, t_pt, &[0xAB; 32]).unwrap();
        let gaps_wire = gaps.to_wire_bytes();
        let gaps_dec = GenericAdaptorPreSig::<G>::from_wire_bytes(&gaps_wire).expect("gaps decode");
        assert_eq!(gaps_dec.r_prime, gaps.r_prime);
        assert_eq!(gaps_dec.s_tilde, gaps.s_tilde);
        assert_eq!(gaps_dec.parity, gaps.parity);
        assert_eq!(gaps_dec.r_x, gaps.r_x);

        // 8. RoundParams & Phase1InputRegistration
        let asp_sec = Scalar::random(&mut rng);
        let coord = WsArkCoordinator::<G, S>::new(
            &mut rng,
            99,
            1,
            500,
            1000,
            850_000,
            2,
            LockMode::PtlcAdaptor,
            asp_sec,
            signer,
            HashSet::new(),
        );
        let rp_params_wire = coord.params.to_wire_bytes();
        let rp_params_dec = RoundParams::<G>::from_wire_bytes(&rp_params_wire).expect("round params decode");
        assert_eq!(rp_params_dec.to_wire_bytes(), rp_params_wire);
        assert_eq!(rp_params_dec.signer_scheme, coord.params.signer_scheme);
        assert!(rp_params_dec.verify_asp_sig::<S>());

        let owner_sk = Scalar::random(&mut rng);
        let owner_pk = Point::GENERATOR.smul(owner_sk);
        let cosigner_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let vtxo_id = [0x11; 32];
        let prev_outpoint = OutPoint::new(Txid::from_byte_array([0x77; 32]), 3);
        let amount_sat = 100_000;
        let v_serial = G::Scalar::random(&mut rng);
        let (vreq, _) = create_blind_issue_request::<G, _>(
            &mut rng,
            G::Scalar::from_u64(99_000),
            v_serial,
            true,
            &coord.phase1_context(),
        );
        let anti_dos_reqs = vec![ad_req];
        let own_msg = crate::ws_ark::input_attestation_digest(
            &coord.params.digest(),
            &vtxo_id,
            prev_outpoint,
            amount_sat,
            12,
            0,
            cosigner_pk,
            &vreq,
            &anti_dos_reqs,
        );
        let own_sig = sign_bip340(&mut rng, owner_sk, &own_msg);
        let p1 = Phase1InputRegistration {
            vtxo_id,
            prev_outpoint,
            amount_sat,
            input_exit_delta: 12,
            remaining_blocks: 0,
            owner_pk,
            cosigner_pk,
            ownership_sig: own_sig,
            value_cred_req: vreq,
            anti_dos_reqs,
        };
        let p1_wire = p1.to_wire_bytes();
        let p1_dec = Phase1InputRegistration::<G>::from_wire_bytes(&p1_wire).expect("p1 decode");
        assert_eq!(p1_dec.vtxo_id, p1.vtxo_id);
        assert_eq!(p1_dec.prev_outpoint, p1.prev_outpoint);
        assert_eq!(p1_dec.amount_sat, p1.amount_sat);
        assert_eq!(p1_dec.owner_pk, p1.owner_pk);
        assert_eq!(p1_dec.cosigner_pk, p1.cosigner_pk);
        assert_eq!(p1_dec.ownership_sig, p1.ownership_sig);
        assert_eq!(p1_dec.anti_dos_reqs.len(), 1);
    }

    #[test]
    fn wire_roundtrip_secp256k1_and_p521_all_types() {
        let mut rng = StdRng::seed_from_u64(0x5EED_1001);
        let s_bip340 = Bip340SchnorrSigner::random(&mut rng);

        roundtrip_group_kvac_and_round::<Secp256k1Group, _>(101, s_bip340);
        #[cfg(feature = "p521")]
        {
            let s_p521 = P521SchnorrSigner::random(&mut rng);
            roundtrip_group_kvac_and_round::<P521Group, _>(202, s_p521);
        }
        #[cfg(feature = "pq-research")]
        {
            let s_shrincs = ShrincsHashSigner::from_seed([0x5A; 32]);
            roundtrip_group_kvac_and_round::<Secp256k1Group, _>(303, s_shrincs);
        }
    }

    #[test]
    fn wire_roundtrip_non_generic_types() {
        let mut rng = StdRng::seed_from_u64(0x5EED_2002);

        // AnonOutputSpec, OutputInclusionReceipt, EquivocationFraudProof
        let mut signer = Bip340SchnorrSigner::random(&mut rng);
        let pk_bytes = signer.public_key_bytes();
        let out_spec = AnonOutputSpec {
            output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            amount_sat: 50_000,
            ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        };
        assert_eq!(
            AnonOutputSpec::from_wire_bytes(&out_spec.to_wire_bytes()).unwrap(),
            out_spec
        );

        let mut receipt = OutputInclusionReceipt {
            round_id: 7,
            attempt_seq: 2,
            output: out_spec.clone(),
            idempotency_nf: vec![0x02; 33],
            asp_sig: Vec::new(),
        };
        receipt.asp_sig = signer.sign_digest(&mut rng, &receipt.digest());
        let rcpt_wire = receipt.to_wire_bytes();
        let rcpt_dec = OutputInclusionReceipt::from_wire_bytes(&rcpt_wire).unwrap();
        assert_eq!(rcpt_dec, receipt);
        assert!(rcpt_dec.verify::<Bip340SchnorrSigner>(&pk_bytes));

        let other_out = AnonOutputSpec {
            output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            amount_sat: 20_000,
            ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        };
        let tx_round_txid = Txid::from_byte_array([0x41; 32]);
        let tree_root_txid = Txid::from_byte_array([0x42; 32]);
        let prop_digest = proposal_digest(
            7,
            2,
            tx_round_txid,
            tree_root_txid,
            std::slice::from_ref(&other_out),
        );
        let fraud = EquivocationFraudProof {
            receipt,
            proposal_round_id: 7,
            proposal_attempt_seq: 2,
            proposal_tx_round_txid: tx_round_txid,
            proposal_vtxo_tree_root_txid: tree_root_txid,
            proposal_outputs: vec![other_out],
            proposal_asp_sig: signer.sign_digest(&mut rng, &prop_digest),
        };
        let fraud_wire = fraud.to_wire_bytes();
        let fraud_dec = EquivocationFraudProof::from_wire_bytes(&fraud_wire).unwrap();
        assert!(fraud_dec.verify::<Bip340SchnorrSigner>(&pk_bytes));

        // MuSig2PubNonce, LockMode, PtlcVtxoPolicy, AdaptorPreSig
        let (_sec_n, pub_n) = MuSig2SecNonce::random(&mut rng);
        assert_eq!(
            MuSig2PubNonce::from_wire_bytes(&pub_n.to_wire_bytes()).unwrap(),
            pub_n
        );
        for mode in [LockMode::PtlcAdaptor, LockMode::PureHashHtlc] {
            assert_eq!(LockMode::from_wire_bytes(&mode.to_wire_bytes()).unwrap(), mode);
        }

        let policy = PtlcVtxoPolicy {
            alice_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            gateway_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            server_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            expiry_height: 900_000,
            exit_delta: 144,
            claim_exit_delta: 24,
        };
        let pol_dec = PtlcVtxoPolicy::from_wire_bytes(&policy.to_wire_bytes()).unwrap();
        assert_eq!(pol_dec.alice_pk, policy.alice_pk);
        assert_eq!(pol_dec.gateway_pk, policy.gateway_pk);
        assert_eq!(pol_dec.server_pk, policy.server_pk);
        assert_eq!(pol_dec.expiry_height, policy.expiry_height);

        let d = Scalar::random(&mut rng);
        let t_pt = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let aps = adaptor_pre_sign(&mut rng, d, t_pt, &[0xCC; 32]).unwrap();
        assert_eq!(AdaptorPreSig::from_wire_bytes(&aps.to_wire_bytes()).unwrap(), aps);

        // PQ statement & spend proofs
        #[cfg(feature = "pq-research")]
        {
            let stmt = PqVoucherStarkStatement {
                merkle_root: [0x12; 32],
                nullifiers: vec![[0x34; 32], [0x56; 32]],
                public_out_sat: 50_000,
                fee_sat: 1_000,
                change_leaf_commits: vec![[0x78; 32]],
                context_digest: [0x9A; 32],
            };
            assert_eq!(
                PqVoucherStarkStatement::from_wire_bytes(&stmt.to_wire_bytes()).unwrap(),
                stmt
            );
            let pq_spend = PqVoucherSpendProof {
                stmt: stmt.clone(),
                stark_proof_bytes: vec![0xDE, 0xAD, 0xBE, 0xEF],
            };
            let pq_spend_dec =
                PqVoucherSpendProof::from_wire_bytes(&pq_spend.to_wire_bytes()).unwrap();
            assert_eq!(pq_spend_dec.stmt, stmt);
            assert_eq!(pq_spend_dec.stark_proof_bytes, pq_spend.stark_proof_bytes);

            let pq_ad = PqAntiDosSpendProof {
                epoch_expiry: 999,
                payment_hash: [0xEF; 32],
                stmt: stmt.clone(),
                stark_proof_bytes: vec![1, 2, 3, 4, 5],
            };
            let pq_ad_dec =
                PqAntiDosSpendProof::from_wire_bytes(&pq_ad.to_wire_bytes()).unwrap();
            assert_eq!(pq_ad_dec.epoch_expiry, 999);
            assert_eq!(pq_ad_dec.payment_hash, [0xEF; 32]);
            assert_eq!(pq_ad_dec.stmt, stmt);
        }

        // VtxoTaint, WalletVtxo, EphemeralMailbox
        for t in [VtxoTaint::PreMix, VtxoTaint::Clean, VtxoTaint::Quarantined] {
            assert_eq!(VtxoTaint::from_wire_bytes(&t.to_wire_bytes()).unwrap(), t);
        }
        let vtxo = WalletVtxo {
            id: [0x55; 32],
            amount_sat: 100_000,
            pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            taint: VtxoTaint::Clean,
        };
        assert_eq!(WalletVtxo::from_wire_bytes(&vtxo.to_wire_bytes()).unwrap(), vtxo);

        let (_mb_sk, mb) = EphemeralMailbox::generate(&mut rng);
        assert_eq!(EphemeralMailbox::from_wire_bytes(&mb.to_wire_bytes()).unwrap(), mb);
    }

    #[test]
    fn wire_rejects_malformed_truncated_trailing_identity_and_bad_modes() {
        let mut rng = StdRng::seed_from_u64(0xBAD_CAFE);
        let (_sec, pub_n) = MuSig2SecNonce::random(&mut rng);
        let valid = pub_n.to_wire_bytes();

        // 1. Wrong magic & version
        let mut bad_magic = valid.clone();
        bad_magic[0] = b'X';
        assert!(MuSig2PubNonce::from_wire_bytes(&bad_magic).is_err());

        let mut bad_ver = valid.clone();
        bad_ver[4] = 99;
        assert!(MuSig2PubNonce::from_wire_bytes(&bad_ver).is_err());

        // 2. Truncation at every prefix length
        for cut in 0..valid.len() {
            assert!(MuSig2PubNonce::from_wire_bytes(&valid[..cut]).is_err());
        }

        // 3. Trailing bytes rejected
        let mut trailing = valid.clone();
        trailing.push(0x00);
        assert!(MuSig2PubNonce::from_wire_bytes(&trailing).is_err());

        // 4. Identity point rejected in MuSig2PubNonce, IssuerPublicParams, PtlcVtxoPolicy
        let id_nonce = MuSig2PubNonce {
            r1: Point::IDENTITY,
            r2: pub_n.r2,
        };
        assert!(MuSig2PubNonce::from_wire_bytes(&id_nonce.to_wire_bytes()).is_err());

        let bad_pp = IssuerPublicParams::<Secp256k1Group> {
            c_x0: Point::IDENTITY,
            x1_pub: Point::GENERATOR,
            x2_pub: Point::GENERATOR,
        };
        assert!(IssuerPublicParams::<Secp256k1Group>::from_wire_bytes(&bad_pp.to_wire_bytes()).is_err());

        #[cfg(feature = "p521")]
        {
            let bad_p521_pp = IssuerPublicParams::<P521Group> {
                c_x0: <P521Group as PrimeGroup>::Point::GENERATOR,
                x1_pub: <P521Group as PrimeGroup>::Point::IDENTITY,
                x2_pub: <P521Group as PrimeGroup>::Point::GENERATOR,
            };
            assert!(
                IssuerPublicParams::<P521Group>::from_wire_bytes(&bad_p521_pp.to_wire_bytes())
                    .is_err()
            );
        }

        let bad_policy = PtlcVtxoPolicy {
            alice_pk: Point::GENERATOR,
            gateway_pk: Point::GENERATOR, // duplicate key!
            server_pk: Point::GENERATOR.smul(Scalar::from_u64(3)),
            expiry_height: 900_000,
            exit_delta: 10,
            claim_exit_delta: 5,
        };
        assert!(PtlcVtxoPolicy::from_wire_bytes(&bad_policy.to_wire_bytes()).is_err());

        // 5. Invalid scalar (>= n) rejected in AdaptorPreSig
        let d = Scalar::random(&mut rng);
        let t_pt = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let aps = adaptor_pre_sign(&mut rng, d, t_pt, &[0x11; 32]).unwrap();
        let mut bad_scalar_aps = aps.to_wire_bytes();
        // Header (5) + r_prime (33) = offset 38..70 is s_tilde; overwrite with 0xFF..FF (> n)
        for b in &mut bad_scalar_aps[38..70] {
            *b = 0xFF;
        }
        assert!(AdaptorPreSig::from_wire_bytes(&bad_scalar_aps).is_err());

        // 6. Bad range-proof mode tag & dual-proof mutual exclusion on NewCredOutputProof
        let gens = KvacGens::<Secp256k1Group>::standard();
        let sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
        let pp = sk.public_params(&gens);
        let m_serial = Scalar::random(&mut rng);
        let (req, st) = create_blind_issue_request::<Secp256k1Group, _>(
            &mut rng,
            Scalar::from_u64(50_000),
            m_serial,
            true,
            b"m",
        );
        let resp = issuer_blind_issue(&mut rng, &gens, &sk, &req, b"m").unwrap();
        let cred = user_verify_and_unblind(&gens, &pp, &req, &resp, &st, b"m").unwrap();
        let chg_s = Scalar::random(&mut rng);
        let (mut reissue, _) = prove_value_reissue_compact(
            &mut rng,
            &gens,
            &pp,
            &[cred],
            &[(20_000, chg_s)],
            29_000,
            1_000,
            b"m2",
        )
        .unwrap();
        // Corrupt the mode tag byte right before the Bulletproof payload!
        let mut out_bytes = reissue.outputs[0].to_wire_bytes();
        let bp_mode_offset = out_bytes.len() - (4 * 32) - BulletproofRange51::<Secp256k1Group>::WIRE_BYTES - 1;
        assert_eq!(out_bytes[bp_mode_offset], RANGE_MODE_BULLETPROOF51);
        out_bytes[bp_mode_offset] = 0x04; // unknown mode tag
        assert!(NewCredOutputProof::<Secp256k1Group>::from_wire_bytes(&out_bytes).is_err());

        // Dual proof (both bulletproof and AOS bits present) encodes invalid tag and fails decode!
        let rp_rho = Scalar::random(&mut rng);
        let (_, rp) = RangeProof51::<Secp256k1Group>::prove(&mut rng, &gens, 100, rp_rho, b"x").unwrap();
        reissue.outputs[0].range_proof = rp;
        let dual_bytes = reissue.outputs[0].to_wire_bytes();
        assert!(NewCredOutputProof::<Secp256k1Group>::from_wire_bytes(&dual_bytes).is_err());

        // 7. Oversized length prefix rejected cleanly without panic/OOM
        #[cfg(feature = "pq-research")]
        {
            let mut huge_len = WireWriter::new_framed();
            huge_len.write_fixed(&[0u8; 32]); // merkle_root
            huge_len.write_u32(u32::MAX); // absurd nullifiers count
            assert!(PqVoucherStarkStatement::from_wire_bytes(&huge_len.into_bytes()).is_err());
        }

        // 8. Oversized payload > MAX_WIRE_BYTES rejected cleanly
        let too_big = vec![0u8; MAX_WIRE_BYTES + 1];
        assert!(WireReader::new(&too_big).is_err());
    }
}
