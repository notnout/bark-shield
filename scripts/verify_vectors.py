#!/usr/bin/env python3
"""
Independent Zero-Dependency Pure-Python 3 Cross-Verifier for Bark-Shield (`spec/test_vectors.json`).

Uses ONLY the Python 3 standard library (ZERO third-party packages).
Independently verifies all canonical vector families plus adversarial negative tamper tests:

  1. BIP-340 Tagged Hashes, Custom-IV Single-Block FIPS 180-4 SHA-256 (`PQ_SER_IV`, `PQ_NODE_IV`,
     WHIR `MERKLE_NODE_IV = SHA256("BarkShield/WHIR/MerkleNode/IV/v1")`, `pq_serial_commit`,
     `pq_merkle_node`), AND `InteractiveConnectorForfeitGate` pre-broadcast forfeit/culprit gate.
  2. Canonical 1-2-5 Denomination Decompositions (19 entries up to 5 BTC) & Exact Value Conservation.
  3. Non-Custodial 3-Leaf Zero-Hash `PtlcVtxoPolicy` Audit (`NUM_LEAVES = 3`, 0 `OP_SHA256`,
     0 `OP_HASH160`, 0 `OP_HASH256`, NO unguarded `MuSig2(gateway, server)` theft leaf, Leaf 1
     40 B 5-instruction `CLTV(expiry_height) + MuSig2(payer, server)` with zero CSV,
     `MIN_CLAIM_WINDOW = 12`), `0 sat` BIP-433 P2A ephemeral anchors (`OP_1 0x4e73`) on BOTH
     `adaptor_claim_tx` and `keypath_3of3_adaptor`, full pure-Python BIP-327 `KeyAgg` + BIP-341
     Taproot tweak -> 34 B P2TR `scriptPubKey`, `BSHW` v1 wire frames, pure-Python secp256k1
     `AdaptorPreSig` + BIP-340 Schnorr check, AND full split 3-party 3-of-3 keypath adaptor
     verification + negative tamper tests.
  4. Full Independent Pure-Python `SHRINCS` Verifier (tree height 11 -> 2,048 stateful leaves,
     `BarkShield/SHRINCS/Node/v3` binding `(height, node_idx)`, `1,461 B` stateful WOTS+C/XMSS
     `mode=0x00`, strictly one-time `2,369 B` FORS fallback `mode=0x01`, 128-bit classical /
     64-bit Grover PQ for BOTH stateful WOTS+C and 1-time FORS) + 5 negative tamper tests.
  5. FULL Pure-Python Cryptographic Verification on BOTH `secp256k1` AND `NIST P-521`:
     - `BulletproofRange51` (`secp256k1` 688 B & `NIST P-521` 1,402 B): exact `BpGens`
       `hash_to_curve`, raw 32 B SHA-256 `BpTranscript` binding `H(bp_gens)`, `delta(y, z)`,
       Check 1 polynomial commitment equation, AND Check 2 full 6-round collapsed IPA equation
       + negative tamper tests (`t_hat`, `l_vec`, `commit`, `context`),
     - `AggregatedBulletproof51` (`m = 4`, `820 B` on `secp256k1`): exact 8-round collapsed IPA
       equation over all 4 commitments + negative tamper tests,
     - `ValueReissueProof` (`wire_reissue_compact_hex`, `1,725 B`): full CMZ14 `Show` Schnorr +
       `MAC_GGM` algebraic check, `BlindIssueRequest` proof, `OutEq` ElGamal-to-Pedersen proof,
       `Balance` zero-sum Pedersen conservation proof, AND embedded `BulletproofRange51` check
       + negative tamper tests,
     - Independent 9-equation `HonestIssue/v3` NIZK (`verify_honest_issue_nizk`) + negative tampers,
     - Updated `RoundParams` (`1,782 B`, `RoundParams/v5` committing `ppm_per_1000_blocks`,
       `vtxo_exit_delta`, and `wakeup_prefix_bits`) & `OutputInclusionReceipt` (`1,593 B`, `OutputReceipt/v3`)
       SHRINCS height-11 verification.
  6. Independent Pure-Python KoalaBear F_{p^5} WHIR-PCS + Transcript + Sumcheck-Transition Verifier
     (`BSPQ` v1 proof; sparse R1CS/LogUp circuit relation `M(r_w)*v_w + pub_coeff*pub_total == sc3_reduced_rhs`
     stays verified by Rust `spartan_whir_verify`; standalone Python check verifies framing, transcript,
     SC1/GKR sumcheck transitions, SC3 transcript chaining + CFS17 mask opening, and WHIR PCS opening only)
     + 7 negative tamper tests.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import struct
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

# ============================================================================
# 1. Pure-Python FIPS 180-4 SHA-256 Compression (Arbitrary Custom IV)
# ============================================================================

SHA256_IV: Tuple[int, ...] = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)

SHA256_K: Tuple[int, ...] = (
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5,
    0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3,
    0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC,
    0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7,
    0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13,
    0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
    0xA2BFE8A1, 0xA81A664B, 0xC24B8B70, 0xC76C51A3,
    0xD192E819, 0xD6990624, 0xF40E3585, 0x106AA070,
    0x19A4C116, 0x1E376C08, 0x2748774C, 0x34B0BCB5,
    0x391C0CB3, 0x4ED8AA4A, 0x5B9CCA4F, 0x682E6FF3,
    0x748F82EE, 0x78A5636F, 0x84C87814, 0x8CC70208,
    0x90BEFFFA, 0xA4506CEB, 0xBEF9A3F7, 0xC67178F2,
)

MASK32 = 0xFFFFFFFF


def sha256_compress(iv: Sequence[int], block64: bytes) -> Tuple[int, ...]:
    """Pure-Python FIPS 180-4 single-block Davies-Meyer SHA-256 compression."""
    if len(iv) != 8 or len(block64) != 64:
        raise ValueError("sha256_compress requires 8 u32 IV words and a 64-byte block")
    w = list(struct.unpack(">16I", block64))
    w.extend([0] * 48)
    for i in range(16, 64):
        x = w[i - 15]
        s0 = ((x >> 7) | ((x << 25) & MASK32)) ^ ((x >> 18) | ((x << 14) & MASK32)) ^ (x >> 3)
        y = w[i - 2]
        s1 = ((y >> 17) | ((y << 15) & MASK32)) ^ ((y >> 19) | ((y << 13) & MASK32)) ^ (y >> 10)
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) & MASK32

    a, b, c, d, e, f, g, h = iv
    k_tbl = SHA256_K
    for i in range(64):
        s1 = ((e >> 6) | ((e << 26) & MASK32)) ^ ((e >> 11) | ((e << 21) & MASK32)) ^ ((e >> 25) | ((e << 7) & MASK32))
        ch = (e & f) ^ ((~e & MASK32) & g)
        t1 = (h + s1 + ch + k_tbl[i] + w[i]) & MASK32
        s0 = ((a >> 2) | ((a << 30) & MASK32)) ^ ((a >> 13) | ((a << 19) & MASK32)) ^ ((a >> 22) | ((a << 10) & MASK32))
        maj = (a & b) ^ (a & c) ^ (b & c)
        t2 = (s0 + maj) & MASK32
        h = g
        g = f
        f = e
        e = (d + t1) & MASK32
        d = c
        c = b
        b = a
        a = (t1 + t2) & MASK32

    return (
        (iv[0] + a) & MASK32,
        (iv[1] + b) & MASK32,
        (iv[2] + c) & MASK32,
        (iv[3] + d) & MASK32,
        (iv[4] + e) & MASK32,
        (iv[5] + f) & MASK32,
        (iv[6] + g) & MASK32,
        (iv[7] + h) & MASK32,
    )


def sha256_pure(data: bytes) -> bytes:
    """Complete FIPS 180-4 SHA-256 implemented directly over `sha256_compress`."""
    bit_len = len(data) * 8
    padded = bytearray(data)
    padded.append(0x80)
    while (len(padded) % 64) != 56:
        padded.append(0)
    padded.extend(struct.pack(">Q", bit_len))
    st = SHA256_IV
    for off in range(0, len(padded), 64):
        st = sha256_compress(st, bytes(padded[off : off + 64]))
    return struct.pack(">8I", *st)


def sha256_fast(data: bytes) -> bytes:
    """Standard-IV SHA-256 (cross-checked against `sha256_pure` at startup)."""
    return hashlib.sha256(data).digest()


def sha256_compress_domain_64(iv: Sequence[int], left32: bytes, right32: bytes) -> bytes:
    assert len(left32) == 32 and len(right32) == 32
    st = sha256_compress(iv, left32 + right32)
    return struct.pack(">8I", *st)


def derive_iv_u32(domain: bytes) -> Tuple[int, ...]:
    digest = sha256_pure(domain)
    return struct.unpack(">8I", digest)


def tagged_hash(tag: str, parts: Sequence[bytes], *, pure: bool = False) -> bytes:
    hfn = sha256_pure if pure else sha256_fast
    tag_h = hfn(tag.encode("utf-8"))
    if pure:
        return hfn(tag_h + tag_h + b"".join(parts))
    h = hashlib.sha256()
    h.update(tag_h)
    h.update(tag_h)
    for part in parts:
        h.update(part)
    return h.digest()


# ============================================================================
# 2. Pure-Python Elliptic Curve Arithmetic (secp256k1 & NIST P-521, Jacobian + Pippenger MSM)
# ============================================================================

AffPoint = Optional[Tuple[int, int]]
JacPoint = Optional[Tuple[int, int, int]]

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G: Tuple[int, int] = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

P521_P = (1 << 521) - 1
P521_N = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
P521_B = 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
P521_G: Tuple[int, int] = (
    0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66,
    0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650,
)


class PrimeCurve:
    """Short-Weierstrass prime-order elliptic curve y^2 = x^3 + a*x + b (mod p) with Jacobian & Pippenger MSM."""

    def __init__(
        self,
        name: str,
        p: int,
        n: int,
        a: int,
        b: int,
        g: Tuple[int, int],
        plen: int,
        slen: int,
    ):
        self.name = name
        self.p = p
        self.n = n
        self.a = a % p
        self.a_is_zero = (a % p) == 0
        self.a_is_neg3 = (a % p) == (p - 3)
        self.b = b % p
        self.G = g
        self.plen = plen
        self.slen = slen
        self.sqrt_exp = (p + 1) // 4
        assert (p & 3) == 3, "curve prime must satisfy p == 3 (mod 4)"
        assert (g[1] * g[1] - (pow(g[0], 3, p) + self.a * g[0] + self.b)) % p == 0

    def is_on_curve(self, pt: AffPoint) -> bool:
        if pt is None:
            return True
        x, y = pt
        return 0 <= x < self.p and 0 <= y < self.p and (
            (y * y - (pow(x, 3, self.p) + self.a * x + self.b)) % self.p == 0
        )

    def compress(self, pt: AffPoint) -> bytes:
        if pt is None:
            return bytes(self.plen)
        x, y = pt
        prefix = 0x02 if (y & 1) == 0 else 0x03
        return bytes([prefix]) + x.to_bytes(self.plen - 1, "big")

    def decompress(self, b: bytes, *, allow_identity: bool = False) -> AffPoint:
        if len(b) != self.plen:
            raise ValueError(f"{self.name}: invalid compressed point length {len(b)} != {self.plen}")
        if allow_identity and all(v == 0 for v in b):
            return None
        if b[0] not in (0x02, 0x03):
            raise ValueError(f"{self.name}: invalid SEC1 prefix 0x{b[0]:02x}")
        x = int.from_bytes(b[1:], "big")
        if x >= self.p:
            raise ValueError(f"{self.name}: x coordinate >= p")
        rhs = (pow(x, 3, self.p) + self.a * x + self.b) % self.p
        y = pow(rhs, self.sqrt_exp, self.p)
        if (y * y) % self.p != rhs:
            raise ValueError(f"{self.name}: point not on curve")
        want_odd = b[0] == 0x03
        if (y & 1) != int(want_odd):
            y = self.p - y
        return (x, y)

    def lift_x_even(self, x_bytes: bytes) -> Tuple[int, int]:
        if len(x_bytes) != self.plen - 1:
            raise ValueError(f"{self.name}: x-only bytes must be {self.plen - 1} bytes")
        pt = self.decompress(b"\x02" + x_bytes, allow_identity=False)
        assert pt is not None
        return pt

    def neg(self, pt: AffPoint) -> AffPoint:
        if pt is None:
            return None
        return (pt[0], (-pt[1]) % self.p)

    def jac_double(self, pt: JacPoint) -> JacPoint:
        if pt is None:
            return None
        x1, y1, z1 = pt
        if y1 == 0:
            return None
        p = self.p
        if self.a_is_zero:
            xx = (x1 * x1) % p
            yy = (y1 * y1) % p
            yyyy = (yy * yy) % p
            s = (4 * x1 * yy) % p
            m = (3 * xx) % p
            x3 = (m * m - 2 * s) % p
            y3 = (m * (s - x3) - 8 * yyyy) % p
            z3 = (2 * y1 * z1) % p
            return (x3, y3, z3)
        if self.a_is_neg3:
            delta = (z1 * z1) % p
            gamma = (y1 * y1) % p
            beta = (x1 * gamma) % p
            alpha = (3 * (x1 - delta) * (x1 + delta)) % p
            x3 = (alpha * alpha - 8 * beta) % p
            z3 = (2 * y1 * z1) % p
            y3 = (alpha * (4 * beta - x3) - 8 * gamma * gamma) % p
            return (x3, y3, z3)
        zz = (z1 * z1) % p
        xx = (x1 * x1) % p
        yy = (y1 * y1) % p
        s = (4 * x1 * yy) % p
        m = (3 * xx + self.a * zz * zz) % p
        x3 = (m * m - 2 * s) % p
        y3 = (m * (s - x3) - 8 * yy * yy) % p
        z3 = (2 * y1 * z1) % p
        return (x3, y3, z3)

    def jac_add(self, p1: JacPoint, p2: JacPoint) -> JacPoint:
        if p1 is None:
            return p2
        if p2 is None:
            return p1
        x1, y1, z1 = p1
        x2, y2, z2 = p2
        p = self.p
        z1z1 = (z1 * z1) % p
        z2z2 = (z2 * z2) % p
        u1 = (x1 * z2z2) % p
        u2 = (x2 * z1z1) % p
        s1 = (y1 * z2 * z2z2) % p
        s2 = (y2 * z1 * z1z1) % p
        if u1 == u2:
            if s1 == s2:
                return self.jac_double(p1)
            return None
        h = (u2 - u1) % p
        r = (s2 - s1) % p
        hh = (h * h) % p
        hhh = (hh * h) % p
        u1hh = (u1 * hh) % p
        x3 = (r * r - hhh - 2 * u1hh) % p
        y3 = (r * (u1hh - x3) - s1 * hhh) % p
        z3 = (z1 * z2 * h) % p
        return (x3, y3, z3)

    def jac_add_mixed(self, p1: JacPoint, p2_aff: Tuple[int, int]) -> JacPoint:
        """Fast mixed addition: Jacobian p1 + affine p2 (z2 = 1)."""
        if p1 is None:
            return (p2_aff[0], p2_aff[1], 1)
        x1, y1, z1 = p1
        x2, y2 = p2_aff
        p = self.p
        z1z1 = (z1 * z1) % p
        u2 = (x2 * z1z1) % p
        s2 = (y2 * z1 * z1z1) % p
        if x1 == u2:
            if y1 == s2:
                return self.jac_double(p1)
            return None
        h = (u2 - x1) % p
        r = (s2 - y1) % p
        hh = (h * h) % p
        hhh = (hh * h) % p
        u1hh = (x1 * hh) % p
        x3 = (r * r - hhh - 2 * u1hh) % p
        y3 = (r * (u1hh - x3) - y1 * hhh) % p
        z3 = (z1 * h) % p
        return (x3, y3, z3)

    def to_affine(self, pt: JacPoint) -> AffPoint:
        if pt is None:
            return None
        x, y, z = pt
        if z == 0:
            return None
        p = self.p
        z_inv = pow(z, -1, p)
        z_inv2 = (z_inv * z_inv) % p
        z_inv3 = (z_inv2 * z_inv) % p
        return ((x * z_inv2) % p, (y * z_inv3) % p)

    def add(self, p1: AffPoint, p2: AffPoint) -> AffPoint:
        if p1 is None:
            return p2
        if p2 is None:
            return p1
        x1, y1 = p1
        x2, y2 = p2
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.a) * pow(2 * y1, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def sub(self, p1: AffPoint, p2: AffPoint) -> AffPoint:
        return self.add(p1, self.neg(p2))

    def smul(self, k: int, pt: AffPoint = None) -> AffPoint:
        if pt is None:
            pt = self.G
        k %= self.n
        if k == 0:
            return None
        acc: JacPoint = None
        for bit in range(k.bit_length() - 1, -1, -1):
            if acc is not None:
                acc = self.jac_double(acc)
            if (k >> bit) & 1:
                acc = self.jac_add_mixed(acc, pt)
        return self.to_affine(acc)

    def msm(self, points: Sequence[AffPoint], scalars: Sequence[int]) -> AffPoint:
        """Exact Pippenger bucket multi-scalar multiplication sum_i (scalars[i] * points[i])."""
        assert len(points) == len(scalars)
        pairs: List[Tuple[Tuple[int, int], int]] = []
        n = self.n
        for pt, sc in zip(points, scalars):
            if pt is None:
                continue
            s = sc % n
            if s != 0:
                pairs.append((pt, s))
        m = len(pairs)
        if m == 0:
            return None
        if m <= 4:
            acc: JacPoint = None
            for pt, s in pairs:
                sub_aff = self.smul(s, pt)
                if sub_aff is not None:
                    acc = self.jac_add_mixed(acc, sub_aff)
            return self.to_affine(acc)

        w = 4 if m < 48 else (5 if m < 192 else 6)
        mask = (1 << w) - 1
        num_buckets = (1 << w) - 1
        max_bits = n.bit_length()
        num_windows = (max_bits + w - 1) // w

        total: JacPoint = None
        for win in range(num_windows - 1, -1, -1):
            if total is not None:
                for _ in range(w):
                    total = self.jac_double(total)
            buckets: List[JacPoint] = [None] * num_buckets
            shift = win * w
            for pt, s in pairs:
                digit = (s >> shift) & mask
                if digit:
                    buckets[digit - 1] = self.jac_add_mixed(buckets[digit - 1], pt)
            running: JacPoint = None
            win_sum: JacPoint = None
            for b_idx in range(num_buckets - 1, -1, -1):
                if buckets[b_idx] is not None:
                    running = self.jac_add(running, buckets[b_idx])
                if running is not None:
                    win_sum = self.jac_add(win_sum, running)
            if win_sum is not None:
                total = self.jac_add(total, win_sum)
        return self.to_affine(total)

    def hash_to_scalar(self, tag: str, parts: Sequence[bytes]) -> int:
        if self.name == "secp256k1":
            return int.from_bytes(tagged_hash(tag, parts), "big") % self.n
        if self.name == "NIST-P521":
            # Exact match to `P521Scalar::hash_to_scalar` (`p521_group.rs`)
            h0 = tagged_hash(tag, [b"\x00", *parts])
            h1 = tagged_hash(tag, [b"\x01", *parts])
            h2 = tagged_hash(tag, [b"\x02", *parts])
            buf = bytes([h2[0] & 0x01, h2[1]]) + h0 + h1
            return int.from_bytes(buf, "big") % self.n
        raise ValueError(f"unsupported curve {self.name}")

    def hash_to_curve(self, domain: str, msg: bytes) -> Tuple[int, int]:
        if self.name == "secp256k1":
            # Exact match to `Point::hash_to_curve` (`secp_group.rs`)
            for ctr in range(0, 1 << 32):
                cand = tagged_hash(domain, [msg, struct.pack(">I", ctr)])
                try:
                    return self.lift_x_even(cand)
                except ValueError:
                    continue
        elif self.name == "NIST-P521":
            # Exact match to `P521Point::hash_to_curve` (`p521_group.rs`: ASCII b"0", b"1", b"2")
            for ctr in range(0, 1 << 32):
                ctr_b = struct.pack(">I", ctr)
                h0 = tagged_hash(domain, [b"0", msg, ctr_b])
                h1 = tagged_hash(domain, [b"1", msg, ctr_b])
                h2 = tagged_hash(domain, [b"2", msg, ctr_b])
                x_bytes = bytes([h2[0] & 0x01, h2[1]]) + h0 + h1
                try:
                    return self.lift_x_even(x_bytes)
                except ValueError:
                    continue
        raise RuntimeError(f"hash_to_curve failed on {self.name}")


SECP256K1 = PrimeCurve("secp256k1", SECP_P, SECP_N, 0, 7, SECP_G, 33, 32)
NIST_P521 = PrimeCurve("NIST-P521", P521_P, P521_N, P521_P - 3, P521_B, P521_G, 67, 66)


def musig2_key_agg_context(
    pubkeys: Sequence[Tuple[int, int]], tap_tweak: Optional[int] = None
) -> Dict[str, object]:
    """Exact pure-Python BIP-327 KeySort + KeyAgg + optional BIP-341 x-only Taproot tweak."""
    sorted_pairs = sorted((SECP256K1.compress(p), p) for p in pubkeys)
    l_hash = tagged_hash("KeyAgg list", [b"".join(enc for enc, _ in sorted_pairs)])
    first_enc = sorted_pairs[0][0]
    second_distinct = next((enc for enc, _ in sorted_pairs if enc != first_enc), None)
    coeffs: Dict[bytes, int] = {}
    agg: AffPoint = None
    for enc, pt in sorted_pairs:
        if enc == second_distinct:
            coeff = 1
        else:
            coeff = SECP256K1.hash_to_scalar("KeyAgg coefficient", [l_hash, enc])
        coeffs[enc] = coeff
        agg = SECP256K1.add(agg, SECP256K1.smul(coeff, pt))
    if agg is None:
        raise ValueError("MuSig2 KeyAgg produced identity")
    g_agg = 1 if (agg[1] & 1) == 0 else (SECP_N - 1)
    gacc = 1
    tacc = 0
    if tap_tweak is not None:
        g_step = (SECP_N - 1) if g_agg != 1 else 1
        base = agg if g_agg == 1 else SECP256K1.neg(agg)
        q = SECP256K1.add(base, SECP256K1.smul(tap_tweak))
        if q is None:
            raise ValueError("tweaked aggregated key is identity")
        agg = q
        g_agg = 1 if (agg[1] & 1) == 0 else (SECP_N - 1)
        gacc = (g_step * gacc) % SECP_N
        tacc = (tap_tweak + g_step * tacc) % SECP_N
    g_eff = (g_agg * gacc) % SECP_N
    eff_tweak = (g_agg * tacc) % SECP_N
    return {
        "coeffs": coeffs,
        "agg_point": agg,
        "agg_xonly": agg[0].to_bytes(32, "big"),
        "g_eff": g_eff,
        "effective_tweak": eff_tweak,
    }


def musig2_key_agg_xonly(pubkeys: Sequence[Tuple[int, int]]) -> bytes:
    """Exact pure-Python BIP-327 KeySort + KeyAgg (`KeyAggContext::aggregate` in `ptlc.rs`)."""
    return musig2_key_agg_context(pubkeys)["agg_xonly"]  # type: ignore[return-value]


def encode_script_int_push(val: int) -> bytes:
    """Minimal Bitcoin script integer push (`ScriptBuilder::push_int`)."""
    assert val >= 0
    if val == 0:
        return b"\x00"
    if 1 <= val <= 16:
        return bytes([0x50 + val])
    raw = bytearray()
    v = val
    while v > 0:
        raw.append(v & 0xFF)
        v >>= 8
    if raw[-1] & 0x80:
        raw.append(0x00)
    assert len(raw) < 0x4C
    return bytes([len(raw)]) + bytes(raw)


def _read_varint(buf: bytes, pos: int) -> Tuple[int, int]:
    first = buf[pos]
    pos += 1
    if first < 0xFD:
        return first, pos
    if first == 0xFD:
        return struct.unpack_from("<H", buf, pos)[0], pos + 2
    if first == 0xFE:
        return struct.unpack_from("<I", buf, pos)[0], pos + 4
    return struct.unpack_from("<Q", buf, pos)[0], pos + 8


def parse_btc_tx(raw: bytes) -> Dict[str, object]:
    """Minimal pure-Python Bitcoin consensus transaction parser (legacy + SegWit)."""
    pos = 0
    version = struct.unpack_from("<i", raw, pos)[0]
    pos += 4
    segwit = False
    if raw[pos] == 0x00 and raw[pos + 1] == 0x01:
        segwit = True
        pos += 2
    n_in, pos = _read_varint(raw, pos)
    inputs: List[Dict[str, object]] = []
    for _ in range(n_in):
        prev_txid = raw[pos : pos + 32]
        pos += 32
        prev_vout = struct.unpack_from("<I", raw, pos)[0]
        pos += 4
        ss_len, pos = _read_varint(raw, pos)
        script_sig = raw[pos : pos + ss_len]
        pos += ss_len
        seq = struct.unpack_from("<I", raw, pos)[0]
        pos += 4
        inputs.append(
            {
                "prev_txid": prev_txid,
                "prev_vout": prev_vout,
                "script_sig": script_sig,
                "sequence": seq,
            }
        )
    n_out, pos = _read_varint(raw, pos)
    outputs: List[Dict[str, object]] = []
    for _ in range(n_out):
        value = struct.unpack_from("<Q", raw, pos)[0]
        pos += 8
        spk_len, pos = _read_varint(raw, pos)
        spk = raw[pos : pos + spk_len]
        pos += spk_len
        outputs.append({"value": value, "script_pubkey": spk})
    if segwit:
        for _ in range(n_in):
            n_wit, pos = _read_varint(raw, pos)
            for _ in range(n_wit):
                item_len, pos = _read_varint(raw, pos)
                pos += item_len
    lock_time = struct.unpack_from("<I", raw, pos)[0]
    pos += 4
    assert pos == len(raw), f"trailing bytes in Bitcoin tx: {len(raw) - pos}"
    return {
        "version": version,
        "inputs": inputs,
        "outputs": outputs,
        "lock_time": lock_time,
    }


def _encode_compact_size(n: int) -> bytes:
    if n < 0xFD:
        return bytes([n])
    if n <= 0xFFFF:
        return b"\xfd" + struct.pack("<H", n)
    if n <= 0xFFFFFFFF:
        return b"\xfe" + struct.pack("<I", n)
    return b"\xff" + struct.pack("<Q", n)


def bip341_taproot_sighash_default(
    tx: Dict[str, object],
    input_index: int,
    prevouts: Sequence[Tuple[int, bytes]],
    leaf_script: Optional[bytes] = None,
    leaf_version: int = 0xC0,
) -> bytes:
    """Independent pure-Python BIP-341 Taproot sighash (`SIGHASH_DEFAULT = 0x00`) for keypath
    (`leaf_script=None`) OR Tapscript (`leaf_script=bytes`)."""
    inputs: List[Dict[str, object]] = tx["inputs"]  # type: ignore[assignment]
    outputs: List[Dict[str, object]] = tx["outputs"]  # type: ignore[assignment]
    assert len(inputs) == len(prevouts), "prevouts length mismatch"
    assert 0 <= input_index < len(inputs), "input_index out of bounds"

    prevouts_bytes = b"".join(
        inp["prev_txid"] + struct.pack("<I", inp["prev_vout"])  # type: ignore[operator]
        for inp in inputs
    )
    amounts_bytes = b"".join(struct.pack("<Q", amt) for amt, _ in prevouts)
    spks_bytes = b"".join(_encode_compact_size(len(spk)) + spk for _, spk in prevouts)
    seqs_bytes = b"".join(struct.pack("<I", inp["sequence"]) for inp in inputs)
    outs_bytes = b"".join(
        struct.pack("<Q", out["value"])
        + _encode_compact_size(len(out["script_pubkey"]))  # type: ignore[arg-type]
        + out["script_pubkey"]  # type: ignore[operator]
        for out in outputs
    )

    ext_flag = 1 if leaf_script is not None else 0
    spend_type = ext_flag << 1
    msg = bytearray()
    msg.append(0x00)  # epoch 0
    msg.append(0x00)  # SIGHASH_DEFAULT
    msg.extend(struct.pack("<i", tx["version"]))  # type: ignore[arg-type]
    msg.extend(struct.pack("<I", tx["lock_time"]))  # type: ignore[arg-type]
    msg.extend(hashlib.sha256(prevouts_bytes).digest())
    msg.extend(hashlib.sha256(amounts_bytes).digest())
    msg.extend(hashlib.sha256(spks_bytes).digest())
    msg.extend(hashlib.sha256(seqs_bytes).digest())
    msg.extend(hashlib.sha256(outs_bytes).digest())
    msg.append(spend_type)
    msg.extend(struct.pack("<I", input_index))
    if leaf_script is not None:
        tlh = tagged_hash(
            "TapLeaf",
            [bytes([leaf_version]), _encode_compact_size(len(leaf_script)), leaf_script],
        )
        msg.extend(tlh)
        msg.append(0x00)  # key_version = 0
        msg.extend(struct.pack("<I", 0xFFFFFFFF))  # codesep_pos = 0xFFFFFFFF
    return tagged_hash("TapSighash", [bytes(msg)])


def bip340_verify(xonly_pk: bytes, msg32: bytes, sig64: bytes) -> bool:
    """Independent pure-Python BIP-340 Schnorr signature verifier over secp256k1."""
    if len(xonly_pk) != 32 or len(msg32) != 32 or len(sig64) != 64:
        return False
    try:
        q_even = SECP256K1.lift_x_even(xonly_pk)
    except Exception:
        return False
    r_x = sig64[:32]
    r_int = int.from_bytes(r_x, "big")
    s_int = int.from_bytes(sig64[32:], "big")
    if r_int >= SECP256K1.p or not (0 < s_int < SECP_N):
        return False
    e = SECP256K1.hash_to_scalar("BIP0340/challenge", [r_x, xonly_pk, msg32])
    r_pt = SECP256K1.sub(SECP256K1.smul(s_int), SECP256K1.smul(e, q_even))
    return r_pt is not None and (r_pt[1] & 1) == 0 and r_pt[0].to_bytes(32, "big") == r_x


# ============================================================================
# 3. Bitcoin Tapscript Opcode Parser (Section 3)
# ============================================================================

OP_DROP = 0x75
OP_SHA256 = 0xA8
OP_HASH160 = 0xA9
OP_HASH256 = 0xAA
OP_CHECKSIG = 0xAC
OP_CLTV = 0xB1
OP_CSV = 0xB2


def parse_bitcoin_script(script: bytes) -> List[Tuple[str, object]]:
    """Parse raw Bitcoin script bytes into an instruction list of ('PUSH', bytes) | ('OP', int)."""
    out: List[Tuple[str, object]] = []
    pos = 0
    n = len(script)
    while pos < n:
        op = script[pos]
        pos += 1
        if 1 <= op <= 0x4B:
            if pos + op > n:
                raise ValueError(f"truncated direct push of {op} bytes")
            out.append(("PUSH", script[pos : pos + op]))
            pos += op
        elif op == 0x4C:  # OP_PUSHDATA1
            if pos + 1 > n:
                raise ValueError("truncated OP_PUSHDATA1 length")
            ln = script[pos]
            pos += 1
            if pos + ln > n:
                raise ValueError("truncated OP_PUSHDATA1 payload")
            out.append(("PUSH", script[pos : pos + ln]))
            pos += ln
        elif op == 0x4D:  # OP_PUSHDATA2
            if pos + 2 > n:
                raise ValueError("truncated OP_PUSHDATA2 length")
            ln = struct.unpack_from("<H", script, pos)[0]
            pos += 2
            if pos + ln > n:
                raise ValueError("truncated OP_PUSHDATA2 payload")
            out.append(("PUSH", script[pos : pos + ln]))
            pos += ln
        elif op == 0x4E:  # OP_PUSHDATA4
            if pos + 4 > n:
                raise ValueError("truncated OP_PUSHDATA4 length")
            ln = struct.unpack_from("<I", script, pos)[0]
            pos += 4
            if pos + ln > n:
                raise ValueError("truncated OP_PUSHDATA4 payload")
            out.append(("PUSH", script[pos : pos + ln]))
            pos += ln
        else:
            out.append(("OP", op))
    return out


def decode_script_num(data: bytes) -> int:
    """Decode Bitcoin minimal CScriptNum (signed little-endian with sign bit on MSB)."""
    if not data:
        return 0
    neg = bool(data[-1] & 0x80)
    raw = bytearray(data)
    raw[-1] &= 0x7F
    val = int.from_bytes(raw, "little")
    return -val if neg else val


def tapleaf_hash(script: bytes) -> bytes:
    assert len(script) < 253
    return tagged_hash("TapLeaf", [b"\xc0", bytes([len(script)]), script])


def tapbranch_hash(a: bytes, b: bytes) -> bytes:
    return tagged_hash("TapBranch", [a, b] if a <= b else [b, a])


# ============================================================================
# 4. Full Independent Pure-Python SHRINCS Verifier (Height 11, 2,048 Leaves + One-Time FORS)
# ============================================================================

WOTS_NIBBLES = 64
WOTS_CSUM_NIBBLES = 3
WOTS_CHAINS = WOTS_NIBBLES + WOTS_CSUM_NIBBLES  # 67
WOTS_HASH_LEN = 16
PK_SEED_LEN = 16
SHRINCS_TREE_HEIGHT = 11
SHRINCS_STATEFUL_LEAVES = 1 << SHRINCS_TREE_HEIGHT  # 2,048
SHRINCS_STATEFUL_SIG_BYTES = 1 + 4 + 32 + WOTS_CHAINS * WOTS_HASH_LEN + SHRINCS_TREE_HEIGHT * 32  # 1461

# FORS emergency fallback: k = 16 trees x 2^8 leaves (128-bit classical / 64-bit PQ due to Grover
# over attacker-chosen rand_salt and 16-byte hash elements; strictly one-time-only).
FORS_TREES = 16
FORS_HEIGHT = 8
FORS_ELEM_LEN = 16
SHRINCS_FORS_SIG_BYTES = 1 + 32 + 32 + FORS_TREES * (FORS_ELEM_LEN + FORS_HEIGHT * FORS_ELEM_LEN)  # 2369


def wots_nibbles_with_checksum(digest: bytes) -> List[int]:
    assert len(digest) == 32
    nibs: List[int] = []
    csum = 0
    for b in digest:
        hi = b >> 4
        lo = b & 0x0F
        nibs.append(hi)
        nibs.append(lo)
        csum += (15 - hi) + (15 - lo)
    nibs.append((csum >> 8) & 0x0F)
    nibs.append((csum >> 4) & 0x0F)
    nibs.append(csum & 0x0F)
    assert len(nibs) == WOTS_CHAINS
    return nibs


def wots_chain(
    pk_seed: bytes, seed: bytes, start: int, steps: int, leaf_idx: int, chain_idx: int
) -> bytes:
    cur = seed
    leaf_be = struct.pack(">I", leaf_idx)
    for step in range(start, start + steps):
        h = tagged_hash(
            "BarkShield/SHRINCS/WOTS/v2",
            [pk_seed, leaf_be, bytes([chain_idx, step]), cur],
        )
        cur = h[:WOTS_HASH_LEN]
    return cur


def shrincs_merkle_parent(
    pk_seed: bytes, tree_height: int, node_idx: int, left: bytes, right: bytes
) -> bytes:
    return tagged_hash(
        "BarkShield/SHRINCS/Node/v3",
        [pk_seed, bytes([tree_height]), struct.pack(">I", node_idx), left, right],
    )


def fors_leaf_pk(pk_seed: bytes, sk: bytes, tree_idx: int, leaf_idx: int) -> bytes:
    h = tagged_hash(
        "BarkShield/SHRINCS/FORS/PK/v2",
        [pk_seed, struct.pack(">I", tree_idx), struct.pack(">I", leaf_idx), sk],
    )
    return h[:FORS_ELEM_LEN]


def fors_parent(
    pk_seed: bytes, tree_idx: int, height: int, node_idx: int, left: bytes, right: bytes
) -> bytes:
    h = tagged_hash(
        "BarkShield/SHRINCS/FORS/Node/v3",
        [pk_seed, bytes([tree_idx, height]), struct.pack(">I", node_idx), left, right],
    )
    return h[:FORS_ELEM_LEN]


def shrincs_verify(pk_bytes: bytes, digest: bytes, sig_bytes: bytes) -> bool:
    """Bit-for-bit independent pure-Python verifier for `ShrincsHashSigner::verify_digest` (height 11)."""
    if len(pk_bytes) != PK_SEED_LEN + 32 or len(digest) != 32 or len(sig_bytes) == 0:
        return False
    pk_seed = pk_bytes[:PK_SEED_LEN]
    expected_root = pk_bytes[PK_SEED_LEN:]
    mode = sig_bytes[0]

    if mode == 0x00:
        if len(sig_bytes) != SHRINCS_STATEFUL_SIG_BYTES:
            return False
        leaf_idx = struct.unpack_from(">I", sig_bytes, 1)[0]
        if leaf_idx >= SHRINCS_STATEFUL_LEAVES:
            return False
        fallback_root = sig_bytes[5:37]
        nibs = wots_nibbles_with_checksum(digest)
        all_pks = bytearray()
        off = 37
        for c in range(WOTS_CHAINS):
            sig_el = sig_bytes[off : off + WOTS_HASH_LEN]
            off += WOTS_HASH_LEN
            pk_el = wots_chain(pk_seed, sig_el, nibs[c], 15 - nibs[c], leaf_idx, c)
            all_pks.extend(pk_el)
        node = tagged_hash(
            "BarkShield/SHRINCS/LeafPK/v2",
            [pk_seed, struct.pack(">I", leaf_idx), bytes(all_pks)],
        )
        idx = leaf_idx
        for h in range(SHRINCS_TREE_HEIGHT):
            sib = sig_bytes[off : off + 32]
            off += 32
            parent_idx = idx >> 1
            if (idx & 1) == 0:
                node = shrincs_merkle_parent(pk_seed, h, parent_idx, node, sib)
            else:
                node = shrincs_merkle_parent(pk_seed, h, parent_idx, sib, node)
            idx = parent_idx
        assert off == len(sig_bytes)
        recomputed = tagged_hash(
            "BarkShield/SHRINCS/CombinedPK/v2",
            [pk_seed, node, fallback_root],
        )
        return recomputed == expected_root

    if mode == 0x01:
        if len(sig_bytes) != SHRINCS_FORS_SIG_BYTES:
            return False
        stateful_root = sig_bytes[1:33]
        rand_salt = sig_bytes[33:65]
        idx_hash = tagged_hash(
            "BarkShield/SHRINCS/FORS/Idx/v2",
            [pk_seed, rand_salt, digest],
        )
        off = 65
        fors_roots_concat = bytearray()
        for t in range(FORS_TREES):
            sk = sig_bytes[off : off + FORS_ELEM_LEN]
            off += FORS_ELEM_LEN
            idx = idx_hash[t]
            node = fors_leaf_pk(pk_seed, sk, t, idx)
            for h in range(FORS_HEIGHT):
                sib = sig_bytes[off : off + FORS_ELEM_LEN]
                off += FORS_ELEM_LEN
                parent_idx = idx >> 1
                if (idx & 1) == 0:
                    node = fors_parent(pk_seed, t, h, parent_idx, node, sib)
                else:
                    node = fors_parent(pk_seed, t, h, parent_idx, sib, node)
                idx = parent_idx
            fors_roots_concat.extend(node)
        assert off == len(sig_bytes)
        fallback_root = tagged_hash(
            "BarkShield/SHRINCS/FallbackRoot/v2",
            [pk_seed, bytes(fors_roots_concat)],
        )
        recomputed = tagged_hash(
            "BarkShield/SHRINCS/CombinedPK/v2",
            [pk_seed, stateful_root, fallback_root],
        )
        return recomputed == expected_root

    return False


# ============================================================================
# 5. Canonical BSHW v1 Wire Reader, Full BulletproofRange51, AggregatedBulletproof51 & KVAC
# ============================================================================

WIRE_MAGIC = b"BSHW"
WIRE_VERSION = 1

BP_N = 64
BP_LOG_N = 6
VALUE_BITS = 51
VALUE_BOUND = 1 << VALUE_BITS


class WireReader:
    def __init__(self, data: bytes, framed: bool = True):
        self.buf = data
        self.pos = 0
        if framed:
            magic = self.read_fixed(4)
            if magic != WIRE_MAGIC:
                raise ValueError(f"bad wire magic {magic!r}, expected {WIRE_MAGIC!r}")
            ver = self.read_u8()
            if ver != WIRE_VERSION:
                raise ValueError(f"unsupported wire version {ver}")

    def read_fixed(self, n: int) -> bytes:
        if self.pos + n > len(self.buf):
            raise ValueError("wire EOF")
        s = self.buf[self.pos : self.pos + n]
        self.pos += n
        return s

    def read_u8(self) -> int:
        return self.read_fixed(1)[0]

    def read_u16(self) -> int:
        return struct.unpack(">H", self.read_fixed(2))[0]

    def read_u32(self) -> int:
        return struct.unpack(">I", self.read_fixed(4))[0]

    def read_u64(self) -> int:
        return struct.unpack(">Q", self.read_fixed(8))[0]

    def read_bytes(self) -> bytes:
        ln = self.read_u32()
        return self.read_fixed(ln)

    def read_secp_point_bytes(self) -> bytes:
        b = self.read_fixed(33)
        SECP256K1.decompress(b)
        return b

    def read_secp_point(self) -> Tuple[int, int]:
        pt = SECP256K1.decompress(self.read_fixed(33))
        assert pt is not None
        return pt

    def read_secp_scalar(self) -> int:
        s = int.from_bytes(self.read_fixed(32), "big")
        if s >= SECP_N:
            raise ValueError("non-canonical secp256k1 scalar")
        return s

    def read_opt_secp_scalar(self) -> Optional[int]:
        tag = self.read_u8()
        if tag == 0:
            return None
        if tag == 1:
            return self.read_secp_scalar()
        raise ValueError(f"invalid opt scalar tag {tag}")

    def read_bool(self) -> bool:
        b = self.read_u8()
        if b == 0:
            return False
        if b == 1:
            return True
        raise ValueError(f"invalid bool byte {b}")

    def read_point(self, curve: PrimeCurve) -> Tuple[int, int]:
        pt = curve.decompress(self.read_fixed(curve.plen))
        assert pt is not None
        return pt

    def read_scalar(self, curve: PrimeCurve) -> int:
        s = int.from_bytes(self.read_fixed(curve.slen), "big")
        if s >= curve.n:
            raise ValueError(f"non-canonical {curve.name} scalar")
        return s

    def read_opt_scalar(self, curve: PrimeCurve) -> Optional[int]:
        tag = self.read_u8()
        if tag == 0:
            return None
        if tag == 1:
            return self.read_scalar(curve)
        raise ValueError(f"invalid opt scalar tag {tag}")

    def read_outpoint(self) -> Tuple[bytes, int]:
        txid = self.read_fixed(32)
        vout = self.read_u32()
        return (txid, vout)

    def ensure_eof(self) -> None:
        if self.pos != len(self.buf):
            raise ValueError(f"trailing wire bytes: {len(self.buf) - self.pos}")


def kvac_gens(curve: PrimeCurve) -> Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]:
    """Exact NUMS generators (G, H, H_nf) matching `KvacGens<G>::standard()` (`kvac.rs`)."""
    g = curve.G
    h = curve.hash_to_curve("BarkShield/KVAC/H/v1", b"pedersen-blinding-generator")
    h_nf = curve.hash_to_curve("BarkShield/KVAC/H_nf/v1", b"nullifier-generator")
    return g, h, h_nf


def compute_bp_gens(
    curve: PrimeCurve, n_slots: int
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]], bytes]:
    """Derive deterministic NUMS Bulletproof generators and `H(g_vec || h_vec)` (`bulletproof.rs`)."""
    g_vec: List[Tuple[int, int]] = []
    h_vec: List[Tuple[int, int]] = []
    for i in range(n_slots):
        idx = struct.pack(">I", i)
        g_vec.append(curve.hash_to_curve("BarkShield/BP51/G/v1", idx))
        h_vec.append(curve.hash_to_curve("BarkShield/BP51/H/v1", idx))
    gens_hash = compute_bp_gens_hash(curve, g_vec, h_vec)
    return g_vec, h_vec, gens_hash


def compute_bp_gens_hash(
    curve: PrimeCurve,
    g_slice: Sequence[Tuple[int, int]],
    h_slice: Sequence[Tuple[int, int]],
) -> bytes:
    """Exact match to `compute_bp_gens_hash` (`bulletproof.rs`)."""
    assert len(g_slice) == len(h_slice)
    tag_h = sha256_fast(b"BarkShield/BP51/Gens/v2")
    eng = hashlib.sha256()
    eng.update(tag_h)
    eng.update(tag_h)
    name_b = curve.name.encode("ascii")
    eng.update(struct.pack(">I", len(name_b)))
    eng.update(name_b)
    eng.update(struct.pack(">I", len(g_slice)))
    for pt in g_slice:
        eng.update(curve.compress(pt))
    for pt in h_slice:
        eng.update(curve.compress(pt))
    return eng.digest()


class BpTranscript:
    """Exact raw 32-byte SHA-256 Fiat-Shamir transcript (`BpTranscript<G>` in `bulletproof.rs`)."""

    def __init__(
        self,
        curve: PrimeCurve,
        bp_gens_hash: bytes,
        n_slots: int,
        m_outputs: int,
        real_commit_count: int,
        context: bytes,
        g_base: Tuple[int, int],
        h_base: Tuple[int, int],
        commits: Sequence[Tuple[int, int]],
    ):
        self.curve = curve
        commits_buf = bytearray(struct.pack(">I", len(commits)))
        for c in commits:
            commits_buf.extend(curve.compress(c))
        name_b = curve.name.encode("ascii")
        self.state = tagged_hash(
            "BarkShield/BP51/Transcript/Init/v2",
            [
                struct.pack(">I", len(name_b)),
                name_b,
                bp_gens_hash,
                struct.pack(">I", n_slots),
                struct.pack(">I", m_outputs),
                struct.pack(">I", real_commit_count),
                struct.pack(">I", VALUE_BITS),
                struct.pack(">Q", len(context)),
                context,
                curve.compress(g_base),
                curve.compress(h_base),
                bytes(commits_buf),
            ],
        )

    def absorb(self, label: str, data: bytes) -> None:
        lb = label.encode("ascii")
        self.state = tagged_hash(
            "BarkShield/BP51/Transcript/Absorb/v2",
            [
                self.state,
                struct.pack(">I", len(lb)),
                lb,
                struct.pack(">Q", len(data)),
                data,
            ],
        )

    def absorb_point(self, label: str, pt: Tuple[int, int]) -> None:
        self.absorb(label, self.curve.compress(pt))

    def absorb_scalar(self, label: str, sc: int) -> None:
        self.absorb(label, sc.to_bytes(self.curve.slen, "big"))

    def challenge_nonzero(self, label: str) -> int:
        lb = label.encode("ascii")
        lb_len = struct.pack(">I", len(lb))
        for ctr in range(0, 1 << 32):
            ctr_b = struct.pack(">I", ctr)
            c = self.curve.hash_to_scalar(
                "BarkShield/BP51/Transcript/Challenge/v2",
                [self.state, lb_len, lb, ctr_b],
            )
            if c != 0:
                self.state = tagged_hash(
                    "BarkShield/BP51/Transcript/Ratchet/v2",
                    [self.state, lb_len, lb, ctr_b, c.to_bytes(self.curve.slen, "big")],
                )
                return c
        raise RuntimeError("BpTranscript failed to sample non-zero challenge")


def compute_delta_m(q: int, y: int, z: int, m: int) -> int:
    """Exact `delta_m(y, z) = (z - z^2) * <1^N, y^N> - (sum_{j=0}^{m-1} z^{3+j}) * (2^51 - 1)`."""
    n = BP_N * m
    sum_y = 0
    y_pow = 1
    for _ in range(n):
        sum_y = (sum_y + y_pow) % q
        y_pow = (y_pow * y) % q
    z_sq = (z * z) % q
    sum_z_pows = 0
    z_pow = (z_sq * z) % q
    for _ in range(m):
        sum_z_pows = (sum_z_pows + z_pow) % q
        z_pow = (z_pow * z) % q
    return ((z - z_sq) * sum_y - sum_z_pows * (VALUE_BOUND - 1)) % q


def parse_bulletproof_raw(
    curve: PrimeCurve, raw: bytes, m: int
) -> Dict[str, object]:
    """Strictly parse canonical `BulletproofRange51` (m=1) or `AggregatedBulletproof51` (m in {1,2,4})."""
    if m not in (1, 2, 4):
        raise ValueError(f"unsupported bulletproof multiplicity m={m}")
    log_n = BP_LOG_N + (m.bit_length() - 1)
    expected_len = (4 + 2 * log_n) * curve.plen + 5 * curve.slen
    if len(raw) != expected_len:
        raise ValueError(f"{curve.name} m={m} bulletproof len {len(raw)} != {expected_len}")

    off = 0

    def read_pt() -> Tuple[int, int]:
        nonlocal off
        pt = curve.decompress(raw[off : off + curve.plen], allow_identity=False)
        assert pt is not None
        off += curve.plen
        return pt

    def read_sc() -> int:
        nonlocal off
        sc = int.from_bytes(raw[off : off + curve.slen], "big")
        if sc >= curve.n:
            raise ValueError(f"non-canonical scalar in {curve.name} bulletproof")
        off += curve.slen
        return sc

    a = read_pt()
    s_pt = read_pt()
    t1 = read_pt()
    t2 = read_pt()
    l_vec = [read_pt() for _ in range(log_n)]
    r_vec = [read_pt() for _ in range(log_n)]
    tau_x = read_sc()
    mu = read_sc()
    t_hat = read_sc()
    a_final = read_sc()
    b_final = read_sc()
    assert off == len(raw)

    return {
        "m": m,
        "log_n": log_n,
        "a": a,
        "s": s_pt,
        "t1": t1,
        "t2": t2,
        "l_vec": l_vec,
        "r_vec": r_vec,
        "tau_x": tau_x,
        "mu": mu,
        "t_hat": t_hat,
        "a_final": a_final,
        "b_final": b_final,
    }


def verify_bulletproof_crypto(
    curve: PrimeCurve,
    g_vec: Sequence[Tuple[int, int]],
    h_vec: Sequence[Tuple[int, int]],
    bp_gens_hash: bytes,
    g_base: Tuple[int, int],
    h_base: Tuple[int, int],
    commits: Sequence[Tuple[int, int]],
    context: bytes,
    raw: bytes,
    m: int,
) -> bool:
    """
    FULL cryptographic pure-Python verifier for `BulletproofRange51` (m=1) & `AggregatedBulletproof51` (m=1,2,4).

    Independently verifies:
      - Canonical curve membership & canonical scalars,
      - Raw 32 B SHA-256 `BpTranscript` binding `bp_gens_hash`, group name, `g_base`, `h_base`, `commits`,
      - Check 1 (exact polynomial commitment equation):
            `(t_hat - delta) * G + tau_x * H - sum_j z^{2+j} * V_j - x * T1 - x^2 * T2 == O`
      - Check 2 (exact `log_n`-round collapsed `O(N)` IPA equation via Pippenger MSM):
            `sum_i (a_f * s_i + z) * g_i
             + sum_i ((b_f * s_{n-1-i} - z^{2+j} * d_ell) * y^{-i} - z) * h_i
             + (a_f * b_f - t_hat) * u_chal * G + mu * H
             - A - x * S - sum_k (u_k^2 * L_k + u_k^{-2} * R_k) == O`
    """
    if not commits or len(commits) > 4:
        return False
    expected_m = 1 << (len(commits) - 1).bit_length()
    if m != expected_m or m not in (1, 2, 4):
        return False
    try:
        pr = parse_bulletproof_raw(curve, raw, m)
    except ValueError:
        return False

    n = BP_N * m
    log_n: int = pr["log_n"]  # type: ignore[assignment]
    if len(g_vec) < n or len(h_vec) < n:
        return False

    a: Tuple[int, int] = pr["a"]  # type: ignore[assignment]
    s_pt: Tuple[int, int] = pr["s"]  # type: ignore[assignment]
    t1: Tuple[int, int] = pr["t1"]  # type: ignore[assignment]
    t2: Tuple[int, int] = pr["t2"]  # type: ignore[assignment]
    l_vec: List[Tuple[int, int]] = pr["l_vec"]  # type: ignore[assignment]
    r_vec: List[Tuple[int, int]] = pr["r_vec"]  # type: ignore[assignment]
    tau_x: int = pr["tau_x"]  # type: ignore[assignment]
    mu: int = pr["mu"]  # type: ignore[assignment]
    t_hat: int = pr["t_hat"]  # type: ignore[assignment]
    a_final: int = pr["a_final"]  # type: ignore[assignment]
    b_final: int = pr["b_final"]  # type: ignore[assignment]

    padded_commits = list(commits) + [h_base] * (m - len(commits))

    # 1. Replay strong raw-SHA-256 Fiat-Shamir transcript identically to Rust `BpTranscript`
    tr = BpTranscript(curve, bp_gens_hash, n, m, len(commits), context, g_base, h_base, padded_commits)
    tr.absorb_point("A", a)
    tr.absorb_point("S", s_pt)
    y = tr.challenge_nonzero("y")
    z = tr.challenge_nonzero("z")

    tr.absorb_point("T1", t1)
    tr.absorb_point("T2", t2)
    x = tr.challenge_nonzero("x")

    tr.absorb_scalar("t_hat", t_hat)
    tr.absorb_scalar("tau_x", tau_x)
    tr.absorb_scalar("mu", mu)
    u_chal = tr.challenge_nonzero("u_chal")

    u: List[int] = []
    for j in range(log_n):
        tr.absorb_point(f"L{j}", l_vec[j])
        tr.absorb_point(f"R{j}", r_vec[j])
        u.append(tr.challenge_nonzero(f"u{j}"))

    q = curve.n
    z_sq = (z * z) % q
    x_sq = (x * x) % q
    delta = compute_delta_m(q, y, z, m)

    # 2. Check 1 (polynomial commitment equation):
    #    (t_hat - delta)*G + tau_x*H - sum_{j=0}^{m-1} z^{2+j}*V_j - x*T1 - x^2*T2 == O
    chk1_pts: List[AffPoint] = [g_base, h_base, curve.neg(t1), curve.neg(t2)]
    chk1_scs: List[int] = [(t_hat - delta) % q, tau_x, x, x_sq]
    z_j = z_sq
    for c_j in padded_commits:
        chk1_pts.append(curve.neg(c_j))
        chk1_scs.append(z_j)
        z_j = (z_j * z) % q
    if curve.msm(chk1_pts, chk1_scs) is not None:
        return False

    # 3. Check 2 (collapsed log_n-round IPA equation):
    y_inv = pow(y, -1, q)
    u_inv = [pow(uj, -1, q) for uj in u]
    u_sq = [(uj * uj) % q for uj in u]
    u_inv_sq = [(uij * uij) % q for uij in u_inv]

    s = [0] * n
    s0 = 1
    for uij in u_inv:
        s0 = (s0 * uij) % q
    s[0] = s0
    for i in range(1, n):
        lg = i.bit_length() - 1
        k = 1 << lg
        round_j = log_n - 1 - lg
        s[i] = (s[i - k] * u_sq[round_j]) % q

    chk2_pts: List[AffPoint] = []
    chk2_scs: List[int] = []

    for i in range(n):
        chk2_pts.append(g_vec[i])
        chk2_scs.append((a_final * s[i] + z) % q)

    y_inv_pow = 1
    z_j_pow = z_sq
    for j in range(m):
        base = j * BP_N
        for ell in range(BP_N):
            i = base + ell
            coeff = (b_final * s[n - 1 - i]) % q
            if ell < VALUE_BITS:
                coeff = (coeff - z_j_pow * (1 << ell)) % q
            chk2_pts.append(h_vec[i])
            chk2_scs.append((coeff * y_inv_pow - z) % q)
            y_inv_pow = (y_inv_pow * y_inv) % q
        z_j_pow = (z_j_pow * z) % q

    chk2_pts.append(g_base)
    chk2_scs.append(((a_final * b_final - t_hat) * u_chal) % q)
    chk2_pts.append(h_base)
    chk2_scs.append(mu)
    chk2_pts.append(curve.neg(s_pt))
    chk2_scs.append(x)
    chk2_pts.append(curve.neg(a))
    chk2_scs.append(1)
    for k in range(log_n):
        chk2_pts.append(curve.neg(l_vec[k]))
        chk2_scs.append(u_sq[k])
        chk2_pts.append(curve.neg(r_vec[k]))
        chk2_scs.append(u_inv_sq[k])

    return curve.msm(chk2_pts, chk2_scs) is None


# Full Pure-Python CMZ14 KVAC `ValueReissueProof` Verifier (`kvac.rs`)


def kvac_blind_req_challenge(
    curve: PrimeCurve,
    g: Tuple[int, int],
    h: Tuple[int, int],
    context: bytes,
    revealed_m1: Optional[int],
    user_pk: Tuple[int, int],
    ct1: Tuple[Tuple[int, int], Tuple[int, int]],
    ct2: Tuple[Tuple[int, int], Tuple[int, int]],
    a_pk: AffPoint,
    a_11: AffPoint,
    a_12: AffPoint,
    a_21: AffPoint,
    a_22: AffPoint,
) -> int:
    name_b = curve.name.encode("ascii")
    rev_flag = b"\x01" if revealed_m1 is not None else b"\x00"
    rev_bytes = revealed_m1.to_bytes(curve.slen, "big") if revealed_m1 is not None else bytes(curve.slen)
    return curve.hash_to_scalar(
        "BarkShield/KVAC/BlindReq/v2",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(context)),
            context,
            curve.compress(g),
            curve.compress(h),
            rev_flag,
            rev_bytes,
            curve.compress(user_pk),
            curve.compress(ct1[0]),
            curve.compress(ct1[1]),
            curve.compress(ct2[0]),
            curve.compress(ct2[1]),
            curve.compress(a_pk),
            curve.compress(a_11),
            curve.compress(a_12),
            curve.compress(a_21),
            curve.compress(a_22),
        ],
    )


def kvac_show_challenge(
    curve: PrimeCurve,
    g: Tuple[int, int],
    h: Tuple[int, int],
    h_nf: Tuple[int, int],
    pp_bytes: bytes,
    context: bytes,
    revealed_m1: Optional[int],
    u_bar: Tuple[int, int],
    c_m1: Tuple[int, int],
    c_m2: Tuple[int, int],
    c_u_prime: Tuple[int, int],
    nullifier: Tuple[int, int],
    pedersen_val: Tuple[int, int],
    a_v: AffPoint,
    a_cm1: AffPoint,
    a_cm2: AffPoint,
    a_nf: AffPoint,
    a_ped: AffPoint,
) -> int:
    name_b = curve.name.encode("ascii")
    rev_flag = b"\x01" if revealed_m1 is not None else b"\x00"
    rev_bytes = revealed_m1.to_bytes(curve.slen, "big") if revealed_m1 is not None else bytes(curve.slen)
    return curve.hash_to_scalar(
        "BarkShield/KVAC/Show/v2",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(context)),
            context,
            curve.compress(g),
            curve.compress(h),
            curve.compress(h_nf),
            pp_bytes,
            rev_flag,
            rev_bytes,
            curve.compress(u_bar),
            curve.compress(c_m1),
            curve.compress(c_m2),
            curve.compress(c_u_prime),
            curve.compress(nullifier),
            curve.compress(pedersen_val),
            curve.compress(a_v),
            curve.compress(a_cm1),
            curve.compress(a_cm2),
            curve.compress(a_nf),
            curve.compress(a_ped),
        ],
    )


def kvac_out_eq_challenge(
    curve: PrimeCurve,
    g: Tuple[int, int],
    h: Tuple[int, int],
    range_ctx: bytes,
    user_pk: Tuple[int, int],
    ct1: Tuple[Tuple[int, int], Tuple[int, int]],
    pedersen_out: Tuple[int, int],
    t_c1: AffPoint,
    t_c2: AffPoint,
    t_ped: AffPoint,
) -> int:
    name_b = curve.name.encode("ascii")
    return curve.hash_to_scalar(
        "BarkShield/KVAC/OutEq/v2",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(range_ctx)),
            range_ctx,
            curve.compress(g),
            curve.compress(h),
            curve.compress(user_pk),
            curve.compress(ct1[0]),
            curve.compress(ct1[1]),
            curve.compress(pedersen_out),
            curve.compress(t_c1),
            curve.compress(t_c2),
            curve.compress(t_ped),
        ],
    )


def kvac_balance_challenge(
    curve: PrimeCurve,
    g: Tuple[int, int],
    h: Tuple[int, int],
    context: bytes,
    inputs: Sequence[Dict[str, object]],
    outputs: Sequence[Dict[str, object]],
    public_out_sats: int,
    fee_sats: int,
    delta_p: AffPoint,
    t_bal: AffPoint,
) -> int:
    binding = bytearray()
    binding.extend(struct.pack(">I", len(inputs)))
    for inp in inputs:
        binding.extend(curve.compress(inp["nullifier"]))  # type: ignore[arg-type]
        binding.extend(curve.compress(inp["pedersen_val"]))  # type: ignore[arg-type]
    binding.extend(struct.pack(">I", len(outputs)))
    for out in outputs:
        binding.extend(curve.compress(out["pedersen_out"]))  # type: ignore[arg-type]
    name_b = curve.name.encode("ascii")
    return curve.hash_to_scalar(
        "BarkShield/KVAC/Balance/v3",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(context)),
            context,
            curve.compress(g),
            curve.compress(h),
            bytes(binding),
            struct.pack(">Q", public_out_sats),
            struct.pack(">Q", fee_sats),
            curve.compress(delta_p),
            curve.compress(t_bal),
        ],
    )


def decode_value_reissue_secp(wire_bytes: bytes) -> Dict[str, object]:
    """Strictly decode a framed `BSHW\\x01` `ValueReissueProof<Secp256k1Group>`."""
    vr = WireReader(wire_bytes, framed=True)
    n_in = vr.read_u32()
    if not (1 <= n_in <= 16):
        raise ValueError(f"invalid ValueReissueProof input count {n_in}")
    inputs: List[Dict[str, object]] = []
    for _ in range(n_in):
        inputs.append(
            {
                "u_bar": vr.read_secp_point(),
                "c_m1": vr.read_secp_point(),
                "c_m2": vr.read_secp_point(),
                "c_u_prime": vr.read_secp_point(),
                "nullifier": vr.read_secp_point(),
                "pedersen_val": vr.read_secp_point(),
                "revealed_m1": vr.read_opt_secp_scalar(),
                "chal": vr.read_secp_scalar(),
                "s_m1": vr.read_secp_scalar(),
                "s_m2": vr.read_secp_scalar(),
                "s_z1": vr.read_secp_scalar(),
                "s_z2": vr.read_secp_scalar(),
                "s_r": vr.read_secp_scalar(),
                "s_rho": vr.read_secp_scalar(),
            }
        )
    n_out = vr.read_u32()
    if n_out > 16:
        raise ValueError(f"invalid ValueReissueProof output count {n_out}")
    outputs: List[Dict[str, object]] = []
    for _ in range(n_out):
        user_pk = vr.read_secp_point()
        ct1 = (vr.read_secp_point(), vr.read_secp_point())
        ct2 = (vr.read_secp_point(), vr.read_secp_point())
        revealed_m1 = vr.read_opt_secp_scalar()
        challenge = vr.read_secp_scalar()
        resp_k = vr.read_secp_scalar()
        resp_m1 = vr.read_secp_scalar()
        resp_m2 = vr.read_secp_scalar()
        resp_r1 = vr.read_secp_scalar()
        resp_r2 = vr.read_secp_scalar()
        pedersen_out = vr.read_secp_point()
        range_mode = vr.read_u8()
        if range_mode == 0x02:
            bp_raw: Optional[bytes] = vr.read_fixed(688)
        elif range_mode == 0x03:
            bp_raw = None
        else:
            raise ValueError(f"unexpected range_mode 0x{range_mode:02x} in compact ValueReissueProof")
        eq_chal = vr.read_secp_scalar()
        eq_s_m1 = vr.read_secp_scalar()
        eq_s_r1 = vr.read_secp_scalar()
        eq_s_rho = vr.read_secp_scalar()
        outputs.append(
            {
                "user_pk": user_pk,
                "ct1": ct1,
                "ct2": ct2,
                "revealed_m1": revealed_m1,
                "challenge": challenge,
                "resp_k": resp_k,
                "resp_m1": resp_m1,
                "resp_m2": resp_m2,
                "resp_r1": resp_r1,
                "resp_r2": resp_r2,
                "pedersen_out": pedersen_out,
                "range_mode": range_mode,
                "bp_raw": bp_raw,
                "eq_chal": eq_chal,
                "eq_s_m1": eq_s_m1,
                "eq_s_r1": eq_s_r1,
                "eq_s_rho": eq_s_rho,
            }
        )
    agg_tag = vr.read_u8()
    if agg_tag == 0:
        agg_bp_raw: Optional[bytes] = None
    elif agg_tag == 1:
        agg_bp_raw = vr.read_bytes()
    else:
        raise ValueError(f"invalid agg_bulletproof tag {agg_tag}")
    public_out_sats = vr.read_u64()
    fee_sats = vr.read_u64()
    bal_chal = vr.read_secp_scalar()
    bal_s_rho = vr.read_secp_scalar()
    vr.ensure_eof()

    return {
        "inputs": inputs,
        "outputs": outputs,
        "agg_bp_raw": agg_bp_raw,
        "public_out_sats": public_out_sats,
        "fee_sats": fee_sats,
        "bal_chal": bal_chal,
        "bal_s_rho": bal_s_rho,
    }


def verify_value_reissue_secp_crypto(
    proof: Dict[str, object],
    gens: Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]],
    bp_g_vec: Sequence[Tuple[int, int]],
    bp_h_vec: Sequence[Tuple[int, int]],
    bp_gens_hash: bytes,
    pp: Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]],
    sk_x: Tuple[int, int, int],
    context: bytes,
) -> None:
    """
    FULL cryptographic verification of `ValueReissueProof<Secp256k1Group>` (`kvac.rs::verify_value_reissue`):
      1. Every input `ShowPresentation`: CMZ14 `MAC_GGM` algebraic check + 5-equation Schnorr NIZK + distinct nullifiers
      2. Every output `BlindIssueRequest`: 5-equation ElGamal Schnorr NIZK
      3. Every output embedded `BulletproofRange51`: full Check 1 + 6-round collapsed IPA Check 2
      4. Every output `OutEq`: 3-equation ElGamal-to-Pedersen `m1` equality NIZK
      5. `Balance`: zero-sum Pedersen conservation Schnorr NIZK (`sum(in) - sum(out) - (pub + fee)*G`)
    """
    c = SECP256K1
    g, h, h_nf = gens
    c_x0, x1_pub, x2_pub = pp
    x0, x1, x2 = sk_x
    pp_bytes = c.compress(c_x0) + c.compress(x1_pub) + c.compress(x2_pub)

    inputs: List[Dict[str, object]] = proof["inputs"]  # type: ignore[assignment]
    outputs: List[Dict[str, object]] = proof["outputs"]  # type: ignore[assignment]
    pub_out: int = proof["public_out_sats"]  # type: ignore[assignment]
    fee: int = proof["fee_sats"]  # type: ignore[assignment]

    if not (1 <= len(inputs) <= 16) or len(outputs) > 16:
        raise ValueError("KVAC reissue item count out of bounds")
    if pub_out >= VALUE_BOUND or fee >= VALUE_BOUND:
        raise ValueError("KVAC reissue public_out or fee exceeds 51-bit bound")

    # 1. Verify all input ShowPresentations + CMZ14 MAC algebraic equation
    seen_nfs = set()
    sum_in_p: AffPoint = None
    for inp in inputs:
        if inp["revealed_m1"] is not None:
            raise ValueError("hidden KVAC input must not reveal m1")
        nf: Tuple[int, int] = inp["nullifier"]  # type: ignore[assignment]
        nf_b = c.compress(nf)
        if nf_b in seen_nfs:
            raise ValueError("duplicate nullifier in ValueReissueProof")
        seen_nfs.add(nf_b)

        u_bar: Tuple[int, int] = inp["u_bar"]  # type: ignore[assignment]
        c_m1: Tuple[int, int] = inp["c_m1"]  # type: ignore[assignment]
        c_m2: Tuple[int, int] = inp["c_m2"]  # type: ignore[assignment]
        c_u_prime: Tuple[int, int] = inp["c_u_prime"]  # type: ignore[assignment]
        ped_val: Tuple[int, int] = inp["pedersen_val"]  # type: ignore[assignment]
        chal: int = inp["chal"]  # type: ignore[assignment]
        s_m1: int = inp["s_m1"]  # type: ignore[assignment]
        s_m2: int = inp["s_m2"]  # type: ignore[assignment]
        s_z1: int = inp["s_z1"]  # type: ignore[assignment]
        s_z2: int = inp["s_z2"]  # type: ignore[assignment]
        s_r: int = inp["s_r"]  # type: ignore[assignment]
        s_rho: int = inp["s_rho"]  # type: ignore[assignment]

        # MAC_GGM algebraic relation: v_check = x0*u_bar + x1*c_m1 + x2*c_m2 - c_u_prime
        v_check = c.msm([u_bar, c_m1, c_m2, c.neg(c_u_prime)], [x0, x1, x2, 1])
        a_v = c.msm([x1_pub, x2_pub, c.neg(g), c.neg(v_check)], [s_z1, s_z2, s_r, chal])
        a_cm1 = c.msm([u_bar, h, c.neg(c_m1)], [s_m1, s_z1, chal])
        a_cm2 = c.msm([u_bar, h, c.neg(c_m2)], [s_m2, s_z2, chal])
        a_nf = c.msm([h_nf, c.neg(nf)], [s_m2, chal])
        a_ped = c.msm([g, h, c.neg(ped_val)], [s_m1, s_rho, chal])

        expected_show = kvac_show_challenge(
            c, g, h, h_nf, pp_bytes, context, None,
            u_bar, c_m1, c_m2, c_u_prime, nf, ped_val,
            a_v, a_cm1, a_cm2, a_nf, a_ped,
        )
        if expected_show != chal:
            raise ValueError("KVAC Show Schnorr / MAC_GGM verification failed")
        sum_in_p = c.add(sum_in_p, ped_val)

    # 2, 3, 4. Verify every output BlindIssueRequest + embedded BulletproofRange51 + OutEq
    sum_out_p: AffPoint = None
    for idx, out in enumerate(outputs):
        if out["revealed_m1"] is not None:
            raise ValueError("hidden KVAC output must not reveal m1")
        user_pk: Tuple[int, int] = out["user_pk"]  # type: ignore[assignment]
        ct1: Tuple[Tuple[int, int], Tuple[int, int]] = out["ct1"]  # type: ignore[assignment]
        ct2: Tuple[Tuple[int, int], Tuple[int, int]] = out["ct2"]  # type: ignore[assignment]
        ch: int = out["challenge"]  # type: ignore[assignment]
        rk: int = out["resp_k"]  # type: ignore[assignment]
        rm1: int = out["resp_m1"]  # type: ignore[assignment]
        rm2: int = out["resp_m2"]  # type: ignore[assignment]
        rr1: int = out["resp_r1"]  # type: ignore[assignment]
        rr2: int = out["resp_r2"]  # type: ignore[assignment]

        a_pk = c.msm([g, c.neg(user_pk)], [rk, ch])
        a_11 = c.msm([g, c.neg(ct1[0])], [rr1, ch])
        a_12 = c.msm([g, user_pk, c.neg(ct1[1])], [rm1, rr1, ch])
        a_21 = c.msm([g, c.neg(ct2[0])], [rr2, ch])
        a_22 = c.msm([g, user_pk, c.neg(ct2[1])], [rm2, rr2, ch])
        exp_req = kvac_blind_req_challenge(
            c, g, h, context, None, user_pk, ct1, ct2, a_pk, a_11, a_12, a_21, a_22
        )
        if exp_req != ch:
            raise ValueError("KVAC output BlindIssueRequest Schnorr verification failed")

        ped_out: Tuple[int, int] = out["pedersen_out"]  # type: ignore[assignment]
        range_ctx = context + struct.pack(">I", idx)

        bp_raw: Optional[bytes] = out["bp_raw"]  # type: ignore[assignment]
        if bp_raw is None:
            raise ValueError("expected embedded BulletproofRange51 in compact ValueReissueProof")
        if not verify_bulletproof_crypto(
            c, bp_g_vec, bp_h_vec, bp_gens_hash, g, h, [ped_out], range_ctx, bp_raw, 1
        ):
            raise ValueError("KVAC output embedded BulletproofRange51 verification failed")

        eq_ch: int = out["eq_chal"]  # type: ignore[assignment]
        eq_sm1: int = out["eq_s_m1"]  # type: ignore[assignment]
        eq_sr1: int = out["eq_s_r1"]  # type: ignore[assignment]
        eq_srho: int = out["eq_s_rho"]  # type: ignore[assignment]
        t_c1 = c.msm([g, c.neg(ct1[0])], [eq_sr1, eq_ch])
        t_c2 = c.msm([g, user_pk, c.neg(ct1[1])], [eq_sm1, eq_sr1, eq_ch])
        t_ped = c.msm([g, h, c.neg(ped_out)], [eq_sm1, eq_srho, eq_ch])
        exp_eq = kvac_out_eq_challenge(c, g, h, range_ctx, user_pk, ct1, ped_out, t_c1, t_c2, t_ped)
        if exp_eq != eq_ch:
            raise ValueError("KVAC OutEq ElGamal-to-Pedersen m1 equality verification failed")

        sum_out_p = c.add(sum_out_p, ped_out)

    # 5. Verify Balance zero-sum Pedersen conservation proof
    pub_total = pub_out + fee
    delta_p = c.sub(c.sub(sum_in_p, sum_out_p), c.smul(pub_total, g))
    bal_ch: int = proof["bal_chal"]  # type: ignore[assignment]
    bal_s_rho: int = proof["bal_s_rho"]  # type: ignore[assignment]
    t_bal = c.msm([h, c.neg(delta_p)], [bal_s_rho, bal_ch])
    exp_bal = kvac_balance_challenge(
        c, g, h, context, inputs, outputs, pub_out, fee, delta_p, t_bal
    )
    if exp_bal != bal_ch:
        raise ValueError("KVAC Balance zero-sum Pedersen conservation verification failed")


def decode_blind_issue_request_secp(wire_bytes: bytes) -> Dict[str, object]:
    """Decode framed `BSHW\\x01` `BlindIssueRequest<Secp256k1Group>`."""
    r = WireReader(wire_bytes, framed=True)
    req = {
        "user_pk": r.read_secp_point(),
        "ct1": (r.read_secp_point(), r.read_secp_point()),
        "ct2": (r.read_secp_point(), r.read_secp_point()),
        "revealed_m1": r.read_opt_secp_scalar(),
        "challenge": r.read_secp_scalar(),
        "resp_k": r.read_secp_scalar(),
        "resp_m1": r.read_secp_scalar(),
        "resp_m2": r.read_secp_scalar(),
        "resp_r1": r.read_secp_scalar(),
        "resp_r2": r.read_secp_scalar(),
    }
    r.ensure_eof()
    return req


def decode_blind_issue_response_secp(wire_bytes: bytes) -> Dict[str, object]:
    """Decode framed `BSHW\\x01` `BlindIssueResponse<Secp256k1Group>`."""
    r = WireReader(wire_bytes, framed=True)
    resp = {
        "u": r.read_secp_point(),
        "e1_tilde": r.read_secp_point(),
        "e2_tilde": r.read_secp_point(),
        "p_cx0": r.read_secp_point(),
        "p_x1": r.read_secp_point(),
        "p_x2": r.read_secp_point(),
        "chal": r.read_secp_scalar(),
        "s_b": r.read_secp_scalar(),
        "s_bx0": r.read_secp_scalar(),
        "s_bx1": r.read_secp_scalar(),
        "s_bx2": r.read_secp_scalar(),
        "s_bx0_blind": r.read_secp_scalar(),
        "s_r_iss": r.read_secp_scalar(),
    }
    r.ensure_eof()
    return resp


def verify_honest_issue_nizk(
    gens: Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]],
    pp: Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]],
    req: Dict[str, object],
    resp: Dict[str, object],
    context: bytes,
) -> None:
    """
    Independent pure-Python verification of ALL 9 equations of `BarkShield/KVAC/HonestIssue/v3`
    (`kvac.rs::user_verify_and_unblind`), proving the ASP used committed `pp = (C_x0, X1_pub, X2_pub)`
    and fresh ElGamal re-randomization `r_iss` with zero rogue per-user tagging keys.
    """
    c = SECP256K1
    g, h, _ = gens
    c_x0, x1_pub, x2_pub = pp
    pp_bytes = c.compress(c_x0) + c.compress(x1_pub) + c.compress(x2_pub)

    user_pk: Tuple[int, int] = req["user_pk"]  # type: ignore[assignment]
    ct1: Tuple[Tuple[int, int], Tuple[int, int]] = req["ct1"]  # type: ignore[assignment]
    ct2: Tuple[Tuple[int, int], Tuple[int, int]] = req["ct2"]  # type: ignore[assignment]

    u: Tuple[int, int] = resp["u"]  # type: ignore[assignment]
    e1_tilde: Tuple[int, int] = resp["e1_tilde"]  # type: ignore[assignment]
    e2_tilde: Tuple[int, int] = resp["e2_tilde"]  # type: ignore[assignment]
    p_cx0: Tuple[int, int] = resp["p_cx0"]  # type: ignore[assignment]
    p_x1: Tuple[int, int] = resp["p_x1"]  # type: ignore[assignment]
    p_x2: Tuple[int, int] = resp["p_x2"]  # type: ignore[assignment]
    chal: int = resp["chal"]  # type: ignore[assignment]
    s_b: int = resp["s_b"]  # type: ignore[assignment]
    s_bx0: int = resp["s_bx0"]  # type: ignore[assignment]
    s_bx1: int = resp["s_bx1"]  # type: ignore[assignment]
    s_bx2: int = resp["s_bx2"]  # type: ignore[assignment]
    s_bx0_blind: int = resp["s_bx0_blind"]  # type: ignore[assignment]
    s_r_iss: int = resp["s_r_iss"]  # type: ignore[assignment]

    # 9-equation Schnorr verification (exact match to `kvac.rs::user_verify_and_unblind`):
    t_u = c.msm([g, c.neg(u)], [s_b, chal])
    t_b_cx0 = c.msm([c_x0, c.neg(p_cx0)], [s_b, chal])
    t_b_x1 = c.msm([x1_pub, c.neg(p_x1)], [s_b, chal])
    t_b_x2 = c.msm([x2_pub, c.neg(p_x2)], [s_b, chal])
    t_cx0 = c.msm([g, h, c.neg(p_cx0)], [s_bx0, s_bx0_blind, chal])
    t_x1 = c.msm([h, c.neg(p_x1)], [s_bx1, chal])
    t_x2 = c.msm([h, c.neg(p_x2)], [s_bx2, chal])
    t_e1 = c.msm([g, ct1[0], ct2[0], c.neg(e1_tilde)], [s_r_iss, s_bx1, s_bx2, chal])
    t_e2 = c.msm(
        [user_pk, g, ct1[1], ct2[1], c.neg(e2_tilde)],
        [s_r_iss, s_bx0, s_bx1, s_bx2, chal],
    )

    name_b = c.name.encode("ascii")
    expected = c.hash_to_scalar(
        "BarkShield/KVAC/HonestIssue/v3",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(context)),
            context,
            c.compress(g),
            c.compress(h),
            pp_bytes,
            c.compress(user_pk),
            c.compress(ct1[0]),
            c.compress(ct1[1]),
            c.compress(ct2[0]),
            c.compress(ct2[1]),
            c.compress(u),
            c.compress(p_cx0),
            c.compress(p_x1),
            c.compress(p_x2),
            c.compress(e1_tilde),
            c.compress(e2_tilde),
            c.compress(t_u),
            c.compress(t_b_cx0),
            c.compress(t_b_x1),
            c.compress(t_b_x2),
            c.compress(t_cx0),
            c.compress(t_x1),
            c.compress(t_x2),
            c.compress(t_e1),
            c.compress(t_e2),
        ],
    )
    if expected != chal:
        raise ValueError("KVAC 9-equation HonestIssue/v3 NIZK verification failed")


# ============================================================================
# 6. Full Independent Pure-Python KoalaBear F_{p^5} & WHIR-STARK Verifier
# ============================================================================

KOALA_P = 0x7F000001  # 2^31 - 2^24 + 1 = 2,130,706,433
KOALA_W24 = 0x6AC49F88  # 3^127 mod KOALA_P
KOALA_W = 3
KOALA_INV_TWO = (KOALA_P + 1) // 2

Fp5 = Tuple[int, int, int, int, int]
FP5_ZERO: Fp5 = (0, 0, 0, 0, 0)
FP5_ONE: Fp5 = (1, 0, 0, 0, 0)
FP5_BASIS: Tuple[Fp5, ...] = (
    (1, 0, 0, 0, 0),
    (0, 1, 0, 0, 0),
    (0, 0, 1, 0, 0),
    (0, 0, 0, 1, 0),
    (0, 0, 0, 0, 1),
)


def fp_inv(a: int) -> int:
    if a % KOALA_P == 0:
        raise ZeroDivisionError("Fp division by zero")
    return pow(a, KOALA_P - 2, KOALA_P)


def fp_two_adic_root(log_n: int) -> int:
    assert 0 <= log_n <= 24
    w = KOALA_W24
    for _ in range(log_n, 24):
        w = (w * w) % KOALA_P
    return w


def fp5_from_fp(x: int) -> Fp5:
    return (x % KOALA_P, 0, 0, 0, 0)


def fp5_add(a: Fp5, b: Fp5) -> Fp5:
    p = KOALA_P
    return (
        (a[0] + b[0]) % p,
        (a[1] + b[1]) % p,
        (a[2] + b[2]) % p,
        (a[3] + b[3]) % p,
        (a[4] + b[4]) % p,
    )


def fp5_sub(a: Fp5, b: Fp5) -> Fp5:
    p = KOALA_P
    return (
        (a[0] - b[0]) % p,
        (a[1] - b[1]) % p,
        (a[2] - b[2]) % p,
        (a[3] - b[3]) % p,
        (a[4] - b[4]) % p,
    )


def fp5_neg(a: Fp5) -> Fp5:
    p = KOALA_P
    return (
        (-a[0]) % p,
        (-a[1]) % p,
        (-a[2]) % p,
        (-a[3]) % p,
        (-a[4]) % p,
    )


def fp5_scale(a: Fp5, s: int) -> Fp5:
    p = KOALA_P
    return (
        (a[0] * s) % p,
        (a[1] * s) % p,
        (a[2] * s) % p,
        (a[3] * s) % p,
        (a[4] * s) % p,
    )


def fp5_mul(a: Fp5, b: Fp5) -> Fp5:
    """Exact multiplication in F_p[X] / (X^5 + X^2 - 1)."""
    p = KOALA_P
    a0, a1, a2, a3, a4 = a
    b0, b1, b2, b3, b4 = b
    d0 = a0 * b0
    d1 = a0 * b1 + a1 * b0
    d2 = a0 * b2 + a1 * b1 + a2 * b0
    d3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
    d4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
    d5 = a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
    d6 = a2 * b4 + a3 * b3 + a4 * b2
    d7 = a3 * b4 + a4 * b3
    d8 = a4 * b4
    return (
        (d0 + d5 - d8) % p,
        (d1 + d6) % p,
        (d2 - d5 + d7 + d8) % p,
        (d3 - d6 + d8) % p,
        (d4 - d7) % p,
    )


def _poly_trim(a: List[int]) -> List[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def _poly_sub(a: List[int], b: List[int]) -> List[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % KOALA_P for i in range(n)]
    return _poly_trim(out)


def _poly_mul(a: List[int], b: List[int]) -> List[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % KOALA_P
    return _poly_trim(out)


def _poly_divmod(a: List[int], b: List[int]) -> Tuple[List[int], List[int]]:
    r = list(a)
    _poly_trim(r)
    db = len(b) - 1
    inv_lb = fp_inv(b[-1])
    if len(r) < len(b):
        return [], r
    q = [0] * (len(r) - db)
    while len(r) >= len(b):
        deg_diff = len(r) - len(b)
        coef = (r[-1] * inv_lb) % KOALA_P
        q[deg_diff] = coef
        for i in range(len(b)):
            r[deg_diff + i] = (r[deg_diff + i] - coef * b[i]) % KOALA_P
        _poly_trim(r)
    return _poly_trim(q), r


def fp5_inv(a: Fp5) -> Fp5:
    """Independent polynomial Extended Euclidean Algorithm inversion in F_p[X]/(X^5 + X^2 - 1)."""
    if a == FP5_ZERO:
        raise ZeroDivisionError("Fp5 division by zero")
    r0 = [KOALA_P - 1, 0, 1, 0, 0, 1]  # X^5 + X^2 - 1
    r1 = _poly_trim(list(a))
    t0: List[int] = []
    t1: List[int] = [1]
    while r1:
        q, rem = _poly_divmod(r0, r1)
        r0, r1 = r1, rem
        t0, t1 = t1, _poly_sub(t0, _poly_mul(q, t1))
    if len(r0) != 1 or r0[0] == 0:
        raise ValueError("Fp5 element not invertible")
    inv_lead = fp_inv(r0[0])
    res = [(c * inv_lead) % KOALA_P for c in t0]
    res.extend([0] * (5 - len(res)))
    out: Fp5 = (res[0], res[1], res[2], res[3], res[4])
    if fp5_mul(a, out) != FP5_ONE:
        raise AssertionError("Fp5 inversion self-check failed")
    return out


# 31-bit LSB-first canonical bit-packing (exact match to `koala.rs`)


def pack_fp_slice(elems: Sequence[int]) -> bytes:
    out = bytearray()
    acc = 0
    bits = 0
    for e in elems:
        acc |= (e & 0x7FFFFFFF) << bits
        bits += 31
        while bits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            bits -= 8
    if bits > 0:
        out.append(acc & 0xFF)
    return bytes(out)


def unpack_fp_slice(data: bytes, offset: int, count: int) -> Tuple[List[int], int]:
    need_bytes = (count * 31 + 7) // 8
    if offset + need_bytes > len(data):
        raise ValueError("unpack_fp_slice: EOF")
    out: List[int] = []
    acc = 0
    bits = 0
    pos = offset
    for _ in range(count):
        while bits < 31:
            acc |= data[pos] << bits
            pos += 1
            bits += 8
        v = acc & 0x7FFFFFFF
        if v >= KOALA_P:
            raise ValueError(f"unpack_fp_slice: non-canonical Fp element {v} >= KOALA_P")
        out.append(v)
        acc >>= 31
        bits -= 31
    if acc != 0:
        raise ValueError("unpack_fp_slice: non-zero high padding bits (malleability rejected)")
    return out, offset + need_bytes


def pack_fp5_slice(elems: Sequence[Fp5]) -> bytes:
    flat: List[int] = []
    for e in elems:
        flat.extend(e)
    return pack_fp_slice(flat)


def unpack_fp5_slice(data: bytes, offset: int, count: int) -> Tuple[List[Fp5], int]:
    flat, new_off = unpack_fp_slice(data, offset, count * 5)
    out: List[Fp5] = [
        (flat[5 * i], flat[5 * i + 1], flat[5 * i + 2], flat[5 * i + 3], flat[5 * i + 4])
        for i in range(count)
    ]
    return out, new_off


# Domain-separated Fiat-Shamir Transcript & PoW verifier (exact match to `transcript.rs`)


class Transcript:
    def __init__(self, domain_sep: bytes):
        self.state: bytes = sha256_fast(domain_sep)
        self.counter: int = 0

    def absorb_bytes(self, tag: int, data: bytes) -> None:
        buf = self.state + bytes([tag]) + struct.pack("<Q", len(data)) + data
        self.state = sha256_fast(buf)
        self.counter = 0

    def absorb_fp5(self, tag: int, x: Fp5) -> None:
        self.absorb_bytes(tag, struct.pack("<5I", *x))

    def squeeze_bytes32(self) -> bytes:
        block = bytearray(64)
        block[0:32] = self.state
        block[32] = 0x01  # Distinct squeeze domain tag (vs 0x02 for PoW)
        block[33:41] = struct.pack("<Q", self.counter)
        block[41] = 0x80
        block[62] = 0x01
        block[63] = 0x48  # 41 bytes = 328 bits = 0x0148
        st = sha256_compress(SHA256_IV, bytes(block))
        self.counter += 1
        return struct.pack(">8I", *st)

    def challenge_fp(self) -> int:
        while True:
            b = self.squeeze_bytes32()
            for off in range(0, 32, 4):
                v = struct.unpack_from("<I", b, off)[0] & 0x7FFFFFFF
                if v < KOALA_P:
                    return v

    def challenge_fp5(self) -> Fp5:
        return (
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
        )

    def challenge_fp5_nonzero(self) -> Fp5:
        while True:
            v = self.challenge_fp5()
            if v != FP5_ZERO:
                return v

    def challenge_fp5_not_one(self) -> Fp5:
        while True:
            v = self.challenge_fp5()
            if v != FP5_ONE:
                return v

    def challenge_ood_fp5(self) -> Fp5:
        while True:
            z = self.challenge_fp5()
            if z[1] != 0 or z[2] != 0 or z[3] != 0 or z[4] != 0:
                return z

    def challenge_indices(self, count: int, bits: int) -> List[int]:
        mask = (1 << bits) - 1
        out: List[int] = []
        while len(out) < count:
            b = self.squeeze_bytes32()
            for off in range(0, 32, 4):
                if len(out) == count:
                    break
                out.append(struct.unpack_from("<I", b, off)[0] & mask)
        return out

    @staticmethod
    def leading_zero_bits_u32(val: int) -> int:
        if val == 0:
            return 32
        return 32 - val.bit_length()

    def verify_pow(self, nonce: int, pow_bits: int) -> None:
        if pow_bits > 0:
            if pow_bits > 64:
                raise ValueError("transcript: pow_bits exceeds 64")
            block = bytearray(64)
            block[0:32] = self.state
            block[32] = 0x02  # Distinct PoW domain tag (vs 0x01 for squeeze)
            block[33:41] = struct.pack("<Q", self.counter)
            block[41:49] = struct.pack("<Q", nonce)
            block[49] = 0x80
            block[62] = 0x01
            block[63] = 0x88  # 49 bytes = 392 bits = 0x0188
            st = sha256_compress(SHA256_IV, bytes(block))
            leading = (
                32 + self.leading_zero_bits_u32(st[1])
                if st[0] == 0
                else self.leading_zero_bits_u32(st[0])
            )
            if leading < pow_bits:
                raise ValueError(
                    f"transcript: invalid PoW nonce (got {leading} leading zero bits < {pow_bits})"
                )
        self.absorb_bytes(0xEE, struct.pack("<Q", nonce))


# Octopus Merged Merkle Tree Verifier with `MERKLE_NODE_IV` (`octopus_merkle.rs`)

MERKLE_NODE_IV_DOMAIN = b"BarkShield/WHIR/MerkleNode/IV/v1"
MERKLE_NODE_IV: Tuple[int, ...] = derive_iv_u32(MERKLE_NODE_IV_DOMAIN)


def hash_leaf_hw(domain_tag: int, payload: bytes) -> bytes:
    return sha256_fast(bytes([domain_tag]) + payload)


def hash_node_hw(left32: bytes, right32: bytes, digest_bytes: int) -> bytes:
    block = bytearray(64)
    block[0:digest_bytes] = left32[:digest_bytes]
    block[32 : 32 + digest_bytes] = right32[:digest_bytes]
    st = sha256_compress(MERKLE_NODE_IV, bytes(block))
    out = bytearray(struct.pack(">8I", *st))
    for i in range(digest_bytes, 32):
        out[i] = 0
    return bytes(out)


def verify_octopus(
    expected_root: bytes,
    height: int,
    digest_bytes: int,
    sorted_unique_indices: Sequence[int],
    leaf_hashes: Sequence[bytes],
    siblings_bytes: bytes,
) -> int:
    if not sorted_unique_indices or len(sorted_unique_indices) != len(leaf_hashes):
        raise ValueError("octopus: invalid leaf count")
    num_leaves = 1 << height
    for a, b in zip(sorted_unique_indices, sorted_unique_indices[1:]):
        if a >= b:
            raise ValueError("octopus: indices not strictly sorted")
    if sorted_unique_indices[-1] >= num_leaves:
        raise ValueError("octopus: index out of range")
    if len(siblings_bytes) % digest_bytes != 0:
        raise ValueError("octopus: unaligned siblings")

    cur: List[Tuple[int, bytes]] = [
        (idx, h[:digest_bytes] + b"\x00" * (32 - digest_bytes))
        for idx, h in zip(sorted_unique_indices, leaf_hashes)
    ]
    sib_pos = 0
    hash_count = 0

    for _lvl in range(height):
        nxt: List[Tuple[int, bytes]] = []
        i = 0
        n_cur = len(cur)
        while i < n_cur:
            idx, h = cur[i]
            sib_idx = idx ^ 1
            if i + 1 < n_cur and cur[i + 1][0] == sib_idx:
                h_sib = cur[i + 1][1]
                i += 2
            else:
                if sib_pos + digest_bytes > len(siblings_bytes):
                    raise ValueError("octopus: truncated siblings")
                h_sib = siblings_bytes[sib_pos : sib_pos + digest_bytes] + b"\x00" * (
                    32 - digest_bytes
                )
                sib_pos += digest_bytes
                i += 1
            left, right = (h, h_sib) if (idx & 1) == 0 else (h_sib, h)
            parent = hash_node_hw(left, right, digest_bytes)
            hash_count += 1
            nxt.append((idx >> 1, parent))
        cur = nxt

    if sib_pos != len(siblings_bytes):
        raise ValueError("octopus: trailing unused sibling bytes")
    if len(cur) != 1 or cur[0][0] != 0:
        raise ValueError("octopus: did not converge to root")
    if cur[0][1][:digest_bytes] != expected_root[:digest_bytes]:
        raise ValueError("octopus: root mismatch")
    return hash_count


# Polynomial & Coset Folding Helpers (`koala.rs`, `whir_pcs.rs`, `spartan_whir.rs`)


def bit_reverse(x: int, bits: int) -> int:
    res = 0
    for _ in range(bits):
        res = (res << 1) | (x & 1)
        x >>= 1
    return res


def fold_bitrev_coset(
    coset_evals: Sequence[Fp5], coset_idx: int, domain_log2: int, alphas: Sequence[Fp5]
) -> Tuple[Fp5, int]:
    k = len(alphas)
    assert len(coset_evals) == (1 << k)
    if domain_log2 <= 24:
        sub_log2, local_leaf, shift = domain_log2, coset_idx, 1
    else:
        local_bits = 24 - k
        coset_c = coset_idx >> local_bits
        local_leaf = coset_idx & ((1 << local_bits) - 1)
        sub_log2 = 24
        shift = pow(KOALA_W, coset_c, KOALA_P)

    w_dom = fp_two_adic_root(sub_log2)
    base_idx = local_leaf << k
    xs = [
        (shift * pow(w_dom, bit_reverse(base_idx + off, sub_log2), KOALA_P)) % KOALA_P
        for off in range(1 << k)
    ]
    vals = list(coset_evals)
    for alpha in alphas:
        one_minus_a = fp5_sub(FP5_ONE, alpha)
        half = len(vals) // 2
        nxt_vals: List[Fp5] = []
        nxt_xs: List[int] = []
        for j in range(half):
            f_pos = vals[2 * j]
            f_neg = vals[2 * j + 1]
            x = xs[2 * j]
            if xs[2 * j + 1] != (-x) % KOALA_P:
                raise AssertionError("bit-reversed coset pair invariant (x, -x) violated")
            f_even = fp5_scale(fp5_add(f_pos, f_neg), KOALA_INV_TWO)
            f_odd = fp5_scale(fp5_sub(f_pos, f_neg), (KOALA_INV_TWO * fp_inv(x)) % KOALA_P)
            nxt_vals.append(fp5_add(fp5_mul(one_minus_a, f_even), fp5_mul(alpha, f_odd)))
            nxt_xs.append((x * x) % KOALA_P)
        vals = nxt_vals
        xs = nxt_xs
    assert len(vals) == 1
    return vals[0], xs[0]


def build_eq_table(r: Sequence[Fp5]) -> List[Fp5]:
    eq: List[Fp5] = [FP5_ONE]
    for ri in r:
        omr = fp5_sub(FP5_ONE, ri)
        cur_len = len(eq)
        for i in range(cur_len):
            v = eq[i]
            eq[i] = fp5_mul(v, omr)
            eq.append(fp5_mul(v, ri))
    return eq


def build_pow_eq_table(z: Sequence[Fp5]) -> List[Fp5]:
    w: List[Fp5] = [FP5_ONE]
    for zi in z:
        cur_len = len(w)
        for i in range(cur_len):
            w.append(fp5_mul(w[i], zi))
    return w


def eval_multilinear_fp5(coeffs: Sequence[Fp5], z: Sequence[Fp5]) -> Fp5:
    w = build_pow_eq_table(z)
    acc = FP5_ZERO
    for c, wi in zip(coeffs, w):
        acc = fp5_add(acc, fp5_mul(c, wi))
    return acc


def eval_univariate_fp5(coeffs: Sequence[Fp5], y: Fp5) -> Fp5:
    acc = FP5_ZERO
    for c in reversed(coeffs):
        acc = fp5_add(fp5_mul(acc, y), c)
    return acc


def eval_deg2_012(g0: Fp5, g1: Fp5, g2: Fp5, alpha: Fp5) -> Fp5:
    a1 = fp5_sub(alpha, FP5_ONE)
    a2 = fp5_sub(alpha, fp5_from_fp(2))
    l0 = fp5_scale(fp5_mul(a1, a2), KOALA_INV_TWO)
    l1 = fp5_neg(fp5_mul(alpha, a2))
    l2 = fp5_scale(fp5_mul(alpha, a1), KOALA_INV_TWO)
    return fp5_add(fp5_add(fp5_mul(g0, l0), fp5_mul(g1, l1)), fp5_mul(g2, l2))


def eval_deg_n(g: Sequence[Fp5], alpha: Fp5) -> Fp5:
    n = len(g)
    diff = [fp5_sub(alpha, fp5_from_fp(i)) for i in range(n)]
    pref = [FP5_ONE] * n
    for i in range(1, n):
        pref[i] = fp5_mul(pref[i - 1], diff[i - 1])
    suff = [FP5_ONE] * n
    for i in range(n - 2, -1, -1):
        suff[i] = fp5_mul(suff[i + 1], diff[i + 1])
    fact = [1] * n
    for i in range(1, n):
        fact[i] = (fact[i - 1] * i) % KOALA_P
    acc = FP5_ZERO
    for i in range(n):
        denom = (fact[i] * fact[n - 1 - i]) % KOALA_P
        if ((n - 1 - i) & 1) == 1:
            denom = (-denom) % KOALA_P
        w_i = fp_inv(denom)
        acc = fp5_add(acc, fp5_mul(g[i], fp5_scale(fp5_mul(pref[i], suff[i]), w_i)))
    return acc


def eval_frac_gate(p_vals: Sequence[Fp5], q_vals: Sequence[Fp5]) -> Tuple[Fp5, Fp5]:
    k = len(p_vals)
    pref = [FP5_ONE] * k
    for i in range(1, k):
        pref[i] = fp5_mul(pref[i - 1], q_vals[i - 1])
    prod_q = fp5_mul(pref[k - 1], q_vals[k - 1])
    suff = FP5_ONE
    sum_p = FP5_ZERO
    for i in range(k - 1, -1, -1):
        sum_p = fp5_add(sum_p, fp5_mul(p_vals[i], fp5_mul(pref[i], suff)))
        suff = fp5_mul(suff, q_vals[i])
    return sum_p, prod_q


def mle_point_to_whir_pow_point(r: Sequence[Fp5]) -> Tuple[Fp5, List[Fp5]]:
    scale = FP5_ONE
    u: List[Fp5] = []
    for ri in r:
        omr = fp5_sub(FP5_ONE, ri)
        scale = fp5_mul(scale, omr)
        u.append(fp5_mul(ri, fp5_inv(omr)))
    return scale, u


# ZkPolyLayout & CFS17 Mask Linear Terms (`spartan_whir.rs`)

LOGUP_BOT_K = 5
LOGUP_BOT_DEG = 5
LOGUP_UP_K = 4
LOGUP_UP_DEG = 4
SC1_DEG = 2
LOGUP_BLIND_BUCKETS = 8
LOGUP_BLIND_PAIRS = 20


def next_power_of_two(x: int) -> int:
    if x <= 1:
        return 1
    return 1 << (x - 1).bit_length()


def logup_gkr_n_bot(l_len: int, t_len: int) -> int:
    total = l_len + t_len
    real_buckets = (total + LOGUP_BOT_K - 1) // LOGUP_BOT_K
    return max(16, next_power_of_two(real_buckets + LOGUP_BLIND_BUCKETS))


def logup_gkr_m_top(m_bot: int) -> int:
    return 2 if (m_bot & 1) == 0 else 3


class ZkPolyLayout:
    SUBCUBE_SLICES = 1024
    SUBCUBE_BLIND_LEN = 16

    def __init__(self, num_priv: int, t_len: int, l_len: int, num_constraints: int):
        self.num_priv = num_priv
        self.t_len = t_len
        self.log_c = max(2, next_power_of_two(num_constraints)).bit_length() - 1
        self.n_bot = logup_gkr_n_bot(l_len, t_len)
        self.m_bot = self.n_bot.bit_length() - 1
        self.m_top = logup_gkr_m_top(self.m_bot)

        self.logup_blind_start = num_priv + t_len
        self.sc1_mask_start = self.logup_blind_start + LOGUP_BLIND_PAIRS * 2
        cursor = self.sc1_mask_start + 5 * (1 + self.log_c * SC1_DEG)

        self.gkr_mask_starts: List[Tuple[int, int, int]] = []
        m_cur = self.m_top
        while m_cur < self.m_bot:
            self.gkr_mask_starts.append((cursor, m_cur, LOGUP_UP_DEG))
            cursor += 5 * (1 + m_cur * LOGUP_UP_DEG)
            m_cur += 2
        self.gkr_mask_starts.append((cursor, self.m_bot, LOGUP_BOT_DEG))
        cursor += 5 * (1 + self.m_bot * LOGUP_BOT_DEG)
        self.sc3_mask_start = cursor

        log_w = 12
        while True:
            n_w = 1 << log_w
            if log_w >= 18:
                num_slices = self.SUBCUBE_SLICES
                slice_sz = n_w // num_slices
                blind_per_slice = self.SUBCUBE_BLIND_LEN
            else:
                num_slices = min(256, n_w // 32)
                slice_sz = n_w // num_slices
                blind_per_slice = slice_sz // 2
            data_per_slice = slice_sz - blind_per_slice
            total_data_slots = self.sc3_mask_start + 5 * (1 + log_w * 2)
            if total_data_slots <= num_slices * data_per_slice:
                self.log_w = log_w
                self.n_w = n_w
                self.slice_sz = slice_sz
                self.blind_per_slice = blind_per_slice
                self.data_per_slice = data_per_slice
                break
            log_w += 1

    @staticmethod
    def subcube_blind_start(log_w: int, c: int) -> int:
        if log_w >= 19:
            s = c & 3
            j = c >> 2
            b = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7
            q = ((c >> 5) + s) & 3
            return b * 64 + q * 16
        b = ((c >> 4) + ((c >> 3) & 1) + (c & 3) * (c >> 6) + ((c >> 2) & 3) * (c >> 8)) & 3
        q = ((c & 3) + (c >> 2) + (c >> 6)) & 3
        return b * 64 + q * 16

    def blind_start_in_slice(self, c: int) -> int:
        if self.log_w >= 18:
            return self.subcube_blind_start(self.log_w, c)
        return (c & 1) * self.blind_per_slice

    def slot_to_poly_idx(self, slot: int) -> int:
        c = slot // self.data_per_slice
        rem = slot % self.data_per_slice
        bs = self.blind_start_in_slice(c)
        off = rem if rem < bs else rem + self.blind_per_slice
        return c * self.slice_sz + off


def cfs_mask_linear_terms_plain(
    layout: ZkPolyLayout,
    start_slot: int,
    m: int,
    deg: int,
    r: Sequence[Fp5],
    lam_sum: Fp5,
    lam_eval: Fp5,
) -> List[Tuple[int, Fp5]]:
    """Exact match to `cfs_mask_linear_terms(..., eq_tau=None, ...)` for SC3 mask opening."""
    out: List[Tuple[int, Fp5]] = []

    def push_fp5(slot_base: int, w: Fp5) -> None:
        for b_idx in range(5):
            out.append((layout.slot_to_poly_idx(slot_base + b_idx), fp5_mul(w, FP5_BASIS[b_idx])))

    pow_m = pow(2, m, KOALA_P)
    pow_m1 = pow(2, m - 1, KOALA_P)
    push_fp5(start_slot, fp5_add(fp5_scale(lam_sum, pow_m), lam_eval))
    slot = start_slot + 5
    sum_part = fp5_scale(lam_sum, pow_m1)
    for i in range(m):
        rp = r[i]
        for _j in range(deg):
            push_fp5(slot, fp5_add(sum_part, fp5_mul(lam_eval, rp)))
            slot += 5
            rp = fp5_mul(rp, r[i])
    return out


def absorb_whir_config(tr: Transcript, num_vars: int, cfg: Dict[str, object]) -> None:
    fold_ks: List[int] = cfg["fold_ks"]  # type: ignore[assignment]
    inv_rates: List[int] = cfg["inv_rate_log2s"]  # type: ignore[assignment]
    queries: List[int] = cfg["queries"]  # type: ignore[assignment]
    pow_bits: List[int] = cfg["pow_bits"]  # type: ignore[assignment]
    buf = bytearray()
    buf.extend(struct.pack("<4I", num_vars, cfg["digest_bytes"], cfg["ood_samples"], len(fold_ks)))
    for k in fold_ks:
        buf.extend(struct.pack("<I", k))
    for r in inv_rates:
        buf.extend(struct.pack("<I", r))
    for q in queries:
        buf.extend(struct.pack("<I", q))
    for p in pow_bits:
        buf.extend(struct.pack("<I", p))
    tr.absorb_bytes(0x05, bytes(buf))


def whir_verify_chained(
    num_vars: int,
    cfg: Dict[str, object],
    tr: Transcript,
    root0: bytes,
    z: Sequence[Fp5],
    claimed_v: Fp5,
    extra_sparse: Optional[Tuple[Sequence[Tuple[int, Fp5]], Fp5]],
    proof_bytes: bytes,
) -> Dict[str, object]:
    """Independent pure-Python verifier for `whir_verify_chained` (`whir_pcs.rs`)."""
    digest_bytes: int = cfg["digest_bytes"]  # type: ignore[assignment]
    ood_samples: int = cfg["ood_samples"]  # type: ignore[assignment]
    fold_ks: List[int] = cfg["fold_ks"]  # type: ignore[assignment]
    inv_rates: List[int] = cfg["inv_rate_log2s"]  # type: ignore[assignment]
    queries: List[int] = cfg["queries"]  # type: ignore[assignment]
    pow_bits: List[int] = cfg["pow_bits"]  # type: ignore[assignment]
    num_rounds = len(fold_ks)

    pos = 0

    def read_u32() -> int:
        nonlocal pos
        if pos + 4 > len(proof_bytes):
            raise ValueError("whir: eof u32")
        v = struct.unpack_from("<I", proof_bytes, pos)[0]
        pos += 4
        return v

    def read_u64() -> int:
        nonlocal pos
        if pos + 8 > len(proof_bytes):
            raise ValueError("whir: eof u64")
        v = struct.unpack_from("<Q", proof_bytes, pos)[0]
        pos += 8
        return v

    def read_bytes(ln: int) -> bytes:
        nonlocal pos
        if pos + ln > len(proof_bytes):
            raise ValueError("whir: eof bytes")
        s = proof_bytes[pos : pos + ln]
        pos += ln
        return s

    def read_fp(cnt: int) -> List[int]:
        nonlocal pos
        vals, pos = unpack_fp_slice(proof_bytes, pos, cnt)
        return vals

    def read_fp5(cnt: int) -> List[Fp5]:
        nonlocal pos
        vals, pos = unpack_fp5_slice(proof_bytes, pos, cnt)
        return vals

    absorb_whir_config(tr, num_vars, cfg)
    tr.absorb_bytes(0x02, root0[:digest_bytes])
    for zi in z:
        tr.absorb_fp5(0x03, zi)
    tr.absorb_fp5(0x04, claimed_v)

    cur_sum = claimed_v
    cur_vars = num_vars
    all_alphas: List[Fp5] = []
    verifier_hashes = 0
    pow_offsets: List[int] = []
    unique_queries: List[int] = []
    ood_count_verified = 0

    constraints: List[Tuple[int, Fp5, str, object]] = [(0, FP5_ONE, "full", list(z))]
    if extra_sparse is not None:
        terms, extra_val = extra_sparse
        tr.absorb_fp5(0x06, extra_val)
        gamma_extra = tr.challenge_fp5()
        constraints.append((0, gamma_extra, "sparse", list(terms)))
        cur_sum = fp5_add(cur_sum, fp5_mul(gamma_extra, extra_val))

    def verify_sc(k: int) -> List[Fp5]:
        nonlocal cur_sum
        flat = read_fp5(k * 2)
        alphas: List[Fp5] = []
        for i in range(k):
            g0 = flat[2 * i]
            g2 = flat[2 * i + 1]
            g1 = fp5_sub(cur_sum, g0)
            tr.absorb_fp5(0x10, g0)
            tr.absorb_fp5(0x11, g2)
            alpha = tr.challenge_fp5()
            cur_sum = eval_deg2_012(g0, g1, g2, alpha)
            alphas.append(alpha)
            all_alphas.append(alpha)
        return alphas

    prev_alphas = verify_sc(fold_ks[0])
    prev_root = root0[:digest_bytes] + b"\x00" * (32 - digest_bytes)
    prev_dom_log2 = num_vars + inv_rates[0]
    prev_k = fold_ks[0]
    prev_is_base = True
    cur_vars -= fold_ks[0]

    for r in range(1, num_rounds):
        root_r_slice = read_bytes(digest_bytes)
        root_r = root_r_slice + b"\x00" * (32 - digest_bytes)
        tr.absorb_bytes(0x20, root_r_slice)

        ood_pts: List[Fp5] = []
        for _ in range(ood_samples):
            z_ood = tr.challenge_ood_fp5()
            if z_ood[1] == 0 and z_ood[2] == 0 and z_ood[3] == 0 and z_ood[4] == 0:
                raise ValueError("whir: OOD point fell inside base field F_p")
            ood_pts.append(z_ood)
            ood_count_verified += 1
        ood_vals = read_fp5(ood_samples)
        for v in ood_vals:
            tr.absorb_fp5(0x21, v)

        pow_offsets.append(pos)
        pow_nonce = read_u64()
        tr.verify_pow(pow_nonce, pow_bits[r - 1])
        verifier_hashes += 1

        prev_height = prev_dom_log2 - prev_k
        sorted_idx = sorted(set(tr.challenge_indices(queries[r - 1], prev_height)))
        n_uniq = len(sorted_idx)
        unique_queries.append(n_uniq)
        coset_sz = 1 << prev_k

        leaf_hashes: List[bytes] = []
        shift_pts: List[Fp5] = []
        shift_vals: List[Fp5] = []

        if prev_is_base:
            flat_leaves = read_fp(n_uniq * coset_sz)
            for i, idx in enumerate(sorted_idx):
                sl = flat_leaves[i * coset_sz : (i + 1) * coset_sz]
                packed = pack_fp_slice(sl)
                leaf_hashes.append(hash_leaf_hw(0x01, packed))
                verifier_hashes += (len(packed) + 64) // 64
                as_fp5 = [fp5_from_fp(x) for x in sl]
                folded_val, y_pt = fold_bitrev_coset(as_fp5, idx, prev_dom_log2, prev_alphas)
                shift_pts.append(fp5_from_fp(y_pt))
                shift_vals.append(folded_val)
        else:
            flat_leaves_5 = read_fp5(n_uniq * coset_sz)
            for i, idx in enumerate(sorted_idx):
                sl5 = flat_leaves_5[i * coset_sz : (i + 1) * coset_sz]
                packed = pack_fp5_slice(sl5)
                leaf_hashes.append(hash_leaf_hw(0x02, packed))
                verifier_hashes += (len(packed) + 64) // 64
                folded_val, y_pt = fold_bitrev_coset(sl5, idx, prev_dom_log2, prev_alphas)
                shift_pts.append(fp5_from_fp(y_pt))
                shift_vals.append(folded_val)

        sib_len = read_u32()
        sib_bytes = read_bytes(sib_len)
        verifier_hashes += verify_octopus(
            prev_root, prev_height, digest_bytes, sorted_idx, leaf_hashes, sib_bytes
        )

        for val in shift_vals:
            tr.absorb_fp5(0x22, val)

        start_var = len(all_alphas)
        gamma = tr.challenge_fp5()
        g_pow = gamma
        for pt, val in zip(ood_pts, ood_vals):
            constraints.append((start_var, g_pow, "univar", pt))
            cur_sum = fp5_add(cur_sum, fp5_mul(g_pow, val))
            g_pow = fp5_mul(g_pow, gamma)
        for pt, val in zip(shift_pts, shift_vals):
            constraints.append((start_var, g_pow, "univar", pt))
            cur_sum = fp5_add(cur_sum, fp5_mul(g_pow, val))
            g_pow = fp5_mul(g_pow, gamma)

        prev_alphas = verify_sc(fold_ks[r])
        prev_root = root_r
        prev_dom_log2 = cur_vars + inv_rates[r]
        prev_k = fold_ks[r]
        prev_is_base = False
        cur_vars -= fold_ks[r]

    final_len = 1 << cur_vars
    final_coeffs = read_fp5(final_len)
    for c in final_coeffs:
        tr.absorb_fp5(0x30, c)

    pow_offsets.append(pos)
    final_pow_nonce = read_u64()
    tr.verify_pow(final_pow_nonce, pow_bits[num_rounds - 1])
    verifier_hashes += 1

    prev_height = prev_dom_log2 - prev_k
    sorted_idx = sorted(set(tr.challenge_indices(queries[num_rounds - 1], prev_height)))
    n_uniq = len(sorted_idx)
    unique_queries.append(n_uniq)
    coset_sz = 1 << prev_k

    leaf_hashes = []
    if prev_is_base:
        flat_leaves = read_fp(n_uniq * coset_sz)
        for i, idx in enumerate(sorted_idx):
            sl = flat_leaves[i * coset_sz : (i + 1) * coset_sz]
            packed = pack_fp_slice(sl)
            leaf_hashes.append(hash_leaf_hw(0x01, packed))
            verifier_hashes += (len(packed) + 64) // 64
            as_fp5 = [fp5_from_fp(x) for x in sl]
            folded_val, y_pt = fold_bitrev_coset(as_fp5, idx, prev_dom_log2, prev_alphas)
            expected_val = eval_univariate_fp5(final_coeffs, fp5_from_fp(y_pt))
            if folded_val != expected_val:
                raise ValueError("whir: final STIR evaluation mismatch")
    else:
        flat_leaves_5 = read_fp5(n_uniq * coset_sz)
        for i, idx in enumerate(sorted_idx):
            sl5 = flat_leaves_5[i * coset_sz : (i + 1) * coset_sz]
            packed = pack_fp5_slice(sl5)
            leaf_hashes.append(hash_leaf_hw(0x02, packed))
            verifier_hashes += (len(packed) + 64) // 64
            folded_val, y_pt = fold_bitrev_coset(sl5, idx, prev_dom_log2, prev_alphas)
            expected_val = eval_univariate_fp5(final_coeffs, fp5_from_fp(y_pt))
            if folded_val != expected_val:
                raise ValueError("whir: final STIR evaluation mismatch")

    sib_len = read_u32()
    sib_bytes = read_bytes(sib_len)
    verifier_hashes += verify_octopus(
        prev_root, prev_height, digest_bytes, sorted_idx, leaf_hashes, sib_bytes
    )

    if pos != len(proof_bytes):
        raise ValueError(f"whir: trailing proof bytes ({len(proof_bytes) - pos})")

    folded_vars = len(all_alphas)
    assert folded_vars + cur_vars == num_vars

    expected_sum = FP5_ZERO
    for start_var, coeff, kind, payload in constraints:
        if kind == "full":
            pt: List[Fp5] = payload  # type: ignore[assignment]
            prefix = coeff
            for i in range(start_var, folded_vars):
                a = all_alphas[i]
                prefix = fp5_mul(prefix, fp5_add(fp5_sub(FP5_ONE, a), fp5_mul(a, pt[i])))
            tail_eval = eval_multilinear_fp5(final_coeffs, pt[folded_vars:])
            expected_sum = fp5_add(expected_sum, fp5_mul(prefix, tail_eval))
        elif kind == "univar":
            y_pow: Fp5 = payload  # type: ignore[assignment]
            prefix = coeff
            for i in range(start_var, folded_vars):
                a = all_alphas[i]
                prefix = fp5_mul(prefix, fp5_add(fp5_sub(FP5_ONE, a), fp5_mul(a, y_pow)))
                y_pow = fp5_mul(y_pow, y_pow)
            tail_eval = eval_univariate_fp5(final_coeffs, y_pow)
            expected_sum = fp5_add(expected_sum, fp5_mul(prefix, tail_eval))
        elif kind == "sparse":
            terms_sp: List[Tuple[int, Fp5]] = payload  # type: ignore[assignment]
            lo_mask = (1 << folded_vars) - 1
            acc = FP5_ZERO
            for idx_s, c_s in terms_sp:
                lo = idx_s & lo_mask
                hi = idx_s >> folded_vars
                eq_lo = FP5_ONE
                for b_i in range(folded_vars):
                    a = all_alphas[b_i]
                    eq_lo = fp5_mul(eq_lo, a if ((lo >> b_i) & 1) == 1 else fp5_sub(FP5_ONE, a))
                acc = fp5_add(acc, fp5_mul(fp5_mul(c_s, eq_lo), final_coeffs[hi]))
            expected_sum = fp5_add(expected_sum, fp5_mul(coeff, acc))
        else:
            raise AssertionError(f"unknown constraint kind {kind}")

    if expected_sum != cur_sum:
        raise ValueError("whir: final sumcheck inner-product mismatch")

    return {
        "verifier_hashes": verifier_hashes,
        "unique_queries": unique_queries,
        "ood_count": ood_count_verified,
        "final_poly_len": final_len,
        "pow_offsets": pow_offsets,
    }


def encode_pq_voucher_publics(
    stmt: Dict[str, object], merkle_depth: int
) -> Tuple[bytes, List[int]]:
    """Reconstruct exact transcript journal and public Fp inputs from `statement` JSON."""
    merkle_root = bytes.fromhex(stmt["merkle_root"])  # type: ignore[arg-type]
    nullifiers = [bytes.fromhex(x) for x in stmt["nullifiers"]]  # type: ignore[union-attr]
    public_out_sat = int(stmt["public_out_sat"])  # type: ignore[arg-type]
    fee_sat = int(stmt["fee_sat"])  # type: ignore[arg-type]
    change_commits = [bytes.fromhex(x) for x in stmt["change_leaf_commits"]]  # type: ignore[union-attr]
    context_digest = bytes.fromhex(stmt["context_digest"])  # type: ignore[arg-type]

    if len(merkle_root) != 32 or len(context_digest) != 32:
        raise ValueError("statement merkle_root/context_digest must be 32 bytes")
    if public_out_sat >= VALUE_BOUND or fee_sat >= VALUE_BOUND:
        raise ValueError("statement public_out_sat or fee_sat exceeds 51-bit bound")

    journal = bytearray(b"BarkShield/PQ/VoucherStmt/v1")
    journal.extend(struct.pack(">3I", len(nullifiers), len(change_commits), merkle_depth))
    journal.extend(merkle_root)
    for nf in nullifiers:
        assert len(nf) == 32
        journal.extend(nf)
    journal.extend(struct.pack(">2Q", public_out_sat, fee_sat))
    for cl in change_commits:
        assert len(cl) == 32
        journal.extend(cl)
    journal.extend(context_digest)

    pub_raw = bytearray(merkle_root)
    for nf in nullifiers:
        pub_raw.extend(nf)
    pub_raw.extend(struct.pack(">2Q", public_out_sat, fee_sat))
    for cl in change_commits:
        pub_raw.extend(cl)
    pub_raw.extend(context_digest)
    pub_inputs = list(pub_raw)
    return bytes(journal), pub_inputs


def verify_whir_stark_pq_proof(
    vec: Dict[str, object],
    proof_bytes: bytes,
    stmt_override: Optional[Dict[str, object]] = None,
) -> Dict[str, object]:
    """Full independent pure-Python verifier for the `BSPQ` v1 Spartan-WHIR + LogUp-GKR proof."""
    if len(proof_bytes) < 8:
        raise ValueError("BSPQ proof too short")
    if proof_bytes[0:4] != b"BSPQ":
        raise ValueError("BSPQ bad magic")
    if proof_bytes[4] != 1:
        raise ValueError(f"BSPQ unsupported version {proof_bytes[4]}")
    profile = proof_bytes[5]
    if profile != vec["profile"]:
        raise ValueError(f"BSPQ profile mismatch: {profile} != {vec['profile']}")
    merkle_depth = proof_bytes[6]
    if merkle_depth != vec["merkle_depth"]:
        raise ValueError(f"BSPQ merkle_depth mismatch: {merkle_depth} != {vec['merkle_depth']}")
    raw = proof_bytes[7:]

    stmt = stmt_override if stmt_override is not None else vec["statement"]  # type: ignore[assignment]
    journal, pub_inputs = encode_pq_voucher_publics(stmt, merkle_depth)
    if stmt_override is None:
        if journal != bytes.fromhex(vec["journal_hex"]):  # type: ignore[arg-type]
            raise ValueError("reconstructed journal != journal_hex")
        if len(pub_inputs) != vec["pub_inputs_len"]:
            raise ValueError("reconstructed pub_inputs_len mismatch")

    layout = ZkPolyLayout(
        num_priv=vec["num_priv"],  # type: ignore[arg-type]
        t_len=vec["t_len"],  # type: ignore[arg-type]
        l_len=vec["l_len"],  # type: ignore[arg-type]
        num_constraints=vec["num_constraints"],  # type: ignore[arg-type]
    )
    assert layout.log_w == vec["num_vars"]
    assert layout.log_c == vec["log_c"]
    assert layout.n_bot == vec["n_bot"]
    assert layout.m_bot == vec["m_bot"]
    assert layout.m_top == vec["m_top"]
    assert layout.slice_sz == vec["slice_sz"]
    assert layout.blind_per_slice == vec["blind_per_slice"]
    assert layout.data_per_slice == vec["data_per_slice"]
    assert layout.logup_blind_start == vec["logup_blind_start"]
    assert layout.sc1_mask_start == vec["sc1_mask_start"]
    assert [list(x) for x in layout.gkr_mask_starts] == vec["gkr_mask_starts"]
    assert layout.sc3_mask_start == vec["sc3_mask_start"]

    cfg: Dict[str, object] = vec["whir_config"]  # type: ignore[assignment]
    digest_bytes: int = cfg["digest_bytes"]  # type: ignore[assignment]
    n_top = 1 << layout.m_top

    pos = 0

    def take_bytes(ln: int) -> bytes:
        nonlocal pos
        if pos + ln > len(raw):
            raise ValueError("spartan: eof")
        s = raw[pos : pos + ln]
        pos += ln
        return s

    def take_fp5(cnt: int) -> List[Fp5]:
        nonlocal pos
        v, pos = unpack_fp5_slice(raw, pos, cnt)
        return v

    root_w = take_bytes(digest_bytes)

    tr = Transcript(b"bark-shield:pq-voucher-zk-spartan-whir-gkr:v1")
    dims = struct.pack(
        "<6I",
        len(pub_inputs),
        vec["num_priv"],  # type: ignore[arg-type]
        vec["num_constraints"],  # type: ignore[arg-type]
        vec["l_len"],  # type: ignore[arg-type]
        vec["t_len"],  # type: ignore[arg-type]
        layout.log_w,
    )
    tr.absorb_bytes(0x00, dims)
    absorb_whir_config(tr, layout.log_w, cfg)
    tr.absorb_bytes(0x01, journal)
    for p_val in pub_inputs:
        tr.absorb_bytes(0x02, struct.pack("<I", p_val))
    tr.absorb_bytes(0x03, root_w)

    _beta = tr.challenge_fp5()
    _gamma = tr.challenge_fp5()

    # 1. Gruen eq-Factored Masked Sumcheck 1 (R1CS Zero-Check, degree 2)
    sc1_start_off = 7 + pos
    tau_c = [tr.challenge_fp5_nonzero() for _ in range(layout.log_c)]
    s_r1 = take_fp5(1)[0]
    tr.absorb_fp5(0x48, s_r1)
    rho_1 = tr.challenge_fp5()

    sc1 = take_fp5(layout.log_c * SC1_DEG)
    r_c: List[Fp5] = []
    sum1 = fp5_mul(rho_1, s_r1)
    for i in range(layout.log_c):
        h0 = sc1[2 * i]
        h2 = sc1[2 * i + 1]
        tk = tau_c[i]
        h1 = fp5_mul(fp5_sub(sum1, fp5_mul(fp5_sub(FP5_ONE, tk), h0)), fp5_inv(tk))
        tr.absorb_fp5(0x40, h0)
        tr.absorb_fp5(0x41, h2)
        r = tr.challenge_fp5()
        r_c.append(r)
        sum1 = eval_deg2_012(h0, h1, h2, r)

    v_a, v_b, v_c, v_r1 = take_fp5(4)
    if fp5_add(fp5_sub(fp5_mul(v_a, v_b), v_c), fp5_mul(rho_1, v_r1)) != sum1:
        raise ValueError("spartan: SC1 R1CS zero-check final evaluation failed")
    tr.absorb_fp5(0x50, v_a)
    tr.absorb_fp5(0x51, v_b)
    tr.absorb_fp5(0x52, v_c)
    tr.absorb_fp5(0x53, v_r1)

    # 2. Gruen eq-Factored Masked 4-ary + 5-ary LogUp-GKR Tree
    gkr_start_off = 7 + pos
    expected_gkr_elems = 2 * n_top
    m_iter = layout.m_top
    upper_layers = 0
    while m_iter < layout.m_bot:
        expected_gkr_elems += 1 + m_iter * LOGUP_UP_DEG + 2 * LOGUP_UP_K + 1
        m_iter += 2
        upper_layers += 1
    expected_gkr_elems += 1 + layout.m_bot * LOGUP_BOT_DEG + 2 * LOGUP_BOT_K + 1

    gkr_flat = take_fp5(expected_gkr_elems)
    gp = 0
    top_p = gkr_flat[gp : gp + n_top]
    gp += n_top
    top_q = gkr_flat[gp : gp + n_top]
    gp += n_top

    frac_sum = FP5_ZERO
    for i in range(n_top):
        if top_q[i] == FP5_ZERO:
            raise ValueError("spartan: LogUp-GKR zero top denominator")
        frac_sum = fp5_add(frac_sum, fp5_mul(top_p[i], fp5_inv(top_q[i])))
    if frac_sum != FP5_ZERO:
        raise ValueError("spartan: LogUp-GKR top fractional sum != 0")

    for v in top_p:
        tr.absorb_fp5(0x58, v)
    for v in top_q:
        tr.absorb_fp5(0x59, v)

    r_cur = [tr.challenge_fp5_nonzero() for _ in range(layout.m_top)]
    eq_top = build_eq_table(r_cur)
    claim_p = FP5_ZERO
    claim_q = FP5_ZERO
    for i in range(n_top):
        claim_p = fp5_add(claim_p, fp5_mul(top_p[i], eq_top[i]))
        claim_q = fp5_add(claim_q, fp5_mul(top_q[i], eq_top[i]))

    gkr_mask_vals: List[Tuple[Fp5, Fp5]] = []
    gkr_layers_checked = 0
    m_cur = layout.m_top
    while m_cur < layout.m_bot:
        lam = tr.challenge_fp5()
        s_mk = gkr_flat[gp]
        gp += 1
        tr.absorb_fp5(0x5A, s_mk)
        rho_mk = tr.challenge_fp5()

        sc_slice = gkr_flat[gp : gp + m_cur * LOGUP_UP_DEG]
        gp += m_cur * LOGUP_UP_DEG
        r_next: List[Fp5] = []
        run_sum = fp5_add(fp5_add(claim_p, fp5_mul(lam, claim_q)), fp5_mul(rho_mk, s_mk))
        for i in range(m_cur):
            ch = sc_slice[i * LOGUP_UP_DEG : (i + 1) * LOGUP_UP_DEG]
            tk = r_cur[i]
            h = [FP5_ZERO] * (LOGUP_UP_DEG + 1)
            h[0] = ch[0]
            h[1] = fp5_mul(fp5_sub(run_sum, fp5_mul(fp5_sub(FP5_ONE, tk), h[0])), fp5_inv(tk))
            tr.absorb_fp5(0x60, h[0])
            for t in range(2, LOGUP_UP_DEG + 1):
                h[t] = ch[t - 1]
                tr.absorb_fp5(0x61, h[t])
            r = tr.challenge_fp5_nonzero()
            r_next.append(r)
            run_sum = eval_deg_n(h, r)

        vp = gkr_flat[gp : gp + LOGUP_UP_K]
        gp += LOGUP_UP_K
        vq = gkr_flat[gp : gp + LOGUP_UP_K]
        gp += LOGUP_UP_K
        v_mk = gkr_flat[gp]
        gp += 1

        gp_val, gq_val = eval_frac_gate(vp, vq)
        if fp5_add(fp5_add(gp_val, fp5_mul(lam, gq_val)), fp5_mul(rho_mk, v_mk)) != run_sum:
            raise ValueError(f"spartan: LogUp-GKR 4-ary layer m={m_cur} check failed")
        for k in range(LOGUP_UP_K):
            tr.absorb_fp5(0x62, vp[k])
            tr.absorb_fp5(0x63, vq[k])
        tr.absorb_fp5(0x66, v_mk)
        gkr_mask_vals.append((s_mk, v_mk))

        u0 = tr.challenge_fp5_nonzero()
        u1 = tr.challenge_fp5_nonzero()
        o0 = fp5_sub(FP5_ONE, u0)
        o1 = fp5_sub(FP5_ONE, u1)
        w4 = (fp5_mul(o0, o1), fp5_mul(u0, o1), fp5_mul(o0, u1), fp5_mul(u0, u1))
        claim_p = FP5_ZERO
        claim_q = FP5_ZERO
        for k in range(4):
            claim_p = fp5_add(claim_p, fp5_mul(w4[k], vp[k]))
            claim_q = fp5_add(claim_q, fp5_mul(w4[k], vq[k]))
        r_cur = [u0, u1] + r_next
        m_cur += 2
        gkr_layers_checked += 1

    # Bottom 5-ary GKR layer
    lam_bot = tr.challenge_fp5()
    s_mk_bot = gkr_flat[gp]
    gp += 1
    tr.absorb_fp5(0x5A, s_mk_bot)
    rho_bot = tr.challenge_fp5()

    bot_sc = gkr_flat[gp : gp + layout.m_bot * LOGUP_BOT_DEG]
    gp += layout.m_bot * LOGUP_BOT_DEG
    r_bot: List[Fp5] = []
    run_bot = fp5_add(fp5_add(claim_p, fp5_mul(lam_bot, claim_q)), fp5_mul(rho_bot, s_mk_bot))
    for i in range(layout.m_bot):
        ch = bot_sc[i * LOGUP_BOT_DEG : (i + 1) * LOGUP_BOT_DEG]
        tk = r_cur[i]
        h = [FP5_ZERO] * (LOGUP_BOT_DEG + 1)
        h[0] = ch[0]
        h[1] = fp5_mul(fp5_sub(run_bot, fp5_mul(fp5_sub(FP5_ONE, tk), h[0])), fp5_inv(tk))
        tr.absorb_fp5(0x60, h[0])
        for t in range(2, LOGUP_BOT_DEG + 1):
            h[t] = ch[t - 1]
            tr.absorb_fp5(0x61, h[t])
        r = tr.challenge_fp5_nonzero()
        r_bot.append(r)
        run_bot = eval_deg_n(h, r)

    vp_bot = gkr_flat[gp : gp + LOGUP_BOT_K]
    gp += LOGUP_BOT_K
    vq_bot = gkr_flat[gp : gp + LOGUP_BOT_K]
    gp += LOGUP_BOT_K
    v_mk_bot = gkr_flat[gp]
    gp += 1
    assert gp == len(gkr_flat)

    gp_bot, gq_bot = eval_frac_gate(vp_bot, vq_bot)
    if fp5_add(fp5_add(gp_bot, fp5_mul(lam_bot, gq_bot)), fp5_mul(rho_bot, v_mk_bot)) != run_bot:
        raise ValueError("spartan: LogUp-GKR 5-ary bottom layer check failed")
    for k in range(LOGUP_BOT_K):
        tr.absorb_fp5(0x64, vp_bot[k])
        tr.absorb_fp5(0x65, vq_bot[k])
    tr.absorb_fp5(0x66, v_mk_bot)
    gkr_mask_vals.append((s_mk_bot, v_mk_bot))
    gkr_layers_checked += 1

    # 3. Full 18-Round Zero-Knowledge Masked Sumcheck 3 Verification (`spartan_whir.rs` lines 2285-2343)
    lam_abc = [tr.challenge_fp5() for _ in range(3)]
    lam_p = [tr.challenge_fp5() for _ in range(LOGUP_BOT_K)]
    lam_q = [tr.challenge_fp5() for _ in range(LOGUP_BOT_K)]
    lam_sc1_s = tr.challenge_fp5()
    lam_sc1_e = tr.challenge_fp5()
    gkr_lams = [(tr.challenge_fp5(), tr.challenge_fp5()) for _ in range(gkr_layers_checked)]

    sc3_start_off = 7 + pos
    s_r3 = take_fp5(1)[0]
    tr.absorb_fp5(0x49, s_r3)
    rho_3 = tr.challenge_fp5()

    sc3 = take_fp5(layout.log_w * 2)

    # Exact initial batched linear target (excluding `-pub_total`, which comes from the sparse
    # R1CS/LogUp matrix contraction and is tracked symbolically via `pub_coeff` across all 18 rounds!)
    cur_sum3 = fp5_add(
        fp5_add(
            fp5_add(fp5_mul(lam_abc[0], v_a), fp5_mul(lam_abc[1], v_b)),
            fp5_mul(lam_abc[2], v_c),
        ),
        fp5_add(
            fp5_add(fp5_mul(lam_sc1_s, s_r1), fp5_mul(lam_sc1_e, v_r1)),
            fp5_mul(rho_3, s_r3),
        ),
    )
    for k in range(LOGUP_BOT_K):
        cur_sum3 = fp5_add(
            cur_sum3,
            fp5_add(fp5_mul(lam_p[k], vp_bot[k]), fp5_mul(lam_q[k], vq_bot[k])),
        )
    for idx, (s_mk_i, v_mk_i) in enumerate(gkr_mask_vals):
        ls, le = gkr_lams[idx]
        cur_sum3 = fp5_add(
            cur_sum3,
            fp5_add(fp5_mul(ls, s_mk_i), fp5_mul(le, v_mk_i)),
        )

    r_w: List[Fp5] = []
    pub_coeff = FP5_ONE
    for i in range(layout.log_w):
        g0 = sc3[2 * i]
        g2 = sc3[2 * i + 1]
        tr.absorb_fp5(0x46, g0)
        tr.absorb_fp5(0x47, g2)
        r_i = tr.challenge_fp5_not_one()
        r_w.append(r_i)

        # SC3 round transition: derive g1 = cur_sum3 - g0 and advance via degree-2 Lagrange evaluation at r_i
        g1 = fp5_sub(cur_sum3, g0)
        cur_sum3 = eval_deg2_012(g0, g1, g2, r_i)
        l1_i = fp5_neg(fp5_mul(r_i, fp5_sub(r_i, fp5_from_fp(2))))
        pub_coeff = fp5_mul(pub_coeff, l1_i)

    v_w, v_r3 = take_fp5(2)
    tr.absorb_fp5(0x56, v_w)
    tr.absorb_fp5(0x57, v_r3)

    # Final SC3 consistency relation:
    #   m_at_rw * v_w + pub_coeff * pub_total == cur_sum3 - rho_3 * v_r3
    # Both `v_w` and `(s_r3, v_r3)` are cryptographically opened by the chained WHIR proof below!
    sc3_reduced_rhs = fp5_sub(cur_sum3, fp5_mul(rho_3, v_r3))
    if v_w == FP5_ZERO or pub_coeff == FP5_ZERO:
        raise ValueError("spartan: degenerate SC3 final evaluation state")

    # 4. Verify Chained Single-Poly WHIR Opening Proof for BOTH `poly_w(r_w)` AND `R_sc3`!
    len_w = struct.unpack("<I", take_bytes(4))[0]
    whir_start_off = 7 + pos
    whir_bytes = take_bytes(len_w)
    if pos != len(raw):
        raise ValueError(f"spartan: trailing bytes in proof ({len(raw) - pos})")

    scale_w, u_w = mle_point_to_whir_pow_point(r_w)
    beta_r3 = tr.challenge_fp5()
    extra_terms = cfs_mask_linear_terms_plain(
        layout, layout.sc3_mask_start, layout.log_w, 2, r_w, FP5_ONE, beta_r3
    )
    extra_val = fp5_add(s_r3, fp5_mul(beta_r3, v_r3))

    whir_info = whir_verify_chained(
        layout.log_w,
        cfg,
        tr,
        root_w,
        u_w,
        fp5_mul(v_w, fp5_inv(scale_w)),
        (extra_terms, extra_val),
        whir_bytes,
    )

    return {
        "sc1_rounds": layout.log_c,
        "gkr_upper_layers": upper_layers,
        "gkr_total_layers": gkr_layers_checked,
        "sc3_rounds": layout.log_w,
        "sc3_reduced_rhs": sc3_reduced_rhs,
        "whir_bytes": len_w,
        "sc1_start_off": sc1_start_off,
        "gkr_start_off": gkr_start_off,
        "sc3_start_off": sc3_start_off,
        "whir_start_off": whir_start_off,
        "pow_abs_offsets": [whir_start_off + o for o in whir_info["pow_offsets"]],  # type: ignore[index]
        "verifier_hashes": whir_info["verifier_hashes"],
        "unique_queries": whir_info["unique_queries"],
        "ood_count": whir_info["ood_count"],
        "final_poly_len": whir_info["final_poly_len"],
    }


# ============================================================================
# Section Runners
# ============================================================================


def verify_section_1(vectors: Dict[str, object]) -> None:
    # Self-check pure-Python FIPS 180-4 SHA-256 against stdlib hashlib on NIST boundary vectors
    for probe in (b"", b"abc", b"a" * 55, b"a" * 56, b"a" * 64, b"a" * 128):
        assert sha256_pure(probe) == hashlib.sha256(probe).digest(), "pure SHA-256 mismatch"

    th_vec = vectors["tagged_hash_vectors"]  # type: ignore[index]
    bip_list = th_vec["bip340_tagged_hashes"]
    assert len(bip_list) == 6
    for entry in bip_list:
        tag = entry["tag"]
        msg = bytes.fromhex(entry["msg_hex"])
        expected = bytes.fromhex(entry["digest_hex"])
        got = tagged_hash(tag, [msg], pure=True)
        assert got == expected, f"tagged_hash mismatch for {tag}"

    pq_sb = th_vec["pq_single_block_sha256"]
    ser_iv = derive_iv_u32(b"BarkShield/PQ/Ser/IV/v2")
    node_iv = derive_iv_u32(b"BarkShield/PQ/Node/IV/v2")
    expected_whir_iv = (
        0x8C0B6EF1, 0xFB612362, 0x432E837A, 0xC2E88D31,
        0x809B4482, 0x261277E1, 0xA15128FA, 0xD1E9E163,
    )
    assert MERKLE_NODE_IV == expected_whir_iv, "MERKLE_NODE_IV constant mismatch"
    assert pq_sb["whir_merkle_node_iv_domain"] == "BarkShield/WHIR/MerkleNode/IV/v1"
    assert list(ser_iv) == pq_sb["pq_ser_iv_u32"], "PQ_SER_IV derivation mismatch"
    assert list(node_iv) == pq_sb["pq_node_iv_u32"], "PQ_NODE_IV derivation mismatch"
    assert list(MERKLE_NODE_IV) == pq_sb["whir_merkle_node_iv_u32"], "WHIR MERKLE_NODE_IV mismatch"
    assert len({SHA256_IV, ser_iv, node_iv, MERKLE_NODE_IV}) == 4, "Domain IVs not pairwise distinct"

    left = bytes.fromhex(pq_sb["left_hex"])
    right = bytes.fromhex(pq_sb["right_hex"])
    assert sha256_compress_domain_64(ser_iv, left, right) == bytes.fromhex(
        pq_sb["pq_serial_commit_hex"]
    ), "pq_serial_commit mismatch"
    assert sha256_compress_domain_64(node_iv, left, right) == bytes.fromhex(
        pq_sb["pq_merkle_node_hex"]
    ), "pq_merkle_node mismatch"

    # Independently replay `interactive_connector_gate_vector` (honest pre-broadcast forfeit gate)
    gate = vectors["interactive_connector_gate_vector"]  # type: ignore[index]
    gate_round_id = gate["round_id"]
    root_txid = bytes.fromhex(gate["connector_chain_root_txid_hex"])
    root_vout = gate["connector_chain_root_vout"]
    reg_inputs = [bytes.fromhex(x) for x in gate["registered_input_vtxo_ids_hex"]]
    holdout_culprit = bytes.fromhex(gate["holdout_culprit_vtxo_id_hex"])

    assert len(root_txid) == 32 and root_vout >= 0
    assert len(reg_inputs) == gate["connector_chain_length"] == 3
    assert len(set(reg_inputs)) == len(reg_inputs) and all(len(x) == 32 for x in reg_inputs)
    assert holdout_culprit in reg_inputs
    assert gate["holdout_aborts_pre_broadcast"] is True
    assert gate["full_forfeit_authorizes_broadcast"] is True

    verified_forfeits: Dict[bytes, bytes] = {}
    invalid_culprits = set()
    reg_set = set(reg_inputs)

    def submit_forfeit(vtxo_id: bytes, forfeit_txid: bytes, sig_valid: bool) -> bool:
        if vtxo_id not in reg_set or vtxo_id in verified_forfeits:
            return False
        if not sig_valid:
            invalid_culprits.add(vtxo_id)
            return False
        invalid_culprits.discard(vtxo_id)
        verified_forfeits[vtxo_id] = forfeit_txid
        return True

    def finalize_pre_broadcast() -> Tuple[str, List[bytes]]:
        culprits = [x for x in reg_inputs if (x not in verified_forfeits) or (x in invalid_culprits)]
        if not culprits and len(verified_forfeits) == len(reg_inputs):
            return ("BroadcastAuthorized", [])
        return ("PreBroadcastBlameAbort", culprits)

    # Submit honest forfeits for all inputs EXCEPT holdout_culprit -> MUST abort pre-broadcast!
    for i, vid in enumerate(reg_inputs):
        if vid != holdout_culprit:
            assert submit_forfeit(vid, bytes([0xF1 + i]) * 32, True)
    outcome, culprits = finalize_pre_broadcast()
    assert outcome == "PreBroadcastBlameAbort" and culprits == [holdout_culprit]
    # Negative checks: forged forfeit, duplicate forfeit, unknown vtxo_id ALL rejected
    assert not submit_forfeit(holdout_culprit, b"\x00" * 32, False)
    assert finalize_pre_broadcast() == ("PreBroadcastBlameAbort", [holdout_culprit])
    assert not submit_forfeit(reg_inputs[0], b"\xEE" * 32, True)
    assert not submit_forfeit(b"\x99" * 32, b"\xDD" * 32, True)
    # Valid final forfeit -> authorizes broadcast of tx_round (round_id, root_txid, root_vout)
    assert submit_forfeit(holdout_culprit, b"\xF3" * 32, True)
    assert finalize_pre_broadcast() == ("BroadcastAuthorized", [])

    # Independently verify `forfeit_tx_vector`: TRUC v3, Bitcoin Core v29+ Ephemeral Dust `fee == 0`,
    # and exact BIP-341 Taproot keypath sighash!
    ftv = gate["forfeit_tx_vector"]
    ff_tx = parse_btc_tx(bytes.fromhex(ftv["tx_hex"]))
    assert ff_tx["version"] == 3, "forfeit_tx must be TRUC v3"
    ff_outs: List[Dict[str, object]] = ff_tx["outputs"]  # type: ignore[assignment]
    assert len(ff_outs) == 2
    vtxo_amt = ftv["vtxo_amount_sat"]
    conn_amt = ftv["connector_amount_sat"]
    assert conn_amt == 330
    assert ff_outs[0]["value"] == vtxo_amt + conn_amt == ftv["output0_sat"]
    assert ff_outs[1]["value"] == 0 == ftv["output1_sat"]
    assert ff_outs[1]["script_pubkey"] == bytes.fromhex("51024e73")
    fee_sat = (vtxo_amt + conn_amt) - (ff_outs[0]["value"] + ff_outs[1]["value"])  # type: ignore[operator]
    assert fee_sat == 0 == ftv["fee_sat"], "Bitcoin Core v29+ Ephemeral Dust requires fee == 0 sat on forfeit_tx!"
    asp_xonly = bytes.fromhex(ftv["asp_xonly_hex"])
    conn_tw = int.from_bytes(tagged_hash("TapTweak", [asp_xonly]), "big")
    conn_q = SECP256K1.add(SECP256K1.lift_x_even(asp_xonly), SECP256K1.smul(conn_tw))
    assert conn_q is not None
    asp_spk = b"\x51\x20" + conn_q[0].to_bytes(32, "big")
    assert ff_outs[0]["script_pubkey"] == asp_spk, "forfeit_tx output[0] must pay to tweaked BIP-341 ASP P2TR key!"
    recomputed_ff_sh = bip341_taproot_sighash_default(
        ff_tx,
        0,
        [(vtxo_amt, bytes.fromhex(ftv["vtxo_prev_spk_hex"])), (conn_amt, asp_spk)],
    )
    assert recomputed_ff_sh == bytes.fromhex(ftv["sighash_hex"]), "forfeit_tx BIP-341 sighash mismatch!"

    print(
        "[PASS] 1. Tagged Hashes, Custom-IV SHA-256 & InteractiveConnectorForfeitGate: "
        f"6/6 BIP-340 tagged hashes + PQ_SER_IV/PQ_NODE_IV/MERKLE_NODE_IV (BarkShield/WHIR/MerkleNode/IV/v1) + "
        f"pq_serial_commit + pq_merkle_node + round={gate_round_id} pre-broadcast forfeit gate + "
        f"forfeit_tx v29+ Ephemeral Dust (fee=0 sat, BIP-341 sighash verified)"
    )


def _plan_canonical_denoms_py(amount_sat: int, max_outputs: int, palette: List[int]) -> Tuple[List[int], int]:
    outs: List[int] = []
    rem = amount_sat
    for d in palette:
        while rem >= d and len(outs) < max_outputs:
            outs.append(d)
            rem -= d
    return outs, rem


def _plan_pr1_stock_refresh_outputs_py(
    amount_sat: int, max_outputs: int, palette: List[int]
) -> Tuple[List[int], Optional[int]]:
    if amount_sat == 0:
        return [], None
    if max_outputs == 0 or amount_sat < 330:
        return [], amount_sat
    if max_outputs == 1:
        outs, rem = _plan_canonical_denoms_py(amount_sat, 1, palette)
        return (outs, None) if rem == 0 else ([], amount_sat)
    full_outs, full_rem = _plan_canonical_denoms_py(amount_sat, max_outputs, palette)
    if full_rem == 0:
        return full_outs, None
    clean_cap = max_outputs - 1
    outs, rem = _plan_canonical_denoms_py(amount_sat, clean_cap, palette)
    if rem >= 330:
        return outs, rem
    last_d = outs.pop()
    budget = last_d + rem
    slots_left = clean_cap - len(outs)
    cleanable = budget - 330
    sub_outs, sub_rem = _plan_canonical_denoms_py(cleanable, slots_left, palette)
    outs.extend(sub_outs)
    return outs, sub_rem + 330


def verify_section_2(vectors: Dict[str, object]) -> None:
    cd = vectors["canonical_denom_vectors"]  # type: ignore[index]
    palette: List[int] = cd["palette_sat"]
    expected_palette = [
        500_000_000, 200_000_000, 100_000_000,
        50_000_000, 20_000_000, 10_000_000, 5_000_000, 2_000_000, 1_000_000, 500_000, 200_000, 100_000,
        50_000, 20_000, 10_000, 5_000, 2_000, 1_000, 500,
    ]
    assert len(palette) == 19 and palette == expected_palette, "unexpected 19-entry canonical 1-2-5 palette"

    decomps = cd["decompositions"]
    for row in decomps:
        amt = row["amount_sat"]
        rem = amt
        strict: List[int] = []
        for d in palette:
            while rem >= d:
                strict.append(d)
                rem -= d
        canonical = list(strict)
        if rem >= 330:
            canonical.append(rem)
        assert strict == row["strict_outputs_sat"], f"strict denom mismatch for {amt}"
        assert rem == row["private_residual_sat"], f"residual mismatch for {amt}"
        assert canonical == row["canonical_outputs_sat"], f"canonical denom mismatch for {amt}"
        assert sum(strict) + rem == amt, f"conservation violated for {amt}"
        assert 0 <= rem < palette[-1], f"residual >= min denom for {amt}"

    pr1_plans = cd["pr1_stock_refresh_plans"]
    assert len(pr1_plans) >= 1
    for plan in pr1_plans:
        amt = plan["amount_sat"]
        max_out = plan["max_outputs"]
        clean, quar = _plan_pr1_stock_refresh_outputs_py(amt, max_out, palette)
        assert clean == plan["clean_outputs_sat"], f"PR-1 clean mismatch for {amt}"
        assert quar == plan["quarantined_sat"], f"PR-1 quarantined mismatch for {amt}"
        assert sum(clean) + (quar or 0) == amt, f"PR-1 conservation failed for {amt}"
        assert len(clean) + (1 if quar is not None else 0) <= max_out
        if quar is not None and amt >= 330:
            assert quar >= 330, f"PR-1 sub-dust quarantine {quar} for {amt}"
    # Explicitly verify greedy-cliff vector `1_000_200 -> [500_000, 200_000, 200_000] + 100_200`
    c_cliff, q_cliff = _plan_pr1_stock_refresh_outputs_py(1_000_200, 4, palette)
    assert c_cliff == [500_000, 200_000, 200_000] and q_cliff == 100_200

    print(
        f"[PASS] 2. Canonical Denomination Decompositions & PR-1 Stock Refresh Planner: "
        f"19-entry palette (up to 5 BTC) + {len(decomps)}/{len(decomps)} greedy 1-2-5 vectors + "
        f"{len(pr1_plans)}/{len(pr1_plans)} PR-1 greedy-cliff plans (1,000,200 -> 90% cleaned, >=330 sat)"
    )


def verify_section_3(vectors: Dict[str, object]) -> int:
    neg_count = 0
    ptlc = vectors["ptlc_policy_vector"]  # type: ignore[index]
    assert ptlc["leaf_count"] == 3, f"expected 3-leaf non-custodial policy, got {ptlc['leaf_count']}"
    assert "leaf1_cosign_claim_hex" not in ptlc, "legacy unguarded Leaf 1 MUST NOT exist!"

    alice_pk_b = bytes.fromhex(ptlc["alice_pk_hex"])
    gw_pk_b = bytes.fromhex(ptlc["gateway_pk_hex"])
    srv_pk_b = bytes.fromhex(ptlc["server_pk_hex"])
    alice_pt = SECP256K1.decompress(alice_pk_b)
    gw_pt = SECP256K1.decompress(gw_pk_b)
    srv_pt = SECP256K1.decompress(srv_pk_b)
    assert alice_pt is not None and gw_pt is not None and srv_pt is not None

    alice_xonly = alice_pk_b[1:33]
    gw_xonly = gw_pk_b[1:33]
    assert alice_xonly == bytes.fromhex(ptlc["alice_xonly_hex"]), "alice_xonly mismatch"

    # Independently recompute BIP-327 MuSig2 aggregated keys in pure Python!
    internal_3of3_xonly = musig2_key_agg_xonly([alice_pt, gw_pt, srv_pt])
    assert internal_3of3_xonly == bytes.fromhex(
        ptlc["internal_key_3of3_xonly_hex"]
    ), "3-of-3 MuSig2 internal key mismatch"
    alice_srv_xonly = musig2_key_agg_xonly([alice_pt, srv_pt])
    alice_gw_xonly = musig2_key_agg_xonly([alice_pt, gw_pt])
    gw_srv_theft_xonly = musig2_key_agg_xonly([gw_pt, srv_pt])

    leaf1_raw = bytes.fromhex(ptlc["leaf1_cosign_refund_hex"])
    leaf2_raw = bytes.fromhex(ptlc["leaf2_emergency_refund_hex"])
    leaf3_raw = bytes.fromhex(ptlc["leaf3_adaptor_emergency_claim_hex"])
    leaves = [
        ("leaf1_cosign_refund", leaf1_raw),
        ("leaf2_emergency_refund", leaf2_raw),
        ("leaf3_adaptor_emergency_claim", leaf3_raw),
    ]
    hash_ops = {OP_SHA256, OP_HASH160, OP_HASH256}
    hash_count = 0
    parsed_leaves = {}
    for name, raw_script in leaves:
        # Explicitly verify NO unguarded MuSig2(gateway, server) theft key appears in ANY leaf!
        assert gw_srv_theft_xonly not in raw_script, (
            f"SECURITY VIOLATION: MuSig2(gateway, server) theft key found in {name}!"
        )
        instrs = parse_bitcoin_script(raw_script)
        parsed_leaves[name] = instrs
        for kind, val in instrs:
            if kind == "OP" and val in hash_ops:
                hash_count += 1
    assert hash_count == 0 and ptlc["hash_opcode_count"] == 0, "forbidden hash opcode found!"

    # Verify strict non-custodial timelock margins (`MIN_CLAIM_WINDOW = 12`)
    min_claim_window = 12
    assert ptlc["claim_exit_delta"] >= min_claim_window, "claim_exit_delta must be >= MIN_CLAIM_WINDOW (12)"
    assert ptlc["exit_delta"] >= ptlc["claim_exit_delta"] + min_claim_window, (
        "exit_delta must be >= claim_exit_delta + MIN_CLAIM_WINDOW (12)"
    )
    assert (ptlc["claim_exit_delta"] + min_claim_window) < ptlc["expiry_height"] < 500_000_000, (
        "PTLC expiry_height must be a block height > claim_exit_delta + 12 and < 500_000_000"
    )

    # Verify exact non-custodial Tapscript templates of all 3 leaves:
    # Leaf 1: exact 40 B 5-instruction `<expiry_height> OP_CLTV OP_DROP <xonly(MuSig2(alice, server))> OP_CHECKSIG`
    # (ZERO OP_CSV, matching `bark`'s HtlcVtxoPolicy refund semantics so captaind can sweep at confHeight+0 after expiry!)
    l1 = parsed_leaves["leaf1_cosign_refund"]
    assert len(leaf1_raw) == 40, f"expected 40 B Leaf 1, got {len(leaf1_raw)}"
    assert (
        len(l1) == 5
        and l1[0][0] == "PUSH"
        and decode_script_num(l1[0][1]) == ptlc["expiry_height"]  # type: ignore[arg-type]
        and l1[1] == ("OP", OP_CLTV)
        and l1[2] == ("OP", OP_DROP)
        and l1[3] == ("PUSH", alice_srv_xonly)
        and l1[4] == ("OP", OP_CHECKSIG)
    ), "Leaf 1 template / 5-instruction CLTV+MuSig2(alice, server) (zero CSV) mismatch"
    assert all(not (k == "OP" and v == OP_CSV) for k, v in l1), "Leaf 1 MUST NOT contain OP_CSV!"

    l2 = parsed_leaves["leaf2_emergency_refund"]
    assert (
        len(l2) == 8
        and l2[0][0] == "PUSH"
        and decode_script_num(l2[0][1]) == ptlc["expiry_height"]  # type: ignore[arg-type]
        and l2[1] == ("OP", OP_CLTV)
        and l2[2] == ("OP", OP_DROP)
        and l2[3][0] == "PUSH"
        and decode_script_num(l2[3][1]) == ptlc["exit_delta"]  # type: ignore[arg-type]
        and l2[4] == ("OP", OP_CSV)
        and l2[5] == ("OP", OP_DROP)
        and l2[6] == ("PUSH", alice_xonly)
        and l2[7] == ("OP", OP_CHECKSIG)
    ), "Leaf 2 template / alice_xonly mismatch"

    l3 = parsed_leaves["leaf3_adaptor_emergency_claim"]
    assert (
        len(l3) == 5
        and l3[0][0] == "PUSH"
        and decode_script_num(l3[0][1]) == ptlc["claim_exit_delta"]  # type: ignore[arg-type]
        and l3[1] == ("OP", OP_CSV)
        and l3[2] == ("OP", OP_DROP)
        and l3[3] == ("PUSH", alice_gw_xonly)
        and l3[4] == ("OP", OP_CHECKSIG)
    ), "Leaf 3 template / MuSig2(alice, gateway) key mismatch"

    # Independently recompute BIP-341 Taproot Merkle root (depths [1, 2, 2]) & P2TR scriptPubKey!
    merkle_root = tapbranch_hash(
        tapleaf_hash(leaf1_raw),
        tapbranch_hash(tapleaf_hash(leaf2_raw), tapleaf_hash(leaf3_raw)),
    )
    tweak = int.from_bytes(tagged_hash("TapTweak", [internal_3of3_xonly, merkle_root]), "big")
    assert tweak < SECP_N
    q_tweaked = SECP256K1.add(SECP256K1.lift_x_even(internal_3of3_xonly), SECP256K1.smul(tweak))
    assert q_tweaked is not None
    expected_spk = b"\x51\x20" + q_tweaked[0].to_bytes(32, "big")
    spk = bytes.fromhex(ptlc["txout_script_pubkey_hex"])
    assert len(spk) == 34 and spk == expected_spk, "BIP-341 3-leaf P2TR scriptPubKey mismatch!"
    assert ptlc["txout_amount_sat"] > 0

    # Verify Leaf-3 adaptor claim tx is TRUC v3 with `0 sat` BIP-433 P2A ephemeral anchor (`OP_1 0x4e73`)!
    p2a_spk = bytes.fromhex("51024e73")
    claim_tx = parse_btc_tx(bytes.fromhex(ptlc["adaptor_claim_tx_hex"]))
    assert claim_tx["version"] == 3, "adaptor_claim_tx must be TRUC v3"
    claim_outs: List[Dict[str, object]] = claim_tx["outputs"]  # type: ignore[assignment]
    assert len(claim_outs) == 2
    assert claim_outs[0]["value"] == ptlc["txout_amount_sat"]
    assert claim_outs[1]["value"] == 0 and claim_outs[1]["script_pubkey"] == p2a_spk, (
        "adaptor_claim_tx output[1] must be 0-sat BIP-433 P2A ephemeral anchor OP_1 0x4e73!"
    )

    # Parse policy_wire_hex (`BSHW\x01`)
    pr = WireReader(bytes.fromhex(ptlc["policy_wire_hex"]), framed=True)
    assert pr.read_secp_point_bytes() == alice_pk_b
    assert pr.read_secp_point_bytes() == gw_pk_b
    assert pr.read_secp_point_bytes() == srv_pk_b
    assert pr.read_u32() == ptlc["expiry_height"]
    assert pr.read_u16() == ptlc["exit_delta"]
    assert pr.read_u16() == ptlc["claim_exit_delta"]
    pr.ensure_eof()

    # Parse adaptor_presig_wire_hex (`BSHW\x01`) & independently verify single-signer AdaptorPreSig + BIP-340 sig!
    ar = WireReader(bytes.fromhex(ptlc["adaptor_presig_wire_hex"]), framed=True)
    r_prime_bytes = ar.read_secp_point_bytes()
    s_tilde = ar.read_secp_scalar()
    parity = ar.read_u8()
    assert parity in (0, 1)
    r_x = ar.read_fixed(32)
    SECP256K1.lift_x_even(r_x)
    ar.ensure_eof()

    adaptor_pt = SECP256K1.decompress(bytes.fromhex(ptlc["adaptor_point_hex"]))
    assert adaptor_pt is not None
    r_prime = SECP256K1.decompress(r_prime_bytes)
    r_comb = SECP256K1.add(r_prime, adaptor_pt)
    assert r_comb is not None
    assert r_comb[0].to_bytes(32, "big") == r_x
    r_comb_even = (r_comb[1] & 1) == 0
    assert (parity == 0) == r_comb_even

    q_even = SECP256K1.lift_x_even(alice_xonly)
    adaptor_msg = bytes.fromhex(ptlc["adaptor_msg_hex"])
    e = SECP256K1.hash_to_scalar("BIP0340/challenge", [r_x, alice_xonly, adaptor_msg])
    b_r_prime = r_prime if parity == 0 else SECP256K1.neg(r_prime)
    assert SECP256K1.smul(s_tilde) == SECP256K1.add(
        b_r_prime, SECP256K1.smul(e, q_even)
    ), "AdaptorPreSig check failed"

    comp_sig = bytes.fromhex(ptlc["completed_bip340_sig_hex"])
    assert len(comp_sig) == 64 and comp_sig[:32] == r_x
    s_comp = int.from_bytes(comp_sig[32:], "big")
    assert 0 < s_comp < SECP_N
    r_check = SECP256K1.sub(SECP256K1.smul(s_comp), SECP256K1.smul(e, q_even))
    assert r_check is not None and (r_check[1] & 1) == 0 and r_check[0].to_bytes(32, "big") == r_x

    # Independently verify the SPLIT 3-party interactive 3-of-3 keypath adaptor vector!
    kp3 = ptlc["keypath_3of3_adaptor"]
    kp3_tx = parse_btc_tx(bytes.fromhex(kp3["tx_hex"]))
    assert kp3_tx["version"] == 3, "keypath_3of3_adaptor tx must be TRUC v3"
    kp3_outs: List[Dict[str, object]] = kp3_tx["outputs"]  # type: ignore[assignment]
    assert len(kp3_outs) == 2
    assert kp3_outs[0]["value"] == ptlc["txout_amount_sat"]
    assert kp3_outs[1]["value"] == 0 and kp3_outs[1]["script_pubkey"] == p2a_spk, (
        "keypath_3of3_adaptor output[1] must be 0-sat BIP-433 P2A ephemeral anchor!"
    )
    # Independently derive Ark `PubkeyVtxoPolicy(gateway, server, exit_delta)` output[0] P2TR spk!
    gw_vtxo_leaf = (
        encode_script_int_push(ptlc["exit_delta"])
        + bytes([OP_CSV, OP_DROP, 0x20])
        + gw_xonly
        + bytes([OP_CHECKSIG])
    )
    gw_vtxo_tweak = int.from_bytes(
        tagged_hash("TapTweak", [gw_srv_theft_xonly, tapleaf_hash(gw_vtxo_leaf)]), "big"
    )
    gw_vtxo_q = SECP256K1.add(SECP256K1.lift_x_even(gw_srv_theft_xonly), SECP256K1.smul(gw_vtxo_tweak))
    assert gw_vtxo_q is not None
    expected_gw_vtxo_spk = b"\x51\x20" + gw_vtxo_q[0].to_bytes(32, "big")
    assert kp3_outs[0]["script_pubkey"] == expected_gw_vtxo_spk == bytes.fromhex(
        kp3["target_vtxo_spk_hex"]
    ), "keypath_3of3_adaptor output[0] must target PubkeyVtxoPolicy(gateway, server, exit_delta)!"

    # Independently verify Leaf-3 Tapscript control block Merkle path + BIP-341 Tapscript sighash + BIP-340 sig!
    l3_claim = ptlc["leaf3_tapscript_claim"]
    l3_tx = parse_btc_tx(bytes.fromhex(l3_claim["tx_hex"]))
    assert l3_tx["version"] == 3
    l3_cb = bytes.fromhex(l3_claim["control_block_hex"])
    l3_sig = bytes.fromhex(l3_claim["sig_hex"])
    l3_script_vec = bytes.fromhex(l3_claim["leaf_script_hex"])
    assert l3_script_vec == leaf3_raw
    assert [bytes.fromhex(x) for x in l3_claim["witness_stack_hex"]] == [l3_sig, l3_script_vec, l3_cb]

    def _verify_taproot_control_block(cb_bytes: bytes, script: bytes, expected_q: Tuple[int, int]) -> bool:
        if len(cb_bytes) < 33 or len(cb_bytes) > 33 + 128 * 32 or (len(cb_bytes) - 33) % 32 != 0:
            return False
        leaf_ver = cb_bytes[0] & 0xFE
        if leaf_ver != 0xC0:
            return False
        out_par = cb_bytes[0] & 0x01
        int_xonly = cb_bytes[1:33]
        node_h = tagged_hash("TapLeaf", [bytes([leaf_ver]), _encode_compact_size(len(script)), script])
        for off in range(33, len(cb_bytes), 32):
            sib = cb_bytes[off : off + 32]
            node_h = tapbranch_hash(node_h, sib)
        tw = int.from_bytes(tagged_hash("TapTweak", [int_xonly, node_h]), "big")
        if tw >= SECP_N:
            return False
        q_re = SECP256K1.add(SECP256K1.lift_x_even(int_xonly), SECP256K1.smul(tw))
        return q_re is not None and q_re[0] == expected_q[0] and (q_re[1] & 1) == out_par

    assert _verify_taproot_control_block(l3_cb, l3_script_vec, q_tweaked), (
        "Leaf-3 control block Merkle path failed BIP-341 Taproot commitment verification!"
    )
    # Recompute BIP-341 Tapscript sighash directly from `l3_tx` + `(txout_amount_sat, expected_spk, leaf3_raw)`!
    l3_sh_recomputed = bip341_taproot_sighash_default(
        l3_tx, 0, [(ptlc["txout_amount_sat"], expected_spk)], leaf_script=leaf3_raw
    )
    assert l3_sh_recomputed == bytes.fromhex(l3_claim["sighash_hex"]), (
        "Leaf-3 Tapscript BIP-341 sighash mismatch!"
    )
    assert bytes.fromhex(l3_claim["agg_xonly_hex"]) == alice_gw_xonly
    assert bip340_verify(alice_gw_xonly, l3_sh_recomputed, l3_sig), (
        "Leaf-3 Tapscript BIP-340 signature failed verification against recomputed sighash!"
    )
    # Negative tamper checks on Leaf-3 control block & Tapscript sighash (2 checks)
    bad_cb = bytearray(l3_cb)
    bad_cb[-1] ^= 0x01
    assert not _verify_taproot_control_block(bytes(bad_cb), l3_script_vec, q_tweaked)
    neg_count += 1
    bad_l3_tx = dict(l3_tx)
    bad_l3_outs = [dict(o) for o in l3_tx["outputs"]]  # type: ignore[union-attr]
    bad_l3_outs[0]["value"] = bad_l3_outs[0]["value"] - 1  # type: ignore[operator]
    bad_l3_tx["outputs"] = bad_l3_outs
    bad_l3_sh = bip341_taproot_sighash_default(
        bad_l3_tx, 0, [(ptlc["txout_amount_sat"], expected_spk)], leaf_script=leaf3_raw
    )
    assert not bip340_verify(alice_gw_xonly, bad_l3_sh, l3_sig)
    neg_count += 1

    # Independently compute Taproot-tweaked 3-of-3 KeyAggContext AND recompute BIP-341 keypath sighash
    # directly from `kp3_tx` spending `(ptlc["txout_amount_sat"], expected_spk)` (ZERO trust in JSON sighash!)
    kp3_ctx = musig2_key_agg_context([alice_pt, gw_pt, srv_pt], tap_tweak=tweak)
    kp3_q_xonly: bytes = kp3_ctx["agg_xonly"]  # type: ignore[assignment]
    assert kp3_q_xonly == q_tweaked[0].to_bytes(32, "big") == bytes.fromhex(kp3["output_xonly_hex"])
    kp3_sh = bip341_taproot_sighash_default(
        kp3_tx, 0, [(ptlc["txout_amount_sat"], expected_spk)], leaf_script=None
    )
    assert len(kp3_sh) == 32 and kp3_sh == bytes.fromhex(kp3["sighash_hex"]), (
        "Independently recomputed BIP-341 Taproot keypath sighash mismatch against kp3_tx!"
    )

    def _dec_pub_nonce(hex_str: str) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        raw_n = bytes.fromhex(hex_str)
        assert len(raw_n) == 66
        p1 = SECP256K1.decompress(raw_n[:33])
        p2 = SECP256K1.decompress(raw_n[33:])
        assert p1 is not None and p2 is not None
        return p1, p2

    pn_a = _dec_pub_nonce(kp3["pub_nonce_alice_hex"])
    pn_g = _dec_pub_nonce(kp3["pub_nonce_gateway_hex"])
    pn_s = _dec_pub_nonce(kp3["pub_nonce_server_hex"])
    agg_r1 = SECP256K1.add(SECP256K1.add(pn_a[0], pn_g[0]), pn_s[0])
    agg_r2 = SECP256K1.add(SECP256K1.add(pn_a[1], pn_g[1]), pn_s[1])
    agg_bytes_expected = SECP256K1.compress(agg_r1) + SECP256K1.compress(agg_r2)
    assert agg_bytes_expected == bytes.fromhex(kp3["agg_nonce_hex"]), "3of3 agg_nonce mismatch"

    def _verify_3of3_partial(
        part_scalar: int,
        pub_n: Tuple[Tuple[int, int], Tuple[int, int]],
        signer_pt: Tuple[int, int],
        t_pt_check: Tuple[int, int],
    ) -> bool:
        b_c = SECP256K1.hash_to_scalar(
            "BarkShield/MuSig2Adaptor/noncecoef/v1",
            [SECP256K1.compress(agg_r1), SECP256K1.compress(agg_r2), SECP256K1.compress(t_pt_check), kp3_q_xonly, kp3_sh],
        )
        rp_eff = SECP256K1.add(agg_r1, SECP256K1.smul(b_c, agg_r2))
        if rp_eff is None:
            return False
        rc_eff = SECP256K1.add(rp_eff, t_pt_check)
        if rc_eff is None:
            return False
        rx_eff = rc_eff[0].to_bytes(32, "big")
        par_even = (rc_eff[1] & 1) == 0
        e_eff = SECP256K1.hash_to_scalar("BIP0340/challenge", [rx_eff, kp3_q_xonly, kp3_sh])
        a_i = kp3_ctx["coeffs"][SECP256K1.compress(signer_pt)]  # type: ignore[index]
        g_eff: int = kp3_ctx["g_eff"]  # type: ignore[assignment]
        r_i = SECP256K1.add(pub_n[0], SECP256K1.smul(b_c, pub_n[1]))
        r_i_signed = r_i if par_even else SECP256K1.neg(r_i)
        lhs = SECP256K1.smul(part_scalar)
        rhs = SECP256K1.add(r_i_signed, SECP256K1.smul((e_eff * g_eff * a_i) % SECP_N, signer_pt))
        return lhs == rhs

    part_a = int.from_bytes(bytes.fromhex(kp3["partial_alice_hex"]), "big")
    part_g = int.from_bytes(bytes.fromhex(kp3["partial_gateway_hex"]), "big")
    part_s = int.from_bytes(bytes.fromhex(kp3["partial_server_hex"]), "big")
    assert _verify_3of3_partial(part_a, pn_a, alice_pt, adaptor_pt), "3of3 Alice partial invalid"
    assert _verify_3of3_partial(part_g, pn_g, gw_pt, adaptor_pt), "3of3 Gateway partial invalid"
    assert _verify_3of3_partial(part_s, pn_s, srv_pt, adaptor_pt), "3of3 Server partial invalid"

    # Negative tamper checks on split 3-of-3 keypath adaptor partials (2 checks)
    assert not _verify_3of3_partial((part_a + 1) % SECP_N, pn_a, alice_pt, adaptor_pt), (
        "tampered 3of3 Alice partial accepted!"
    )
    neg_count += 1
    bad_t_pt = SECP256K1.add(adaptor_pt, SECP256K1.G)
    assert bad_t_pt is not None
    assert not _verify_3of3_partial(part_g, pn_g, gw_pt, bad_t_pt), (
        "3of3 partial accepted under wrong adaptor point T!"
    )
    neg_count += 1

    # Verify aggregated pre-sig + completed BIP-340 Schnorr signature on keypath 3-of-3 claim tx
    kp3_b = SECP256K1.hash_to_scalar(
        "BarkShield/MuSig2Adaptor/noncecoef/v1",
        [SECP256K1.compress(agg_r1), SECP256K1.compress(agg_r2), SECP256K1.compress(adaptor_pt), kp3_q_xonly, kp3_sh],
    )
    kp3_r_prime = SECP256K1.add(agg_r1, SECP256K1.smul(kp3_b, agg_r2))
    assert kp3_r_prime is not None
    kp3_r_comb = SECP256K1.add(kp3_r_prime, adaptor_pt)
    assert kp3_r_comb is not None
    kp3_r_x = kp3_r_comb[0].to_bytes(32, "big")
    kp3_par = 0 if (kp3_r_comb[1] & 1) == 0 else 1
    kp3_e = SECP256K1.hash_to_scalar("BIP0340/challenge", [kp3_r_x, kp3_q_xonly, kp3_sh])
    kp3_eff_tw: int = kp3_ctx["effective_tweak"]  # type: ignore[assignment]
    expected_kp3_stilde = (part_a + part_g + part_s + kp3_e * kp3_eff_tw) % SECP_N

    kp3_ar = WireReader(bytes.fromhex(kp3["presig_wire_hex"]), framed=True)
    assert kp3_ar.read_secp_point() == kp3_r_prime
    assert kp3_ar.read_secp_scalar() == expected_kp3_stilde
    assert kp3_ar.read_u8() == kp3_par
    assert kp3_ar.read_fixed(32) == kp3_r_x
    kp3_ar.ensure_eof()

    kp3_q_even = SECP256K1.lift_x_even(kp3_q_xonly)
    kp3_b_rp = kp3_r_prime if kp3_par == 0 else SECP256K1.neg(kp3_r_prime)
    assert SECP256K1.smul(expected_kp3_stilde) == SECP256K1.add(
        kp3_b_rp, SECP256K1.smul(kp3_e, kp3_q_even)
    ), "3of3 keypath AdaptorPreSig check failed"

    kp3_comp = bytes.fromhex(kp3["completed_bip340_sig_hex"])
    assert len(kp3_comp) == 64 and kp3_comp[:32] == kp3_r_x
    assert bip340_verify(kp3_q_xonly, kp3_sh, kp3_comp), "3of3 keypath completed BIP-340 sig invalid!"
    # Negative tamper check: mutating `kp3_tx` output value MUST reject `kp3_comp` under recomputed BIP-341 sighash!
    bad_kp3_tx = dict(kp3_tx)
    bad_kp3_outs = [dict(o) for o in kp3_tx["outputs"]]  # type: ignore[union-attr]
    bad_kp3_outs[0]["value"] = bad_kp3_outs[0]["value"] - 1  # type: ignore[operator]
    bad_kp3_tx["outputs"] = bad_kp3_outs
    bad_kp3_sh = bip341_taproot_sighash_default(
        bad_kp3_tx, 0, [(ptlc["txout_amount_sat"], expected_spk)], leaf_script=None
    )
    assert not bip340_verify(kp3_q_xonly, bad_kp3_sh, kp3_comp)
    neg_count += 1

    print(
        "[PASS] 3. Non-Custodial 3-Leaf PtlcVtxoPolicy Tapscript, Control Block, BIP-341 Sighashes & 3-Party Keypath Adaptor: "
        "3/3 Tapscript leaves verified (Leaf 1 = 40 B 5-instr CLTV+MuSig2(payer,server), 0 CSV; "
        "MIN_CLAIM_WINDOW=12; 0 hash opcodes; 0 MuSig2(gw,srv) theft leaf), "
        "Leaf-3 control-block Merkle path + recomputed BIP-341 Tapscript sighash + BIP-340 sig verified, "
        "0-sat BIP-433 P2A anchors (fee=0) on BOTH Leaf-3 & 3-of-3 claim txs, "
        "recomputed BIP-341 keypath sighash + split 3-party 3-of-3 keypath partials/agg/sig verified; "
        f"{neg_count}/{neg_count} negative tampers rejected"
    )
    return neg_count


def verify_section_4(vectors: Dict[str, object]) -> int:
    sv = vectors["shrincs_vectors"]  # type: ignore[index]
    assert sv.get("node_domain_tag") == "BarkShield/SHRINCS/Node/v3"
    assert sv.get("fors_node_domain_tag") == "BarkShield/SHRINCS/FORS/Node/v3"
    seed = bytes.fromhex(sv["seed_hex"])
    pk = bytes.fromhex(sv["pk_hex"])
    msg = bytes.fromhex(sv["msg_hex"])
    sig_stateful = bytes.fromhex(sv["stateful_sig_hex"])
    sig_stateless = bytes.fromhex(sv["stateless_fors_sig_hex"])

    assert sv["tree_height"] == SHRINCS_TREE_HEIGHT == 11
    assert sv["max_leaves"] == SHRINCS_STATEFUL_LEAVES == 2048
    assert sv["fors_one_time_only"] is True
    assert len(pk) == 48 and sv["pk_bytes"] == 48
    expected_pk_seed = tagged_hash("BarkShield/SHRINCS/PkSeed/v2", [seed])[:PK_SEED_LEN]
    assert pk[:PK_SEED_LEN] == expected_pk_seed, "SHRINCS pk_seed derivation mismatch"

    assert (
        len(sig_stateful) == SHRINCS_STATEFUL_SIG_BYTES == 1461
        and sv["stateful_sig_bytes"] == 1461
        and sig_stateful[0] == 0x00
    )
    assert (
        len(sig_stateless) == SHRINCS_FORS_SIG_BYTES == 2369
        and sv["stateless_fors_sig_bytes"] == 2369
        and sig_stateless[0] == 0x01
    )
    assert sv["next_leaf"] == 1 and sv["next_leaf_exhausted"] == SHRINCS_STATEFUL_LEAVES == 2048

    # Positive verification of BOTH stateful WOTS+C/XMSS (height 11, Node/v3) and one-time FORS fallback
    assert shrincs_verify(pk, msg, sig_stateful), "valid SHRINCS stateful sig rejected!"
    assert shrincs_verify(pk, msg, sig_stateless), "valid SHRINCS one-time FORS sig rejected!"

    # 5 Negative tamper tests (ALL MUST BE REJECTED)
    bad_msg = bytearray(msg)
    bad_msg[0] ^= 0x01
    assert not shrincs_verify(pk, bytes(bad_msg), sig_stateful), "tampered msg accepted (stateful)!"
    assert not shrincs_verify(pk, bytes(bad_msg), sig_stateless), "tampered msg accepted (FORS)!"

    bad_sf = bytearray(sig_stateful)
    bad_sf[40] ^= 0xFF
    assert not shrincs_verify(pk, msg, bytes(bad_sf)), "tampered stateful sig accepted!"

    bad_sl = bytearray(sig_stateless)
    bad_sl[100] ^= 0xFF
    assert not shrincs_verify(pk, msg, bytes(bad_sl)), "tampered FORS sig accepted!"

    bad_mode = bytearray(sig_stateful)
    bad_mode[0] = 0x02
    assert not shrincs_verify(pk, msg, bytes(bad_mode)), "unknown mode 0x02 accepted!"

    assert not shrincs_verify(pk, msg, sig_stateful[:-1]), "truncated stateful sig accepted!"
    assert not shrincs_verify(pk, msg, sig_stateless[:-1]), "truncated FORS sig accepted!"
    assert not shrincs_verify(pk, msg, b""), "empty sig accepted!"

    print(
        "[PASS] 4. Independent Pure-Python SHRINCS Verifier: "
        "height-11 (2,048 leaves, Node/v3 + FORS/Node/v3 height+idx bound) 1,461 B stateful WOTS+C/XMSS (mode=0x00) + "
        "one-time 2,369 B FORS (mode=0x01) verified "
        "(128-bit classical / 64-bit Grover PQ for stateful WOTS+C and 1-time FORS); "
        "5/5 negative tamper tests rejected"
    )
    return 5


def verify_section_5(vectors: Dict[str, object]) -> int:
    t0 = time.perf_counter()
    assert vectors["format_version"] == 1 and vectors["wire_magic"] == "BSHW"
    bp = vectors["bulletproof_vectors"]  # type: ignore[index]

    # Derive KVAC & Bulletproof NUMS generators on BOTH secp256k1 (256 slots for m=4 + first 64 for m=1) & NIST P-521 (64 slots)
    secp_g, secp_h, secp_h_nf = kvac_gens(SECP256K1)
    secp_agg_g, secp_agg_h, secp_agg_hash_m4 = compute_bp_gens(SECP256K1, BP_N * 4)
    secp_bp_g = secp_agg_g[:BP_N]
    secp_bp_h = secp_agg_h[:BP_N]
    secp_bp_hash_m1 = compute_bp_gens_hash(SECP256K1, secp_bp_g, secp_bp_h)

    p521_g, p521_h, _p521_h_nf = kvac_gens(NIST_P521)
    p521_bp_g, p521_bp_h, p521_bp_hash_m1 = compute_bp_gens(NIST_P521, BP_N)

    # 5A. FULL Cryptographic Verification: secp256k1 BulletproofRange51 (688 B)
    s_bp = bp["secp256k1"]
    s_val = int(s_bp["value_sat"])
    s_ctx = bytes.fromhex(s_bp["context_hex"])
    s_blind = int.from_bytes(bytes.fromhex(s_bp["blinding_hex"]), "big")
    assert 0 < s_blind < SECP_N
    s_commit = SECP256K1.decompress(bytes.fromhex(s_bp["commit_hex"]))
    assert s_commit is not None
    assert s_commit == SECP256K1.msm([secp_g, secp_h], [s_val, s_blind]), "secp256k1 Pedersen commit mismatch"
    s_raw = bytes.fromhex(s_bp["proof_hex"])
    s_wire = bytes.fromhex(s_bp["proof_wire_hex"])
    assert len(s_raw) == 688 and s_bp["proof_bytes"] == 688
    assert s_wire == b"BSHW\x01" + s_raw
    assert verify_bulletproof_crypto(
        SECP256K1, secp_bp_g, secp_bp_h, secp_bp_hash_m1, secp_g, secp_h, [s_commit], s_ctx, s_raw, 1
    ), "secp256k1 BulletproofRange51 cryptographic verification FAILED!"

    # Negative tamper tests on secp256k1 BulletproofRange51 (t_hat, l_vec, a_final, commit, context)
    bad_s_that = bytearray(s_raw)
    bad_s_that[16 * 33 + 2 * 32 + 31] ^= 0x01  # LSB of t_hat (stays canonical < n)
    assert not verify_bulletproof_crypto(
        SECP256K1, secp_bp_g, secp_bp_h, secp_bp_hash_m1, secp_g, secp_h, [s_commit], s_ctx, bytes(bad_s_that), 1
    ), "secp256k1 BP51 accepted tampered t_hat!"
    bad_s_lvec = bytearray(s_raw)
    bad_s_lvec[4 * 33] ^= 0x01  # flip SEC1 parity 0x02 <-> 0x03 of L0 (valid curve point, tests IPA math!)
    assert not verify_bulletproof_crypto(
        SECP256K1, secp_bp_g, secp_bp_h, secp_bp_hash_m1, secp_g, secp_h, [s_commit], s_ctx, bytes(bad_s_lvec), 1
    ), "secp256k1 BP51 accepted tampered l_vec[0]!"
    bad_s_afinal = bytearray(s_raw)
    bad_s_afinal[16 * 33 + 3 * 32 + 31] ^= 0x01  # LSB of a_final (unchanged transcript + Check 1, purely tests IPA Check 2!)
    assert not verify_bulletproof_crypto(
        SECP256K1, secp_bp_g, secp_bp_h, secp_bp_hash_m1, secp_g, secp_h, [s_commit], s_ctx, bytes(bad_s_afinal), 1
    ), "secp256k1 BP51 accepted tampered a_final!"
    bad_s_commit = SECP256K1.add(s_commit, secp_g)
    assert bad_s_commit is not None
    assert not verify_bulletproof_crypto(
        SECP256K1, secp_bp_g, secp_bp_h, secp_bp_hash_m1, secp_g, secp_h, [bad_s_commit], s_ctx, s_raw, 1
    ), "secp256k1 BP51 accepted tampered commit!"
    assert not verify_bulletproof_crypto(
        SECP256K1, secp_bp_g, secp_bp_h, secp_bp_hash_m1, secp_g, secp_h, [s_commit], s_ctx + b"!", s_raw, 1
    ), "secp256k1 BP51 accepted tampered context!"

    # 5B. FULL Cryptographic Verification: NIST P-521 BulletproofRange51 (1,402 B)
    p_bp = bp["p521"]
    p_val = int(p_bp["value_sat"])
    p_ctx = bytes.fromhex(p_bp["context_hex"])
    p_blind = int.from_bytes(bytes.fromhex(p_bp["blinding_hex"]), "big")
    assert 0 < p_blind < P521_N
    p_commit = NIST_P521.decompress(bytes.fromhex(p_bp["commit_hex"]))
    assert p_commit is not None
    assert p_commit == NIST_P521.msm([p521_g, p521_h], [p_val, p_blind]), "P-521 Pedersen commit mismatch"
    p_raw = bytes.fromhex(p_bp["proof_hex"])
    p_wire = bytes.fromhex(p_bp["proof_wire_hex"])
    assert len(p_raw) == 1402 and p_bp["proof_bytes"] == 1402
    assert p_wire == b"BSHW\x01" + p_raw
    assert verify_bulletproof_crypto(
        NIST_P521, p521_bp_g, p521_bp_h, p521_bp_hash_m1, p521_g, p521_h, [p_commit], p_ctx, p_raw, 1
    ), "NIST P-521 BulletproofRange51 cryptographic verification FAILED!"

    # Negative tamper tests on NIST P-521 BulletproofRange51 (t_hat, l_vec, commit)
    bad_p_that = bytearray(p_raw)
    bad_p_that[16 * 67 + 2 * 66 + 65] ^= 0x01  # LSB of t_hat
    assert not verify_bulletproof_crypto(
        NIST_P521, p521_bp_g, p521_bp_h, p521_bp_hash_m1, p521_g, p521_h, [p_commit], p_ctx, bytes(bad_p_that), 1
    ), "P-521 BP51 accepted tampered t_hat!"
    bad_p_lvec = bytearray(p_raw)
    bad_p_lvec[4 * 67] ^= 0x01  # flip SEC1 parity of L0 (valid curve point, tests IPA math!)
    assert not verify_bulletproof_crypto(
        NIST_P521, p521_bp_g, p521_bp_h, p521_bp_hash_m1, p521_g, p521_h, [p_commit], p_ctx, bytes(bad_p_lvec), 1
    ), "P-521 BP51 accepted tampered l_vec[0]!"
    bad_p_commit = NIST_P521.add(p_commit, p521_g)
    assert bad_p_commit is not None
    assert not verify_bulletproof_crypto(
        NIST_P521, p521_bp_g, p521_bp_h, p521_bp_hash_m1, p521_g, p521_h, [bad_p_commit], p_ctx, p_raw, 1
    ), "P-521 BP51 accepted tampered commit!"

    # 5B-2. Independent verification of NIST P-521 Packed66 Schnorr & Parity-Free Packed66 Adaptor
    def framed_xof_sha256_py(protocol_id: str, out_len: int, label: str, parts: List[bytes]) -> bytes:
        q = bytearray()
        for raw in (protocol_id.encode("utf-8"), label.encode("utf-8")):
            q.extend(len(raw).to_bytes(8, "big"))
            q.extend(raw)
        q.extend(out_len.to_bytes(8, "big"))
        for part in parts:
            q.extend(len(part).to_bytes(8, "big"))
            q.extend(part)
        out = bytearray()
        ctr = 0
        while len(out) < out_len:
            blk = hashlib.sha256(ctr.to_bytes(8, "big") + bytes(q)).digest()
            take = min(32, out_len - len(out))
            out.extend(blk[:take])
            ctr += 1
        return bytes(out)

    def unpack66_p521(b: bytes) -> Optional[Tuple[int, int]]:
        if len(b) != 66:
            return None
        y_is_odd = (b[0] & 0x80) != 0
        x_bytes = bytearray(b)
        x_bytes[0] &= 0x7F  # preserve reserved bits 521..526 so any nonzero bit fails x < P521_P
        x = int.from_bytes(x_bytes, "big")
        if x >= P521_P:
            return None
        rhs = (pow(x, 3, P521_P) - 3 * x + P521_B) % P521_P
        y = pow(rhs, 1 << 519, P521_P)
        if (y * y) % P521_P != rhs:
            return None
        if (y & 1 == 1) != y_is_odd:
            y = (P521_P - y) % P521_P
        return (x, y)

    def verify_p521_packed66_sig(label: str, pk_b: bytes, msg_b: bytes, sig_b: bytes) -> bool:
        if len(pk_b) != 66 or len(sig_b) != 132:
            return False
        pk_pt = unpack66_p521(pk_b)
        r_pt = unpack66_p521(sig_b[:66])
        if pk_pt is None or r_pt is None:
            return False
        s_val = int.from_bytes(sig_b[66:132], "big")
        if s_val == 0 or s_val >= P521_N:
            return False
        e_bytes = framed_xof_sha256_py("BarkShield/v1", 66, label, [sig_b[:66], pk_b, msg_b])
        e_val = int.from_bytes(e_bytes, "big") % P521_N
        lhs = NIST_P521.smul(s_val, P521_G)
        rhs = NIST_P521.add(r_pt, NIST_P521.smul(e_val, pk_pt))
        return lhs == rhs

    p66 = bp["p521_packed66"]
    p66_pk = bytes.fromhex(p66["schnorr_pk_packed66_hex"])
    p66_msg = bytes.fromhex(p66["schnorr_msg_hex"])
    p66_sig = bytes.fromhex(p66["schnorr_sig_packed132_hex"])
    assert len(p66_pk) == 66 and len(p66_sig) == 132
    assert verify_p521_packed66_sig("BarkShield/P521Schnorr/Packed66/v2", p66_pk, p66_msg, p66_sig), (
        "P-521 Packed66 Schnorr verification FAILED!"
    )
    # Negative tamper check #35: reserved bit 522 (`0x04`) in packed66 R rejected!
    bad_p66_res = bytearray(p66_sig)
    bad_p66_res[0] |= 0x04
    assert not verify_p521_packed66_sig("BarkShield/P521Schnorr/Packed66/v2", p66_pk, p66_msg, bytes(bad_p66_res)), (
        "P-521 Packed66 Schnorr accepted nonzero reserved bit!"
    )
    # Negative tamper check #36: 7-spare-bit malleable scalar `s + P521_N` (fits in 66 B!) rejected!
    s_orig_int = int.from_bytes(p66_sig[66:132], "big")
    s_malleated = s_orig_int + P521_N
    assert s_malleated < (1 << 528), "s + P521_N must fit in 66 bytes"
    bad_p66_mal = bytearray(p66_sig)
    bad_p66_mal[66:132] = s_malleated.to_bytes(66, "big")
    assert not verify_p521_packed66_sig("BarkShield/P521Schnorr/Packed66/v2", p66_pk, p66_msg, bytes(bad_p66_mal)), (
        "P-521 Packed66 Schnorr accepted 7-spare-bit malleable s + n!"
    )
    # Parity-free Packed66 P-521 Adaptor pre-sig, completed sig, and exact witness extraction
    ad_pk = bytes.fromhex(p66["adaptor_pk_packed66_hex"])
    ad_t = int.from_bytes(bytes.fromhex(p66["adaptor_t_secret_hex"]), "big")
    ad_t_pt = unpack66_p521(bytes.fromhex(p66["adaptor_t_packed66_hex"]))
    assert ad_t_pt == NIST_P521.smul(ad_t, P521_G)
    ad_msg = bytes.fromhex(p66["adaptor_msg_hex"])
    ad_rp_pt = unpack66_p521(bytes.fromhex(p66["adaptor_r_prime_packed66_hex"]))
    ad_rc_b = bytes.fromhex(p66["adaptor_r_comb_packed66_hex"])
    ad_rc_pt = unpack66_p521(ad_rc_b)
    assert ad_rp_pt is not None and ad_rc_pt is not None
    assert NIST_P521.add(ad_rp_pt, ad_t_pt) == ad_rc_pt
    ad_stilde = int.from_bytes(bytes.fromhex(p66["adaptor_s_tilde_hex"]), "big")
    ad_e = int.from_bytes(
        framed_xof_sha256_py("BarkShield/v1", 66, "BarkShield/P521Adaptor/Packed66/v1", [ad_rc_b, ad_pk, ad_msg]),
        "big",
    ) % P521_N
    ad_pk_pt = unpack66_p521(ad_pk)
    assert ad_pk_pt is not None
    assert NIST_P521.smul(ad_stilde, P521_G) == NIST_P521.add(ad_rp_pt, NIST_P521.smul(ad_e, ad_pk_pt))
    ad_sig = bytes.fromhex(p66["adaptor_completed_sig132_hex"])
    assert verify_p521_packed66_sig("BarkShield/P521Adaptor/Packed66/v1", ad_pk, ad_msg, ad_sig)
    assert (int.from_bytes(ad_sig[66:132], "big") - ad_stilde) % P521_N == ad_t

    # 5C. FULL Cryptographic Verification: AggregatedBulletproof51 (m = 4, 820 B on secp256k1)
    agg = bp["secp256k1_aggregated_m4"]
    assert agg["m"] == 4
    agg_vals = [int(v) for v in agg["values_sat"]]
    agg_ctx = bytes.fromhex(agg["context_hex"])
    agg_blinds = [int.from_bytes(bytes.fromhex(x), "big") for x in agg["blindings_hex"]]
    agg_commits = [SECP256K1.decompress(bytes.fromhex(x)) for x in agg["commits_hex"]]
    assert len(agg_vals) == 4 and len(agg_blinds) == 4 and len(agg_commits) == 4
    agg_commits_nn: List[Tuple[int, int]] = []
    for j in range(4):
        cj = agg_commits[j]
        assert cj is not None and 0 < agg_blinds[j] < SECP_N
        assert cj == SECP256K1.msm([secp_g, secp_h], [agg_vals[j], agg_blinds[j]])
        agg_commits_nn.append(cj)
    agg_raw = bytes.fromhex(agg["proof_hex"])
    agg_wire = bytes.fromhex(agg["proof_wire_hex"])
    assert len(agg_raw) == 820 and agg["proof_bytes"] == 820
    # AggregatedBulletproof51 wire codec uses `w.write_bytes(&self.to_bytes())` (4B length prefix)
    aw = WireReader(agg_wire, framed=True)
    assert aw.read_bytes() == agg_raw
    aw.ensure_eof()
    assert verify_bulletproof_crypto(
        SECP256K1, secp_agg_g, secp_agg_h, secp_agg_hash_m4, secp_g, secp_h, agg_commits_nn, agg_ctx, agg_raw, 4
    ), "AggregatedBulletproof51 (m=4) cryptographic verification FAILED!"

    # Negative tamper tests on AggregatedBulletproof51 (m = 4): t_hat, l_vec[0], commits[2]
    bad_a_that = bytearray(agg_raw)
    bad_a_that[20 * 33 + 2 * 32 + 31] ^= 0x01
    assert not verify_bulletproof_crypto(
        SECP256K1, secp_agg_g, secp_agg_h, secp_agg_hash_m4, secp_g, secp_h, agg_commits_nn, agg_ctx, bytes(bad_a_that), 4
    ), "AggBP51 (m=4) accepted tampered t_hat!"
    bad_a_lvec = bytearray(agg_raw)
    bad_a_lvec[4 * 33] ^= 0x01
    assert not verify_bulletproof_crypto(
        SECP256K1, secp_agg_g, secp_agg_h, secp_agg_hash_m4, secp_g, secp_h, agg_commits_nn, agg_ctx, bytes(bad_a_lvec), 4
    ), "AggBP51 (m=4) accepted tampered l_vec[0]!"
    bad_a_commits = list(agg_commits_nn)
    bad_c2 = SECP256K1.add(bad_a_commits[2], secp_g)
    assert bad_c2 is not None
    bad_a_commits[2] = bad_c2
    assert not verify_bulletproof_crypto(
        SECP256K1, secp_agg_g, secp_agg_h, secp_agg_hash_m4, secp_g, secp_h, bad_a_commits, agg_ctx, agg_raw, 4
    ), "AggBP51 (m=4) accepted tampered commits[2]!"

    # 5D. Updated `RoundParams` (1,782 B, `RoundParams/v5` committing ppm_per_1000_blocks,
    #     vtxo_exit_delta & wakeup_prefix_bits) & `OutputInclusionReceipt` (1,593 B, OutputReceipt/v3) SHRINCS height-11 verification
    rp_bytes = bytes.fromhex(bp["wire_round_params_hex"])
    assert len(rp_bytes) == 1782, f"expected 1,782 B RoundParams/v5, got {len(rp_bytes)}"
    rp = WireReader(rp_bytes, framed=True)
    rp_round_id = rp.read_u64()
    rp_attempt_seq = rp.read_u32()
    rp_epoch = rp.read_u64()
    rp_antidos_epoch = rp.read_u64()
    rp_fee_per_in = rp.read_u64()
    rp_ppm_per_1000 = rp.read_u64()
    rp_expiry = rp.read_u32()
    rp_vtxo_exit_delta = rp.read_u16()
    assert rp_vtxo_exit_delta > 0, "RoundParams vtxo_exit_delta must be non-zero"
    rp_wakeup_prefix_bits = rp.read_u8()
    assert rp_wakeup_prefix_bits in (6, 8, 10, 12), "RoundParams wakeup_prefix_bits invalid"
    rp_min_anon = rp.read_u64()
    rp_lock_mode = rp.read_u8()
    assert rp_lock_mode in (1, 2)
    rp_range_mode = rp.read_u8()
    assert rp_range_mode in (1, 2, 3)
    kvac_c_x0 = rp.read_secp_point_bytes()
    kvac_x1 = rp.read_secp_point_bytes()
    kvac_x2 = rp.read_secp_point_bytes()
    ad_c_x0 = rp.read_secp_point_bytes()
    ad_x1 = rp.read_secp_point_bytes()
    ad_x2 = rp.read_secp_point_bytes()
    rp_signer_tag = rp.read_u8()
    assert rp_signer_tag == 3, "expected SHRINCS signer_scheme tag (3)"
    rp_asp_pk = rp.read_bytes()
    rp_asp_sig = rp.read_bytes()
    rp.ensure_eof()
    assert len(rp_asp_pk) == 48 and len(rp_asp_sig) == SHRINCS_STATEFUL_SIG_BYTES == 1461

    rp_digest = tagged_hash(
        "BarkShield/WS-Ark/RoundParams/v5",
        [
            struct.pack(">I", len(b"secp256k1")),
            b"secp256k1",
            struct.pack(">I", len(b"SHRINCS-SHA256-WOTS+C")),
            b"SHRINCS-SHA256-WOTS+C",
            bytes([rp_lock_mode]),
            bytes([rp_range_mode]),
            struct.pack(">Q", rp_round_id),
            struct.pack(">I", rp_attempt_seq),
            struct.pack(">Q", rp_epoch),
            struct.pack(">Q", rp_antidos_epoch),
            struct.pack(">Q", rp_fee_per_in),
            struct.pack(">Q", rp_ppm_per_1000),
            struct.pack(">I", rp_expiry),
            struct.pack(">H", rp_vtxo_exit_delta),
            bytes([rp_wakeup_prefix_bits]),
            struct.pack(">Q", rp_min_anon),
            kvac_c_x0 + kvac_x1 + kvac_x2,
            ad_c_x0 + ad_x1 + ad_x2,
            rp_asp_pk,
        ],
    )
    assert shrincs_verify(rp_asp_pk, rp_digest, rp_asp_sig), "RoundParams/v5 SHRINCS sig invalid!"

    rc_bytes = bytes.fromhex(bp["wire_receipt_hex"])
    assert len(rc_bytes) == 1593, f"expected 1,593 B OutputInclusionReceipt, got {len(rc_bytes)}"
    rc = WireReader(rc_bytes, framed=True)
    rc_round_id = rc.read_u64()
    rc_attempt_seq = rc.read_u32()
    rc_out_pk = rc.read_secp_point_bytes()
    rc_amt = rc.read_u64()
    rc_eph_pk = rc.read_secp_point_bytes()
    rc_nf = rc.read_bytes()
    rc_sig = rc.read_bytes()
    rc.ensure_eof()
    assert rc_round_id == rp_round_id and rc_attempt_seq == rp_attempt_seq
    assert rc_amt >= 330 and len(rc_sig) == SHRINCS_STATEFUL_SIG_BYTES == 1461
    assert SECP256K1.decompress(rc_eph_pk) is not None, "OutputInclusionReceipt ephemeral_pk invalid!"
    rc_digest = tagged_hash(
        "BarkShield/WS-Ark/OutputReceipt/v3",
        [
            struct.pack(">Q", rc_round_id),
            struct.pack(">I", rc_attempt_seq),
            rc_out_pk,
            rc_eph_pk,
            struct.pack(">Q", rc_amt),
            rc_nf,
        ],
    )
    assert shrincs_verify(rp_asp_pk, rc_digest, rc_sig), "OutputInclusionReceipt/v3 SHRINCS sig invalid!"
    # Negative tamper check: mutating ephemeral_pk MUST invalidate OutputReceipt/v3 signature!
    rc_eph_pt = SECP256K1.decompress(rc_eph_pk)
    assert rc_eph_pt is not None
    rc_eph_bad = SECP256K1.compress(SECP256K1.add(rc_eph_pt, SECP_G))
    rc_digest_bad = tagged_hash(
        "BarkShield/WS-Ark/OutputReceipt/v3",
        [
            struct.pack(">Q", rc_round_id),
            struct.pack(">I", rc_attempt_seq),
            rc_out_pk,
            rc_eph_bad,
            struct.pack(">Q", rc_amt),
            rc_nf,
        ],
    )
    assert not shrincs_verify(rp_asp_pk, rc_digest_bad, rc_sig), "SECURITY FAILURE: OutputReceipt/v3 accepted mutated ephemeral_pk!"

    # 5E. FULL Cryptographic Verification: `ValueReissueProof` (`wire_reissue_compact_hex`, 1,725 B)
    pp_reader = WireReader(bytes.fromhex(bp["kvac_pp_hex"]), framed=True)
    pp_c_x0 = pp_reader.read_secp_point()
    pp_x1 = pp_reader.read_secp_point()
    pp_x2 = pp_reader.read_secp_point()
    pp_reader.ensure_eof()
    sk_x0 = int.from_bytes(bytes.fromhex(bp["kvac_sk_x0_hex"]), "big")
    sk_x1 = int.from_bytes(bytes.fromhex(bp["kvac_sk_x1_hex"]), "big")
    sk_x2 = int.from_bytes(bytes.fromhex(bp["kvac_sk_x2_hex"]), "big")
    assert 0 < sk_x0 < SECP_N and 0 < sk_x1 < SECP_N and 0 < sk_x2 < SECP_N
    assert SECP256K1.smul(sk_x1, secp_h) == pp_x1, "kvac_pp.x1_pub != x1 * H"
    assert SECP256K1.smul(sk_x2, secp_h) == pp_x2, "kvac_pp.x2_pub != x2 * H"

    reissue_ctx = bytes.fromhex(bp["reissue_context_hex"])
    reissue_bytes = bytes.fromhex(bp["wire_reissue_compact_hex"])
    assert len(reissue_bytes) == 1725, f"expected 1,725 B ValueReissueProof, got {len(reissue_bytes)}"
    reissue = decode_value_reissue_secp(reissue_bytes)
    assert reissue["public_out_sats"] == bp["reissue_public_out_sat"]
    assert reissue["fee_sats"] == bp["reissue_fee_sat"]
    assert reissue["agg_bp_raw"] is None

    verify_value_reissue_secp_crypto(
        reissue,
        (secp_g, secp_h, secp_h_nf),
        secp_bp_g,
        secp_bp_h,
        secp_bp_hash_m1,
        (pp_c_x0, pp_x1, pp_x2),
        (sk_x0, sk_x1, sk_x2),
        reissue_ctx,
    )

    # Negative tamper tests on ValueReissueProof (Show MAC, OutEq, Balance, embedded BP51)
    def assert_reissue_rejected(label: str, mod_proof: Dict[str, object], sk_ovr: Tuple[int, int, int] = (sk_x0, sk_x1, sk_x2)) -> None:
        try:
            verify_value_reissue_secp_crypto(
                mod_proof,
                (secp_g, secp_h, secp_h_nf),
                secp_bp_g,
                secp_bp_h,
                secp_bp_hash_m1,
                (pp_c_x0, pp_x1, pp_x2),
                sk_ovr,
                reissue_ctx,
            )
        except ValueError:
            return
        raise AssertionError(f"SECURITY FAILURE: ValueReissueProof tamper '{label}' was NOT rejected!")

    assert_reissue_rejected("wrong sk_x0 (MAC)", reissue, ((sk_x0 + 1) % SECP_N, sk_x1, sk_x2))
    bad_bal = dict(reissue)
    bad_bal["public_out_sats"] = int(reissue["public_out_sats"]) + 1  # type: ignore[arg-type]
    assert_reissue_rejected("inflated public_out_sats (Balance)", bad_bal)
    bad_eq = decode_value_reissue_secp(reissue_bytes)
    bad_eq["outputs"][0]["eq_s_m1"] = (bad_eq["outputs"][0]["eq_s_m1"] + 1) % SECP_N  # type: ignore[index]
    assert_reissue_rejected("tampered eq_s_m1 (OutEq)", bad_eq)
    bad_emb_bp = decode_value_reissue_secp(reissue_bytes)
    emb_raw = bytearray(bad_emb_bp["outputs"][0]["bp_raw"])  # type: ignore[index]
    emb_raw[16 * 33 + 2 * 32 + 31] ^= 0x01
    bad_emb_bp["outputs"][0]["bp_raw"] = bytes(emb_raw)  # type: ignore[index]
    assert_reissue_rejected("tampered embedded BP51 t_hat", bad_emb_bp)

    # 5F. Independent Pure-Python Verification of ALL 9 Equations of `HonestIssue/v2` NIZK
    hi_vec = bp["honest_issue_vector"]
    hi_ctx = bytes.fromhex(hi_vec["context_hex"])
    hi_req = decode_blind_issue_request_secp(bytes.fromhex(hi_vec["req_wire_hex"]))
    hi_resp = decode_blind_issue_response_secp(bytes.fromhex(hi_vec["resp_wire_hex"]))
    verify_honest_issue_nizk(
        (secp_g, secp_h, secp_h_nf),
        (pp_c_x0, pp_x1, pp_x2),
        hi_req,
        hi_resp,
        hi_ctx,
    )
    # Negative tamper checks on HonestIssue/v3 NIZK (3 checks: rogue pp.x1_pub, tampered s_bx1, tampered s_r_iss)
    rogue_x1 = SECP256K1.add(pp_x1, secp_h)
    assert rogue_x1 is not None
    try:
        verify_honest_issue_nizk(
            (secp_g, secp_h, secp_h_nf), (pp_c_x0, rogue_x1, pp_x2), hi_req, hi_resp, hi_ctx
        )
    except ValueError:
        pass
    else:
        raise AssertionError("SECURITY FAILURE: HonestIssue/v3 accepted rogue pp.x1_pub!")

    bad_hi_resp = dict(hi_resp)
    bad_hi_resp["s_bx1"] = (int(hi_resp["s_bx1"]) + 1) % SECP_N  # type: ignore[arg-type]
    try:
        verify_honest_issue_nizk(
            (secp_g, secp_h, secp_h_nf), (pp_c_x0, pp_x1, pp_x2), hi_req, bad_hi_resp, hi_ctx
        )
    except ValueError:
        pass
    else:
        raise AssertionError("SECURITY FAILURE: HonestIssue/v3 accepted tampered s_bx1!")

    bad_hi_riss = dict(hi_resp)
    bad_hi_riss["s_r_iss"] = (int(hi_resp["s_r_iss"]) + 1) % SECP_N  # type: ignore[arg-type]
    try:
        verify_honest_issue_nizk(
            (secp_g, secp_h, secp_h_nf), (pp_c_x0, pp_x1, pp_x2), hi_req, bad_hi_riss, hi_ctx
        )
    except ValueError:
        pass
    else:
        raise AssertionError("SECURITY FAILURE: HonestIssue/v3 accepted tampered s_r_iss!")

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    print(
        f"[PASS] 5. FULL Pure-Python BulletproofRange51, AggBP51, KVAC ValueReissueProof, HonestIssue/v3 & BSHW\\x01 Wire "
        f"({elapsed_ms:.1f} ms):\n"
        f"       - secp256k1 BulletproofRange51 (688 B): Check 1 + 6-round IPA Check 2 PASS; 5/5 tampers rejected\n"
        f"       - NIST P-521 BulletproofRange51 (1,402 B): Check 1 + 6-round IPA Check 2 PASS; 3/3 tampers rejected\n"
        f"       - NIST P-521 Packed66 Schnorr (66 B pk, 132 B sig) & Parity-Free Packed66 Adaptor: U64_BE framed XOF + extract PASS; 2/2 tampers rejected\n"
        f"       - secp256k1 AggregatedBulletproof51 (m=4, 820 B): Check 1 + 8-round IPA Check 2 PASS; 3/3 tampers rejected\n"
        f"       - KVAC ValueReissueProof (1,725 B): Show MAC + BlindReq + OutEq + Balance + embedded BP51 PASS; 4/4 tampers rejected\n"
        f"       - KVAC 9-equation HonestIssue/v3 NIZK: PASS; 3/3 tampers rejected (rogue pp.x1_pub + s_bx1 + s_r_iss)\n"
        f"       - RoundParams (1,782 B, v5 digest with ppm_per_1000={rp_ppm_per_1000}, exit_delta={rp_vtxo_exit_delta}, wakeup_bits={rp_wakeup_prefix_bits}) "
        f"& OutputInclusionReceipt (1,593 B, OutputReceipt/v3 incl. ephemeral_pk): SHRINCS height-11 sigs verified; 1/1 eph_pk tamper rejected"
    )
    return 5 + 3 + 2 + 3 + 4 + 3 + 1


def verify_section_6(vectors: Dict[str, object]) -> int:
    # Field root-of-unity & updated MERKLE_NODE_IV sanity checks
    assert pow(KOALA_W, 127, KOALA_P) == KOALA_W24
    assert pow(KOALA_W24, 1 << 24, KOALA_P) == 1
    assert pow(KOALA_W24, 1 << 23, KOALA_P) == KOALA_P - 1
    assert MERKLE_NODE_IV == (
        0x8C0B6EF1, 0xFB612362, 0x432E837A, 0xC2E88D31,
        0x809B4482, 0x261277E1, 0xA15128FA, 0xD1E9E163,
    )

    vec = vectors["whir_stark_pq_vector"]  # type: ignore[index]
    assert vec["merkle_node_iv_domain"] == "BarkShield/WHIR/MerkleNode/IV/v1"
    assert vec["merkle_node_iv_u32"] == list(MERKLE_NODE_IV)

    proof_bytes = bytes.fromhex(vec["proof_hex"])
    assert len(proof_bytes) == vec["proof_bytes"], "proof_hex byte length != proof_bytes"
    assert 50_000 <= len(proof_bytes) <= 85_000, f"unexpected Pq100 Joint-Grover QROM proof length {len(proof_bytes)}"

    # Independently verify Joint-Grover QROM query+PoW soundness inequality on EVERY WHIR round!
    # Under Johnson query rate, query_bits = (inv_rate_log2 * queries) / 2, requiring
    # query_bits + pow_bits >= 2 * (100 + union_bits + 1) => inv_rate_log2 * queries + 2 * pow_bits >= 4 * eff_target.
    wcfg = vec["whir_config"]
    n_rounds = len(wcfg["inv_rate_log2s"])
    union_bits = (max(1, n_rounds) - 1).bit_length()
    eff_target = 100 + union_bits + 1  # JohnsonBound +1 proximity slack
    for r_i, (r_log2, q_i, p_i) in enumerate(
        zip(wcfg["inv_rate_log2s"], wcfg["queries"], wcfg["pow_bits"])
    ):
        assert r_log2 * q_i + 2 * p_i >= 4 * eff_target, (
            f"WHIR round {r_i} fails Joint-Grover QROM >=100b inequality: "
            f"{r_log2}*{q_i} + 2*{p_i} < 4*{eff_target}"
        )

    t0 = time.perf_counter()
    info = verify_whir_stark_pq_proof(vec, proof_bytes)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    # Mandatory Adversarial Negative Tamper Tests on the real PQ WHIR-STARK proof (including SC3 flip!)
    reject_reasons: List[str] = []

    def assert_rejected(
        label: str,
        tampered_proof: bytes,
        stmt_ovr: Optional[Dict[str, object]] = None,
        expect_substr: str = "",
    ) -> None:
        try:
            verify_whir_stark_pq_proof(vec, tampered_proof, stmt_override=stmt_ovr)
        except Exception as exc:
            msg = str(exc)
            if expect_substr and expect_substr.lower() not in msg.lower():
                raise AssertionError(
                    f"negative test '{label}' failed with unexpected error: {exc!r} (wanted {expect_substr!r})"
                ) from exc
            reject_reasons.append(f"{label} -> {msg}")
            return
        raise AssertionError(f"SECURITY FAILURE: negative test '{label}' was NOT rejected!")

    # (a) Flip 1 byte inside WHIR opening proof (inside Merkle/leaf body past Round-1 PoW)
    p_whir_flip = bytearray(proof_bytes)
    whir_flip_off = info["pow_abs_offsets"][0] + 64  # type: ignore[index]
    p_whir_flip[whir_flip_off] ^= 0x01
    assert_rejected("(a) WHIR flip", bytes(p_whir_flip))

    # (b) Flip 1 byte in SC1, LogUp-GKR, AND SC3!
    p_sc1_flip = bytearray(proof_bytes)
    p_sc1_flip[info["sc1_start_off"] + 12] ^= 0x01  # type: ignore[operator]
    assert_rejected("(b1) SC1 flip", bytes(p_sc1_flip))

    p_gkr_flip = bytearray(proof_bytes)
    p_gkr_flip[info["gkr_start_off"] + 25] ^= 0x01  # type: ignore[operator]
    assert_rejected("(b2) LogUp-GKR flip", bytes(p_gkr_flip))

    p_sc3_flip = bytearray(proof_bytes)
    p_sc3_flip[info["sc3_start_off"] + 40] ^= 0x01  # type: ignore[operator]
    assert_rejected("(b3) SC3 flip", bytes(p_sc3_flip))

    # (c) Tamper merkle_root in statement JSON
    bad_stmt = dict(vec["statement"])
    mr = bytearray(bytes.fromhex(bad_stmt["merkle_root"]))
    mr[0] ^= 0x80
    bad_stmt["merkle_root"] = mr.hex()
    assert_rejected("(c) merkle_root tamper", proof_bytes, stmt_ovr=bad_stmt)

    # (d) Append 1 trailing byte
    assert_rejected("(d) trailing byte", proof_bytes + b"\x00", expect_substr="trailing")

    # (e) Corrupt PoW nonce (flip 1 bit of exact Round-1 PoW nonce!)
    pow_off = info["pow_abs_offsets"][0]  # type: ignore[index]
    p_pow_flip = bytearray(proof_bytes)
    p_pow_flip[pow_off] ^= 0x01
    assert_rejected("(e) PoW nonce corrupt", bytes(p_pow_flip), expect_substr="pow")

    reasons_fmt = "\n".join(f"         * {r}" for r in reject_reasons)
    print(
        f"[PASS] 6. WHIR-PCS + Transcript + Sumcheck-Transition Verifier "
        f"({len(proof_bytes):,} B proof verified in {elapsed_ms:.1f} ms):\n"
        f"       - MERKLE_NODE_IV = SHA256(\"BarkShield/WHIR/MerkleNode/IV/v1\") verified\n"
        f"       - BSPQ v1 header + journal ({len(bytes.fromhex(vec['journal_hex']))} B) + "
        f"pub_inputs ({vec['pub_inputs_len']} Fp) reconstructed & verified\n"
        f"       - SC1 Gruen eq-factored R1CS zero-check: {info['sc1_rounds']} rounds + final check PASS\n"
        f"       - LogUp-GKR: top frac sum == 0 & Q_top != 0; "
        f"{info['gkr_upper_layers']} 4-ary + 1 5-ary ({info['gkr_total_layers']} layers) PASS\n"
        f"       - SC3 masked sumcheck: {info['sc3_rounds']} rounds parsed & transcript-chained + "
        f"CFS17 mask sparse opening verified; full circuit relation M(r_w)*v_w + pub_coeff*pub_total == sc3_reduced_rhs verified by Rust spartan_whir_verify\n"
        f"       - WHIR PCS opening ({info['whir_bytes']:,} B): {info['ood_count']} OOD (z not in F_p), "
        f"PoW {vec['whir_config']['pow_bits']} bits, Octopus Merkle ({info['verifier_hashes']} hashes, "
        f"queries={info['unique_queries']}), FinalPoly ({info['final_poly_len']} Fp5), 0 trailing bytes PASS\n"
        f"       - Negative tamper tests: {len(reject_reasons)}/{len(reject_reasons)} rejected "
        f"(incl. SC3 bit-flip):\n"
        f"{reasons_fmt}\n"
        f"       - Honest scope: WHIR-PCS + Transcript + Sumcheck-Transition Verifier "
        f"(full circuit relation M(r_w)*v_w + pub_coeff*pub_total == sc3_reduced_rhs verified by Rust spartan_whir_verify; "
        f"this standalone check verifies framing, transcript, SC1/GKR sumcheck transitions, SC3 transcript chaining + CFS17 mask sparse opening, "
        f"and WHIR PCS opening only)."
    )
    return len(reject_reasons)


def verify_section_7(vectors: Dict[str, object]) -> int:
    t0 = time.perf_counter()
    vec = vectors["stealth_and_mod500_vector"]  # type: ignore[index]
    tag = str(vec["tag"])  # type: ignore[index]
    assert tag == "BarkShield/Stealth/v2", tag
    output_idx = int(vec["output_idx"])  # type: ignore[index]
    idx_be = struct.pack(">I", output_idx)

    def framed_xof_sha256_py(protocol_id: str, out_len: int, label: str, parts: List[bytes]) -> bytes:
        q = bytearray()
        for raw in (protocol_id.encode("utf-8"), label.encode("utf-8")):
            q.extend(len(raw).to_bytes(8, "big"))
            q.extend(raw)
        q.extend(out_len.to_bytes(8, "big"))
        for part in parts:
            q.extend(len(part).to_bytes(8, "big"))
            q.extend(part)
        out = bytearray()
        ctr = 0
        while len(out) < out_len:
            blk = hashlib.sha256(ctr.to_bytes(8, "big") + bytes(q)).digest()
            take = min(32, out_len - len(out))
            out.extend(blk[:take])
            ctr += 1
        return bytes(out)

    def parse_bshield1(raw: str, curve: PrimeCurve) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        if not raw.startswith("bshield1:"):
            raise ValueError("bad prefix")
        parts = raw[len("bshield1:") :].split(":")
        if len(parts) != 2:
            raise ValueError("bad parts")
        expected_hex_len = curve.plen * 2
        for h in parts:
            if len(h) != expected_hex_len or any(c not in "0123456789abcdef" for c in h):
                raise ValueError("non-canonical hex (must be exact-length lowercase hex)")
        b0 = bytes.fromhex(parts[0])
        b1 = bytes.fromhex(parts[1])
        p0 = curve.decompress(b0, allow_identity=False)
        p1 = curve.decompress(b1, allow_identity=False)
        assert p0 is not None and p1 is not None
        return p0, p1

    def encode_bshield1(p0: Tuple[int, int], p1: Tuple[int, int], curve: PrimeCurve) -> str:
        return f"bshield1:{curve.compress(p0).hex()}:{curve.compress(p1).hex()}"

    scan_sk = int(vec["scan_sk_hex"], 16)  # type: ignore[index]
    spend_sk = int(vec["spend_sk_hex"], 16)  # type: ignore[index]
    eph_sk = int(vec["ephemeral_sk_hex"], 16)  # type: ignore[index]
    assert 0 < scan_sk < SECP_N and 0 < spend_sk < SECP_N and 0 < eph_sk < SECP_N
    addr = str(vec["bshield1_address"])  # type: ignore[index]

    scan_pk, spend_pk = parse_bshield1(addr, SECP256K1)
    assert encode_bshield1(scan_pk, spend_pk, SECP256K1) == addr
    assert SECP256K1.smul(scan_sk, SECP_G) == scan_pk
    assert SECP256K1.smul(spend_sk, SECP_G) == spend_pk

    eph_bytes = bytes.fromhex(vec["ephemeral_pk_hex"])  # type: ignore[index]
    eph_pk = SECP256K1.decompress(eph_bytes, allow_identity=False)
    out_pk = SECP256K1.decompress(bytes.fromhex(vec["output_pk_hex"]), allow_identity=False)  # type: ignore[index]
    assert eph_pk is not None and out_pk is not None
    assert SECP256K1.smul(eph_sk, SECP_G) == eph_pk

    shared_s = SECP256K1.smul(eph_sk, scan_pk)
    shared_r = SECP256K1.smul(scan_sk, eph_pk)
    assert shared_s is not None and shared_s == shared_r
    shared_bytes = SECP256K1.compress(shared_s)
    assert shared_bytes.hex() == vec["shared_point_hex"]  # type: ignore[index]
    spend_bytes = SECP256K1.compress(spend_pk)

    tweak = SECP256K1.hash_to_scalar(tag, [b"secp256k1", shared_bytes, eph_bytes, spend_bytes, idx_be])
    assert 0 < tweak < SECP_N
    assert f"{tweak:064x}" == vec["tweak_hex"]  # type: ignore[index]
    assert SECP256K1.add(spend_pk, SECP256K1.smul(tweak, SECP_G)) == out_pk

    rec_sk = (spend_sk + tweak) % SECP_N
    assert 0 < rec_sk < SECP_N
    assert f"{rec_sk:064x}" == vec["recovered_spend_sk_hex"]  # type: ignore[index]
    assert SECP256K1.smul(rec_sk, SECP_G) == out_pk

    out_xonly = bytes.fromhex(vec["output_xonly_hex"])  # type: ignore[index]
    assert out_xonly == out_pk[0].to_bytes(32, "big")
    msg32 = bytes.fromhex(vec["msg_hex"])  # type: ignore[index]
    sig64 = bytes.fromhex(vec["bip340_sig_hex"])  # type: ignore[index]
    assert bip340_verify(out_xonly, msg32, sig64), "stealth BIP-340 signature failed"

    # NIST P-521 context-bound stealth vector (66-byte framed XOF "BarkShield/v1", "BarkShield/Stealth/v2")
    p521_vec = vec["p521_stealth"]  # type: ignore[index]
    assert p521_vec["curve"] == "NIST-P521"  # type: ignore[index]
    p521_idx = int(p521_vec["output_idx"])  # type: ignore[index]
    p521_idx_be = struct.pack(">I", p521_idx)
    p521_scan_sk = int(p521_vec["scan_sk_hex"], 16)  # type: ignore[index]
    p521_spend_sk = int(p521_vec["spend_sk_hex"], 16)  # type: ignore[index]
    p521_eph_sk = int(p521_vec["ephemeral_sk_hex"], 16)  # type: ignore[index]
    assert 0 < p521_scan_sk < P521_N and 0 < p521_spend_sk < P521_N and 0 < p521_eph_sk < P521_N
    p521_addr = str(p521_vec["bshield1_address"])  # type: ignore[index]
    p521_scan_pk, p521_spend_pk = parse_bshield1(p521_addr, NIST_P521)
    assert encode_bshield1(p521_scan_pk, p521_spend_pk, NIST_P521) == p521_addr
    assert NIST_P521.smul(p521_scan_sk, P521_G) == p521_scan_pk
    assert NIST_P521.smul(p521_spend_sk, P521_G) == p521_spend_pk
    p521_eph_bytes = bytes.fromhex(p521_vec["ephemeral_pk_hex"])  # type: ignore[index]
    p521_eph_pk = NIST_P521.decompress(p521_eph_bytes, allow_identity=False)
    p521_out_pk = NIST_P521.decompress(bytes.fromhex(p521_vec["output_pk_hex"]), allow_identity=False)  # type: ignore[index]
    assert p521_eph_pk is not None and p521_out_pk is not None
    assert NIST_P521.smul(p521_eph_sk, P521_G) == p521_eph_pk
    p521_shared_s = NIST_P521.smul(p521_eph_sk, p521_scan_pk)
    p521_shared_r = NIST_P521.smul(p521_scan_sk, p521_eph_pk)
    assert p521_shared_s is not None and p521_shared_s == p521_shared_r
    p521_shared_bytes = NIST_P521.compress(p521_shared_s)
    assert p521_shared_bytes.hex() == p521_vec["shared_point_hex"]  # type: ignore[index]
    p521_spend_bytes = NIST_P521.compress(p521_spend_pk)
    p521_tweak_raw = framed_xof_sha256_py(
        "BarkShield/v1", 66, tag,
        [b"NIST-P521", p521_shared_bytes, p521_eph_bytes, p521_spend_bytes, p521_idx_be],
    )
    p521_tweak = int.from_bytes(p521_tweak_raw, "big") % P521_N
    assert 0 < p521_tweak < P521_N
    assert p521_tweak.to_bytes(66, "big").hex() == p521_vec["tweak_hex"]  # type: ignore[index]
    assert NIST_P521.add(p521_spend_pk, NIST_P521.smul(p521_tweak, P521_G)) == p521_out_pk
    p521_rec_sk = (p521_spend_sk + p521_tweak) % P521_N
    assert 0 < p521_rec_sk < P521_N
    assert p521_rec_sk.to_bytes(66, "big").hex() == p521_vec["recovered_spend_sk_hex"]  # type: ignore[index]
    assert NIST_P521.smul(p521_rec_sk, P521_G) == p521_out_pk

    palette_list = [int(x) for x in vectors["canonical_denom_vectors"]["palette_sat"]]  # type: ignore[index]
    palette = set(palette_list)

    def plan_canonical_denoms_py(amount_sat: int, max_outputs: int) -> Tuple[List[int], int]:
        out: List[int] = []
        rem = amount_sat
        for d in palette_list:
            while len(out) < max_outputs and rem >= d:
                out.append(d)
                rem -= d
        return out, rem

    def plan_pr1_stock_refresh_py(amount_sat: int, max_outputs: int) -> Tuple[List[int], Optional[int]]:
        if max_outputs == 0 or amount_sat == 0:
            return [], None
        if max_outputs == 1:
            outs, rem = plan_canonical_denoms_py(amount_sat, 1)
            return (outs, None) if rem == 0 else ([], amount_sat)
        full_outs, full_rem = plan_canonical_denoms_py(amount_sat, max_outputs)
        if full_rem == 0:
            return full_outs, None
        clean_cap = max_outputs - 1
        outs, rem = plan_canonical_denoms_py(amount_sat, clean_cap)
        if rem >= 330:
            return outs, rem
        if not outs:
            return [], amount_sat
        last_d = outs.pop()
        cleanable = last_d + rem - 330
        sub_outs, sub_rem = plan_canonical_denoms_py(cleanable, clean_cap - len(outs))
        outs.extend(sub_outs)
        return outs, sub_rem + 330

    def plan_arbitrary_blinded_send_py(
        total_in: int, amt: int, max_out: int, policy: str
    ) -> Optional[Tuple[List[int], Optional[int], List[int], Optional[int], int]]:
        if max_out == 0 or amt < 330 or total_in < amt or total_in % 500 != 0:
            return None
        rc, rq = plan_pr1_stock_refresh_py(amt, max_out)
        chg = total_in - amt
        if chg == 0:
            return rc, rq, [], None, 0
        if policy == "ExactWithQuarantinedChange":
            if chg < 330:
                return rc, rq, [], None, chg
            cc, cq = plan_pr1_stock_refresh_py(chg, max_out)
            return rc, rq, cc, cq, 0
        if policy == "Phase2UnredeemedBurn":
            cc, rem = plan_canonical_denoms_py(chg, max_out)
            if rem >= 500:
                return None
            return rc, rq, cc, None, rem
        raise ValueError(f"unknown policy {policy}")

    def count_pairs(outs: Sequence[int]) -> int:
        odds = [x % 500 for x in outs if x % 500 != 0]
        c = 0
        for i in range(len(odds)):
            for j in range(i + 1, len(odds)):
                if (odds[i] + odds[j]) % 500 == 0:
                    c += 1
        return c

    # Non-canonical 500-multiples and 0 MUST NOT trigger false-positive mod-500 pairs
    assert count_pairs([1500, 3000]) == 0
    assert count_pairs([0, 0]) == 0

    def check_plan(name: str, policy: str, expect_pairs: int, expect_chg_q_none: bool) -> None:
        p = vec[name]  # type: ignore[index]
        rc = [int(x) for x in p["recip_clean"]]  # type: ignore[index]
        rq = p["recip_quarantined"]  # type: ignore[index]
        cc = [int(x) for x in p["change_clean"]]  # type: ignore[index]
        cq = p["change_quarantined"]  # type: ignore[index]
        burn = int(p["phase2_unredeemed_burn_sat"])  # type: ignore[index]
        total_in = int(p["total_clean_in_sat"])  # type: ignore[index]
        amt = int(p["amount_sat"])  # type: ignore[index]
        recomputed = plan_arbitrary_blinded_send_py(total_in, amt, 16, policy)
        assert recomputed == (rc, rq, cc, cq, burn), f"plan mismatch for {name}: {recomputed}"
        assert total_in % 500 == 0 and burn < 500
        assert rq is None or int(rq) >= 330
        assert cq is None or int(cq) >= 330
        assert all(x in palette for x in rc) and all(x in palette for x in cc)
        assert sum(rc) + (int(rq) if rq is not None else 0) == amt
        assert (cq is None) == expect_chg_q_none
        if policy == "Phase2UnredeemedBurn":
            assert burn == (total_in - amt) % 500
        all_outs = rc + ([int(rq)] if rq is not None else []) + cc + ([int(cq)] if cq is not None else [])
        assert sum(all_outs) + burn == total_in
        pairs = count_pairs(all_outs)
        assert pairs == expect_pairs == int(p["mod500_complement_pairs"])  # type: ignore[index]

    check_plan("arbitrary_send_6123_exact", "ExactWithQuarantinedChange", 1, False)
    check_plan("arbitrary_send_6123_phase2_burn", "Phase2UnredeemedBurn", 0, True)
    check_plan("arbitrary_send_9800_exact", "ExactWithQuarantinedChange", 1, False)

    # Tight-cap Phase2UnredeemedBurn MUST fail closed (None) instead of burning >= 500 sat
    tc = vec["arbitrary_send_tight_cap_rejected"]  # type: ignore[index]
    assert tc["expected_result"] is None  # type: ignore[index]
    assert (
        plan_arbitrary_blinded_send_py(
            int(tc["total_clean_in_sat"]),  # type: ignore[index]
            int(tc["amount_sat"]),  # type: ignore[index]
            int(tc["max_outputs_per_side"]),  # type: ignore[index]
            str(tc["policy"]),  # type: ignore[index]
        )
        is None
    )

    # Phase-1 fee burn anti-pattern identity (read from JSON vector)
    p1_ap = vec["phase1_fee_burn_anti_pattern"]  # type: ignore[index]
    p1_in = int(p1_ap["total_clean_in_sat"])  # type: ignore[index]
    p1_amt = int(p1_ap["amount_sat"])  # type: ignore[index]
    p1_fee = int(p1_ap["phase1_fee_sat"])  # type: ignore[index]
    p1_net = int(p1_ap["phase1_net_sat"])  # type: ignore[index]
    p1_odd = int(p1_ap["recip_odd_sat"])  # type: ignore[index]
    p1_res = int(p1_ap["shared_residue_mod500"])  # type: ignore[index]
    assert p1_fee == (p1_in - p1_amt) % 500
    assert p1_net == p1_in - p1_fee
    assert p1_net % 500 == p1_odd % 500 == p1_res

    # Negative tamper checks
    neg = 0
    # (a) Wrong scan_sk must fail stealth detection
    wrong_shared = SECP256K1.smul((scan_sk + 1) % SECP_N, eph_pk)
    assert wrong_shared is not None
    wrong_tweak = SECP256K1.hash_to_scalar(
        tag, [b"secp256k1", SECP256K1.compress(wrong_shared), eph_bytes, spend_bytes, idx_be]
    )
    assert SECP256K1.add(spend_pk, SECP256K1.smul(wrong_tweak, SECP_G)) != out_pk
    neg += 1

    # (b) Tampered ephemeral_pk must fail stealth detection
    bad_eph = SECP256K1.add(eph_pk, SECP_G)
    assert bad_eph is not None
    bad_shared = SECP256K1.smul(scan_sk, bad_eph)
    assert bad_shared is not None
    bad_tweak = SECP256K1.hash_to_scalar(
        tag, [b"secp256k1", SECP256K1.compress(bad_shared), SECP256K1.compress(bad_eph), spend_bytes, idx_be]
    )
    assert SECP256K1.add(spend_pk, SECP256K1.smul(bad_tweak, SECP_G)) != out_pk
    neg += 1

    # (c) On-curve tampered key (out_pk + G).x, tampered sig64, and tampered msg32 must fail BIP-340
    oncurve_bad_pk = SECP256K1.add(out_pk, SECP_G)
    assert oncurve_bad_pk is not None
    assert not bip340_verify(oncurve_bad_pk[0].to_bytes(32, "big"), msg32, sig64)
    bad_sig = bytes([sig64[0] ^ 0x01]) + sig64[1:]
    bad_msg = bytes([msg32[0] ^ 0x01]) + msg32[1:]
    assert not bip340_verify(out_xonly, msg32, bad_sig)
    assert not bip340_verify(out_xonly, bad_msg, sig64)
    neg += 1

    # (d) Malformed / non-canonical bshield1: addresses rejected (identity, uppercase, whitespace, wrong prefix, extra ':')
    for bad_addr in [
        "bshield1:02aa:02bb",
        "ark1pfoo",
        "bshield1:02aa:02bb:02cc",
        "bshield1:" + ("00" * 33) + ":" + spend_bytes.hex(),
        addr.upper(),
        " " + addr,
        addr + "\n",
    ]:
        rejected = False
        try:
            parse_bshield1(bad_addr, SECP256K1)
        except ValueError:
            rejected = True
        assert rejected, f"bshield1 accepted malformed input: {bad_addr!r}"
    neg += 1

    # (e) Tampered output_idx must fail stealth detection on both secp256k1 and NIST P-521
    idx_bad_be = struct.pack(">I", output_idx + 1)
    tweak_bad_idx = SECP256K1.hash_to_scalar(
        tag, [b"secp256k1", shared_bytes, eph_bytes, spend_bytes, idx_bad_be]
    )
    assert SECP256K1.add(spend_pk, SECP256K1.smul(tweak_bad_idx, SECP_G)) != out_pk
    p521_tweak_bad_idx = int.from_bytes(
        framed_xof_sha256_py(
            "BarkShield/v1", 66, tag,
            [b"NIST-P521", p521_shared_bytes, p521_eph_bytes, p521_spend_bytes, struct.pack(">I", p521_idx + 1)],
        ),
        "big",
    ) % P521_N
    assert NIST_P521.add(p521_spend_pk, NIST_P521.smul(p521_tweak_bad_idx, P521_G)) != p521_out_pk
    neg += 1

    ms = (time.perf_counter() - t0) * 1000.0
    print(
        f"[PASS] 7. ECDH Stealth/v2 (secp256k1 + NIST P-521) & Mod-500 Complement Law ({ms:.1f} ms): "
        f"DH symmetry, context-bound tweak, framed 66 B XOF, BIP-340 sig, exact plans + tight-cap fail-closed, {neg}/{neg} negative tamper checks PASS"
    )
    return neg


# ============================================================================
# Section 8: `[H1]` `HA-KVAC` OAFE (`secp256k1` Phase 1–4 + `1->2` Reissue + `NIST P-521`)
# ============================================================================


def _oafe_decode_pp(curve: PrimeCurve, raw: bytes) -> Dict[str, Tuple[int, int]]:
    r = WireReader(raw, framed=True)
    pp = {
        "c_x0": r.read_point(curve),
        "x1_pub": r.read_point(curve),
        "x2_pub": r.read_point(curve),
        "x3_g": r.read_point(curve),
        "x3_h": r.read_point(curve),
    }
    r.ensure_eof()
    return pp


def _oafe_decode_req(curve: PrimeCurve, r: WireReader) -> Dict[str, object]:
    user_pk = r.read_point(curve)
    ct1 = (r.read_point(curve), r.read_point(curve))
    ct2 = (r.read_point(curve), r.read_point(curve))
    rev = r.read_opt_scalar(curve)
    chal = r.read_scalar(curve)
    resp_k = r.read_scalar(curve)
    resp_m1 = r.read_scalar(curve)
    resp_nu = r.read_scalar(curve)
    resp_r1 = r.read_scalar(curve)
    resp_r2 = r.read_scalar(curve)
    if rev is not None and resp_m1 != 0:
        raise ValueError("revealed_m1 with nonzero resp_m1")
    return {
        "user_pk": user_pk,
        "ct1": ct1,
        "ct2": ct2,
        "revealed_m1": rev,
        "challenge": chal,
        "resp_k": resp_k,
        "resp_m1": resp_m1,
        "resp_nu": resp_nu,
        "resp_r1": resp_r1,
        "resp_r2": resp_r2,
    }


def _oafe_decode_resp(curve: PrimeCurve, raw: bytes) -> Dict[str, object]:
    r = WireReader(raw, framed=True)
    u = r.read_point(curve)
    y_pt = r.read_point(curve)
    s_asp = r.read_scalar(curve)
    if s_asp == 0:
        raise ValueError("s_asp == 0")
    prove_y = r.read_bool()
    p_cx0 = r.read_point(curve)
    p_x1 = r.read_point(curve)
    p_x2 = r.read_point(curve)
    e1 = r.read_point(curve)
    e2 = r.read_point(curve)
    chal = r.read_scalar(curve)
    s_b = r.read_scalar(curve)
    s_bx0 = r.read_scalar(curve)
    s_bx1 = r.read_scalar(curve)
    s_bx2 = r.read_scalar(curve)
    s_bx0_blind = r.read_scalar(curve)
    s_x3 = r.read_scalar(curve)
    s_r_iss = r.read_scalar(curve)
    s_y = r.read_scalar(curve)
    if not prove_y and s_y != 0:
        raise ValueError("prove_y_dlog=false with nonzero s_y")
    r.ensure_eof()
    return {
        "u": u,
        "y_pt": y_pt,
        "s_asp": s_asp,
        "prove_y_dlog": prove_y,
        "p_cx0": p_cx0,
        "p_x1": p_x1,
        "p_x2": p_x2,
        "e1_tilde": e1,
        "e2_tilde": e2,
        "chal": chal,
        "s_b": s_b,
        "s_bx0": s_bx0,
        "s_bx1": s_bx1,
        "s_bx2": s_bx2,
        "s_bx0_blind": s_bx0_blind,
        "s_x3": s_x3,
        "s_r_iss": s_r_iss,
        "s_y": s_y,
    }


def _oafe_decode_show_direct(curve: PrimeCurve, raw: bytes) -> Dict[str, object]:
    r = WireReader(raw, framed=True)
    m1_sats = r.read_u64()
    if m1_sats == 0 or m1_sats >= VALUE_BOUND:
        raise ValueError("m1_sats out of range")
    out = {
        "m1_sats": m1_sats,
        "u_p": r.read_point(curve),
        "c_m2": r.read_point(curve),
        "nullifier": r.read_point(curve),
        "c_v": r.read_point(curve),
        "t_pt": r.read_point(curve),
        "chal": r.read_scalar(curve),
        "s_m2": r.read_scalar(curve),
        "s_z2": r.read_scalar(curve),
        "s_delta": r.read_scalar(curve),
        "s_rv": r.read_scalar(curve),
    }
    r.ensure_eof()
    return out


def _oafe_decode_show_hidden(curve: PrimeCurve, r: WireReader) -> Dict[str, object]:
    return {
        "u_p": r.read_point(curve),
        "c_m1": r.read_point(curve),
        "c_m2": r.read_point(curve),
        "nullifier": r.read_point(curve),
        "c_v": r.read_point(curve),
        "ped_val": r.read_point(curve),
        "t_pt": r.read_point(curve),
        "chal": r.read_scalar(curve),
        "s_m1": r.read_scalar(curve),
        "s_m2": r.read_scalar(curve),
        "s_z1": r.read_scalar(curve),
        "s_z2": r.read_scalar(curve),
        "s_delta": r.read_scalar(curve),
        "s_rv": r.read_scalar(curve),
        "s_rho": r.read_scalar(curve),
    }


def _oafe_verify_blind_req(curve: PrimeCurve, ctx: bytes, req: Dict[str, object]) -> bool:
    g, h, h_nf = kvac_gens(curve)
    upk = req["user_pk"]
    if upk in (None, h, h_nf):
        return False
    ct1 = req["ct1"]
    ct2 = req["ct2"]
    rev = req["revealed_m1"]
    c = req["challenge"]
    if rev is not None and req["resp_m1"] != 0:
        return False
    a_pk = curve.sub(curve.smul(req["resp_k"], g), curve.smul(c, upk))
    a_11 = curve.sub(curve.smul(req["resp_r1"], g), curve.smul(c, ct1[0]))
    if rev is not None:
        a_12 = curve.sub(
            curve.smul(req["resp_r1"], upk),
            curve.smul(c, curve.sub(ct1[1], curve.smul(rev, g))),
        )
    else:
        a_12 = curve.sub(
            curve.add(curve.smul(req["resp_m1"], g), curve.smul(req["resp_r1"], upk)),
            curve.smul(c, ct1[1]),
        )
    a_21 = curve.sub(curve.smul(req["resp_r2"], g), curve.smul(c, ct2[0]))
    a_22 = curve.sub(
        curve.add(curve.smul(req["resp_nu"], g), curve.smul(req["resp_r2"], upk)),
        curve.smul(c, ct2[1]),
    )
    name_b = curve.name.encode("ascii")
    rev_flag = b"\x01" if rev is not None else b"\x00"
    rev_b = rev.to_bytes(curve.slen, "big") if rev is not None else (b"\x00" * curve.slen)
    exp = curve.hash_to_scalar(
        "BarkShield/OAFE/BlindReq/v1",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(ctx)),
            ctx,
            curve.compress(g),
            curve.compress(h),
            rev_flag,
            rev_b,
            curve.compress(upk),
            curve.compress(ct1[0]),
            curve.compress(ct1[1]),
            curve.compress(ct2[0]),
            curve.compress(ct2[1]),
            curve.compress(a_pk),
            curve.compress(a_11),
            curve.compress(a_12),
            curve.compress(a_21),
            curve.compress(a_22),
        ],
    )
    return exp == c


def _oafe_verify_honest_issue(
    curve: PrimeCurve,
    ctx: bytes,
    pp: Dict[str, Tuple[int, int]],
    req: Dict[str, object],
    resp: Dict[str, object],
    expect_y_dlog: bool,
) -> bool:
    g, h, _ = kvac_gens(curve)
    if resp["prove_y_dlog"] != expect_y_dlog or resp["s_asp"] == 0:
        return False
    if not expect_y_dlog and resp["s_y"] != 0:
        return False
    c = resp["chal"]
    t_u = curve.sub(curve.smul(resp["s_b"], g), curve.smul(c, resp["u"]))
    if expect_y_dlog:
        t_y = curve.sub(curve.smul(resp["s_y"], g), curve.smul(c, resp["y_pt"]))
        t_y_b = curve.compress(t_y)
    else:
        t_y_b = b"\x00" * curve.plen
    t_b_cx0 = curve.sub(curve.smul(resp["s_b"], pp["c_x0"]), curve.smul(c, resp["p_cx0"]))
    t_b_x1 = curve.sub(curve.smul(resp["s_b"], pp["x1_pub"]), curve.smul(c, resp["p_x1"]))
    t_b_x2 = curve.sub(curve.smul(resp["s_b"], pp["x2_pub"]), curve.smul(c, resp["p_x2"]))
    t_cx0 = curve.sub(
        curve.add(curve.smul(resp["s_bx0"], g), curve.smul(resp["s_bx0_blind"], h)),
        curve.smul(c, resp["p_cx0"]),
    )
    t_x1 = curve.sub(curve.smul(resp["s_bx1"], h), curve.smul(c, resp["p_x1"]))
    t_x2 = curve.sub(curve.smul(resp["s_bx2"], h), curve.smul(c, resp["p_x2"]))
    t_x3_g = curve.sub(curve.smul(resp["s_x3"], g), curve.smul(c, pp["x3_g"]))
    t_x3_h = curve.sub(curve.smul(resp["s_x3"], h), curve.smul(c, pp["x3_h"]))
    ct1 = req["ct1"]
    ct2 = req["ct2"]
    t_e1 = curve.sub(
        curve.add(
            curve.add(curve.smul(resp["s_r_iss"], g), curve.smul(resp["s_bx1"], ct1[0])),
            curve.smul(resp["s_bx2"], ct2[0]),
        ),
        curve.smul(c, resp["e1_tilde"]),
    )
    t_e2 = curve.sub(
        curve.add(
            curve.add(
                curve.add(
                    curve.add(
                        curve.smul(resp["s_r_iss"], req["user_pk"]),
                        curve.smul(resp["s_bx0"], g),
                    ),
                    curve.smul(resp["s_bx1"], ct1[1]),
                ),
                curve.smul(resp["s_bx2"], curve.add(ct2[1], curve.smul(resp["s_asp"], g))),
            ),
            curve.smul(resp["s_x3"], resp["y_pt"]),
        ),
        curve.smul(c, resp["e2_tilde"]),
    )
    name_b = curve.name.encode("ascii")
    pp_b = b"".join(curve.compress(pp[k]) for k in ("c_x0", "x1_pub", "x2_pub", "x3_g", "x3_h"))
    exp = curve.hash_to_scalar(
        "BarkShield/OAFE/HonestIssue/v1",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(ctx)),
            ctx,
            curve.compress(g),
            curve.compress(h),
            pp_b,
            curve.compress(req["user_pk"]),
            curve.compress(ct1[0]),
            curve.compress(ct1[1]),
            curve.compress(ct2[0]),
            curve.compress(ct2[1]),
            resp["s_asp"].to_bytes(curve.slen, "big"),
            b"\x01" if expect_y_dlog else b"\x00",
            curve.compress(resp["u"]),
            curve.compress(resp["y_pt"]),
            curve.compress(resp["p_cx0"]),
            curve.compress(resp["p_x1"]),
            curve.compress(resp["p_x2"]),
            curve.compress(resp["e1_tilde"]),
            curve.compress(resp["e2_tilde"]),
            curve.compress(t_u),
            t_y_b,
            curve.compress(t_b_cx0),
            curve.compress(t_b_x1),
            curve.compress(t_b_x2),
            curve.compress(t_cx0),
            curve.compress(t_x1),
            curve.compress(t_x2),
            curve.compress(t_x3_g),
            curve.compress(t_x3_h),
            curve.compress(t_e1),
            curve.compress(t_e2),
        ],
    )
    return exp == c


def _oafe_verify_show_direct(
    curve: PrimeCurve,
    ctx: bytes,
    sk: Tuple[int, int, int, int],
    pp: Dict[str, Tuple[int, int]],
    sh: Dict[str, object],
) -> bool:
    x0, x1, x2, x3 = sk
    g, h, h_nf = kvac_gens(curve)
    m1_sats = sh["m1_sats"]
    if m1_sats == 0 or m1_sats >= VALUE_BOUND:
        return False
    m1 = m1_sats % curve.n
    z_asp = curve.sub(
        curve.add(
            curve.add(
                curve.smul((x0 + x1 * m1) % curve.n, sh["u_p"]),
                curve.smul(x2, sh["c_m2"]),
            ),
            curve.smul(x3, sh["t_pt"]),
        ),
        sh["c_v"],
    )
    c = sh["chal"]
    a_z = curve.sub(
        curve.sub(
            curve.add(curve.smul(sh["s_z2"], pp["x2_pub"]), curve.smul(sh["s_delta"], pp["x3_g"])),
            curve.smul(sh["s_rv"], g),
        ),
        curve.smul(c, z_asp),
    )
    a_cm2 = curve.sub(
        curve.add(curve.smul(sh["s_m2"], sh["u_p"]), curve.smul(sh["s_z2"], h)),
        curve.smul(c, sh["c_m2"]),
    )
    a_nf = curve.sub(curve.smul(sh["s_m2"], h_nf), curve.smul(c, sh["nullifier"]))
    name_b = curve.name.encode("ascii")
    pp_b = b"".join(curve.compress(pp[k]) for k in ("c_x0", "x1_pub", "x2_pub", "x3_g", "x3_h"))
    exp = curve.hash_to_scalar(
        "BarkShield/OAFE/ShowDirect/v1",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(ctx)),
            ctx,
            curve.compress(g),
            curve.compress(h),
            curve.compress(h_nf),
            pp_b,
            struct.pack(">Q", m1_sats),
            curve.compress(sh["u_p"]),
            curve.compress(sh["c_m2"]),
            curve.compress(sh["nullifier"]),
            curve.compress(sh["c_v"]),
            curve.compress(sh["t_pt"]),
            curve.compress(a_z),
            curve.compress(a_cm2),
            curve.compress(a_nf),
        ],
    )
    return exp == c


def _oafe_verify_show_hidden(
    curve: PrimeCurve,
    ctx: bytes,
    sk: Tuple[int, int, int, int],
    pp: Dict[str, Tuple[int, int]],
    sh: Dict[str, object],
) -> bool:
    x0, x1, x2, x3 = sk
    g, h, h_nf = kvac_gens(curve)
    z_asp = curve.sub(
        curve.add(
            curve.add(
                curve.add(curve.smul(x0, sh["u_p"]), curve.smul(x1, sh["c_m1"])),
                curve.smul(x2, sh["c_m2"]),
            ),
            curve.smul(x3, sh["t_pt"]),
        ),
        sh["c_v"],
    )
    c = sh["chal"]
    a_z = curve.sub(
        curve.sub(
            curve.add(
                curve.add(curve.smul(sh["s_z1"], pp["x1_pub"]), curve.smul(sh["s_z2"], pp["x2_pub"])),
                curve.smul(sh["s_delta"], pp["x3_g"]),
            ),
            curve.smul(sh["s_rv"], g),
        ),
        curve.smul(c, z_asp),
    )
    a_cm1 = curve.sub(
        curve.add(curve.smul(sh["s_m1"], sh["u_p"]), curve.smul(sh["s_z1"], h)),
        curve.smul(c, sh["c_m1"]),
    )
    a_cm2 = curve.sub(
        curve.add(curve.smul(sh["s_m2"], sh["u_p"]), curve.smul(sh["s_z2"], h)),
        curve.smul(c, sh["c_m2"]),
    )
    a_nf = curve.sub(curve.smul(sh["s_m2"], h_nf), curve.smul(c, sh["nullifier"]))
    a_ped = curve.sub(
        curve.add(curve.smul(sh["s_m1"], g), curve.smul(sh["s_rho"], h)),
        curve.smul(c, sh["ped_val"]),
    )
    name_b = curve.name.encode("ascii")
    pp_b = b"".join(curve.compress(pp[k]) for k in ("c_x0", "x1_pub", "x2_pub", "x3_g", "x3_h"))
    exp = curve.hash_to_scalar(
        "BarkShield/OAFE/ShowHidden/v1",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(ctx)),
            ctx,
            curve.compress(g),
            curve.compress(h),
            curve.compress(h_nf),
            pp_b,
            curve.compress(sh["u_p"]),
            curve.compress(sh["c_m1"]),
            curve.compress(sh["c_m2"]),
            curve.compress(sh["nullifier"]),
            curve.compress(sh["c_v"]),
            curve.compress(sh["ped_val"]),
            curve.compress(sh["t_pt"]),
            curve.compress(a_z),
            curve.compress(a_cm1),
            curve.compress(a_cm2),
            curve.compress(a_nf),
            curve.compress(a_ped),
        ],
    )
    return exp == c


def _oafe_verify_reissue(
    curve: PrimeCurve,
    ctx: bytes,
    sk: Tuple[int, int, int, int],
    pp: Dict[str, Tuple[int, int]],
    raw: bytes,
) -> Dict[str, object]:
    r = WireReader(raw, framed=True)
    asp_nonce = r.read_fixed(32)
    n_in = r.read_u32()
    assert 1 <= n_in <= 16
    inputs = [_oafe_decode_show_hidden(curve, r) for _ in range(n_in)]
    n_out = r.read_u32()
    assert 1 <= n_out <= 4
    out_commits = [r.read_point(curve) for _ in range(n_out)]
    n_req = r.read_u32()
    assert n_req == n_out
    out_reqs = [_oafe_decode_req(curve, r) for _ in range(n_req)]
    n_bc = r.read_u32()
    assert n_bc == n_out
    out_bc = [r.read_scalar(curve) for _ in range(n_bc)]
    n_br = r.read_u32()
    assert n_br == n_out
    out_br = [r.read_scalar(curve) for _ in range(n_br)]
    bp_raw = r.read_bytes()
    bal_chal = r.read_scalar(curve)
    bal_resp = r.read_scalar(curve)
    r.ensure_eof()

    g, h, _ = kvac_gens(curve)
    for idx, inp in enumerate(inputs):
        assert _oafe_verify_show_hidden(curve, ctx + struct.pack(">I", idx), sk, pp, inp)

    m_pow2 = 1 << (n_out - 1).bit_length()
    bp_g, bp_h, bp_gh = compute_bp_gens(curve, 64 * m_pow2)
    assert verify_bulletproof_crypto(curve, bp_g, bp_h, bp_gh, g, h, out_commits, ctx, bp_raw, m_pow2)

    delta_ped = None
    for inp in inputs:
        delta_ped = curve.add(delta_ped, inp["ped_val"])
    for c_pt in out_commits:
        delta_ped = curve.sub(delta_ped, c_pt)
    t_bal = curve.sub(curve.smul(bal_resp, h), curve.smul(bal_chal, delta_ped))
    name_b = curve.name.encode("ascii")
    exp_bal = curve.hash_to_scalar(
        "BarkShield/OAFE/Reissue/Bal/v1",
        [
            struct.pack(">I", len(name_b)),
            name_b,
            struct.pack(">I", len(ctx)),
            ctx,
            asp_nonce,
            curve.compress(h),
            curve.compress(delta_ped),
            curve.compress(t_bal),
        ],
    )
    assert exp_bal == bal_chal

    for j, oreq in enumerate(out_reqs):
        assert oreq["revealed_m1"] is None
        out_ctx = ctx + b"out" + struct.pack(">I", j)
        assert _oafe_verify_blind_req(curve, out_ctx, oreq)
        diff_base = curve.sub(h, oreq["user_pk"])
        assert diff_base is not None
        diff_pt = curve.sub(out_commits[j], oreq["ct1"][1])
        a_bind = curve.sub(curve.smul(out_br[j], diff_base), curve.smul(out_bc[j], diff_pt))
        a_c1 = curve.sub(curve.smul(out_br[j], g), curve.smul(out_bc[j], oreq["ct1"][0]))
        exp_b = curve.hash_to_scalar(
            "BarkShield/OAFE/Reissue/Ct1PedBind/v1",
            [
                struct.pack(">I", len(name_b)),
                name_b,
                struct.pack(">I", len(out_ctx)),
                out_ctx,
                curve.compress(g),
                curve.compress(h),
                curve.compress(oreq["user_pk"]),
                curve.compress(out_commits[j]),
                curve.compress(oreq["ct1"][0]),
                curve.compress(oreq["ct1"][1]),
                curve.compress(diff_pt),
                curve.compress(a_bind),
                curve.compress(a_c1),
            ],
        )
        assert exp_b == out_bc[j]
    return {"asp_nonce": asp_nonce, "inputs": inputs, "out_reqs": out_reqs, "out_commits": out_commits, "out_bc": out_bc, "out_br": out_br, "bp_raw": bp_raw}


def _oafe_verify_adaptor_presig(
    q_xonly: bytes, t_pt: Tuple[int, int], msg32: bytes, r_prime: Tuple[int, int], s_tilde: int, parity_odd: bool, r_x: bytes
) -> bool:
    if t_pt is None or r_prime is None:
        return False
    q_even = SECP256K1.lift_x_even(q_xonly)
    r_comb = SECP256K1.add(r_prime, t_pt)
    if r_comb is None:
        return False
    if r_comb[0].to_bytes(32, "big") != r_x or ((r_comb[1] & 1) == 1) != parity_odd:
        return False
    e = SECP256K1.hash_to_scalar("BIP0340/challenge", [r_x, q_xonly, msg32])
    lhs = SECP256K1.smul(s_tilde, SECP256K1.G)
    b_rp = SECP256K1.neg(r_prime) if parity_odd else r_prime
    rhs = SECP256K1.add(b_rp, SECP256K1.smul(e, q_even))
    return lhs == rhs


def verify_section_8(vectors: Dict[str, object]) -> int:
    t0 = time.perf_counter()
    v = vectors["oafe_ha_kvac_vector"]  # type: ignore[index]
    ctx = bytes.fromhex(v["round_ctx_hex"])  # type: ignore[index]
    re_ctx = bytes.fromhex(v["reissue_ctx_hex"])  # type: ignore[index]
    pp = _oafe_decode_pp(SECP256K1, bytes.fromhex(v["issuer_pp_wire_hex"]))  # type: ignore[index]
    sk = tuple(int.from_bytes(bytes.fromhex(v[f"issuer_sk_{k}_hex"]), "big") for k in ("x0", "x1", "x2", "x3"))  # type: ignore[index]

    r_req = WireReader(bytes.fromhex(v["blind_issue_req_wire_hex"]), framed=True)  # type: ignore[index]
    req1 = _oafe_decode_req(SECP256K1, r_req)
    r_req.ensure_eof()
    assert _oafe_verify_blind_req(SECP256K1, ctx, req1)

    resp1 = _oafe_decode_resp(SECP256K1, bytes.fromhex(v["blind_issue_resp_wire_hex"]))  # type: ignore[index]
    assert _oafe_verify_honest_issue(SECP256K1, ctx, pp, req1, resp1, True)

    sh1 = _oafe_decode_show_direct(SECP256K1, bytes.fromhex(v["show_direct_wire_hex"]))  # type: ignore[index]
    assert _oafe_verify_show_direct(SECP256K1, ctx, sk, pp, sh1)

    # Verify 1->2 OafeReissue with AggregatedBulletproof51 & ct1-Pedersen DLog bind
    re_raw = bytes.fromhex(v["reissue_1to2_req_wire_hex"])  # type: ignore[index]
    re_obj = _oafe_verify_reissue(SECP256K1, re_ctx, sk, pp, re_raw)

    # Zero-connector TRUC v3 tx_round == 154 vB
    rtx = parse_btc_tx(bytes.fromhex(v["round_tx_hex"]))  # type: ignore[index]
    assert rtx["version"] == 3 and len(rtx["inputs"]) == 1 and len(rtx["outputs"]) == 2
    assert v["round_tx_signed_vsize"] == 154  # type: ignore[index]

    # HarkAdaptorLeafPolicy + BIP-341 Tapscript sighash + AdaptorPreSig + completed libsecp256k1 claim sigs
    rl = WireReader(bytes.fromhex(v["leaf_wire_hex"]), framed=True)  # type: ignore[index]
    l_upk = rl.read_secp_point()
    l_apk = rl.read_secp_point()
    l_exp = rl.read_u32()
    l_amt = rl.read_u64()
    l_tpt = rl.read_secp_point()
    rl.ensure_eof()
    assert l_tpt == sh1["t_pt"]
    unlock_script = (
        bytes([0x20])
        + l_upk[0].to_bytes(32, "big")
        + bytes([0xAD, 0x20])
        + l_apk[0].to_bytes(32, "big")
        + bytes([0xAC])
    )
    expiry_script = (
        encode_script_int_push(l_exp)
        + bytes([0xB1, 0x75, 0x20])
        + l_apk[0].to_bytes(32, "big")
        + bytes([0xAC])
    )
    internal_x = musig2_key_agg_xonly([l_upk, l_apk])
    h_u = tapleaf_hash(unlock_script)
    h_e = tapleaf_hash(expiry_script)
    merkle = tapbranch_hash(h_e, h_u)
    tweak_int = int.from_bytes(tagged_hash("TapTweak", [internal_x, merkle]), "big") % SECP_N
    q_int = SECP256K1.lift_x_even(internal_x)
    q_tw = SECP256K1.add(q_int, SECP256K1.smul(tweak_int, SECP256K1.G))
    leaf_spk = bytes([0x51, 0x20]) + q_tw[0].to_bytes(32, "big")

    claim_tx = parse_btc_tx(bytes.fromhex(v["leaf_claim_tx_hex"]))  # type: ignore[index]
    assert claim_tx["version"] == 3 and claim_tx["outputs"][1]["value"] == 0 and claim_tx["outputs"][1]["script_pubkey"] == b"\x51\x02\x4e\x73"
    claim_sh = bip341_taproot_sighash_default(claim_tx, 0, [(l_amt, leaf_spk)], unlock_script, 0xC0)
    assert claim_sh == bytes.fromhex(v["leaf_claim_sighash_hex"])  # type: ignore[index]

    rps = WireReader(bytes.fromhex(v["leaf_pre_sig_wire_hex"]), framed=True)  # type: ignore[index]
    l_rp = rps.read_secp_point()
    l_stilde = rps.read_scalar(SECP256K1)
    l_par_odd = rps.read_u8() == 1
    l_rx = rps.read_fixed(32)
    rps.ensure_eof()
    assert _oafe_verify_adaptor_presig(l_apk[0].to_bytes(32, "big"), l_tpt, claim_sh, l_rp, l_stilde, l_par_odd, l_rx)
    asp_sig = bytes.fromhex(v["leaf_asp_completed_sig_hex"])  # type: ignore[index]
    usr_sig = bytes.fromhex(v["leaf_user_sig_hex"])  # type: ignore[index]
    assert bip340_verify(l_apk[0].to_bytes(32, "big"), claim_sh, asp_sig)
    assert bip340_verify(l_upk[0].to_bytes(32, "big"), claim_sh, usr_sig)

    # OldVtxo + BIP-341 keypath forfeit sighash + ForfeitWalEntry + y_batch extraction
    ro = WireReader(bytes.fromhex(v["old_vtxo_wire_hex"]), framed=True)  # type: ignore[index]
    _old_op = ro.read_outpoint()
    old_amt = ro.read_u64()
    old_upk = ro.read_secp_point()
    old_apk = ro.read_secp_point()
    _old_exp = ro.read_u32()
    old_delta = ro.read_u16()
    ro.ensure_eof()
    exit_script = (
        encode_script_int_push(old_delta)
        + bytes([0xB2, 0x75, 0x20])
        + old_upk[0].to_bytes(32, "big")
        + bytes([0xAC])
    )
    old_int_x = musig2_key_agg_xonly([old_upk, old_apk])
    old_tw = int.from_bytes(tagged_hash("TapTweak", [old_int_x, tapleaf_hash(exit_script)]), "big") % SECP_N
    old_ctx = musig2_key_agg_context([old_upk, old_apk], old_tw)
    old_spk = bytes([0x51, 0x20]) + old_ctx["agg_xonly"]  # type: ignore[operator]
    ff_tx = parse_btc_tx(bytes.fromhex(v["forfeit_tx_hex"]))  # type: ignore[index]
    assert ff_tx["version"] == 3 and ff_tx["outputs"][1]["value"] == 0 and ff_tx["outputs"][1]["script_pubkey"] == b"\x51\x02\x4e\x73"
    ff_sh = bip341_taproot_sighash_default(ff_tx, 0, [(old_amt, old_spk)], None)
    assert ff_sh == bytes.fromhex(v["forfeit_sighash_hex"])  # type: ignore[index]

    rwal = WireReader(bytes.fromhex(v["forfeit_wal_wire_hex"]), framed=True)  # type: ignore[index]
    _w_bid = rwal.read_fixed(32)
    _w_op = rwal.read_outpoint()
    w_ypt = rwal.read_secp_point()
    w_rp = rwal.read_secp_point()
    w_stilde = rwal.read_scalar(SECP256K1)
    w_par_odd = rwal.read_u8() == 1
    w_rx = rwal.read_fixed(32)
    rwal.ensure_eof()
    ff_sig = bytes.fromhex(v["forfeit_final_sig_hex"])  # type: ignore[index]
    assert bip340_verify(old_ctx["agg_xonly"], ff_sh, ff_sig)  # type: ignore[arg-type]
    assert _oafe_verify_adaptor_presig(old_ctx["agg_xonly"], w_ypt, ff_sh, w_rp, w_stilde, w_par_odd, w_rx)  # type: ignore[arg-type]
    s_fin = int.from_bytes(ff_sig[32:64], "big")
    diff = (s_fin - w_stilde) % SECP_N
    y_ext = ((SECP_N - diff) % SECP_N) if w_par_odd else diff
    y_batch = int.from_bytes(bytes.fromhex(v["y_batch_hex"]), "big")  # type: ignore[index]
    assert y_ext == y_batch and SECP256K1.smul(y_ext, SECP256K1.G) == w_ypt

    # NIST P-521 HA-KVAC Phase 1 + Phase 2b ShowDirect
    vp = v["p521_oafe"]  # type: ignore[index]
    p521_ctx = bytes.fromhex(vp["ctx_hex"])  # type: ignore[index]
    p521_pp = _oafe_decode_pp(NIST_P521, bytes.fromhex(vp["issuer_pp_wire_hex"]))  # type: ignore[index]
    p521_sk = tuple(int.from_bytes(bytes.fromhex(vp[f"issuer_sk_{k}_hex"]), "big") for k in ("x0", "x1", "x2", "x3"))  # type: ignore[index]
    rp_req = WireReader(bytes.fromhex(vp["blind_issue_req_wire_hex"]), framed=True)  # type: ignore[index]
    p521_req = _oafe_decode_req(NIST_P521, rp_req)
    rp_req.ensure_eof()
    assert _oafe_verify_blind_req(NIST_P521, p521_ctx, p521_req)
    p521_resp = _oafe_decode_resp(NIST_P521, bytes.fromhex(vp["blind_issue_resp_wire_hex"]))  # type: ignore[index]
    assert _oafe_verify_honest_issue(NIST_P521, p521_ctx, p521_pp, p521_req, p521_resp, True)
    p521_sh = _oafe_decode_show_direct(NIST_P521, bytes.fromhex(vp["show_direct_wire_hex"]))  # type: ignore[index]
    assert _oafe_verify_show_direct(NIST_P521, p521_ctx, p521_sk, p521_pp, p521_sh)

    # 9 negative tamper checks
    neg = 0
    for fld in ("s_r_iss", "s_asp", "s_x3"):
        bad = dict(resp1)
        bad[fld] = (bad[fld] + 1) % SECP_N or 1
        assert not _oafe_verify_honest_issue(SECP256K1, ctx, pp, req1, bad, True)
        neg += 1
    # e1_tilde inflation / substitution rejected
    bad_e1 = dict(resp1)
    bad_e1["e1_tilde"] = SECP256K1.add(resp1["e1_tilde"], SECP256K1.G)
    assert not _oafe_verify_honest_issue(SECP256K1, ctx, pp, req1, bad_e1, True)
    neg += 1
    # Tampered ShowDirect.t_pt rejected
    bad_sh = dict(sh1)
    bad_sh["t_pt"] = SECP256K1.add(sh1["t_pt"], SECP256K1.G)
    assert not _oafe_verify_show_direct(SECP256K1, ctx, sk, pp, bad_sh)
    neg += 1
    # Rogue Phase-2a prove_y_dlog=false with s_y != 0 rejected
    bad_sy = dict(resp1)
    bad_sy["prove_y_dlog"] = False
    bad_sy["s_y"] = 1
    assert not _oafe_verify_honest_issue(SECP256K1, ctx, pp, req1, bad_sy, False)
    neg += 1
    # Tampered OafeReissue out_bind_resp rejected (exact offset before length-prefixed bp_raw + bal_chal + bal_resp)
    bad_br = bytearray(re_raw)
    bind_resp_off = len(re_raw) - 64 - 4 - len(re_obj["bp_raw"]) - 1  # type: ignore[arg-type]
    bad_br[bind_resp_off] ^= 0x01
    re_failed = False
    try:
        _oafe_verify_reissue(SECP256K1, re_ctx, sk, pp, bytes(bad_br))
    except (AssertionError, ValueError):
        re_failed = True
    assert re_failed
    neg += 1
    # Tampered HarkAdaptorLeaf pre-sig s_tilde rejected
    assert not _oafe_verify_adaptor_presig(l_apk[0].to_bytes(32, "big"), l_tpt, claim_sh, l_rp, (l_stilde + 1) % SECP_N, l_par_odd, l_rx)
    neg += 1
    # Tampered forfeit final sig rejected
    bad_ff = bytearray(ff_sig)
    bad_ff[-1] ^= 0x01
    assert not bip340_verify(old_ctx["agg_xonly"], ff_sh, bytes(bad_ff))  # type: ignore[arg-type]
    neg += 1

    ms = (time.perf_counter() - t0) * 1000.0
    print(
        f"[PASS] 8. HA-KVAC OAFE (secp256k1 Phase 1-4 + 1->2 Reissue + NIST P-521) ({ms:.1f} ms): "
        f"zero-conn tx_round=154 vB, BIP-341 sighashes, AggBP51 reissue, y_batch extract, {neg}/{neg} negative tamper checks PASS"
    )
    return neg


def main() -> int:
    default_path = pathlib.Path(__file__).resolve().parent.parent / "spec" / "test_vectors.json"
    vec_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    with vec_path.open("r", encoding="utf-8") as fh:
        vectors = json.load(fh)

    t_all = time.perf_counter()
    print(f"=== Bark-Shield Independent Pure-Python 3 Cross-Verifier ({vec_path.name}) ===")
    verify_section_1(vectors)
    verify_section_2(vectors)
    neg_total = 0
    neg_total += verify_section_3(vectors)
    neg_total += verify_section_4(vectors)
    neg_total += verify_section_5(vectors)
    neg_total += verify_section_6(vectors)
    neg_total += verify_section_7(vectors)
    neg_total += verify_section_8(vectors)
    total_ms = (time.perf_counter() - t_all) * 1000.0
    print(f"=== ALL 8 SECTIONS + {neg_total} NEGATIVE TAMPER CHECKS PASSED ({total_ms:.1f} ms) ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
