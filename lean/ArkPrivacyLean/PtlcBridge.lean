/-
  ArkPrivacyLean.PtlcBridge
  =========================
  Crypto-agile algebraic formal verification of BIP-340 / MuSig2 Taproot Schnorr
  Adaptor Signatures parameterized over ANY `PrimeGroup G q` (covering both
  `secp256k1` mainnet Taproot PTLCs AND `NIST P-521` off-chain/future adaptor PTLCs).

  Scope: proves algebraic pre-signature/adaptor verification completeness, exact
  adaptor witness extraction, 2-of-2 and 3-of-3 MuSig2 + Taproot tweak algebraic
  completeness (1-nonce and BIP-327 2-nonce, including unilateral gateway completion
  of pre-signed 3-of-3 keypath adaptors under explicit BIP-340 even-y parity
  exclusivity/exhaustiveness, non-identity, and challenge-binding predicates),
  `bark`-compatible exact 3-regime 3-leaf Taproot timelock partition (covering every
  `confHeight : Nat` across Leaf 1 `CLTV`-only vs. Leaf 2 `CLTV+CSV` vs. Leaf 3 `CSV`
  vs. Ark batch sweep `CLTV`, plus Gateway LN-CLTV confirmation-margin safety), and
  AMHL/A2L hop-blinding bijectivity over `Scalar q`. Cryptographic unforgeability
  (EUF-CMA, OMDL/AGM, and ROS/Wagner security against concurrent signing sessions)
  is outside this algebraic model.

  Note on PQ Layering: `PtlcBridge` is strictly an **optional enhancement layer**
  for hop-to-hop lock decorrelation. Core `WS-Ark` + Anonymous Anti-DoS + Quarantine
  privacy holds cleanly even WITHOUT linear adaptors (e.g., under pure-SHA-256 HTLCs
  + SHRINCS), as formally verified in `PqVoucherSoundness.lean`.

  Pure Lean 4 (zero `sorry`, zero `native_decide`).
-/

import ArkPrivacyLean.Group

namespace ArkPrivacy.Ptlc

open PrimeGroup

/-- Even/odd y-parity sign of an elliptic-curve point: `+1` (even y) or `-1` (odd y). -/
inductive Parity where
  | even
  | odd
deriving DecidableEq, Repr

def Parity.toScalar {q : Nat} [ValidGroupOrder q] : Parity → Scalar q
  | .even => 1
  | .odd  => -1

theorem Parity.sq_eq_one {q : Nat} [ValidGroupOrder q] (p : Parity) :
    (p.toScalar (q := q)) * (p.toScalar (q := q)) = 1 := by
  cases p with
  | even => exact Scalar.one_mul 1
  | odd  => exact Scalar.neg_one_sq

/-- Single-party Schnorr adaptor pre-signature `(R', s_tilde, b)` where `b = parity(R' + T)`. -/
structure AdaptorPreSig (q : Nat) (G : Type) where
  rPrime : G
  sTilde : Scalar q
  parity : Parity

def preSign {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (d k e : Scalar q) (b : Parity) : AdaptorPreSig q G where
  rPrime := smul k gen
  sTilde := b.toScalar * k + e * d
  parity := b

def verifyPreSig {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (Q : G) (e : Scalar q) (ps : AdaptorPreSig q G) : Prop :=
  smul ps.sTilde gen = add (smul ps.parity.toScalar ps.rPrime) (smul e Q)

def adapt {q : Nat} [ValidGroupOrder q] {G : Type}
    (ps : AdaptorPreSig q G) (t : Scalar q) : Scalar q :=
  ps.sTilde + ps.parity.toScalar * t

def extract {q : Nat} [ValidGroupOrder q] {G : Type}
    (ps : AdaptorPreSig q G) (s : Scalar q) : Scalar q :=
  ps.parity.toScalar * (s - ps.sTilde)

def verifyBip340 {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (Q rEff : G) (e s : Scalar q) : Prop :=
  sub (smul s gen) (smul e Q) = rEff

theorem preSign_verifies {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (d k e : Scalar q) (b : Parity) :
    verifyPreSig (smul d (gen : G)) e (preSign d k e b) := by
  dsimp [verifyPreSig, preSign]
  rw [smul_add_scalar, smul_mul, smul_mul]

theorem adaptor_complete_verifies {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (Q T : G) (e t : Scalar q) (ps : AdaptorPreSig q G)
    (hPre : verifyPreSig Q e ps)
    (hT : T = smul t gen) :
    verifyBip340 Q (smul ps.parity.toScalar (add ps.rPrime T)) e (adapt ps t) := by
  dsimp [verifyBip340, adapt]
  rw [smul_add_scalar, hPre, smul_mul, ← hT, smul_add_point]
  rw [add_assoc, add_comm (smul e Q), ← add_assoc, add_sub_cancel]

theorem adaptor_extract_exact {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (Q T : G) (e s : Scalar q) (ps : AdaptorPreSig q G)
    (hPre : verifyPreSig Q e ps)
    (hBip : verifyBip340 Q (smul ps.parity.toScalar (add ps.rPrime T)) e s) :
    smul (extract ps s) gen = T := by
  dsimp [extract]
  rw [smul_mul, smul_sub_scalar]
  have hsG : smul s gen = add (smul ps.parity.toScalar (add ps.rPrime T)) (smul e Q) := by
    have h1 := congrArg (fun p => add p (smul e Q)) hBip
    simpa [sub_add_cancel] using h1
  rw [hsG, hPre, smul_add_point]
  have hDiff : sub (add (add (smul ps.parity.toScalar ps.rPrime) (smul ps.parity.toScalar T)) (smul e Q))
                   (add (smul ps.parity.toScalar ps.rPrime) (smul e Q))
      = smul ps.parity.toScalar T := by
    apply add_right_cancel (z := add (smul ps.parity.toScalar ps.rPrime) (smul e Q))
    rw [sub_add_cancel]
    rw [add_assoc, add_comm (smul ps.parity.toScalar T), ← add_assoc]
    rw [add_assoc (smul ps.parity.toScalar ps.rPrime), add_comm (smul ps.parity.toScalar T), ← add_assoc]
  rw [hDiff, ← smul_mul, Parity.sq_eq_one, smul_one]

theorem adaptor_extract_scalar_eq {q : Nat} [ValidGroupOrder q] {G : Type}
    (t : Scalar q) (ps : AdaptorPreSig q G) :
    extract ps (adapt ps t) = t := by
  dsimp [extract, adapt]
  rw [Scalar.add_comm, Scalar.add_sub_cancel, ← Scalar.mul_assoc, Parity.sq_eq_one, Scalar.one_mul]

/-- 2-of-2 MuSig2 + Taproot Tweak Adaptor Model (generic over `PrimeGroup q G`). -/
structure Musig2TaprootParams (q : Nat) where
  a1 : Scalar q
  a2 : Scalar q
  d1 : Scalar q
  d2 : Scalar q
  gAgg : Parity
  tweak : Scalar q
  gOut : Parity

def Musig2TaprootParams.effectiveSecret {q : Nat} [ValidGroupOrder q]
    (p : Musig2TaprootParams q) : Scalar q :=
  p.gOut.toScalar * (p.gAgg.toScalar * (p.a1 * p.d1 + p.a2 * p.d2) + p.tweak)

def musig2AliceAdaptorPartial {q : Nat} [ValidGroupOrder q]
    (p : Musig2TaprootParams q) (k1 e : Scalar q) (b : Parity) : Scalar q :=
  b.toScalar * k1 + e * (p.gOut.toScalar * p.gAgg.toScalar * p.a1 * p.d1)

def musig2GatewayPartial {q : Nat} [ValidGroupOrder q]
    (p : Musig2TaprootParams q) (k2 e : Scalar q) (b : Parity) : Scalar q :=
  b.toScalar * k2 + e * (p.gOut.toScalar * p.gAgg.toScalar * p.a2 * p.d2)

def musig2CombinePreSig {q : Nat} [ValidGroupOrder q]
    (p : Musig2TaprootParams q) (s1Tilde s2 e : Scalar q) : Scalar q :=
  s1Tilde + s2 + e * (p.gOut.toScalar * p.tweak)

theorem musig2_taproot_adaptor_complete_verifies {q : Nat} [ValidGroupOrder q]
    {G : Type} [PrimeGroup G q]
    (p : Musig2TaprootParams q) (k1 k2 e t : Scalar q) (b : Parity) :
    let Q := smul p.effectiveSecret (gen : G)
    let R1 := smul k1 (gen : G)
    let R2 := smul k2 (gen : G)
    let T := smul t (gen : G)
    let s1Tilde := musig2AliceAdaptorPartial p k1 e b
    let s2 := musig2GatewayPartial p k2 e b
    let sTilde := musig2CombinePreSig p s1Tilde s2 e
    let s := sTilde + b.toScalar * t
    verifyBip340 Q (smul b.toScalar (add (add R1 R2) T)) e s := by
  dsimp only [verifyBip340, musig2CombinePreSig, musig2AliceAdaptorPartial, musig2GatewayPartial,
              Musig2TaprootParams.effectiveSecret]
  have hScalar :
      (b.toScalar * k1 + e * (p.gOut.toScalar * p.gAgg.toScalar * p.a1 * p.d1)) +
      (b.toScalar * k2 + e * (p.gOut.toScalar * p.gAgg.toScalar * p.a2 * p.d2)) +
      e * (p.gOut.toScalar * p.tweak) =
      b.toScalar * (k1 + k2) +
      e * (p.gOut.toScalar * (p.gAgg.toScalar * (p.a1 * p.d1 + p.a2 * p.d2) + p.tweak)) := by
    rw [Scalar.left_distrib b.toScalar k1 k2]
    rw [Scalar.left_distrib p.gAgg.toScalar (p.a1 * p.d1) (p.a2 * p.d2)]
    rw [Scalar.left_distrib p.gOut.toScalar _ p.tweak]
    rw [Scalar.left_distrib p.gOut.toScalar _ _]
    rw [Scalar.left_distrib e _ (p.gOut.toScalar * p.tweak)]
    rw [Scalar.left_distrib e _ _]
    have h1 : p.gOut.toScalar * p.gAgg.toScalar * p.a1 * p.d1 =
              p.gOut.toScalar * (p.gAgg.toScalar * (p.a1 * p.d1)) := by
      simp [Scalar.mul_assoc]
    have h2 : p.gOut.toScalar * p.gAgg.toScalar * p.a2 * p.d2 =
              p.gOut.toScalar * (p.gAgg.toScalar * (p.a2 * p.d2)) := by
      simp [Scalar.mul_assoc]
    rw [h1, h2]
    let X1 := b.toScalar * k1
    let X2 := b.toScalar * k2
    let Y1 := e * (p.gOut.toScalar * (p.gAgg.toScalar * (p.a1 * p.d1)))
    let Y2 := e * (p.gOut.toScalar * (p.gAgg.toScalar * (p.a2 * p.d2)))
    let Y3 := e * (p.gOut.toScalar * p.tweak)
    change (X1 + Y1) + (X2 + Y2) + Y3 = (X1 + X2) + ((Y1 + Y2) + Y3)
    calc (X1 + Y1) + (X2 + Y2) + Y3
        = ((X1 + X2) + (Y1 + Y2)) + Y3 := by
          congr 1
          rw [Scalar.add_assoc, ← Scalar.add_assoc Y1 X2 Y2, Scalar.add_comm Y1 X2,
              Scalar.add_assoc X2 Y1 Y2, ← Scalar.add_assoc]
      _ = (X1 + X2) + ((Y1 + Y2) + Y3) := Scalar.add_assoc _ _ _
  rw [hScalar]
  let dEff := p.gOut.toScalar * (p.gAgg.toScalar * (p.a1 * p.d1 + p.a2 * p.d2) + p.tweak)
  change sub (smul (b.toScalar * (k1 + k2) + e * dEff + b.toScalar * t) gen)
             (smul e (smul dEff gen))
       = smul b.toScalar (add (add (smul k1 gen) (smul k2 gen)) (smul t gen))
  rw [smul_add_scalar, smul_add_scalar, smul_mul, smul_mul]
  rw [add_assoc, add_comm (smul e (smul dEff gen)), ← add_assoc, add_sub_cancel]
  rw [smul_add_point, smul_add_point, smul_add_scalar, smul_add_point, smul_mul]

/-- Constructive AMHL / A2L hop re-randomization bijection (generic over `PrimeGroup q G`). -/
theorem hop_blind_exact_surjective {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (tArk tLn : Scalar q) :
    ∃ y : Scalar q, add (smul tArk (gen : G)) (smul y gen) = smul tLn gen ∧
      ∀ y' : Scalar q, add (smul tArk (gen : G)) (smul y' gen) = smul tLn gen → y' = y := by
  refine ⟨tLn - tArk, ?_, ?_⟩
  · rw [← smul_add_scalar, Scalar.add_comm, Scalar.sub_add_cancel]
  · intro y' hy
    rw [← smul_add_scalar] at hy
    have hEq := gen_inj _ _ hy
    have h1 := congrArg (· - tArk) hEq
    rwa [Scalar.add_comm tArk y', Scalar.add_sub_cancel] at h1

/--
  **Theorem 6 (BIP-327 2-Nonce MuSig2 Taproot Adaptor Algebraic Verification Completeness):**
  When Alice commits nonce pair `(R1a, R1b) = (k1a*G, k1b*G)` and Gateway commits `(R2a, R2b) =
  (k2a*G, k2b*G)` with BIP-327 nonce binding coefficient `bCoef`, defining:
    `k1Eff = k1a + bCoef * k1b`, `k2Eff = k2a + bCoef * k2b`,
    `R_eff = (R1a + R2a) + bCoef * (R1b + R2b)`,
  the combined 2-nonce adaptor completion `s = sTilde + b * t` satisfies the BIP-340
  verification equation identically under the Taproot-tweaked key `Q` with effective nonce
  `b * (R_eff + T)`.
  (Scope: proves algebraic 2-nonce verification completeness; cryptographic unforgeability
  under concurrent sessions / ROS attacks is a separate ROM/AGM property of BIP-327.)
-/
theorem musig2_2nonce_adaptor_complete_verifies {q : Nat} [ValidGroupOrder q]
    {G : Type} [PrimeGroup G q]
    (p : Musig2TaprootParams q)
    (k1a k1b k2a k2b bCoef t e : Scalar q) (b : Parity) :
    let Q : G := smul p.effectiveSecret gen
    let R1a : G := smul k1a gen
    let R1b : G := smul k1b gen
    let R2a : G := smul k2a gen
    let R2b : G := smul k2b gen
    let R_eff : G := add (add R1a R2a) (smul bCoef (add R1b R2b))
    let T : G := smul t gen
    let k1Eff := k1a + bCoef * k1b
    let k2Eff := k2a + bCoef * k2b
    let s1Tilde := musig2AliceAdaptorPartial p k1Eff e b
    let s2 := musig2GatewayPartial p k2Eff e b
    let sTilde := musig2CombinePreSig p s1Tilde s2 e
    let s := sTilde + b.toScalar * t
    verifyBip340 Q (smul b.toScalar (add R_eff T)) e s := by
  have hReff :
      add (add (smul k1a (gen : G)) (smul k2a gen))
          (smul bCoef (add (smul k1b gen) (smul k2b gen))) =
      add (smul (k1a + bCoef * k1b) gen) (smul (k2a + bCoef * k2b) gen) := by
    rw [smul_add_point, ← smul_mul, ← smul_mul, smul_add_scalar, smul_add_scalar]
    let A1 : G := smul k1a gen
    let A2 : G := smul k2a gen
    let B1 : G := smul (bCoef * k1b) gen
    let B2 : G := smul (bCoef * k2b) gen
    change add (add A1 A2) (add B1 B2) = add (add A1 B1) (add A2 B2)
    rw [add_assoc, ← add_assoc A2 B1 B2, add_comm A2 B1, add_assoc B1 A2 B2, ← add_assoc]
  simpa only [hReff] using
    musig2_taproot_adaptor_complete_verifies (G := G) p (k1a + bCoef * k1b) (k2a + bCoef * k2b) e t b

/-! ### BIP-340 Even-Y Parity, Non-Identity, and Challenge-Binding Predicates -/

/--
  Abstract BIP-340 curve-coordinate & even-y parity specification over `PrimeGroup G q`:
  - `evenY P`: predicate holding when affine point `P` has even y-coordinate (`y(P) % 2 = 0`),
  - `evenY_xor_neg`: exclusivity/exhaustiveness of even-y parity on non-identity points
    (`P ≠ O → (evenY P ↔ ¬ evenY (neg P))`, reflecting odd prime field modulus `p` where
    `y(-P) = p - y(P)` flips parity),
  - `xCoord P`: 32-byte x-only coordinate encoding of `P`,
  - `xCoord_neg`: negating a point preserves its x-only coordinate (`x(-P) = x(P)`).
-/
structure Bip340CurveSpec (q : Nat) [ValidGroupOrder q] (G : Type) [PrimeGroup G q]
    (XCoord : Type) where
  evenY         : G → Prop
  evenY_xor_neg : ∀ P : G, P ≠ zero → (evenY P ↔ ¬ evenY (neg P))
  xCoord        : G → XCoord
  xCoord_neg    : ∀ P : G, xCoord (neg P) = xCoord P

/--
  Exact BIP-340 parity-lift predicate binding parity sign `p ∈ {even, odd}` to point `P`:
  `P` is non-identity, `smul p.toScalar P` has even y-coordinate, and specifically
  `p = .even → evenY P` and `p = .odd → evenY (neg P)`.
-/
def ParitySign {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q] {XCoord : Type}
    (spec : Bip340CurveSpec q G XCoord) (P : G) (p : Parity) : Prop :=
  P ≠ zero ∧
  spec.evenY (smul p.toScalar P) ∧
  (p = .even → spec.evenY P) ∧
  (p = .odd → spec.evenY (neg P))

/-- Under `evenY_xor_neg`, the BIP-340 parity sign of any non-identity point is unique. -/
theorem ParitySign.unique {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    {XCoord : Type} {spec : Bip340CurveSpec q G XCoord} {P : G} {p1 p2 : Parity}
    (h1 : ParitySign spec P p1) (h2 : ParitySign spec P p2) : p1 = p2 := by
  cases p1 <;> cases p2
  · rfl
  · exfalso
    exact ((spec.evenY_xor_neg P h1.1).mp (h1.2.2.1 rfl)) (h2.2.2.2 rfl)
  · exfalso
    exact ((spec.evenY_xor_neg P h1.1).mp (h2.2.2.1 rfl)) (h1.2.2.2 rfl)
  · rfl

/-- Applying a BIP-340 parity sign `±1` preserves x-only coordinates. -/
theorem xCoord_smul_parity {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    {XCoord : Type} (spec : Bip340CurveSpec q G XCoord) (p : Parity) (P : G) :
    spec.xCoord (smul p.toScalar P) = spec.xCoord P := by
  cases p with
  | even =>
    change spec.xCoord (smul 1 P) = spec.xCoord P
    rw [smul_one]
  | odd =>
    change spec.xCoord (smul (-1) P) = spec.xCoord P
    rw [smul_neg_scalar, smul_one, spec.xCoord_neg]

/-- Applying a BIP-340 parity sign `±1` preserves non-identity (`P ≠ O → p • P ≠ O`). -/
theorem smul_parity_ne_zero {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (p : Parity) {P : G} (hNe : P ≠ zero) :
    smul p.toScalar P ≠ zero := by
  intro hZero
  apply hNe
  calc P = smul 1 P := (smul_one P).symm
    _ = smul (p.toScalar * p.toScalar) P := by rw [Parity.sq_eq_one]
    _ = smul p.toScalar (smul p.toScalar P) := smul_mul _ _ _
    _ = smul p.toScalar zero := by rw [hZero]
    _ = zero := smul_point_zero _

/-- Strict BIP-340 Schnorr verification predicate enforcing non-identity, even-y parity on
    both `Q` and `rEff`, and challenge binding `e = chalFn (xCoord rEff) (xCoord Q) msg`. -/
def verifyBip340Strict {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    {XCoord Msg : Type} (spec : Bip340CurveSpec q G XCoord)
    (chalFn : XCoord → XCoord → Msg → Scalar q) (msg : Msg)
    (Q rEff : G) (s : Scalar q) : Prop :=
  Q ≠ zero ∧
  rEff ≠ zero ∧
  spec.evenY Q ∧
  spec.evenY rEff ∧
  verifyBip340 Q rEff (chalFn (spec.xCoord rEff) (spec.xCoord Q) msg) s

/-! ### Off-Chain 3-of-3 Pre-Signed Keypath Adaptor & Two-Regime 3-Leaf Taproot Timelocks -/

/--
  3-of-3 `MuSig2(payer, gateway, server)` + BIP-341 Taproot tweak parameters for the
  cooperative internal keypath of the non-custodial 3-leaf `PtlcVtxoPolicy`.
-/
structure Musig2Taproot3of3Params (q : Nat) where
  aPayer   : Scalar q
  aGateway : Scalar q
  aServer  : Scalar q
  dPayer   : Scalar q
  dGateway : Scalar q
  dServer  : Scalar q
  gAgg     : Parity
  tweak    : Scalar q
  gOut     : Parity

/-- Effective BIP-340 Taproot-tweaked 3-of-3 secret key `gOut * (gAgg * (a1*d1 + a2*d2 + a3*d3) + tweak)`. -/
def Musig2Taproot3of3Params.effectiveSecret {q : Nat} [ValidGroupOrder q]
    (p : Musig2Taproot3of3Params q) : Scalar q :=
  p.gOut.toScalar *
    (p.gAgg.toScalar *
      (p.aPayer * p.dPayer + p.aGateway * p.dGateway + p.aServer * p.dServer) + p.tweak)

/-- Raw aggregated 3-of-3 MuSig2 public key `a1*P1 + a2*P2 + a3*P3` prior to BIP-340 even-y lift. -/
def Musig2Taproot3of3Params.rawAggPubkey {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (p : Musig2Taproot3of3Params q) : G :=
  add (add (smul p.aPayer (smul p.dPayer gen)) (smul p.aGateway (smul p.dGateway gen)))
      (smul p.aServer (smul p.dServer gen))

/-- Raw Taproot-tweaked output key `gAgg • P_agg + tweak • G` prior to final BIP-340 even-y lift. -/
def Musig2Taproot3of3Params.rawTweakedPubkey {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (p : Musig2Taproot3of3Params q) : G :=
  add (smul p.gAgg.toScalar (p.rawAggPubkey (G := G))) (smul p.tweak gen)

/-- Exact equality between the parity-lifted Taproot key `gOut • Q_raw` and `effectiveSecret • G`. -/
theorem Musig2Taproot3of3Params.tweaked_pubkey_eq_effective {q : Nat} [ValidGroupOrder q]
    {G : Type} [PrimeGroup G q] (p : Musig2Taproot3of3Params q) :
    smul p.gOut.toScalar (p.rawTweakedPubkey (G := G)) = smul p.effectiveSecret gen := by
  dsimp only [Musig2Taproot3of3Params.rawTweakedPubkey, Musig2Taproot3of3Params.rawAggPubkey,
              Musig2Taproot3of3Params.effectiveSecret]
  rw [← smul_mul, ← smul_mul, ← smul_mul, ← smul_add_scalar, ← smul_add_scalar,
      ← smul_mul, ← smul_add_scalar, ← smul_mul]

/-- One signer's local BIP-327 2-nonce MuSig2 adaptor partial pre-signature computed at lock time. -/
def musig23of3PartialPreSig {q : Nat} [ValidGroupOrder q]
    (gOut gAgg a d kEff e : Scalar q) (b : Parity) : Scalar q :=
  b.toScalar * kEff + e * (gOut * gAgg * a * d)

/--
  Combine the three lock-time partial adaptor pre-signatures `(sPayer, sGateway, sServer)`
  and the BIP-341 Taproot tweak term into a single `AdaptorPreSig` locked to `T_ark = t_ark • G`.
  Once `t_ark` is revealed, the gateway completes the BIP-340 3-of-3 keypath signature via
  `adapt preSig t_ark` ALONE (zero payer or server interaction required).
-/
def musig23of3CombinePreSig {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (p : Musig2Taproot3of3Params q) (rEff : G)
    (sPayer sGateway sServer e : Scalar q) (b : Parity) : AdaptorPreSig q G where
  rPrime := rEff
  sTilde := sPayer + sGateway + sServer + e * (p.gOut.toScalar * p.tweak)
  parity := b

/--
  **Theorem 7 (Off-Chain 3-of-3 Pre-Signed Keypath Adaptor — Strict BIP-340 Parity, Non-Identity & Challenge-Bound Unilateral Gateway Completion):**
  Given lock-time BIP-327 2-nonce `MuSig2(payer, gateway, server)` partial adaptor
  pre-signatures `(sPayer, sGateway, sServer)` locked to `T_ark = t_ark • G` under the
  Taproot-tweaked 3-of-3 internal key `Q = gOut • (gAgg • P_agg + tweak • G)`, together with:
    - explicit non-identity / non-zero guards (`R_eff + T_ark ≠ O`, `Q ≠ O`, `tArk ≠ 0`),
    - explicit BIP-340 even-y `ParitySign` predicates binding `p.gAgg`, `p.gOut`, and `b`,
    - explicit BIP-340 Fiat–Shamir challenge binding `e = chalFn (xCoord R_bip340) (xCoord Q) msg`:
  proves:
    1. **Lock-time pre-signature validity:** `verifyPreSig Q e preSig` holds BEFORE `t_ark` is revealed,
    2. **Strict BIP-340 keypath validity:** `sCompleted := adapt preSig t_ark` (computed unilaterally
       by the gateway with zero payer interaction) satisfies `verifyBip340Strict spec chalFn msg Q R_bip340 sCompleted`
       (non-identity `Q ≠ O`, `R_bip340 ≠ O`, `evenY Q`, `evenY R_bip340`, AND challenge-bound verification!),
    3. **Exact non-trivial witness extraction:** `extract preSig sCompleted = tArk`,
       `smul (extract preSig sCompleted) gen = T_ark`, and `T_ark ≠ zero`.
-/
theorem ptlc_3of3_presigned_keypath_adaptor_complete_verifies {q : Nat} [ValidGroupOrder q]
    {G : Type} [PrimeGroup G q] {XCoord Msg : Type}
    (spec : Bip340CurveSpec q G XCoord)
    (chalFn : XCoord → XCoord → Msg → Scalar q) (msg : Msg)
    (p : Musig2Taproot3of3Params q)
    (k1a k1b k2a k2b k3a k3b bCoef e tArk : Scalar q) (b : Parity)
    -- Explicit non-identity / non-zero hypotheses
    (hRCombNe : add (add (add (add (smul k1a (gen : G)) (smul k2a gen)) (smul k3a gen))
                         (smul bCoef (add (add (smul k1b gen) (smul k2b gen)) (smul k3b gen))))
                    (smul tArk gen) ≠ zero)
    (hQNe : smul p.effectiveSecret (gen : G) ≠ zero)
    (htArkNe : tArk ≠ 0)
    -- Explicit BIP-340 even-y parity predicate bindings for `gAgg`, `gOut`, and `b`
    (hGAgg : ParitySign spec (p.rawAggPubkey (G := G)) p.gAgg)
    (hGOut : ParitySign spec (p.rawTweakedPubkey (G := G)) p.gOut)
    (hB : ParitySign spec
            (add (add (add (add (smul k1a (gen : G)) (smul k2a gen)) (smul k3a gen))
                      (smul bCoef (add (add (smul k1b gen) (smul k2b gen)) (smul k3b gen))))
                 (smul tArk gen)) b)
    -- Explicit BIP-340 challenge-binding hypothesis `e = chalFn R_x Q_x msg`
    (hChal : e = chalFn
      (spec.xCoord (smul b.toScalar
        (add (add (add (add (smul k1a (gen : G)) (smul k2a gen)) (smul k3a gen))
                  (smul bCoef (add (add (smul k1b gen) (smul k2b gen)) (smul k3b gen))))
             (smul tArk gen))))
      (spec.xCoord (smul p.effectiveSecret (gen : G)))
      msg) :
    let Q : G := smul p.effectiveSecret gen
    let P_agg_even : G := smul p.gAgg.toScalar (p.rawAggPubkey (G := G))
    let R1a : G := smul k1a gen
    let R1b : G := smul k1b gen
    let R2a : G := smul k2a gen
    let R2b : G := smul k2b gen
    let R3a : G := smul k3a gen
    let R3b : G := smul k3b gen
    let R_eff : G := add (add (add R1a R2a) R3a) (smul bCoef (add (add R1b R2b) R3b))
    let T_ark : G := smul tArk gen
    let R_bip340 : G := smul b.toScalar (add R_eff T_ark)
    let k1Eff := k1a + bCoef * k1b
    let k2Eff := k2a + bCoef * k2b
    let k3Eff := k3a + bCoef * k3b
    let sPayer := musig23of3PartialPreSig p.gOut.toScalar p.gAgg.toScalar p.aPayer p.dPayer k1Eff e b
    let sGateway := musig23of3PartialPreSig p.gOut.toScalar p.gAgg.toScalar p.aGateway p.dGateway k2Eff e b
    let sServer := musig23of3PartialPreSig p.gOut.toScalar p.gAgg.toScalar p.aServer p.dServer k3Eff e b
    let preSig := musig23of3CombinePreSig p R_eff sPayer sGateway sServer e b
    let sCompleted := adapt preSig tArk
    P_agg_even ≠ zero ∧
    spec.evenY P_agg_even ∧
    verifyPreSig Q e preSig ∧
    verifyBip340Strict spec chalFn msg Q R_bip340 sCompleted ∧
    extract preSig sCompleted = tArk ∧
    smul (extract preSig sCompleted) gen = T_ark ∧
    T_ark ≠ zero := by
  let Q : G := smul p.effectiveSecret gen
  let R_eff : G :=
    add (add (add (smul k1a gen) (smul k2a gen)) (smul k3a gen))
        (smul bCoef (add (add (smul k1b gen) (smul k2b gen)) (smul k3b gen)))
  let T_ark : G := smul tArk gen
  let R_bip340 : G := smul b.toScalar (add R_eff T_ark)
  let k1Eff := k1a + bCoef * k1b
  let k2Eff := k2a + bCoef * k2b
  let k3Eff := k3a + bCoef * k3b
  let sPayer := musig23of3PartialPreSig p.gOut.toScalar p.gAgg.toScalar p.aPayer p.dPayer k1Eff e b
  let sGateway := musig23of3PartialPreSig p.gOut.toScalar p.gAgg.toScalar p.aGateway p.dGateway k2Eff e b
  let sServer := musig23of3PartialPreSig p.gOut.toScalar p.gAgg.toScalar p.aServer p.dServer k3Eff e b
  let preSig := musig23of3CombinePreSig p R_eff sPayer sGateway sServer e b
  have hReff : R_eff = smul (k1Eff + k2Eff + k3Eff) (gen : G) := by
    dsimp only [R_eff, k1Eff, k2Eff, k3Eff]
    rw [smul_add_point, smul_add_point, ← smul_mul, ← smul_mul, ← smul_mul,
        smul_add_scalar, smul_add_scalar, smul_add_scalar, smul_add_scalar, smul_add_scalar]
    let A1 : G := smul k1a gen
    let A2 : G := smul k2a gen
    let A3 : G := smul k3a gen
    let B1 : G := smul (bCoef * k1b) gen
    let B2 : G := smul (bCoef * k2b) gen
    let B3 : G := smul (bCoef * k3b) gen
    change add (add (add A1 A2) A3) (add (add B1 B2) B3) =
           add (add (add A1 B1) (add A2 B2)) (add A3 B3)
    have h4 : ∀ (x1 y1 x2 y2 : G), add (add x1 y1) (add x2 y2) = add (add x1 x2) (add y1 y2) := by
      intro x1 y1 x2 y2
      rw [add_assoc, ← add_assoc y1 x2 y2, add_comm y1 x2, add_assoc x2 y1 y2, ← add_assoc]
    rw [h4 (add A1 A2) A3 (add B1 B2) B3, h4 A1 A2 B1 B2]
  have hScalar :
      sPayer + sGateway + sServer + e * (p.gOut.toScalar * p.tweak) =
      b.toScalar * (k1Eff + k2Eff + k3Eff) + e * p.effectiveSecret := by
    dsimp only [sPayer, sGateway, sServer, musig23of3PartialPreSig,
                Musig2Taproot3of3Params.effectiveSecret]
    rw [Scalar.left_distrib b.toScalar (k1Eff + k2Eff) k3Eff,
        Scalar.left_distrib b.toScalar k1Eff k2Eff,
        Scalar.left_distrib p.gAgg.toScalar (p.aPayer * p.dPayer + p.aGateway * p.dGateway) (p.aServer * p.dServer),
        Scalar.left_distrib p.gAgg.toScalar (p.aPayer * p.dPayer) (p.aGateway * p.dGateway),
        Scalar.left_distrib p.gOut.toScalar _ p.tweak,
        Scalar.left_distrib p.gOut.toScalar _ _,
        Scalar.left_distrib p.gOut.toScalar _ _,
        Scalar.left_distrib e _ (p.gOut.toScalar * p.tweak),
        Scalar.left_distrib e _ _,
        Scalar.left_distrib e _ _]
    have h1 : p.gOut.toScalar * p.gAgg.toScalar * p.aPayer * p.dPayer =
              p.gOut.toScalar * (p.gAgg.toScalar * (p.aPayer * p.dPayer)) := by
      simp [Scalar.mul_assoc]
    have h2 : p.gOut.toScalar * p.gAgg.toScalar * p.aGateway * p.dGateway =
              p.gOut.toScalar * (p.gAgg.toScalar * (p.aGateway * p.dGateway)) := by
      simp [Scalar.mul_assoc]
    have h3 : p.gOut.toScalar * p.gAgg.toScalar * p.aServer * p.dServer =
              p.gOut.toScalar * (p.gAgg.toScalar * (p.aServer * p.dServer)) := by
      simp [Scalar.mul_assoc]
    rw [h1, h2, h3]
    let X1 := b.toScalar * k1Eff
    let X2 := b.toScalar * k2Eff
    let X3 := b.toScalar * k3Eff
    let Y1 := e * (p.gOut.toScalar * (p.gAgg.toScalar * (p.aPayer * p.dPayer)))
    let Y2 := e * (p.gOut.toScalar * (p.gAgg.toScalar * (p.aGateway * p.dGateway)))
    let Y3 := e * (p.gOut.toScalar * (p.gAgg.toScalar * (p.aServer * p.dServer)))
    let Y4 := e * (p.gOut.toScalar * p.tweak)
    change (((X1 + Y1) + (X2 + Y2)) + (X3 + Y3)) + Y4 =
           ((X1 + X2) + X3) + (((Y1 + Y2) + Y3) + Y4)
    have h4 : ∀ (u1 v1 u2 v2 : Scalar q), (u1 + v1) + (u2 + v2) = (u1 + u2) + (v1 + v2) := by
      intro u1 v1 u2 v2
      rw [Scalar.add_assoc, ← Scalar.add_assoc v1 u2 v2, Scalar.add_comm v1 u2,
          Scalar.add_assoc u2 v1 v2, ← Scalar.add_assoc]
    rw [h4 X1 Y1 X2 Y2, h4 (X1 + X2) (Y1 + Y2) X3 Y3, Scalar.add_assoc]
  have hPre : verifyPreSig Q e preSig := by
    dsimp only [verifyPreSig, preSig, musig23of3CombinePreSig, Q]
    rw [hScalar, hReff, smul_add_scalar, smul_mul, smul_mul]
  have hBipAlg : verifyBip340 Q R_bip340 e (adapt preSig tArk) :=
    adaptor_complete_verifies Q T_ark e tArk preSig hPre rfl
  have hPAggNe : smul p.gAgg.toScalar (p.rawAggPubkey (G := G)) ≠ zero :=
    smul_parity_ne_zero p.gAgg hGAgg.1
  have hQEven : spec.evenY Q := by
    have hEq := p.tweaked_pubkey_eq_effective (G := G)
    dsimp only [Q]
    rw [← hEq]
    exact hGOut.2.1
  have hRBipNe : R_bip340 ≠ zero := smul_parity_ne_zero b hRCombNe
  have hRBipEven : spec.evenY R_bip340 := hB.2.1
  have hStrict : verifyBip340Strict spec chalFn msg Q R_bip340 (adapt preSig tArk) := by
    refine ⟨hQNe, hRBipNe, hQEven, hRBipEven, ?_⟩
    rw [← hChal]
    exact hBipAlg
  have hExt : extract preSig (adapt preSig tArk) = tArk := adaptor_extract_scalar_eq tArk preSig
  have hTNe : T_ark ≠ zero := by
    intro hZero
    apply htArkNe
    have hEq : smul tArk (gen : G) = smul 0 gen := hZero.trans (smul_zero gen).symm
    exact gen_inj tArk 0 hEq
  exact ⟨hPAggNe, hGAgg.2.1, hPre, hStrict, hExt, by rw [hExt], hTNe⟩

/--
  Real `bark`-compatible 3-leaf non-custodial Taproot `PtlcVtxoPolicy` + enclosing Ark batch sweep:
  - **Leaf 1** (`MuSig2(payer, server)` / `captaind` cooperative refund): `CLTV(expiryHeight)` ONLY (zero `CSV`)
  - **Leaf 2** (`payer` unilateral emergency L1 refund): `CLTV(expiryHeight)` AND `CSV(exitDelta)`
  - **Leaf 3** (`MuSig2(payer, gateway)` adaptor claim): `CSV(claimExitDelta)`
  - **Enclosing Ark batch sweep leaf**: `CLTV(batchExpiryHeight)`
-/
structure PtlcTimelockPolicy where
  expiryHeight      : Nat
  exitDelta         : Nat
  claimExitDelta    : Nat
  batchExpiryHeight : Nat
deriving DecidableEq, Repr

/-- BIP-65 exact earliest mineable block height for Leaf 1 (`CLTV(expiryHeight)` ONLY, zero `CSV`):
    `max (expiryHeight + 1) confHeight`. -/
def PtlcTimelockPolicy.leaf1SpendableHeight (pol : PtlcTimelockPolicy) (confHeight : Nat) : Nat :=
  max (pol.expiryHeight + 1) confHeight

/-- Earliest mineable block height for Leaf 2 (`CLTV(expiryHeight) + CSV(exitDelta)`):
    `max (expiryHeight + 1) (confHeight + exitDelta)`. -/
def PtlcTimelockPolicy.leaf2SpendableHeight (pol : PtlcTimelockPolicy) (confHeight : Nat) : Nat :=
  max (pol.expiryHeight + 1) (confHeight + pol.exitDelta)

/-- Earliest mineable block height for Leaf 3 (`CSV(claimExitDelta)`):
    `confHeight + claimExitDelta`. -/
def PtlcTimelockPolicy.leaf3SpendableHeight (pol : PtlcTimelockPolicy) (confHeight : Nat) : Nat :=
  confHeight + pol.claimExitDelta

/-- BIP-65 exact earliest mineable block height for the enclosing Ark batch sweep leaf
    (`CLTV(batchExpiryHeight)`): `batchExpiryHeight + 1`. -/
def PtlcTimelockPolicy.batchSweepSpendableHeight (pol : PtlcTimelockPolicy) : Nat :=
  pol.batchExpiryHeight + 1

/--
  **Theorem 8 (Exact Complete 3-Regime `bark`-Compatible Taproot PTLC Timelock Partition):**
  Under the real `bark`-compatible 3-leaf `PtlcVtxoPolicy` (Leaf 1 = `CLTV(expiryHeight)` ONLY
  with ZERO `CSV`, Leaf 2 = `CLTV(expiryHeight) + CSV(exitDelta)`, Leaf 3 = `CSV(claimExitDelta)`,
  enclosing Ark batch sweep = `CLTV(batchExpiryHeight)`) whenever:
    - `12 ≤ claimExitDelta` (at least 12 blocks for `captaind` off-chain post-expiry refund priority),
    - `claimExitDelta + 12 ≤ exitDelta` (at least 12 blocks between gateway claim and unilateral refund),
    - `claimExitDelta + 12 < expiryHeight` (non-degenerate expiry strictly above the CSV margin),
    - `expiryHeight + exitDelta < batchExpiryHeight` (batch sweep strictly after refund window):
  EVERY confirmation height `confHeight : Nat` falls into ONE OF THREE EXHAUSTIVE REGIMES
  (closing the `≥ 12`-block pre-expiry timelock race gap completely!):
    1. **Regime 1 — Pre-expiry Gateway safe window (`confHeight + claimExitDelta ≤ expiryHeight`):**
       Leaf 3 (`confHeight + claimExitDelta`) strictly beats Leaf 1 (`max (expiryHeight + 1) confHeight`),
       Leaf 2 (`max (expiryHeight + 1) (confHeight + exitDelta)`), AND the enclosing Ark batch sweep
       (`batchExpiryHeight + 1`), and Leaf 2 also beats the enclosing batch sweep, providing an
       exclusive Gateway claim window `[confHeight + claimExitDelta, expiryHeight]`.
    2. **Regime 2 — Exact mempool tie boundary (`confHeight + claimExitDelta = expiryHeight + 1`):**
       `leaf1SpendableHeight = leaf3SpendableHeight = expiryHeight + 1` (exact block-height race tie!),
       while both strictly beat Leaf 2 and the enclosing batch sweep.
    3. **Regime 3 — Post-margin / post-expiry Leaf-1 precedence (`expiryHeight + 2 ≤ confHeight + claimExitDelta`):**
       Covers BOTH the pre-expiry dead-zone (`expiryHeight - claimExitDelta + 2 ≤ confHeight ≤ expiryHeight`,
       where `leaf1 = expiryHeight + 1 < confHeight + claimExitDelta = leaf3`) AND all strictly
       post-expiry confirmations (`expiryHeight < confHeight`, where `leaf1 = confHeight` and
       `leaf1 + 12 ≤ leaf3`): Leaf 1 STRICTLY beats BOTH Leaf 3 and Leaf 2!
-/
theorem ptlc_three_regime_timelock_partition
    (pol : PtlcTimelockPolicy) (confHeight : Nat)
    (hClaimMin : 12 ≤ pol.claimExitDelta)
    (hExitGap : pol.claimExitDelta + 12 ≤ pol.exitDelta)
    (hExpiryGt : pol.claimExitDelta + 12 < pol.expiryHeight)
    (hBatch : pol.expiryHeight + pol.exitDelta < pol.batchExpiryHeight) :
    -- Exhaustive partition covering EVERY `confHeight : Nat` (and non-emptiness of all 3 regimes)
    (confHeight + pol.claimExitDelta ≤ pol.expiryHeight ∨
     confHeight + pol.claimExitDelta = pol.expiryHeight + 1 ∨
     pol.expiryHeight + 2 ≤ confHeight + pol.claimExitDelta) ∧
    (12 < pol.expiryHeight - pol.claimExitDelta ∧
     (pol.expiryHeight + 1 - pol.claimExitDelta) + pol.claimExitDelta = pol.expiryHeight + 1 ∧
     pol.expiryHeight + 2 - pol.claimExitDelta ≤ pol.expiryHeight ∧
     pol.expiryHeight + 2 ≤ (pol.expiryHeight + 2 - pol.claimExitDelta) + pol.claimExitDelta) ∧
    -- Regime 1: Pre-expiry Gateway safe window
    (confHeight + pol.claimExitDelta ≤ pol.expiryHeight →
      pol.leaf3SpendableHeight confHeight < pol.leaf1SpendableHeight confHeight ∧
      pol.leaf3SpendableHeight confHeight < pol.leaf2SpendableHeight confHeight ∧
      pol.leaf3SpendableHeight confHeight < pol.batchSweepSpendableHeight ∧
      pol.leaf2SpendableHeight confHeight < pol.batchSweepSpendableHeight ∧
      ∀ h : Nat,
        pol.leaf3SpendableHeight confHeight ≤ h → h ≤ pol.expiryHeight →
        h < pol.leaf1SpendableHeight confHeight ∧
        h < pol.leaf2SpendableHeight confHeight ∧
        h < pol.batchSweepSpendableHeight) ∧
    -- Regime 2: Exact mempool tie boundary (`leaf1 = leaf3 = expiryHeight + 1`)
    (confHeight + pol.claimExitDelta = pol.expiryHeight + 1 →
      pol.leaf1SpendableHeight confHeight = pol.expiryHeight + 1 ∧
      pol.leaf3SpendableHeight confHeight = pol.expiryHeight + 1 ∧
      pol.leaf1SpendableHeight confHeight = pol.leaf3SpendableHeight confHeight ∧
      pol.leaf3SpendableHeight confHeight < pol.leaf2SpendableHeight confHeight ∧
      pol.leaf3SpendableHeight confHeight < pol.batchSweepSpendableHeight) ∧
    -- Regime 3: Post-margin (pre-expiry dead-zone AND post-expiry) Leaf-1 strict precedence
    (pol.expiryHeight + 2 ≤ confHeight + pol.claimExitDelta →
      pol.leaf1SpendableHeight confHeight < pol.leaf3SpendableHeight confHeight ∧
      pol.leaf1SpendableHeight confHeight < pol.leaf2SpendableHeight confHeight ∧
      (confHeight ≤ pol.expiryHeight →
        pol.leaf1SpendableHeight confHeight = pol.expiryHeight + 1) ∧
      (pol.expiryHeight < confHeight →
        pol.leaf1SpendableHeight confHeight = confHeight ∧
        pol.leaf1SpendableHeight confHeight + 12 ≤ pol.leaf3SpendableHeight confHeight) ∧
      ∀ h : Nat,
        pol.leaf1SpendableHeight confHeight ≤ h → h < pol.leaf3SpendableHeight confHeight →
        h < pol.leaf2SpendableHeight confHeight) := by
  unfold PtlcTimelockPolicy.leaf1SpendableHeight
         PtlcTimelockPolicy.leaf2SpendableHeight
         PtlcTimelockPolicy.leaf3SpendableHeight
         PtlcTimelockPolicy.batchSweepSpendableHeight
  refine ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
  · intro hReg1
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro h hLo hHi
    exact ⟨by omega, by omega, by omega⟩
  · intro hReg2
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro hReg3
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro hPost
      exact ⟨by omega, by omega⟩
    · intro h hLo hHi
      omega

/--
  **Theorem 8b (Gateway LN-CLTV Confirmation-Margin Safety — `ptlc_gateway_ln_cltv_margin_safe`):**
  Proves the exact Gateway safety rule closing the pre-expiry dead-zone and tie boundary:
  if the Gateway enforces `lnCltvExpiry + treeConfirmMargin + claimExitDelta ≤ expiryHeight`
  before forwarding the outgoing Lightning PTLC, then ANY unilateral VTXO tree exit confirming
  at height `confHeight ≤ lnCltvExpiry + treeConfirmMargin` lands STRICTLY inside Regime 1 —
  guaranteeing that Leaf 3 (`CSV(claimExitDelta)`) strictly beats Leaf 1 (`CLTV`), Leaf 2
  (`CLTV + CSV`), AND the enclosing Ark batch sweep (`batchExpiryHeight + 1`)!
-/
theorem ptlc_gateway_ln_cltv_margin_safe
    (pol : PtlcTimelockPolicy)
    (lnCltvExpiry treeConfirmMargin confHeight : Nat)
    (hClaimMin : 12 ≤ pol.claimExitDelta)
    (hExitGap : pol.claimExitDelta + 12 ≤ pol.exitDelta)
    (hExpiryGt : pol.claimExitDelta + 12 < pol.expiryHeight)
    (hBatch : pol.expiryHeight + pol.exitDelta < pol.batchExpiryHeight)
    (hGatewayMargin : lnCltvExpiry + treeConfirmMargin + pol.claimExitDelta ≤ pol.expiryHeight)
    (hExitConf : confHeight ≤ lnCltvExpiry + treeConfirmMargin) :
    confHeight + pol.claimExitDelta ≤ pol.expiryHeight ∧
    pol.leaf3SpendableHeight confHeight < pol.leaf1SpendableHeight confHeight ∧
    pol.leaf3SpendableHeight confHeight < pol.leaf2SpendableHeight confHeight ∧
    pol.leaf3SpendableHeight confHeight < pol.batchSweepSpendableHeight ∧
    pol.leaf2SpendableHeight confHeight < pol.batchSweepSpendableHeight ∧
    ∀ h : Nat,
      pol.leaf3SpendableHeight confHeight ≤ h → h ≤ pol.expiryHeight →
      h < pol.leaf1SpendableHeight confHeight ∧
      h < pol.leaf2SpendableHeight confHeight ∧
      h < pol.batchSweepSpendableHeight := by
  have hReg1Cond : confHeight + pol.claimExitDelta ≤ pol.expiryHeight := by omega
  have hReg1 := (ptlc_three_regime_timelock_partition pol confHeight
    hClaimMin hExitGap hExpiryGt hBatch).2.2.1 hReg1Cond
  exact ⟨hReg1Cond, hReg1⟩

/-- Buggy counterfactual Leaf-1 height if `CSV(exitDelta)` were mistakenly added to Leaf 1. -/
def buggyLeaf1WithCsvSpendableHeight (pol : PtlcTimelockPolicy) (confHeight : Nat) : Nat :=
  max (pol.expiryHeight + 1) (confHeight + pol.exitDelta)

/--
  **Contrast Theorem (`ptlc_leaf1_with_csv_enables_post_expiry_theft`):**
  Proves why putting `CSV(exitDelta)` on Leaf 1 is BROKEN for off-chain expired refunds:
  whenever `claimExitDelta < exitDelta`, EVEN strictly after expiry (`expiryHeight < confHeight`),
  Leaf 3 (`confHeight + claimExitDelta`) unlocks STRICTLY BEFORE a CSV-encumbered Leaf 1
  (`max (expiryHeight + 1) (confHeight + exitDelta) = confHeight + exitDelta`)!
  Moreover, if `claimExitDelta + 12 ≤ exitDelta`, a malicious Gateway gains an exclusive
  `≥ 12`-block theft window `[confHeight + claimExitDelta, confHeight + exitDelta)` AFTER
  `expiryHeight` in which Leaf 3 is spendable while the buggy Leaf-1 refund is still timelocked!
-/
theorem ptlc_leaf1_with_csv_enables_post_expiry_theft
    (pol : PtlcTimelockPolicy) (confHeight : Nat)
    (hPost : pol.expiryHeight < confHeight)
    (hDelta : pol.claimExitDelta < pol.exitDelta) :
    buggyLeaf1WithCsvSpendableHeight pol confHeight = confHeight + pol.exitDelta ∧
    pol.leaf3SpendableHeight confHeight < buggyLeaf1WithCsvSpendableHeight pol confHeight ∧
    ∀ h : Nat,
      pol.leaf3SpendableHeight confHeight ≤ h →
      h < confHeight + pol.exitDelta →
      h < buggyLeaf1WithCsvSpendableHeight pol confHeight := by
  unfold buggyLeaf1WithCsvSpendableHeight PtlcTimelockPolicy.leaf3SpendableHeight
  refine ⟨by omega, by omega, ?_⟩
  intro h _ hLt
  omega

end ArkPrivacy.Ptlc
