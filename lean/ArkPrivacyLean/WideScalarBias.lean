import ArkPrivacyLean.Group
import ArkPrivacyLean.LucasPrimality

/-!
  ArkPrivacyLean.WideScalarBias
  =============================
  Pure Lean 4 (zero Mathlib, zero `Classical.choice`) formalization of:
  1. **Exact Wide-Draw Modular Reduction Total Variation Distance** (ported from
     `Toolkit.WideScalarBias` / `Roasbeef/libp521`):
       `TV(U([0, M)) mod n, U([0, n))) = (r * (n - r)) / (n * M)`, where `r = M % n`.
     Kernel-verified bounds for NIST P-521 66-byte (`256^66`), 98-byte (`256^98`),
     and 521-bit (`2^521`) draws (all `< 2^-262`), plus `secp256k1` 32-byte (`< 2^-127`).
  2. **P-521 7-Spare-Bit Malleability Trap & Strict `s < P521_N` Canonicality:**
     Proves `128 * P521_N < 256^66` (127 malleable multiples fit inside 66 bytes!) and
     that strict canonical decoding (`s < P521_N`) uniquely pins residues mod `P521_N`.
  3. **P-521 Packed 66-Byte `[y000000x][...]` Point Encoding Canonicality & Injectivity:**
     Proves exact roundtrip, rejection of ANY nonzero reserved bit in bits `521..526`
     (matching `libp521/PackedProofs.canonical`), and full-point injectivity eliminating
     x-only parity accumulators on P-521 Schnorr and adaptor paths.
  4. **Parity-Free Packed P-521 Adaptor Completeness & Exact Witness Extraction:**
     Proves over any `[PrimeGroup G P521_N]` that full-point packed commitments eliminate
     all `has_even_y` secret/nonce flips and parity sign accumulators (`g, h, b`).
-/

namespace ArkPrivacy.WideScalarBias

open ArkPrivacy
open ArkPrivacy.PrimeGroup

set_option exponentiation.threshold 2048

/-! ### 1. Exact Wide-Draw Total Variation Bound (Zero Rationals, Zero `Classical.choice`) -/

/-- Count how many `x ∈ [0, m)` satisfy Boolean predicate `test`. -/
def hits (m : Nat) (test : Nat → Bool) : Nat :=
  (List.range m).countP test

private theorem hits_congr {m : Nat} {a b : Nat → Bool} (h : ∀ i < m, a i = b i) :
    hits m a = hits m b := by
  unfold hits
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact congrArg List.length (List.filter_congr (fun i hi => h i (List.mem_range.mp hi)))

private theorem split_hits (d q r : Nat) (test : Nat → Bool) :
    hits (d * q + r) (fun x => test (x % d)) =
      hits (d * q) (fun x => test (x % d)) + hits r (fun x => test (x % d)) := by
  unfold hits
  rw [List.range_add, List.countP_append, List.countP_map]
  simp only [Function.comp_def, Nat.mul_add_mod]

/-- **Exact Residue Counting Identity:**
    Among `0..M-1`, the count of integers whose residue mod `n` satisfies `test` is
    exactly `(M / n) * hits n test + hits (M % n) test`. -/
theorem residue_hits (m n : Nat) (hn : 0 < n) (test : Nat → Bool) :
    hits m (fun x => test (x % n)) = (m / n) * hits n test + hits (m % n) test := by
  have mod_hits (r : Nat) (hr : r ≤ n) : hits r (fun x => test (x % n)) = hits r test := by
    apply hits_congr
    intro x hx
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hr)]
  have full : ∀ q : Nat, hits (n * q) (fun x => test (x % n)) = q * hits n test := by
    intro q
    induction q with
    | zero => simp [hits]
    | succ q ih =>
      rw [Nat.mul_succ, split_hits, ih, mod_hits n (Nat.le_refl _), Nat.succ_mul]
  have hDecomp : n * (m / n) + m % n = m := Nat.div_add_mod m n
  conv => lhs; rw [← hDecomp]
  rw [split_hits, full (m / n), mod_hits (m % n) (Nat.le_of_lt (Nat.mod_lt m hn))]

private theorem hits_le (m : Nat) (test : Nat → Bool) : hits m test ≤ m := by
  simpa only [hits, List.length_range] using
    (List.countP_le_length (p := test) (l := List.range m))

/-- **Exact Universal Total Variation Bound (Cross-Multiplied over `Nat`):**
    For EVERY Boolean event `test` on `Z/nZ`, letting `r = M % n`,
      `|n * hits M (test ∘ mod n) - M * hits n test| ≤ r * (n - r)`. -/
theorem wide_tv_exact (m n : Nat) (hn : 0 < n) (test : Nat → Bool) :
    n * hits m (fun x => test (x % n)) ≤ m * hits n test + (m % n) * (n - m % n) ∧
    m * hits n test ≤ n * hits m (fun x => test (x % n)) + (m % n) * (n - m % n) := by
  let r := m % n
  let hN := hits n test
  let hR := hits r test
  have hrLt : r < n := Nat.mod_lt m hn
  have hDecomp : m = n * (m / n) + r := (Nat.div_add_mod m n).symm
  have hRes := residue_hits m n hn test
  let hTail := (List.range (n - r)).countP (fun i => test (r + i))
  have hSplitN : hN = hR + hTail := by
    have hAdd : r + (n - r) = n := Nat.add_sub_of_le (Nat.le_of_lt hrLt)
    change hits n test = hits r test + (List.range (n - r)).countP (fun i => test (r + i))
    unfold hits
    conv => lhs; rw [← hAdd, List.range_add, List.countP_append, List.countP_map]
    rfl
  have hRLe : hR ≤ r := hits_le r test
  have hTailLe : hTail ≤ n - r := by
    simpa only [hTail, List.length_range] using
      (List.countP_le_length (p := fun i => test (r + i)) (l := List.range (n - r)))
  rw [hRes]
  have hLHS : n * ((m / n) * hN + hR) = n * (m / n) * hN + (r + (n - r)) * hR := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt hrLt), Nat.mul_add, Nat.mul_assoc]
  have hRHS : m * hN = n * (m / n) * hN + r * (hR + hTail) := by
    conv => lhs; rw [hDecomp]
    rw [Nat.add_mul, hSplitN]
  have h1 : (n - r) * hR ≤ r * (n - r) := by
    rw [Nat.mul_comm r (n - r)]
    exact Nat.mul_le_mul_left (n - r) hRLe
  have h2 : r * hTail ≤ r * (n - r) :=
    Nat.mul_le_mul_left r hTailLe
  change n * (m / n * hN + hR) ≤ m * hN + r * (n - r) ∧
         m * hN ≤ n * (m / n * hN + hR) + r * (n - r)
  rw [hLHS, hRHS, Nat.add_mul, Nat.mul_add]
  constructor <;> omega

/-- **Kernel-Verified P-521 (66 B, 98 B, 521-bit) & `secp256k1` (32 B) TV Bounds:**
    - P-521 66-byte (`256^66 mod P521_N`): `TV ∈ (2^-263, 2^-262)`
    - P-521 521-bit (`2^521 mod P521_N`):  `TV ∈ (2^-263, 2^-262)`
    - P-521 98-byte (`256^98 mod P521_N`): `TV ∈ (2^-266, 2^-265)`
    - `secp256k1` 32-byte (`256^32 mod SECP_N`): `TV ∈ (2^-128, 2^-127)` -/
theorem curve_wide_draw_tv_bounds :
    let m66 := 256 ^ 66
    let r66 := m66 % P521_N
    let m521 := 2 ^ 521
    let r521 := m521 % P521_N
    let m98 := 256 ^ 98
    let r98 := m98 % P521_N
    let m32 := 256 ^ 32
    let r32 := m32 % SECP_N
    m66 / P521_N = 128 ∧
    r66 = 128 * (2 ^ 521 - P521_N) ∧
    r66 * (P521_N - r66) * 2 ^ 262 < P521_N * m66 ∧
    P521_N * m66 < r66 * (P521_N - r66) * 2 ^ 263 ∧
    r521 * (P521_N - r521) * 2 ^ 262 < P521_N * m521 ∧
    P521_N * m521 < r521 * (P521_N - r521) * 2 ^ 263 ∧
    r98 * (P521_N - r98) * 2 ^ 265 < P521_N * m98 ∧
    P521_N * m98 < r98 * (P521_N - r98) * 2 ^ 266 ∧
    r32 * (SECP_N - r32) * 2 ^ 127 < SECP_N * m32 ∧
    SECP_N * m32 < r32 * (SECP_N - r32) * 2 ^ 128 := by
  decide +kernel

/-! ### 2. P-521 7-Spare-Bit Malleability Trap & Strict `s < P521_N` Canonicality -/

/-- **7-Spare-Bit Malleability Trap (`Roasbeef/libp521`):**
    Because `128 * P521_N < 256^66`, every valid scalar `s < P521_N` has 127 distinct
    non-canonical multiples `s + k * P521_N` (`1 ≤ k ≤ 127`) that fit inside 66 bytes
    and reduce to `s mod P521_N`. Verifiers MUST enforce strict `s < P521_N`. -/
theorem p521_seven_spare_bits_127_malleable_multiples :
    128 * P521_N < 256 ^ 66 ∧
    ∀ s k : Nat, s < P521_N → 1 ≤ k → k ≤ 127 →
      s + k * P521_N < 256 ^ 66 ∧
      (s + k * P521_N) % P521_N = s ∧
      s + k * P521_N ≠ s := by
  have h128 : 128 * P521_N < 256 ^ 66 := by decide +kernel
  have hPos : 0 < P521_N := ValidGroupOrder.pos P521_N
  refine ⟨h128, fun s k hs hk1 hk127 => ?_⟩
  have hMulLe : (k + 1) * P521_N ≤ 128 * P521_N := Nat.mul_le_mul_right P521_N (by omega)
  have hLt : s + k * P521_N < 256 ^ 66 := by
    have : s + k * P521_N < (k + 1) * P521_N := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le this (Nat.le_trans hMulLe (Nat.le_of_lt h128))
  have hMod : (s + k * P521_N) % P521_N = s := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hNe : s + k * P521_N ≠ s := by
    have : 0 < k * P521_N := Nat.mul_pos (by omega) hPos
    omega
  exact ⟨hLt, hMod, hNe⟩

/-- Strict canonical scalar decoding (`s < P521_N`) uniquely determines the residue mod `P521_N`. -/
theorem p521_strict_canonical_scalar_unique {s1 s2 : Nat}
    (h1 : s1 < P521_N) (h2 : s2 < P521_N)
    (hMod : s1 % P521_N = s2 % P521_N) : s1 = s2 := by
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hMod
  exact hMod

/-! ### 3. P-521 Packed 66-Byte `[y000000x][...]` Point Codec Canonicality & Injectivity -/

/-- Packed 66-byte P-521 point encoding `[y000000x][...]`:
    bit 527 stores `yOdd`, bits 521–526 are `0`, and bits 0–520 store `x < P521_P = 2^521 - 1`. -/
def pack66 (x : Nat) (yOdd : Bool) : Nat :=
  (if yOdd then 2 ^ 527 else 0) + x

/-- Strict canonical decoder for packed 66-byte P-521 points (`[y000000x][...]`):
    strips ONLY bit 527 (`yOdd`) and enforces `rawX < P521_P`, automatically rejecting
    ANY nonzero reserved bit in bits 521–526 as `rawX ≥ 2^521 > P521_P`. -/
def unpack66 (enc : Nat) : Option (Nat × Bool) :=
  if enc < 2 ^ 528 then
    let yOdd := decide (2 ^ 527 ≤ enc)
    let rawX := enc % 2 ^ 527
    if rawX < P521_P then some (rawX, yOdd) else none
  else
    none

private theorem p521_p_lt_pow521 : P521_P < 2 ^ 521 := by
  decide +kernel

private theorem p521_p_lt_pow527 : P521_P < 2 ^ 527 := by
  decide +kernel

/-- **Packed66 Exact Roundtrip:** every canonical `(x < P521_P, yOdd)` roundtrips exactly. -/
theorem p521_pack66_roundtrip (x : Nat) (yOdd : Bool) (hx : x < P521_P) :
    unpack66 (pack66 x yOdd) = some (x, yOdd) := by
  have hx527 : x < 2 ^ 527 := Nat.lt_trans hx p521_p_lt_pow527
  have h527_add : 2 ^ 527 + 2 ^ 527 = 2 ^ 528 := by decide +kernel
  unfold unpack66 pack66
  cases yOdd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hLt528 : x < 2 ^ 528 := by omega
    have hNotGe : ¬ (2 ^ 527 ≤ x) := by omega
    simp only [hLt528, ↓reduceIte, hNotGe, decide_false, Nat.mod_eq_of_lt hx527, hx]
  | true =>
    simp only [↓reduceIte]
    have hLt528 : 2 ^ 527 + x < 2 ^ 528 := by omega
    have hGe : 2 ^ 527 ≤ 2 ^ 527 + x := Nat.le_add_right _ _
    have hMod : (2 ^ 527 + x) % 2 ^ 527 = x := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx527]
    simp only [hLt528, ↓reduceIte, hGe, decide_true, hMod, hx]

/-- **Packed66 Reserved-Bit Rejection (`libp521/PackedProofs.canonical`):**
    Any 66-byte encoding with any nonzero bit in reserved bits 521–526 (`2^521 ≤ enc % 2^527`)
    is strictly rejected by `unpack66`. -/
theorem p521_unpack66_rejects_reserved_bits (enc : Nat) (hRes : 2 ^ 521 ≤ enc % 2 ^ 527) :
    unpack66 enc = none := by
  have hNotLt : ¬ (enc % 2 ^ 527 < P521_P) := by
    have hp := p521_p_lt_pow521
    omega
  unfold unpack66
  split
  · simp [hNotLt]
  · rfl

/-- **Packed66 Full-Point Injectivity:**
    Distinct `(x, yOdd)` pairs always yield distinct 66-byte encodings. -/
theorem p521_pack66_inj {x1 x2 : Nat} {y1 y2 : Bool}
    (hx1 : x1 < P521_P) (hx2 : x2 < P521_P)
    (hEq : pack66 x1 y1 = pack66 x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have h1 := p521_pack66_roundtrip x1 y1 hx1
  have h2 := p521_pack66_roundtrip x2 y2 hx2
  rw [hEq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-! ### 4. Parity-Free Packed P-521 Adaptor Completeness & Exact Witness Extraction -/

/-- **Parity-Free Packed P-521 Adaptor Signature Completeness & Extraction:**
    Because 66-byte packed P-521 points carry full `y`-parity at zero byte overhead,
    no `has_even_y` negation or parity sign accumulator `b ∈ {±1}` is needed:
    pre-signing `sTilde = k + e * d`, completion `s = sTilde + t`, verification
    `s * G = (R' + T) + e * P`, and exact witness extraction `s - sTilde = t` hold
    unconditionally over `[PrimeGroup G P521_N]`. -/
theorem p521_packed_adaptor_complete_and_extract
    {G : Type} [PrimeGroup G P521_N]
    (d k t e : Scalar P521_N) :
    let P := smul d gen
    let R' := smul k gen
    let T := smul t gen
    let sTilde := k + e * d
    let s := sTilde + t
    smul sTilde (gen : G) = add R' (smul e P) ∧
    smul s (gen : G) = add (add R' T) (smul e P) ∧
    s - sTilde = t := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_add_scalar, smul_mul]
  · rw [smul_add_scalar, smul_add_scalar, smul_mul]
    rw [add_assoc (smul k (gen : G)) (smul e (smul d gen)) (smul t gen)]
    rw [add_comm (smul e (smul d (gen : G))) (smul t gen)]
    rw [← add_assoc (smul k (gen : G)) (smul t gen) (smul e (smul d gen))]
  · rw [Scalar.sub_eq_add_neg, Scalar.add_comm (k + e * d) t, Scalar.add_assoc,
        Scalar.add_right_neg, Scalar.add_zero]

end ArkPrivacy.WideScalarBias
