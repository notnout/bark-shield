/-
  ArkPrivacyLean.BulletproofSoundness
  ===================================
  Crypto-agile algebraic formal verification of 64-slot / exact 51-bit Bulletproofs
  range proofs and 1-round Inner Product Argument (IPA) folding completeness,
  parameterized over ANY `PrimeGroup G q` — automatically covering BOTH:
    - `secp256k1` (`q = SECP_N`, Bitcoin mainnet `bark` today), AND
    - `NIST P-521` (`q = P521_N`, drop-in larger-curve backend usable off-chain).

  Proved theorems (pure Lean 4, zero Mathlib, zero `sorry`, zero `native_decide`):
    1. `bit_zero_or_one`: algebraic binary constraint `b * (b - 1) = 0 → b = 0 ∨ b = 1` over `Nat`
       (see `Scalar.bit_eq_zero_or_one_mod` in `Group.lean` for the modular `Scalar q` version
       under `[PrimeOrder q]`).
    2. `evalBits_lt_pow`: LSB-first bit vector evaluation lies strictly below `2 ^ bs.length`.
    3. `evalBits51_lt_value_bound`: any 51-bit binary decomposition lies strictly below
       `VALUE_BOUND = 2 ^ 51` (covering the entire 21M BTC supply without wraparound).
    4. `evalBitsPadded64_eq_51` & `evalBitsPadded64_lt_value_bound`: models the explicit
       64-slot weight vector `d[i] = 2^i` (`i < 51`), `d[i] = 0` (`51 ≤ i < 64`), proving
       `evalWeighted64 aL < VALUE_BOUND` regardless of padding bits `aL[51..64]`.
    5. `bulletproof_poly_constant_term_exact`: over `[PrimeOrder q]`, proves the exact
       polynomial constant-term identity `t0 = <aL - z·1, y^n ∘ (aR + z·1) + z^2 · d> =
       z^2 * v + delta(y, z)` AND forces `aL[i] ∈ {0, 1}` mod `q` for every slot.
    6. `ipa_fold_step_exact`: exact 1-round Bulletproofs IPA algebraic folding completeness
       `x^2 * L + P + x^{-2} * R = a' * G' + b' * H' + (a' * b') * U` over ANY `PrimeGroup G q`
       (proves 1-round algebraic completeness, NOT full 6-round fork-lemma extraction or DL soundness).
    7. `bulletproof_range51_exact_conservation` (plus `secp256k1` / `P-521` instantiations)
       and `bulletproof_padded64_mod_q_conservation`: binary decompositions + modular balance
       over `Scalar q` imply EXACT integer satoshi conservation over `Nat`.
-/

import ArkPrivacyLean.Group

namespace ArkPrivacy.Bulletproof

open PrimeGroup

/-! ### 1. Binary Bit-Constraint & 51-Bit Range Evaluation -/

/--
  **Theorem 1 (Bulletproofs Binary Bit Constraint):**
  The quadratic bit-check `b * (b - 1) = 0` over `Nat` forces `b ∈ {0, 1}`.
-/
theorem bit_zero_or_one (b : Nat) (h : b * (b - 1) = 0) : b = 0 ∨ b = 1 := by
  rcases Nat.mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · omega

/-- LSB-first evaluation of a bit vector: `evalBits [b0, b1, ...] = b0 + 2*b1 + 4*b2 + ...`. -/
def evalBits : List Nat → Nat
  | [] => 0
  | b :: bs => b + 2 * evalBits bs

/--
  **Theorem 2 (Bit-Vector Upper Bound):**
  If every entry of `bs` is in `{0, 1}`, then `evalBits bs < 2 ^ bs.length`.
-/
theorem evalBits_lt_pow (bs : List Nat) (hBits : ∀ b ∈ bs, b = 0 ∨ b = 1) :
    evalBits bs < 2 ^ bs.length := by
  induction bs with
  | nil =>
    simp [evalBits]
  | cons b rest ih =>
    have hb : b = 0 ∨ b = 1 := hBits b (List.mem_cons_self ..)
    have hRest : evalBits rest < 2 ^ rest.length :=
      ih (fun x hx => hBits x (List.mem_cons_of_mem b hx))
    simp only [evalBits, List.length_cons, Nat.pow_succ]
    rcases hb with rfl | rfl <;> omega

/--
  **Theorem 3 (51-Bit Range Bound):**
  Any 51-bit binary vector evaluates strictly below `VALUE_BOUND = 2 ^ 51`.
-/
theorem evalBits51_lt_value_bound (bs : List Nat)
    (hLen : bs.length = 51)
    (hBits : ∀ b ∈ bs, b = 0 ∨ b = 1) :
    evalBits bs < VALUE_BOUND := by
  have h := evalBits_lt_pow bs hBits
  rw [hLen] at h
  exact h

/-- Explicit 64-slot Bulletproofs weight vector `d`:
    `bpWeight i = 2^i` for `i < 51` and `bpWeight i = 0` for `51 ≤ i`. -/
def bpWeight (i : Nat) : Nat :=
  if i < 51 then 2 ^ i else 0

/-- Weighted inner product `<aL, d>` starting at slot offset `idx`. -/
def evalWeightedFrom (idx : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => b * bpWeight idx + evalWeightedFrom (idx + 1) rest

/-- 64-slot Bulletproofs weighted inner product `evalWeighted64 aL = ∑_i aL[i] * d[i]`
    with `d[i] = 2^i` for `i < 51` and `d[i] = 0` for `51 ≤ i < 64`. -/
def evalWeighted64 (aL : List Nat) : Nat :=
  evalWeightedFrom 0 aL

private theorem evalWeightedFrom_ge51 (k : Nat) (hk : 51 ≤ k) (xs : List Nat) :
    evalWeightedFrom k xs = 0 := by
  induction xs generalizing k with
  | nil => rfl
  | cons b rest ih =>
    simp only [evalWeightedFrom, bpWeight, Nat.not_lt.mpr hk, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    exact ih (k + 1) (by omega)

private theorem evalWeightedFrom_eq_pow_mul_evalBits (k : Nat) (hk : k ≤ 51) (xs : List Nat) :
    evalWeightedFrom k xs = 2 ^ k * evalBits (xs.take (51 - k)) := by
  induction xs generalizing k with
  | nil =>
    simp [evalWeightedFrom, evalBits]
  | cons b rest ih =>
    by_cases hLt : k < 51
    · have hSub : 51 - k = (51 - (k + 1)) + 1 := by omega
      rw [hSub, List.take_succ_cons]
      simp only [evalWeightedFrom, bpWeight, hLt, ↓reduceIte, evalBits]
      rw [ih (k + 1) (by omega)]
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm b (2 ^ k), Nat.mul_assoc]
    · have hEq51 : k = 51 := by omega
      subst hEq51
      simp only [Nat.sub_self, List.take_zero, evalBits, Nat.mul_zero]
      exact evalWeightedFrom_ge51 51 (Nat.le_refl 51) (b :: rest)

/--
  **Theorem 3a (64-Slot Padded Weight Vector Collapses Exactly to the Lower 51 Bits):**
  For ANY vector `aL : List Nat`, the 64-slot weighted inner product `evalWeighted64 aL`
  with `d[i] = 2^i` (`i < 51`) and `d[i] = 0` (`51 ≤ i < 64`) equals `evalBits (aL.take 51)`,
  completely ignoring the 13 padding slots `aL[51..64]`.
-/
theorem evalBitsPadded64_eq_51 (aL : List Nat) :
    evalWeighted64 aL = evalBits (aL.take 51) := by
  unfold evalWeighted64
  simpa using evalWeightedFrom_eq_pow_mul_evalBits 0 (by omega) aL

/--
  **Theorem 3b (64-Slot Padded Binary Vector Strictly Below `VALUE_BOUND = 2 ^ 51`):**
  For ANY 64-element binary vector `aL : List Nat` (`aL.length = 64`, every entry in `{0, 1}` —
  regardless of the values of the 13 padding bits `aL[51..64]`!), the weighted inner product
  `evalWeighted64 aL` lies strictly below `VALUE_BOUND` (`2^51`).
-/
theorem evalBitsPadded64_lt_value_bound (aL : List Nat)
    (hLen : aL.length = 64)
    (hBits : ∀ b ∈ aL, b = 0 ∨ b = 1) :
    evalWeighted64 aL < VALUE_BOUND := by
  rw [evalBitsPadded64_eq_51]
  apply evalBits51_lt_value_bound (aL.take 51)
  · simp [List.length_take, hLen]
  · intro b hb
    exact hBits b (List.mem_of_mem_take hb)

/-! ### 1b. Exact Bulletproofs Polynomial Constant-Term Identity Over `[PrimeOrder q]` -/

section PolyIdentity

def scalarSum {q : Nat} [ValidGroupOrder q] : List (Scalar q) → Scalar q
  | [] => 0
  | x :: xs => x + scalarSum xs

def scalarDot {q : Nat} [ValidGroupOrder q] : List (Scalar q) → List (Scalar q) → Scalar q
  | x :: xs, y :: ys => x * y + scalarDot xs ys
  | _, _ => 0

def vecSubConst {q : Nat} [ValidGroupOrder q] (xs : List (Scalar q)) (c : Scalar q) :
    List (Scalar q) :=
  xs.map (fun x => x - c)

def vecAddConst {q : Nat} [ValidGroupOrder q] (xs : List (Scalar q)) (c : Scalar q) :
    List (Scalar q) :=
  xs.map (fun x => x + c)

def vecHadamard {q : Nat} [ValidGroupOrder q] :
    List (Scalar q) → List (Scalar q) → List (Scalar q)
  | x :: xs, y :: ys => (x * y) :: vecHadamard xs ys
  | _, _ => []

def vecScale {q : Nat} [ValidGroupOrder q] (c : Scalar q) (xs : List (Scalar q)) :
    List (Scalar q) :=
  xs.map (fun x => c * x)

def vecAdd {q : Nat} [ValidGroupOrder q] :
    List (Scalar q) → List (Scalar q) → List (Scalar q)
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys
  | _, _ => []

private theorem bp_slot_t0_term {q : Nat} [ValidGroupOrder q]
    (al ar yp di z : Scalar q)
    (hBit : al * ar = 0)
    (hRel : ar = al - 1) :
    (al - z) * (yp * (ar + z) + (z * z) * di) =
    (z * z) * (al * di) + ((z - z * z) * yp - (z * z * z) * di) := by
  have hQuad : (al - z) * (ar + z) = z - z * z := by
    rw [Scalar.sub_mul, Scalar.left_distrib, Scalar.left_distrib, hBit, Scalar.zero_add]
    rw [hRel, Scalar.mul_sub, Scalar.mul_one, Scalar.mul_comm al z]
    rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg]
    rw [Scalar.neg_add, Scalar.neg_add, Scalar.neg_neg]
    rw [← Scalar.add_assoc, ← Scalar.add_assoc, Scalar.add_right_neg, Scalar.zero_add]
  have hTerm1 : (al - z) * (yp * (ar + z)) = (z - z * z) * yp := by
    calc (al - z) * (yp * (ar + z))
        = (al - z) * ((ar + z) * yp) := by rw [Scalar.mul_comm yp (ar + z)]
      _ = ((al - z) * (ar + z)) * yp := (Scalar.mul_assoc _ _ _).symm
      _ = (z - z * z) * yp := by rw [hQuad]
  have hTerm2 : (al - z) * ((z * z) * di) = (z * z) * (al * di) - (z * z * z) * di := by
    rw [Scalar.sub_mul]
    congr 1
    · calc al * ((z * z) * di)
          = (al * (z * z)) * di := (Scalar.mul_assoc _ _ _).symm
        _ = ((z * z) * al) * di := by rw [Scalar.mul_comm al (z * z)]
        _ = (z * z) * (al * di) := Scalar.mul_assoc _ _ _
    · calc z * ((z * z) * di)
          = (z * (z * z)) * di := (Scalar.mul_assoc _ _ _).symm
        _ = ((z * z) * z) * di := by rw [Scalar.mul_comm z (z * z)]
  rw [Scalar.left_distrib, hTerm1, hTerm2]
  let U := (z - z * z) * yp
  let V := (z * z) * (al * di)
  let W := (z * z * z) * di
  change U + (V - W) = V + (U - W)
  rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
      Scalar.add_comm U (V + -W), Scalar.add_assoc, Scalar.add_comm (-W) U]

private theorem bp_t0_sum_aux {q : Nat} [ValidGroupOrder q]
    (aL aR yPows d : List (Scalar q)) (z : Scalar q)
    (hLenR : aR.length = aL.length)
    (hLenY : yPows.length = aL.length)
    (hLenD : d.length = aL.length)
    (hProdZero : ∀ (i : Nat) (h1 : i < aL.length) (h2 : i < aR.length), aL[i] * aR[i] = 0)
    (hBitRel : ∀ (i : Nat) (h1 : i < aL.length) (h2 : i < aR.length), aR[i] = aL[i] - 1) :
    scalarDot (vecSubConst aL z) (vecAdd (vecHadamard yPows (vecAddConst aR z)) (vecScale (z * z) d)) =
    (z * z) * scalarDot aL d + ((z - z * z) * scalarSum yPows - (z * z * z) * scalarSum d) := by
  induction aL generalizing aR yPows d with
  | nil =>
    cases aR with
    | cons _ _ => simp at hLenR
    | nil =>
      cases yPows with
      | cons _ _ => simp at hLenY
      | nil =>
        cases d with
        | cons _ _ => simp at hLenD
        | nil =>
          simp only [vecSubConst, vecHadamard, vecScale, vecAdd,
            scalarDot, scalarSum, List.map_nil, Scalar.mul_zero, Scalar.sub_self, Scalar.add_zero]
  | cons al aLs ih =>
    cases aR with
    | nil => simp at hLenR
    | cons ar aRs =>
      cases yPows with
      | nil => simp at hLenY
      | cons yp yPs =>
        cases d with
        | nil => simp at hLenD
        | cons di ds =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hLenR hLenY hLenD
          have hBit0 : al * ar = 0 := hProdZero 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have hRel0 : ar = al - 1 := hBitRel 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have hTailProd : ∀ (i : Nat) (h1 : i < aLs.length) (h2 : i < aRs.length),
              aLs[i] * aRs[i] = 0 := by
            intro i h1 h2
            exact hProdZero (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
          have hTailRel : ∀ (i : Nat) (h1 : i < aLs.length) (h2 : i < aRs.length),
              aRs[i] = aLs[i] - 1 := by
            intro i h1 h2
            exact hBitRel (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
          have hHead := bp_slot_t0_term al ar yp di z hBit0 hRel0
          have hTail := ih aRs yPs ds hLenR hLenY hLenD hTailProd hTailRel
          change ((al - z) * (yp * (ar + z) + (z * z) * di)) +
              scalarDot (vecSubConst aLs z)
                (vecAdd (vecHadamard yPs (vecAddConst aRs z)) (vecScale (z * z) ds)) =
            (z * z) * (al * di + scalarDot aLs ds) +
              ((z - z * z) * (yp + scalarSum yPs) - (z * z * z) * (di + scalarSum ds))
          rw [hHead, hTail]
          rw [Scalar.left_distrib (z * z) (al * di) (scalarDot aLs ds)]
          rw [Scalar.left_distrib (z - z * z) yp (scalarSum yPs)]
          rw [Scalar.left_distrib (z * z * z) di (scalarSum ds)]
          let A1 := (z * z) * (al * di)
          let A2 := (z * z) * scalarDot aLs ds
          let B1 := (z - z * z) * yp
          let B2 := (z - z * z) * scalarSum yPs
          let C1 := (z * z * z) * di
          let C2 := (z * z * z) * scalarSum ds
          change (A1 + (B1 - C1)) + (A2 + (B2 - C2)) = (A1 + A2) + ((B1 + B2) - (C1 + C2))
          rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.neg_add]
          have hSwap4 : ∀ (x1 y1 x2 y2 : Scalar q),
              (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := by
            intro x1 y1 x2 y2
            rw [Scalar.add_assoc, ← Scalar.add_assoc y1 x2 y2, Scalar.add_comm y1 x2,
                Scalar.add_assoc x2 y1 y2, ← Scalar.add_assoc]
          rw [hSwap4 A1 (B1 + -C1) A2 (B2 + -C2), hSwap4 B1 (-C1) B2 (-C2)]

/--
  **Theorem 3c (Bulletproofs Constant-Term Polynomial Identity & Modular Bit Soundness):**
  Over ANY prime group order `[PrimeOrder q]` and arbitrary equal-length vectors
  `(aL, aR, yPows, d)` (covering 1-slot, 51-slot, and 64-slot proofs uniformly):
  when `aL[i] * aR[i] = 0`, `aR[i] = aL[i] - 1`, and `<aL, d> = v`,
    1. The constant term `t0 = <aL - z·1, y^n ∘ (aR + z·1) + z^2 · d>` equals
       `z^2 * v + delta(y, z)` where `delta(y, z) = (z - z^2) * <1, y^n> - z^3 * <1, d>`, AND
    2. Every coordinate `aL[i]` satisfies `aL[i] = 0 ∨ aL[i] = 1` over `Scalar q`
       (via `Scalar.bit_eq_zero_or_one_mod`).
  (Scope: exact algebraic polynomial identity and modular bit soundness; full Fiat-Shamir
  range-proof soundness additionally relies on Pedersen binding & 6-round fork-lemma extraction.)
-/
theorem bulletproof_poly_constant_term_exact
    {q : Nat} [PrimeOrder q]
    (aL aR yPows d : List (Scalar q)) (z v : Scalar q)
    (hLenR : aR.length = aL.length)
    (hLenY : yPows.length = aL.length)
    (hLenD : d.length = aL.length)
    (hProdZero : ∀ (i : Nat) (h1 : i < aL.length) (h2 : i < aR.length), aL[i] * aR[i] = 0)
    (hBitRel : ∀ (i : Nat) (h1 : i < aL.length) (h2 : i < aR.length), aR[i] = aL[i] - 1)
    (hVal : scalarDot aL d = v) :
    let l0 := vecSubConst aL z
    let r0 := vecAdd (vecHadamard yPows (vecAddConst aR z)) (vecScale (z * z) d)
    let delta := (z - z * z) * scalarSum yPows - (z * z * z) * scalarSum d
    scalarDot l0 r0 = (z * z) * v + delta ∧
    (∀ (i : Nat) (hi : i < aL.length), aL[i] = 0 ∨ aL[i] = 1) := by
  refine ⟨?_, ?_⟩
  · subst hVal
    exact bp_t0_sum_aux aL aR yPows d z hLenR hLenY hLenD hProdZero hBitRel
  · intro i hi
    have h2 : i < aR.length := hLenR ▸ hi
    have hProd := hProdZero i hi h2
    have hRel := hBitRel i hi h2
    rw [hRel] at hProd
    exact Scalar.bit_eq_zero_or_one_mod aL[i] hProd

end PolyIdentity

/-! ### 2. Exact 1-Round Bulletproofs IPA Folding Identity Over Any `PrimeGroup G q` -/

section IpaAlgebra

variable {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]

private def add5 (a b c d e : G) : G :=
  add (add (add (add a b) c) d) e

private theorem add4_comm_pair (x1 y1 x2 y2 : G) :
    add (add x1 y1) (add x2 y2) = add (add x1 x2) (add y1 y2) := by
  rw [add_assoc, ← add_assoc y1 x2 y2, add_comm y1 x2, add_assoc x2 y1 y2, ← add_assoc]

private theorem add5_add (a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : G) :
    add (add5 a1 b1 c1 d1 e1) (add5 a2 b2 c2 d2 e2) =
    add5 (add a1 a2) (add b1 b2) (add c1 c2) (add d1 d2) (add e1 e2) := by
  unfold add5
  rw [add4_comm_pair]; congr 1
  rw [add4_comm_pair]; congr 1
  rw [add4_comm_pair]; congr 1
  rw [add4_comm_pair]

/--
  **Theorem 4 (Exact 1-Round Bulletproofs IPA Algebraic Folding Completeness — Generic over `PrimeGroup G q`):**
  For any valid group order `q` (`SECP_N`, `P521_N`, etc.), any `PrimeGroup G q`,
  any challenge pair `(x, xInv)` with `x * xInv = 1`, any left/right witnesses
  `(aL, aR, bL, bR)`, and any generators `(GL, GR, HL, HR, U)`:
    `(x^2) * L + P + (x^{-2}) * R = a' * G' + b' * H' + (a' * b') * U`.
  (Scope: proves 1-round algebraic folding completeness, NOT full 6-round fork-lemma
  knowledge extraction or discrete-log binding soundness.)
-/
theorem ipa_fold_step_exact
    (aL aR bL bR x xInv : Scalar q) (hX : x * xInv = 1)
    (GL GR HL HR U : G) :
    let P := add (add (add (add (smul aL GL) (smul aR GR)) (smul bL HL)) (smul bR HR))
                 (smul (aL * bL + aR * bR) U)
    let L := add (add (smul aL GR) (smul bR HL)) (smul (aL * bR) U)
    let R := add (add (smul aR GL) (smul bL HR)) (smul (aR * bL) U)
    let a' := x * aL + xInv * aR
    let b' := xInv * bL + x * bR
    let G' := add (smul xInv GL) (smul x GR)
    let H' := add (smul x HL) (smul xInv HR)
    add (add (smul (x * x) L) P) (smul (xInv * xInv) R) =
    add (add (smul a' G') (smul b' H')) (smul (a' * b') U) := by
  dsimp only
  have hXRev : xInv * x = 1 := by
    rw [Scalar.mul_comm, hX]
  -- Rewrite LHS pieces into canonical 5-generator form `(GL, GR, HL, HR, U)`
  have hL5 :
      smul (x * x) (add (add (smul aL GR) (smul bR HL)) (smul (aL * bR) U)) =
      add5 zero (smul ((x * x) * aL) GR) (smul ((x * x) * bR) HL) zero
           (smul ((x * x) * (aL * bR)) U) := by
    unfold add5
    rw [zero_add, add_zero, smul_add_point, smul_add_point, ← smul_mul, ← smul_mul, ← smul_mul]
  have hP5 :
      add (add (add (add (smul aL GL) (smul aR GR)) (smul bL HL)) (smul bR HR))
          (smul (aL * bL + aR * bR) U) =
      add5 (smul aL GL) (smul aR GR) (smul bL HL) (smul bR HR) (smul (aL * bL + aR * bR) U) := rfl
  have hR5 :
      smul (xInv * xInv) (add (add (smul aR GL) (smul bL HR)) (smul (aR * bL) U)) =
      add5 (smul ((xInv * xInv) * aR) GL) zero zero (smul ((xInv * xInv) * bL) HR)
           (smul ((xInv * xInv) * (aR * bL)) U) := by
    unfold add5
    rw [add_zero, add_zero, smul_add_point, smul_add_point, ← smul_mul, ← smul_mul, ← smul_mul]
  -- Rewrite RHS pieces into canonical 5-generator form `(GL, GR, HL, HR, U)`
  have hAG5 :
      smul (x * aL + xInv * aR) (add (smul xInv GL) (smul x GR)) =
      add5 (smul ((x * aL + xInv * aR) * xInv) GL)
           (smul ((x * aL + xInv * aR) * x) GR) zero zero zero := by
    unfold add5
    rw [add_zero, add_zero, add_zero, smul_add_point, ← smul_mul, ← smul_mul]
  have hBH5 :
      smul (xInv * bL + x * bR) (add (smul x HL) (smul xInv HR)) =
      add5 zero zero
           (smul ((xInv * bL + x * bR) * x) HL)
           (smul ((xInv * bL + x * bR) * xInv) HR) zero := by
    unfold add5
    rw [zero_add, zero_add, add_zero, smul_add_point, ← smul_mul, ← smul_mul]
  have hU5 :
      smul ((x * aL + xInv * aR) * (xInv * bL + x * bR)) U =
      add5 zero zero zero zero (smul ((x * aL + xInv * aR) * (xInv * bL + x * bR)) U) := by
    unfold add5
    rw [zero_add, zero_add, zero_add, zero_add]
  -- Collapse both sides into single `add5` terms
  rw [hL5, hP5, hR5, add5_add, add5_add]
  rw [hAG5, hBH5, hU5, add5_add, add5_add]
  -- Simplify zeros and combine scalar multiplications per generator
  simp only [zero_add, add_zero, ← smul_add_scalar]
  -- Match each of the 5 generator coefficients in `Scalar q`
  have hcGL : aL + (xInv * xInv) * aR = (x * aL + xInv * aR) * xInv := by
    rw [Scalar.right_distrib]
    congr 1
    · rw [Scalar.mul_comm (x * aL) xInv, ← Scalar.mul_assoc, hXRev, Scalar.one_mul]
    · rw [Scalar.mul_comm (xInv * aR) xInv, ← Scalar.mul_assoc]
  have hcGR : (x * x) * aL + aR = (x * aL + xInv * aR) * x := by
    rw [Scalar.right_distrib]
    congr 1
    · rw [Scalar.mul_comm (x * aL) x, ← Scalar.mul_assoc]
    · rw [Scalar.mul_comm (xInv * aR) x, ← Scalar.mul_assoc, hX, Scalar.one_mul]
  have hcHL : (x * x) * bR + bL = (xInv * bL + x * bR) * x := by
    rw [Scalar.right_distrib, Scalar.add_comm ((x * x) * bR) bL]
    congr 1
    · rw [Scalar.mul_comm (xInv * bL) x, ← Scalar.mul_assoc, hX, Scalar.one_mul]
    · rw [Scalar.mul_comm (x * bR) x, ← Scalar.mul_assoc]
  have hcHR : bR + (xInv * xInv) * bL = (xInv * bL + x * bR) * xInv := by
    rw [Scalar.right_distrib, Scalar.add_comm bR ((xInv * xInv) * bL)]
    congr 1
    · rw [Scalar.mul_comm (xInv * bL) xInv, ← Scalar.mul_assoc]
    · rw [Scalar.mul_comm (x * bR) xInv, ← Scalar.mul_assoc, hXRev, Scalar.one_mul]
  have hcU :
      (x * x) * (aL * bR) + (aL * bL + aR * bR) + (xInv * xInv) * (aR * bL) =
      (x * aL + xInv * aR) * (xInv * bL + x * bR) := by
    rw [Scalar.right_distrib, Scalar.left_distrib, Scalar.left_distrib]
    have hT1 : (x * aL) * (xInv * bL) = aL * bL := by
      calc (x * aL) * (xInv * bL)
          = x * (aL * (xInv * bL)) := Scalar.mul_assoc _ _ _
        _ = x * ((xInv * bL) * aL) := by rw [Scalar.mul_comm aL (xInv * bL)]
        _ = x * (xInv * (bL * aL)) := by rw [Scalar.mul_assoc]
        _ = (x * xInv) * (bL * aL) := (Scalar.mul_assoc _ _ _).symm
        _ = aL * bL := by rw [hX, Scalar.one_mul, Scalar.mul_comm]
    have hT2 : (x * aL) * (x * bR) = (x * x) * (aL * bR) := by
      calc (x * aL) * (x * bR)
          = x * (aL * (x * bR)) := Scalar.mul_assoc _ _ _
        _ = x * ((x * bR) * aL) := by rw [Scalar.mul_comm aL (x * bR)]
        _ = x * (x * (bR * aL)) := by rw [Scalar.mul_assoc]
        _ = (x * x) * (bR * aL) := (Scalar.mul_assoc _ _ _).symm
        _ = (x * x) * (aL * bR) := by rw [Scalar.mul_comm bR aL]
    have hT3 : (xInv * aR) * (xInv * bL) = (xInv * xInv) * (aR * bL) := by
      calc (xInv * aR) * (xInv * bL)
          = xInv * (aR * (xInv * bL)) := Scalar.mul_assoc _ _ _
        _ = xInv * ((xInv * bL) * aR) := by rw [Scalar.mul_comm aR (xInv * bL)]
        _ = xInv * (xInv * (bL * aR)) := by rw [Scalar.mul_assoc]
        _ = (xInv * xInv) * (bL * aR) := (Scalar.mul_assoc _ _ _).symm
        _ = (xInv * xInv) * (aR * bL) := by rw [Scalar.mul_comm bL aR]
    have hT4 : (xInv * aR) * (x * bR) = aR * bR := by
      calc (xInv * aR) * (x * bR)
          = xInv * (aR * (x * bR)) := Scalar.mul_assoc _ _ _
        _ = xInv * ((x * bR) * aR) := by rw [Scalar.mul_comm aR (x * bR)]
        _ = xInv * (x * (bR * aR)) := by rw [Scalar.mul_assoc]
        _ = (xInv * x) * (bR * aR) := (Scalar.mul_assoc _ _ _).symm
        _ = aR * bR := by rw [hXRev, Scalar.one_mul, Scalar.mul_comm]
    rw [hT1, hT2, hT3, hT4]
    let A := (x * x) * (aL * bR)
    let B := aL * bL
    let C := aR * bR
    let D := (xInv * xInv) * (aR * bL)
    change (A + (B + C)) + D = (B + A) + (D + C)
    rw [Scalar.add_comm B A, Scalar.add_comm D C, ← Scalar.add_assoc (A + B) C D,
        Scalar.add_assoc A B C]
  rw [hcGL, hcGR, hcHL, hcHR, hcU]

end IpaAlgebra

/-! ### 3. 51-Bit Bulletproof Range Conservation (Generic `q`, `secp256k1`, and `NIST P-521`) -/

/--
  **Theorem 5 (51-Bit Bulletproof Exact Satoshi Conservation — Generic over `ValidGroupOrder q`):**
  If every output value `v ∈ outs` admits a 51-bit binary decomposition `bs` satisfying
  `∀ b ∈ bs, b * (b - 1) = 0` and `evalBits bs = v`, inputs and fee are 51-bit bounded,
  and the round balances modulo `q` over `Scalar q`, then satoshi conservation holds
  **EXACTLY over `Nat`** with zero modular wraparound!
-/
theorem bulletproof_range51_exact_conservation
    (q : Nat) [ValidGroupOrder q]
    (ins outs : List Nat) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ v ∈ ins, v < VALUE_BOUND)
    (hOutBits : ∀ v ∈ outs, ∃ bs : List Nat,
      bs.length = 51 ∧ (∀ b ∈ bs, b * (b - 1) = 0) ∧ evalBits bs = v)
    (hFeeBound : fee < VALUE_BOUND)
    (hModEq : Scalar.ofNat (q := q) (listSum ins) = Scalar.ofNat (listSum outs + fee)) :
    listSum ins = listSum outs + fee := by
  have hOutBound : ∀ v ∈ outs, v < VALUE_BOUND := by
    intro v hv
    rcases hOutBits v hv with ⟨bs, hLen, hBitEq, rfl⟩
    exact evalBits51_lt_value_bound bs hLen (fun b hb => bit_zero_or_one b (hBitEq b hb))
  exact mod_q_balance_implies_exact_nat_balance q ins outs fee
    hInLen hOutLen hInBound hOutBound hFeeBound hModEq

/-- Concrete zero-sorry instantiation of 51-bit Bulletproof exact conservation for `secp256k1` (`SECP_N`). -/
theorem secp256k1_bulletproof_range51_conservation
    (ins outs : List Nat) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ v ∈ ins, v < VALUE_BOUND)
    (hOutBits : ∀ v ∈ outs, ∃ bs : List Nat,
      bs.length = 51 ∧ (∀ b ∈ bs, b * (b - 1) = 0) ∧ evalBits bs = v)
    (hFeeBound : fee < VALUE_BOUND)
    (hModEq : Scalar.ofNat (q := SECP_N) (listSum ins) = Scalar.ofNat (listSum outs + fee)) :
    listSum ins = listSum outs + fee :=
  bulletproof_range51_exact_conservation SECP_N ins outs fee
    hInLen hOutLen hInBound hOutBits hFeeBound hModEq

/-- Concrete zero-sorry instantiation of 51-bit Bulletproof exact conservation for `NIST P-521` (`P521_N`). -/
theorem p521_bulletproof_range51_conservation
    (ins outs : List Nat) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ v ∈ ins, v < VALUE_BOUND)
    (hOutBits : ∀ v ∈ outs, ∃ bs : List Nat,
      bs.length = 51 ∧ (∀ b ∈ bs, b * (b - 1) = 0) ∧ evalBits bs = v)
    (hFeeBound : fee < VALUE_BOUND)
    (hModEq : Scalar.ofNat (q := P521_N) (listSum ins) = Scalar.ofNat (listSum outs + fee)) :
    listSum ins = listSum outs + fee :=
  bulletproof_range51_exact_conservation P521_N ins outs fee
    hInLen hOutLen hInBound hOutBits hFeeBound hModEq

/--
  **Theorem 6 (64-Slot Padded Modular-Bit Conservation Over `[PrimeOrder q]`):**
  End-to-end bridge closing the modular-bit audit gap: if every output `v ∈ outs`
  admits a 64-slot `Scalar q` vector `aL` satisfying the modular Bulletproofs bit
  constraint `∀ b ∈ aL, b * (b - 1) = 0` and `evalWeighted64 (aL.map Scalar.val) = v`
  (regardless of padding bits `aL[51..64]`), then `Scalar.bit_eq_zero_or_one_mod` and
  `evalBitsPadded64_lt_value_bound` together with modular balance over `Scalar q`
  force EXACT integer satoshi conservation over `Nat`.
-/
theorem bulletproof_padded64_mod_q_conservation
    (q : Nat) [PrimeOrder q]
    (ins outs : List Nat) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ v ∈ ins, v < VALUE_BOUND)
    (hOutBits : ∀ v ∈ outs, ∃ aL : List (Scalar q),
      aL.length = 64 ∧ (∀ b ∈ aL, b * (b - 1) = 0) ∧ evalWeighted64 (aL.map Scalar.val) = v)
    (hFeeBound : fee < VALUE_BOUND)
    (hModEq : Scalar.ofNat (q := q) (listSum ins) = Scalar.ofNat (listSum outs + fee)) :
    listSum ins = listSum outs + fee := by
  have hOutBound : ∀ v ∈ outs, v < VALUE_BOUND := by
    intro v hv
    rcases hOutBits v hv with ⟨aL, hLen, hBitEq, rfl⟩
    apply evalBitsPadded64_lt_value_bound (aL.map Scalar.val)
    · simpa using hLen
    · intro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      rcases Scalar.bit_eq_zero_or_one_mod b (hBitEq b hb) with rfl | rfl
      · exact Or.inl Scalar.zero_val
      · exact Or.inr Scalar.one_val
  exact mod_q_balance_implies_exact_nat_balance q ins outs fee
    hInLen hOutLen hInBound hOutBound hFeeBound hModEq

end ArkPrivacy.Bulletproof
