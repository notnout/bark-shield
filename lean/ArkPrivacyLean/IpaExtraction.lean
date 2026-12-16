/-
  ArkPrivacyLean.IpaExtraction
  ============================
  Full Inductive `k`-Round Bulletproofs Inner Product Argument (IPA) 4-Forking
  Tree-Extraction Soundness over ANY prime-order cyclic group `[PrimeOrder q]`
  and `[PrimeGroup G q]` (covering `secp256k1`, `NIST P-521`, and arbitrary
  prime-order groups uniformly).

  Formalizes Bünz et al. 2018 (Lemma 1) / Bootle et al. 2016 4-ary transcript
  tree extraction in pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`):
    1. Exact multi-scalar multiplication (`msm`), inner product (`innerProd`),
       IPA commitment (`ipaCommit`), and vector folding (`foldScalar`, `foldGen`)
       with full linearity lemmas.
    2. Explicit 3×3 Laurent-Vandermonde matrix inversion (`vandermonde3_inv_exists`)
       given pairwise-distinct challenge squares `x_i^2` with inverse witnesses.
    3. Exact 1-step 4-branch Tree-Extraction Dichotomy (`ipa_step_extract_or_dlog`):
       from 4 accepting branches with pairwise-distinct challenge squares, either
       reconstruct exact unfolded witness vectors `(aL ++ aR, bL ++ bR)` satisfying
       `ipaCommit (gL ++ gR) (hL ++ hR) u (aL ++ aR) (bL ++ bR) = P`, OR output an
       explicit `NonTrivialDLogRel (gL ++ gR ++ hL ++ hR ++ [u])`.
    4. Full inductive `k`-round tree extraction (`ipa_k_round_tree_extraction`)
       over arbitrary depth `k : Nat` (`2^k` generators), plus concrete instantiations:
         - `ipa_6round_bp51_extraction` (`k = 6`, `n = 64`, single 51-bit range proof)
         - `ipa_7round_agg2_extraction` (`k = 7`, `n = 128`, `m = 2` aggregated proof)
         - `ipa_8round_agg4_extraction` (`k = 8`, `n = 256`, `m = 4` aggregated proof).
-/

import ArkPrivacyLean.Group

namespace ArkPrivacy.IpaExt

open PrimeGroup

/-! ### 1. Field & Polynomial Helpers over `[PrimeOrder q]` -/

section FieldHelpers

variable {q : Nat} [ValidGroupOrder q]

theorem scalar_one_ne_zero : (1 : Scalar q) ≠ 0 := by
  intro h
  have hv := congrArg Scalar.val h
  rw [Scalar.one_val, Scalar.zero_val] at hv
  omega

theorem scalar_sub_eq_zero_iff (a b : Scalar q) : a - b = 0 ↔ a = b := by
  constructor
  · exact Scalar.sub_eq_zero
  · intro h; subst h; exact Scalar.sub_self a

theorem scalar_neg_zero : -(0 : Scalar q) = 0 := by
  have h := Scalar.add_left_neg (0 : Scalar q)
  rwa [Scalar.add_zero] at h

theorem scalar_neg_eq_zero_iff (a : Scalar q) : -a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun x => -x) h
    rw [Scalar.neg_neg, scalar_neg_zero] at h1
    exact h1
  · intro h; subst h; exact scalar_neg_zero

theorem scalar_neg_sub (a b : Scalar q) : -(a - b) = b - a := by
  rw [Scalar.sub_eq_add_neg, Scalar.neg_add, Scalar.neg_neg, Scalar.add_comm, ← Scalar.sub_eq_add_neg]

theorem scalar_mul_eq_one_ne_zero {a b : Scalar q} (h : a * b = 1) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    rw [ha, Scalar.zero_mul] at h
    exact scalar_one_ne_zero h.symm
  · intro hb
    rw [hb, Scalar.mul_zero] at h
    exact scalar_one_ne_zero h.symm

theorem scalar_sq_inv {x xInv : Scalar q} (h : x * xInv = 1) :
    (x * x) * (xInv * xInv) = 1 := by
  calc (x * x) * (xInv * xInv)
      = x * (x * (xInv * xInv)) := Scalar.mul_assoc _ _ _
    _ = x * ((x * xInv) * xInv) := by rw [Scalar.mul_assoc x xInv xInv]
    _ = x * (1 * xInv) := by rw [h]
    _ = x * xInv := by rw [Scalar.one_mul]
    _ = 1 := h

private theorem scalar_add4_swap (a b c d : Scalar q) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Scalar.add_assoc, ← Scalar.add_assoc b c d, Scalar.add_comm b c,
      Scalar.add_assoc c b d, ← Scalar.add_assoc]

private theorem scalar_sub3_group (a1 a2 a3 b1 b2 b3 : Scalar q) :
    (a1 - b1) + (a2 - b2) + (a3 - b3) = (a1 + a2 + a3) - (b1 + b2 + b3) := by
  rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
      Scalar.neg_add, Scalar.neg_add,
      scalar_add4_swap a1 (-b1) a2 (-b2),
      scalar_add4_swap (a1 + a2) ((-b1) + (-b2)) a3 (-b3)]

end FieldHelpers

section PrimeHelpers

variable {q : Nat} [PrimeOrder q]

/-- Pigeonhole length bound on duplicate-free lists of natural numbers below `m`. -/
private theorem nodup_nat_length_le :
    ∀ (m : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < m) → l.length ≤ m
  | 0, l, _, hSub => by
    cases l with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have := hSub x (List.mem_cons_self ..)
      omega
  | m + 1, l, hNodup, hSub => by
    have hEraseNodup : (l.erase m).Nodup := hNodup.erase m
    have hEraseSub : ∀ x ∈ l.erase m, x < m := by
      intro x hx
      have hxIn : x ∈ l := List.mem_of_mem_erase hx
      have hxLt : x < m + 1 := hSub x hxIn
      have hxNe : x ≠ m := by
        intro hEq
        subst hEq
        exact (List.Nodup.not_mem_erase hNodup) hx
      omega
    have ih := nodup_nat_length_le m (l.erase m) hEraseNodup hEraseSub
    by_cases hm : m ∈ l
    · have hLen := List.length_erase_of_mem hm
      have hPos : 0 < l.length := List.length_pos_of_mem hm
      omega
    · rw [List.erase_of_not_mem hm] at ih
      omega

private theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hN, hInj => by
    rw [List.map_cons, List.nodup_cons]
    rcases List.nodup_cons.mp hN with ⟨haNotIn, hasNodup⟩
    refine ⟨?_, nodup_map_on f as hasNodup (fun x hx y hy =>
        hInj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨b, hbIn, hfb⟩
    have hab : a = b := hInj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbIn) hfb.symm
    exact haNotIn (hab ▸ hbIn)

/-- Every nonzero scalar in a prime-order field `[PrimeOrder q]` admits a multiplicative inverse. -/
theorem scalar_exists_inv (a : Scalar q) (ha : a ≠ 0) :
    ∃ b : Scalar q, a * b = 1 := by
  let f : Nat → Nat := fun k => (a.val * k) % q
  let xs : List Nat := (List.range q).map f
  have hLen : xs.length = q := by simp [xs]
  have hSub : ∀ x ∈ xs, x < q := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    exact Nat.mod_lt _ (ValidGroupOrder.pos q)
  have hInj : ∀ i ∈ List.range q, ∀ j ∈ List.range q, f i = f j → i = j := by
    intro i hi j hj hEq
    have hiLt : i < q := List.mem_range.mp hi
    have hjLt : j < q := List.mem_range.mp hj
    have hSc : a * Scalar.ofNat i = a * Scalar.ofNat j := by
      apply Scalar.ext
      change (a.val * (i % q)) % q = (a.val * (j % q)) % q
      rw [Nat.mod_eq_of_lt hiLt, Nat.mod_eq_of_lt hjLt]
      exact hEq
    have hDiff : a * (Scalar.ofNat i - Scalar.ofNat j) = 0 := by
      rw [Scalar.mul_sub, hSc, Scalar.sub_self]
    rcases (Scalar.mul_eq_zero_iff a (Scalar.ofNat i - Scalar.ofNat j)).mp hDiff with h0 | h1
    · exact absurd h0 ha
    · exact Scalar.ofNat_inj_of_lt hiLt hjLt (Scalar.sub_eq_zero h1)
  have hNodup : xs.Nodup := nodup_map_on f (List.range q) List.nodup_range hInj
  have hOneLt : 1 < q := ValidGroupOrder.gt_one q
  have hOneMem : 1 ∈ xs := by
    by_cases hIn : 1 ∈ xs
    · exact hIn
    · exfalso
      have hConsNodup : (1 :: xs).Nodup := List.nodup_cons.mpr ⟨hIn, hNodup⟩
      have hConsSub : ∀ x ∈ 1 :: xs, x < q := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hOld
        · exact hOneLt
        · exact hSub x hOld
      have hBound := nodup_nat_length_le q (1 :: xs) hConsNodup hConsSub
      simp only [List.length_cons, hLen] at hBound
      omega
  rcases List.mem_map.mp hOneMem with ⟨k, hkMem, hkEq⟩
  have hkLt : k < q := List.mem_range.mp hkMem
  refine ⟨⟨k, hkLt⟩, ?_⟩
  apply Scalar.ext
  rw [Scalar.mul_val, Scalar.one_val]
  exact hkEq

/-- Degree-2 polynomial vanishing at 3 pairwise-distinct points over `[PrimeOrder q]` is zero. -/
theorem deg2_three_roots_zero
    (c2 c1 c0 s1 s2 s3 : Scalar q)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (hr1 : c2 * (s1 * s1) + c1 * s1 + c0 = 0)
    (hr2 : c2 * (s2 * s2) + c1 * s2 + c0 = 0)
    (hr3 : c2 * (s3 * s3) + c1 * s3 + c0 = 0) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have hDiff : ∀ t : Scalar q,
      (c2 * (t * t) + c1 * t + c0) - (c2 * (s1 * s1) + c1 * s1 + c0) =
      (t - s1) * (c2 * (t + s1) + c1) := by
    intro t
    have hQuad : c2 * (t * t) - c2 * (s1 * s1) = (t - s1) * (c2 * (t + s1)) := by
      have hSq : (t - s1) * (t + s1) = t * t - s1 * s1 := by
        rw [Scalar.sub_mul, Scalar.left_distrib, Scalar.left_distrib, Scalar.mul_comm s1 t]
        rw [Scalar.sub_eq_add_neg, Scalar.neg_add, Scalar.add_assoc (t * t),
            ← Scalar.add_assoc (t * s1), Scalar.add_right_neg, Scalar.zero_add,
            ← Scalar.sub_eq_add_neg]
      calc c2 * (t * t) - c2 * (s1 * s1)
          = c2 * (t * t - s1 * s1) := (Scalar.mul_sub c2 _ _).symm
        _ = c2 * ((t - s1) * (t + s1)) := by rw [hSq]
        _ = (c2 * (t - s1)) * (t + s1) := (Scalar.mul_assoc _ _ _).symm
        _ = ((t - s1) * c2) * (t + s1) := by rw [Scalar.mul_comm c2 (t - s1)]
        _ = (t - s1) * (c2 * (t + s1)) := Scalar.mul_assoc _ _ _
    have hLin : c1 * t - c1 * s1 = (t - s1) * c1 := by
      rw [← Scalar.mul_sub, Scalar.mul_comm]
    rw [Scalar.left_distrib, ← hQuad, ← hLin]
    let A := c2 * (t * t)
    let B := c1 * t
    let A1 := c2 * (s1 * s1)
    let B1 := c1 * s1
    change (A + B + c0) - (A1 + B1 + c0) = (A - A1) + (B - B1)
    rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
        Scalar.neg_add, Scalar.neg_add]
    rw [Scalar.add_assoc (A + B) c0, Scalar.add_comm c0 (((-A1) + (-B1)) + (-c0)),
        Scalar.add_assoc ((-A1) + (-B1)) (-c0) c0, Scalar.add_left_neg, Scalar.add_zero]
    exact scalar_add4_swap A B (-A1) (-B1)
  have hq2 : c2 * (s2 + s1) + c1 = 0 := by
    have h := hDiff s2
    rw [hr2, hr1, Scalar.sub_self] at h
    rcases (Scalar.mul_eq_zero_iff (s2 - s1) _).mp h.symm with h0 | h1
    · exact absurd (Scalar.sub_eq_zero h0).symm h12
    · exact h1
  have hq3 : c2 * (s3 + s1) + c1 = 0 := by
    have h := hDiff s3
    rw [hr3, hr1, Scalar.sub_self] at h
    rcases (Scalar.mul_eq_zero_iff (s3 - s1) _).mp h.symm with h0 | h1
    · exact absurd (Scalar.sub_eq_zero h0).symm h13
    · exact h1
  have hDiff23 : c2 * (s3 - s2) = 0 := by
    have h : (c2 * (s3 + s1) + c1) - (c2 * (s2 + s1) + c1) = 0 := by
      rw [hq3, hq2, Scalar.sub_self]
    have hSimp : (c2 * (s3 + s1) + c1) - (c2 * (s2 + s1) + c1) = c2 * (s3 - s2) := by
      rw [Scalar.sub_eq_add_neg, Scalar.neg_add,
          Scalar.add_assoc (c2 * (s3 + s1)) c1, Scalar.add_comm c1 (-(c2 * (s2 + s1)) + (-c1)),
          Scalar.add_assoc (-(c2 * (s2 + s1))) (-c1) c1, Scalar.add_left_neg, Scalar.add_zero,
          ← Scalar.sub_eq_add_neg, ← Scalar.mul_sub]
      congr 1
      rw [Scalar.sub_eq_add_neg, Scalar.neg_add, Scalar.add_assoc s3 s1,
          Scalar.add_comm s1 ((-s2) + (-s1)), Scalar.add_assoc (-s2) (-s1) s1,
          Scalar.add_left_neg, Scalar.add_zero, ← Scalar.sub_eq_add_neg]
    rwa [hSimp] at h
  have hc2 : c2 = 0 := by
    rcases (Scalar.mul_eq_zero_iff c2 (s3 - s2)).mp hDiff23 with h0 | h1
    · exact h0
    · exact absurd (Scalar.sub_eq_zero h1).symm h23
  have hc1 : c1 = 0 := by
    rw [hc2, Scalar.zero_mul, Scalar.zero_add] at hq2
    exact hq2
  have hc0 : c0 = 0 := by
    rw [hc2, hc1, Scalar.zero_mul, Scalar.zero_mul, Scalar.zero_add, Scalar.zero_add] at hr1
    exact hr1
  exact ⟨hc2, hc1, hc0⟩

/-- Degree-3 polynomial vanishing at 4 pairwise-distinct points over `[PrimeOrder q]` is zero. -/
theorem deg3_four_roots_zero
    (c3 c2 c1 c0 s1 s2 s3 s4 : Scalar q)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h14 : s1 ≠ s4)
    (h23 : s2 ≠ s3) (h24 : s2 ≠ s4) (h34 : s3 ≠ s4)
    (hr1 : c3 * (s1 * s1 * s1) + c2 * (s1 * s1) + c1 * s1 + c0 = 0)
    (hr2 : c3 * (s2 * s2 * s2) + c2 * (s2 * s2) + c1 * s2 + c0 = 0)
    (hr3 : c3 * (s3 * s3 * s3) + c2 * (s3 * s3) + c1 * s3 + c0 = 0)
    (hr4 : c3 * (s4 * s4 * s4) + c2 * (s4 * s4) + c1 * s4 + c0 = 0) :
    c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  let q2 := c3
  let q1 := c3 * s1 + c2
  let q0 := c3 * (s1 * s1) + c2 * s1 + c1
  have hFactor : ∀ t : Scalar q,
      (c3 * (t * t * t) + c2 * (t * t) + c1 * t + c0) -
      (c3 * (s1 * s1 * s1) + c2 * (s1 * s1) + c1 * s1 + c0) =
      (t - s1) * (q2 * (t * t) + q1 * t + q0) := by
    intro t
    have hCube : (t - s1) * (t * t + t * s1 + s1 * s1) = t * t * t - s1 * s1 * s1 := by
      rw [Scalar.sub_mul, Scalar.left_distrib, Scalar.left_distrib,
          Scalar.left_distrib, Scalar.left_distrib]
      have ha1 : t * (t * t) = t * t * t := (Scalar.mul_assoc t t t).symm
      have ha2 : t * (t * s1) = (t * t) * s1 := (Scalar.mul_assoc t t s1).symm
      have ha3 : s1 * (t * t) = (t * t) * s1 := Scalar.mul_comm s1 (t * t)
      have ha5 : s1 * (t * s1) = t * (s1 * s1) := by
        rw [Scalar.mul_comm t s1, ← Scalar.mul_assoc, Scalar.mul_comm (s1 * s1) t]
      have ha6 : s1 * (s1 * s1) = s1 * s1 * s1 := (Scalar.mul_assoc s1 s1 s1).symm
      rw [ha1, ha2, ha3, ha5, ha6]
      let A := t * t * t
      let B := (t * t) * s1
      let C := t * (s1 * s1)
      let D := s1 * s1 * s1
      change (A + B + C) - (B + C + D) = A - D
      rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.neg_add, Scalar.neg_add]
      rw [Scalar.add_assoc (A + B) C, Scalar.add_assoc A B,
          Scalar.add_comm C (((-B) + (-C)) + (-D)), Scalar.add_assoc ((-B) + (-C)) (-D) C,
          Scalar.add_comm (-D) C, ← Scalar.add_assoc ((-B) + (-C)) C (-D),
          Scalar.add_assoc (-B) (-C) C, Scalar.add_left_neg, Scalar.add_zero,
          ← Scalar.add_assoc B (-B) (-D), Scalar.add_right_neg, Scalar.zero_add]
    have hSq : (t - s1) * (t + s1) = t * t - s1 * s1 := by
      rw [Scalar.sub_mul, Scalar.left_distrib, Scalar.left_distrib, Scalar.mul_comm s1 t]
      rw [Scalar.sub_eq_add_neg, Scalar.neg_add, Scalar.add_assoc (t * t),
          ← Scalar.add_assoc (t * s1), Scalar.add_right_neg, Scalar.zero_add,
          ← Scalar.sub_eq_add_neg]
    have hRhs : q2 * (t * t) + q1 * t + q0 =
        c3 * (t * t + t * s1 + s1 * s1) + c2 * (t + s1) + c1 := by
      dsimp only [q2, q1, q0]
      rw [Scalar.right_distrib, Scalar.left_distrib, Scalar.left_distrib, Scalar.left_distrib]
      have hm1 : c3 * s1 * t = c3 * (t * s1) := by
        rw [Scalar.mul_assoc, Scalar.mul_comm s1 t]
      rw [hm1]
      let X1 := c3 * (t * t)
      let X2 := c3 * (t * s1)
      let X3 := c3 * (s1 * s1)
      let Y1 := c2 * t
      let Y2 := c2 * s1
      change (X1 + (X2 + Y1)) + (X3 + Y2 + c1) = (X1 + X2 + X3) + (Y1 + Y2) + c1
      rw [← Scalar.add_assoc X1 X2 Y1, ← Scalar.add_assoc (X1 + X2 + Y1) (X3 + Y2) c1]
      congr 1
      rw [Scalar.add_assoc (X1 + X2) Y1 (X3 + Y2), Scalar.add_comm Y1 (X3 + Y2),
          Scalar.add_assoc X3 Y2 Y1, Scalar.add_comm Y2 Y1, ← Scalar.add_assoc (X1 + X2) X3 (Y1 + Y2)]
    rw [hRhs, Scalar.left_distrib, Scalar.left_distrib]
    have hm3 : (t - s1) * (c3 * (t * t + t * s1 + s1 * s1)) = c3 * (t * t * t) - c3 * (s1 * s1 * s1) := by
      rw [← Scalar.mul_assoc, Scalar.mul_comm (t - s1) c3, Scalar.mul_assoc, hCube, Scalar.mul_sub]
    have hm2 : (t - s1) * (c2 * (t + s1)) = c2 * (t * t) - c2 * (s1 * s1) := by
      rw [← Scalar.mul_assoc, Scalar.mul_comm (t - s1) c2, Scalar.mul_assoc, hSq, Scalar.mul_sub]
    have hm1 : (t - s1) * c1 = c1 * t - c1 * s1 := by
      rw [Scalar.mul_comm, Scalar.mul_sub]
    rw [hm3, hm2, hm1]
    let A := c3 * (t * t * t)
    let B := c2 * (t * t)
    let C := c1 * t
    let A1 := c3 * (s1 * s1 * s1)
    let B1 := c2 * (s1 * s1)
    let C1 := c1 * s1
    change (A + B + C + c0) - (A1 + B1 + C1 + c0) = (A - A1) + (B - B1) + (C - C1)
    rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
        Scalar.neg_add, Scalar.neg_add, Scalar.neg_add]
    rw [Scalar.add_assoc (A + B + C) c0,
        Scalar.add_comm c0 ((((-A1) + (-B1)) + (-C1)) + (-c0)),
        Scalar.add_assoc (((-A1) + (-B1)) + (-C1)) (-c0) c0,
        Scalar.add_left_neg, Scalar.add_zero]
    rw [scalar_add4_swap (A + B) C ((-A1) + (-B1)) (-C1), scalar_add4_swap A B (-A1) (-B1)]
  have hqRoot : ∀ t : Scalar q, t ≠ s1 →
      c3 * (t * t * t) + c2 * (t * t) + c1 * t + c0 = 0 →
      q2 * (t * t) + q1 * t + q0 = 0 := by
    intro t hne hrt
    have h := hFactor t
    rw [hrt, hr1, Scalar.sub_self] at h
    rcases (Scalar.mul_eq_zero_iff (t - s1) _).mp h.symm with h0 | h1
    · exact absurd (Scalar.sub_eq_zero h0) hne
    · exact h1
  have hq := deg2_three_roots_zero q2 q1 q0 s2 s3 s4 h23 h24 h34
    (hqRoot s2 h12.symm hr2) (hqRoot s3 h13.symm hr3) (hqRoot s4 h14.symm hr4)
  rcases hq with ⟨hq2, hq1, hq0⟩
  have hc3 : c3 = 0 := hq2
  have hc2 : c2 = 0 := by
    dsimp only [q1] at hq1
    rw [hc3, Scalar.zero_mul, Scalar.zero_add] at hq1
    exact hq1
  have hc1 : c1 = 0 := by
    dsimp only [q0] at hq0
    rw [hc3, hc2, Scalar.zero_mul, Scalar.zero_mul, Scalar.zero_add, Scalar.zero_add] at hq0
    exact hq0
  have hc0 : c0 = 0 := by
    rw [hc3, hc2, hc1, Scalar.zero_mul, Scalar.zero_mul, Scalar.zero_mul,
        Scalar.zero_add, Scalar.zero_add, Scalar.zero_add] at hr1
    exact hr1
  exact ⟨hc3, hc2, hc1, hc0⟩

end PrimeHelpers

/-! ### 2. Multi-Scalar Multiplication, Inner Products, Folding & Linearity -/

section VectorOps

variable {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]

/-- Multi-scalar multiplication `msm [g_0, ...] [a_0, ...] = ∑ a_i * g_i`. -/
def msm : List G → List (Scalar q) → G
  | g :: gs, a :: as => add (smul a g) (msm gs as)
  | _, _ => zero

/-- Scalar inner product `innerProd [a_0, ...] [b_0, ...] = ∑ a_i * b_i`. -/
def innerProd : List (Scalar q) → List (Scalar q) → Scalar q
  | a :: as, b :: bs => a * b + innerProd as bs
  | _, _ => 0

/-- IPA Pedersen vector commitment `⟨a, G⟩ + ⟨b, H⟩ + ⟨a, b⟩ * U`. -/
def ipaCommit (gVec hVec : List G) (u : G) (a b : List (Scalar q)) : G :=
  add (add (msm gVec a) (msm hVec b)) (smul (innerProd a b) u)

/-- Componentwise scalar vector addition. -/
def addVec : List (Scalar q) → List (Scalar q) → List (Scalar q)
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | _, _ => []

/-- Componentwise scalar vector subtraction. -/
def subVec : List (Scalar q) → List (Scalar q) → List (Scalar q)
  | a :: as, b :: bs => (a - b) :: subVec as bs
  | _, _ => []

/-- Scalar multiplication of a scalar vector. -/
def scaleVec (c : Scalar q) (xs : List (Scalar q)) : List (Scalar q) :=
  xs.map (fun x => c * x)

/-- 3-way linear combination of equal-length scalar vectors: `c1*v1 + c2*v2 + c3*v3`. -/
def comb3 (c1 c2 c3 : Scalar q) (v1 v2 v3 : List (Scalar q)) : List (Scalar q) :=
  addVec (addVec (scaleVec c1 v1) (scaleVec c2 v2)) (scaleVec c3 v3)

/-- Componentwise group point vector addition. -/
def addPtVec : List G → List G → List G
  | g :: gs, h :: hs => add g h :: addPtVec gs hs
  | _, _ => []

/-- Scalar multiplication of a group point vector. -/
def scalePtVec (c : Scalar q) (gs : List G) : List G :=
  gs.map (fun g => smul c g)

/-- Recursive 1-round IPA scalar folding: `x * l + x^{-1} * r`. -/
def foldScalar (x xInv : Scalar q) (l r : List (Scalar q)) : List (Scalar q) :=
  addVec (scaleVec x l) (scaleVec xInv r)

/-- Recursive 1-round IPA generator folding: `x^{-1} * l + x * r`. -/
def foldGen (x xInv : Scalar q) (l r : List G) : List G :=
  addPtVec (scalePtVec xInv l) (scalePtVec x r)

/-- Non-trivial discrete-logarithm relation among generators `gens`:
    `coeffs.length = gens.length`, `msm gens coeffs = zero`, and at least one coefficient is nonzero. -/
def NonTrivialDLogRel (gens : List G) (coeffs : List (Scalar q)) : Prop :=
  coeffs.length = gens.length ∧ msm gens coeffs = zero ∧ ∃ c ∈ coeffs, c ≠ 0

theorem addVec_length (a b : List (Scalar q)) (h : a.length = b.length) :
    (addVec a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [addVec, ih ys h]

theorem subVec_length (a b : List (Scalar q)) (h : a.length = b.length) :
    (subVec a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [subVec, ih ys h]

theorem scaleVec_length (c : Scalar q) (a : List (Scalar q)) :
    (scaleVec c a).length = a.length :=
  List.length_map _

theorem comb3_length (c1 c2 c3 : Scalar q) (v1 v2 v3 : List (Scalar q))
    (h12 : v1.length = v2.length) (h23 : v2.length = v3.length) :
    (comb3 c1 c2 c3 v1 v2 v3).length = v1.length := by
  unfold comb3
  have hl1 : (scaleVec c1 v1).length = (scaleVec c2 v2).length := by
    rw [scaleVec_length, scaleVec_length, h12]
  have hl2 : (addVec (scaleVec c1 v1) (scaleVec c2 v2)).length = (scaleVec c3 v3).length := by
    rw [addVec_length _ _ hl1, scaleVec_length, scaleVec_length, h12, h23]
  rw [addVec_length _ _ hl2, addVec_length _ _ hl1, scaleVec_length]

theorem addPtVec_length (g h : List G) (hl : g.length = h.length) :
    (addPtVec g h).length = g.length := by
  induction g generalizing h with
  | nil => cases h with | nil => rfl | cons _ _ => simp at hl
  | cons x xs ih =>
    cases h with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp [addPtVec, ih ys hl]

theorem scalePtVec_length (c : Scalar q) (g : List G) :
    (scalePtVec c g).length = g.length :=
  List.length_map _

theorem foldScalar_length (x xInv : Scalar q) (l r : List (Scalar q)) (h : l.length = r.length) :
    (foldScalar x xInv l r).length = l.length := by
  unfold foldScalar
  rw [addVec_length _ _ (by rw [scaleVec_length, scaleVec_length, h]), scaleVec_length]

theorem foldGen_length (x xInv : Scalar q) (l r : List G) (h : l.length = r.length) :
    (foldGen x xInv l r).length = l.length := by
  unfold foldGen
  rw [addPtVec_length _ _ (by rw [scalePtVec_length, scalePtVec_length, h]), scalePtVec_length]

theorem addVec_append (a1 a2 b1 b2 : List (Scalar q)) (h : a1.length = b1.length) :
    addVec (a1 ++ a2) (b1 ++ b2) = addVec a1 b1 ++ addVec a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b1 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [addVec, ih ys h]

theorem scaleVec_append (c : Scalar q) (a1 a2 : List (Scalar q)) :
    scaleVec c (a1 ++ a2) = scaleVec c a1 ++ scaleVec c a2 :=
  List.map_append

theorem comb3_append (c1 c2 c3 : Scalar q) (a1 a2 b1 b2 d1 d2 : List (Scalar q))
    (hab : a1.length = b1.length) (hbd : b1.length = d1.length) :
    comb3 c1 c2 c3 (a1 ++ a2) (b1 ++ b2) (d1 ++ d2) =
    comb3 c1 c2 c3 a1 b1 d1 ++ comb3 c1 c2 c3 a2 b2 d2 := by
  unfold comb3
  rw [scaleVec_append, scaleVec_append, scaleVec_append]
  have hl1 : (scaleVec c1 a1).length = (scaleVec c2 b1).length := by
    rw [scaleVec_length, scaleVec_length, hab]
  have hl2 : (addVec (scaleVec c1 a1) (scaleVec c2 b1)).length = (scaleVec c3 d1).length := by
    rw [addVec_length _ _ hl1, scaleVec_length, scaleVec_length, hab, hbd]
  rw [addVec_append _ _ _ _ hl1, addVec_append _ _ _ _ hl2]

theorem comb3_singleton (c1 c2 c3 a b d : Scalar q) :
    comb3 c1 c2 c3 [a] [b] [d] = [c1 * a + c2 * b + c3 * d] := rfl

theorem msm_singleton (g : G) (a : Scalar q) :
    msm [g] [a] = smul a g := by
  simp [msm, add_zero]

private theorem add4_pt_swap (a b c d : G) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem msm_append (g1 g2 : List G) (a1 a2 : List (Scalar q)) (h : g1.length = a1.length) :
    msm (g1 ++ g2) (a1 ++ a2) = add (msm g1 a1) (msm g2 a2) := by
  induction g1 generalizing a1 with
  | nil =>
    cases a1 with
    | nil => simp [msm, zero_add]
    | cons _ _ => simp at h
  | cons g gs ih =>
    cases a1 with
    | nil => simp at h
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, msm]
      rw [ih as h, add_assoc]

theorem msm_add (g : List G) (a b : List (Scalar q))
    (ha : g.length = a.length) (hb : a.length = b.length) :
    msm g (addVec a b) = add (msm g a) (msm g b) := by
  induction g generalizing a b with
  | nil =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [msm, zero_add]
      | cons _ _ => simp at hb
    | cons _ _ => simp at ha
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons y ys =>
      cases b with
      | nil => simp at hb
      | cons z zs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        simp only [addVec, msm]
        rw [smul_add_scalar, ih ys zs ha hb, add4_pt_swap]

theorem msm_scale (g : List G) (c : Scalar q) (a : List (Scalar q)) :
    msm g (scaleVec c a) = smul c (msm g a) := by
  induction g generalizing a with
  | nil => simp [msm, smul_point_zero]
  | cons x xs ih =>
    cases a with
    | nil => simp [msm, scaleVec, smul_point_zero]
    | cons y ys =>
      change add (smul (c * y) x) (msm xs (scaleVec c ys)) = smul c (add (smul y x) (msm xs ys))
      rw [smul_add_point, smul_mul, ih ys]

theorem msm_comb3 (g : List G) (c1 c2 c3 : Scalar q) (v1 v2 v3 : List (Scalar q))
    (h1 : v1.length = g.length) (h2 : v2.length = g.length) (h3 : v3.length = g.length) :
    msm g (comb3 c1 c2 c3 v1 v2 v3) =
    add (add (smul c1 (msm g v1)) (smul c2 (msm g v2))) (smul c3 (msm g v3)) := by
  unfold comb3
  have hl1 : (scaleVec c1 v1).length = (scaleVec c2 v2).length := by
    rw [scaleVec_length, scaleVec_length, h1, h2]
  have hl12 : (addVec (scaleVec c1 v1) (scaleVec c2 v2)).length = (scaleVec c3 v3).length := by
    rw [addVec_length _ _ hl1, scaleVec_length, scaleVec_length, h1, h3]
  rw [msm_add g _ _ (by rw [addVec_length _ _ hl1, scaleVec_length, h1]) hl12]
  rw [msm_add g _ _ (by rw [scaleVec_length, h1]) hl1]
  rw [msm_scale, msm_scale, msm_scale]

theorem msm_sub (g : List G) (a b : List (Scalar q))
    (ha : g.length = a.length) (hb : a.length = b.length) :
    msm g (subVec a b) = sub (msm g a) (msm g b) := by
  induction g generalizing a b with
  | nil =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [msm, sub, add_right_neg]
      | cons _ _ => simp at hb
    | cons _ _ => simp at ha
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons y ys =>
      cases b with
      | nil => simp at hb
      | cons z zs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        simp only [subVec, msm]
        rw [smul_sub_scalar, ih ys zs ha hb]
        unfold sub
        have hNegAdd : ∀ p1 p2 : G, neg (add p1 p2) = add (neg p1) (neg p2) := by
          intro p1 p2
          apply add_right_cancel (z := add p1 p2)
          rw [add_left_neg, add4_pt_swap, add_left_neg, add_left_neg, zero_add]
        rw [hNegAdd, add4_pt_swap]

theorem msm_foldGen (x xInv : Scalar q) (gL gR : List G) (a : List (Scalar q))
    (hLR : gL.length = gR.length) (hA : a.length = gL.length) :
    msm (foldGen x xInv gL gR) a =
    add (msm gL (scaleVec xInv a)) (msm gR (scaleVec x a)) := by
  induction gL generalizing gR a with
  | nil =>
    cases gR with
    | nil =>
      cases a with
      | nil => simp [foldGen, scalePtVec, addPtVec, msm, zero_add]
      | cons _ _ => simp at hA
    | cons _ _ => simp at hLR
  | cons gl gls ih =>
    cases gR with
    | nil => simp at hLR
    | cons gr grs =>
      cases a with
      | nil => simp at hA
      | cons ai ais =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hLR hA
        change add (smul ai (add (smul xInv gl) (smul x gr))) (msm (foldGen x xInv gls grs) ais) =
          add (add (smul (xInv * ai) gl) (msm gls (scaleVec xInv ais)))
              (add (smul (x * ai) gr) (msm grs (scaleVec x ais)))
        rw [smul_add_point, ← smul_mul, ← smul_mul, Scalar.mul_comm ai xInv, Scalar.mul_comm ai x,
            ih grs ais hLR hA, add4_pt_swap]

theorem innerProd_append (a1 a2 b1 b2 : List (Scalar q)) (h : a1.length = b1.length) :
    innerProd (a1 ++ a2) (b1 ++ b2) = innerProd a1 b1 + innerProd a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => simp [innerProd, Scalar.zero_add]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b1 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, innerProd]
      rw [ih ys h, Scalar.add_assoc]

theorem innerProd_add (a b c : List (Scalar q))
    (hab : a.length = b.length) (hbc : b.length = c.length) :
    innerProd (addVec a b) c = innerProd a c + innerProd b c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil =>
      cases c with
      | nil => simp [innerProd, Scalar.zero_add]
      | cons _ _ => simp at hbc
    | cons _ _ => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hbc
      | cons z zs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hab hbc
        simp only [addVec, innerProd]
        rw [Scalar.right_distrib, ih ys zs hab hbc, scalar_add4_swap]

theorem innerProd_add_right (a b c : List (Scalar q))
    (hab : a.length = b.length) (hbc : b.length = c.length) :
    innerProd a (addVec b c) = innerProd a b + innerProd a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil =>
      cases c with
      | nil => simp [innerProd, Scalar.zero_add]
      | cons _ _ => simp at hbc
    | cons _ _ => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hbc
      | cons z zs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hab hbc
        simp only [addVec, innerProd]
        rw [Scalar.left_distrib, ih ys zs hab hbc, scalar_add4_swap]

theorem innerProd_scale (c : Scalar q) (a b : List (Scalar q)) :
    innerProd (scaleVec c a) b = c * innerProd a b := by
  induction a generalizing b with
  | nil => simp [scaleVec, innerProd, Scalar.mul_zero]
  | cons x xs ih =>
    cases b with
    | nil => simp [scaleVec, innerProd, Scalar.mul_zero]
    | cons y ys =>
      change (c * x) * y + innerProd (scaleVec c xs) ys = c * (x * y + innerProd xs ys)
      rw [ih ys, Scalar.left_distrib, Scalar.mul_assoc]

theorem innerProd_scale_right (c : Scalar q) (a b : List (Scalar q)) :
    innerProd a (scaleVec c b) = c * innerProd a b := by
  induction a generalizing b with
  | nil => simp [innerProd, Scalar.mul_zero]
  | cons x xs ih =>
    cases b with
    | nil => simp [scaleVec, innerProd, Scalar.mul_zero]
    | cons y ys =>
      change x * (c * y) + innerProd xs (scaleVec c ys) = c * (x * y + innerProd xs ys)
      rw [ih ys, Scalar.left_distrib, ← Scalar.mul_assoc, Scalar.mul_comm x c, Scalar.mul_assoc]

theorem innerProd_foldScalar (x xInv : Scalar q) (hX : x * xInv = 1)
    (aL aR bL bR : List (Scalar q))
    (hAR : aL.length = aR.length) (hBL : aL.length = bL.length) (hBR : aL.length = bR.length) :
    innerProd (foldScalar x xInv aL aR) (foldScalar xInv x bL bR) =
    (x * x) * innerProd aL bR + (innerProd aL bL + innerProd aR bR) +
    (xInv * xInv) * innerProd aR bL := by
  unfold foldScalar
  have hS1 : (scaleVec x aL).length = (scaleVec xInv aR).length := by
    rw [scaleVec_length, scaleVec_length, hAR]
  have hS2 : (scaleVec xInv bL).length = (scaleVec x bR).length := by
    rw [scaleVec_length, scaleVec_length, ← hBL, hBR]
  have hS3 : (scaleVec xInv aR).length = (addVec (scaleVec xInv bL) (scaleVec x bR)).length := by
    rw [addVec_length _ _ hS2, scaleVec_length, scaleVec_length, ← hAR, hBL]
  rw [innerProd_add _ _ _ hS1 hS3]
  have hL1 : (scaleVec x aL).length = (scaleVec xInv bL).length := by
    rw [scaleVec_length, scaleVec_length, hBL]
  have hR1 : (scaleVec xInv aR).length = (scaleVec xInv bL).length := by
    rw [scaleVec_length, scaleVec_length, ← hAR, hBL]
  rw [innerProd_add_right _ _ _ hL1 hS2, innerProd_add_right _ _ _ hR1 hS2]
  rw [innerProd_scale, innerProd_scale, innerProd_scale, innerProd_scale]
  rw [innerProd_scale_right, innerProd_scale_right, innerProd_scale_right, innerProd_scale_right]
  rw [← Scalar.mul_assoc, ← Scalar.mul_assoc, ← Scalar.mul_assoc, ← Scalar.mul_assoc]
  have hXRev : xInv * x = 1 := by rw [Scalar.mul_comm, hX]
  rw [hX, hXRev, Scalar.one_mul, Scalar.one_mul]
  let A := (x * x) * innerProd aL bR
  let B := innerProd aL bL
  let C := innerProd aR bR
  let D := (xInv * xInv) * innerProd aR bL
  change (B + A) + (D + C) = (A + (B + C)) + D
  rw [Scalar.add_comm B A, Scalar.add_comm D C, ← Scalar.add_assoc (A + B) C D, Scalar.add_assoc A B C]

/-- Unfold an `ipaCommit` on folded generators into an `msm` over `gL ++ gR ++ hL ++ hR ++ [u]`. -/
theorem ipaCommit_folded_eq_msm (x xInv : Scalar q)
    (gL gR hL hR : List G) (u : G) (a b : List (Scalar q))
    (hg : gL.length = gR.length) (hh : hL.length = hR.length)
    (ha : a.length = gL.length) (hb : b.length = hL.length) :
    ipaCommit (foldGen x xInv gL gR) (foldGen xInv x hL hR) u a b =
    msm (gL ++ gR ++ hL ++ hR ++ [u])
        (scaleVec xInv a ++ scaleVec x a ++ scaleVec x b ++ scaleVec xInv b ++ [innerProd a b]) := by
  unfold ipaCommit
  rw [msm_foldGen x xInv gL gR a hg ha, msm_foldGen xInv x hL hR b hh hb]
  have hLen1 : gL.length = (scaleVec xInv a).length := by simp [scaleVec_length, ha]
  have hLen2 : (gL ++ gR).length = (scaleVec xInv a ++ scaleVec x a).length := by
    simp [scaleVec_length, ha, hg]
  have hLen3 : (gL ++ gR ++ hL).length = (scaleVec xInv a ++ scaleVec x a ++ scaleVec x b).length := by
    simp [scaleVec_length, ha, hg, hb]
  have hLen4 : (gL ++ gR ++ hL ++ hR).length =
      (scaleVec xInv a ++ scaleVec x a ++ scaleVec x b ++ scaleVec xInv b).length := by
    simp [scaleVec_length, ha, hg, hb, hh]
  rw [msm_append _ [u] _ [innerProd a b] hLen4, msm_singleton,
      msm_append _ hR _ (scaleVec xInv b) hLen3,
      msm_append _ hL _ (scaleVec x b) hLen2,
      msm_append gL gR _ (scaleVec x a) hLen1,
      add_assoc (add (msm gL (scaleVec xInv a)) (msm gR (scaleVec x a))) (msm hL (scaleVec x b)) (msm hR (scaleVec xInv b))]

private theorem subVec_all_zero_implies_eq (a b : List (Scalar q)) (h : a.length = b.length)
    (hZero : ∀ c ∈ subVec a b, c = 0) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hHead : x - y = 0 := hZero (x - y) (List.mem_cons_self ..)
      have hxy : x = y := Scalar.sub_eq_zero hHead
      have hTail := ih ys h (fun c hc => hZero c (List.mem_cons_of_mem _ hc))
      rw [hxy, hTail]

/-- Two distinct openings of the same group point over `gens` yield an explicit `NonTrivialDLogRel`. -/
theorem dlog_rel_from_two_openings (gens : List G) (c1 c2 : List (Scalar q))
    (h1 : c1.length = gens.length) (h2 : c2.length = gens.length)
    (hEq : msm gens c1 = msm gens c2) (hNe : c1 ≠ c2) :
    NonTrivialDLogRel gens (subVec c1 c2) := by
  have h12 : c1.length = c2.length := h1.trans h2.symm
  refine ⟨by rw [subVec_length c1 c2 h12, h1], ?_, ?_⟩
  · rw [msm_sub gens c1 c2 h1.symm h12, hEq, sub_self]
  · by_cases hEx : ∃ c ∈ subVec c1 c2, c ≠ 0
    · exact hEx
    · exfalso
      apply hNe
      apply subVec_all_zero_implies_eq c1 c2 h12
      intro c hc
      by_cases hc0 : c = 0
      · exact hc0
      · exact absurd ⟨c, hc, hc0⟩ hEx

private theorem getElem_scaleVec (c : Scalar q) (xs : List (Scalar q)) (i : Nat) (hi : i < xs.length) :
    (scaleVec c xs)[i]'(by rw [scaleVec_length]; exact hi) = c * xs[i] := by
  simp [scaleVec]

private theorem getElem_addVec (a b : List (Scalar q)) (hLen : a.length = b.length)
    (i : Nat) (hi : i < a.length) :
    (addVec a b)[i]'(by rw [addVec_length a b hLen]; exact hi) = a[i] + b[i]'(hLen ▸ hi) := by
  induction a generalizing b i with
  | nil => simp at hi
  | cons x xs ih =>
    cases b with
    | nil => simp at hLen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      cases i with
      | zero => rfl
      | succ k =>
        exact ih ys hLen k (Nat.lt_of_succ_lt_succ hi)

private theorem getElem_comb3 (c1 c2 c3 : Scalar q) (v1 v2 v3 : List (Scalar q))
    (h12 : v1.length = v2.length) (h23 : v2.length = v3.length)
    (i : Nat) (hi : i < v1.length) :
    (comb3 c1 c2 c3 v1 v2 v3)[i]'(by rw [comb3_length _ _ _ _ _ _ h12 h23]; exact hi) =
    c1 * v1[i] + c2 * v2[i]'(h12 ▸ hi) + c3 * v3[i]'(h23 ▸ h12 ▸ hi) := by
  unfold comb3
  have hl1 : (scaleVec c1 v1).length = (scaleVec c2 v2).length := by
    rw [scaleVec_length, scaleVec_length, h12]
  have hl2 : (addVec (scaleVec c1 v1) (scaleVec c2 v2)).length = (scaleVec c3 v3).length := by
    rw [addVec_length _ _ hl1, scaleVec_length, scaleVec_length, h12, h23]
  rw [getElem_addVec _ _ hl2 i (by rw [addVec_length _ _ hl1, scaleVec_length]; exact hi),
      getElem_addVec _ _ hl1 i (by rw [scaleVec_length]; exact hi),
      getElem_scaleVec c1 v1 i hi, getElem_scaleVec c2 v2 i (h12 ▸ hi),
      getElem_scaleVec c3 v3 i (h23 ▸ h12 ▸ hi)]

end VectorOps

section LiftDLog

variable {q : Nat} [PrimeOrder q] {G : Type} [PrimeGroup G q]

/-- Lift a `NonTrivialDLogRel` on folded generators `(foldGen x xInv gL gR ++ foldGen xInv x hL hR ++ [u])`
    to a `NonTrivialDLogRel` on the unfolded generators `(gL ++ gR ++ hL ++ hR ++ [u])`. -/
theorem dlog_rel_lift_fold (x xInv : Scalar q) (hX : x * xInv = 1)
    (gL gR hL hR : List G) (u : G)
    (hg : gL.length = gR.length) (hh : hL.length = hR.length)
    (coeffs' : List (Scalar q))
    (hRel : NonTrivialDLogRel (foldGen x xInv gL gR ++ foldGen xInv x hL hR ++ [u]) coeffs') :
    ∃ coeffs : List (Scalar q), NonTrivialDLogRel (gL ++ gR ++ hL ++ hR ++ [u]) coeffs := by
  rcases hRel with ⟨hLen, hZero, c0, hc0Mem, hc0Ne⟩
  have hFgLen : (foldGen x xInv gL gR).length = gL.length := foldGen_length x xInv gL gR hg
  have hFhLen : (foldGen xInv x hL hR).length = hL.length := foldGen_length xInv x hL hR hh
  let nG := gL.length
  let nH := hL.length
  let cG := coeffs'.take nG
  let rest1 := coeffs'.drop nG
  let cH := rest1.take nH
  let cU := rest1.drop nH
  have hLenTot : coeffs'.length = nG + nH + 1 := by
    simp only [List.length_append, List.length_singleton, hFgLen, hFhLen] at hLen
    exact hLen
  have hcGLen : cG.length = nG := by rw [List.length_take, hLenTot]; omega
  have hRest1Len : rest1.length = nH + 1 := by rw [List.length_drop, hLenTot]; omega
  have hcHLen : cH.length = nH := by rw [List.length_take, hRest1Len]; omega
  have hcULen : cU.length = 1 := by rw [List.length_drop, hRest1Len]; omega
  have hSplit : coeffs' = cG ++ cH ++ cU := by
    have h1 : coeffs' = cG ++ rest1 := (List.take_append_drop nG coeffs').symm
    have h2 : rest1 = cH ++ cU := (List.take_append_drop nH rest1).symm
    rw [h1, h2, List.append_assoc]
  let coeffs := scaleVec xInv cG ++ scaleVec x cG ++ scaleVec x cH ++ scaleVec xInv cH ++ cU
  refine ⟨coeffs, ?_, ?_, ?_⟩
  · simp [coeffs, scaleVec_length, hcGLen, hcHLen, hcULen, hg, hh, nG, nH]
  · rw [hSplit] at hZero
    have hLenFG : (foldGen x xInv gL gR).length = cG.length := by rw [hFgLen, hcGLen]
    have hLenFGH : (foldGen x xInv gL gR ++ foldGen xInv x hL hR).length = (cG ++ cH).length := by
      simp [hFgLen, hFhLen, hcGLen, hcHLen, nG, nH]
    rw [msm_append _ [u] _ cU hLenFGH, msm_append _ _ cG cH hLenFG] at hZero
    rw [msm_foldGen x xInv gL gR cG hg hcGLen, msm_foldGen xInv x hL hR cH hh hcHLen] at hZero
    have hl1 : gL.length = (scaleVec xInv cG).length := by simp [scaleVec_length, hcGLen, nG]
    have hl2 : (gL ++ gR).length = (scaleVec xInv cG ++ scaleVec x cG).length := by
      simp [scaleVec_length, hcGLen, hg, nG]
    have hl3 : (gL ++ gR ++ hL).length =
        (scaleVec xInv cG ++ scaleVec x cG ++ scaleVec x cH).length := by
      simp [scaleVec_length, hcGLen, hcHLen, hg, nG, nH]
    have hl4 : (gL ++ gR ++ hL ++ hR).length =
        (scaleVec xInv cG ++ scaleVec x cG ++ scaleVec x cH ++ scaleVec xInv cH).length := by
      simp [scaleVec_length, hcGLen, hcHLen, hg, hh, nG, nH]
    dsimp only [coeffs]
    rw [msm_append _ [u] _ cU hl4, msm_append _ hR _ (scaleVec xInv cH) hl3,
        msm_append _ hL _ (scaleVec x cH) hl2, msm_append gL gR _ (scaleVec x cG) hl1,
        add_assoc (add (msm gL (scaleVec xInv cG)) (msm gR (scaleVec x cG)))]
    exact hZero
  · have hXNe := scalar_mul_eq_one_ne_zero hX
    rw [hSplit] at hc0Mem
    simp only [List.mem_append] at hc0Mem
    rcases hc0Mem with (hInG | hInH) | hInU
    · refine ⟨xInv * c0, ?_, ?_⟩
      · simp only [coeffs, List.mem_append]
        left; left; left; left
        exact List.mem_map.mpr ⟨c0, hInG, rfl⟩
      · intro hZ
        rcases (Scalar.mul_eq_zero_iff xInv c0).mp hZ with h1 | h2
        · exact hXNe.2 h1
        · exact hc0Ne h2
    · refine ⟨x * c0, ?_, ?_⟩
      · simp only [coeffs, List.mem_append]
        left; left; right
        exact List.mem_map.mpr ⟨c0, hInH, rfl⟩
      · intro hZ
        rcases (Scalar.mul_eq_zero_iff x c0).mp hZ with h1 | h2
        · exact hXNe.1 h1
        · exact hc0Ne h2
    · refine ⟨c0, ?_, hc0Ne⟩
      simp only [coeffs, List.mem_append]
      right; exact hInU

end LiftDLog

/-! ### 3. Explicit 3×3 Laurent–Vandermonde Matrix Inversion -/

section Vandermonde3

variable {q : Nat} [ValidGroupOrder q]

/-- Explicit 3×3 inverse rows `(cL, cP, cR)` for the Laurent–Vandermonde matrix
    with rows `[s_i, 1, s_i^{-1}]` (`i = 1, 2, 3`). -/
structure Vandermonde3Inv (q : Nat) [ValidGroupOrder q]
    (s1 s1Inv s2 s2Inv s3 s3Inv : Scalar q) where
  cL1 : Scalar q
  cL2 : Scalar q
  cL3 : Scalar q
  cP1 : Scalar q
  cP2 : Scalar q
  cP3 : Scalar q
  cR1 : Scalar q
  cR2 : Scalar q
  cR3 : Scalar q
  hL_s   : cL1 * s1 + cL2 * s2 + cL3 * s3 = 1
  hL_1   : cL1 + cL2 + cL3 = 0
  hL_inv : cL1 * s1Inv + cL2 * s2Inv + cL3 * s3Inv = 0
  hP_s   : cP1 * s1 + cP2 * s2 + cP3 * s3 = 0
  hP_1   : cP1 + cP2 + cP3 = 1
  hP_inv : cP1 * s1Inv + cP2 * s2Inv + cP3 * s3Inv = 0
  hR_s   : cR1 * s1 + cR2 * s2 + cR3 * s3 = 0
  hR_1   : cR1 + cR2 + cR3 = 0
  hR_inv : cR1 * s1Inv + cR2 * s2Inv + cR3 * s3Inv = 1

private theorem sum3_w_zero (a b c : Scalar q) :
    (b - c) + (c - a) + (a - b) = 0 := by
  rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg]
  rw [Scalar.add_assoc b (-c) (c + -a), ← Scalar.add_assoc (-c) c (-a),
      Scalar.add_left_neg, Scalar.zero_add,
      Scalar.add_assoc b (-a) (a + -b), ← Scalar.add_assoc (-a) a (-b),
      Scalar.add_left_neg, Scalar.zero_add, Scalar.add_right_neg]

private theorem sum3_sw_zero (s1 s2 s3 : Scalar q) :
    s1 * (s2 - s3) + s2 * (s3 - s1) + s3 * (s1 - s2) = 0 := by
  rw [Scalar.mul_sub, Scalar.mul_sub, Scalar.mul_sub]
  rw [Scalar.mul_comm s2 s1, Scalar.mul_comm s3 s1, Scalar.mul_comm s3 s2]
  rw [Scalar.add_assoc (s1 * s2 - s1 * s3), Scalar.add_comm (s2 * s3 - s1 * s2) (s1 * s3 - s2 * s3),
      ← Scalar.add_assoc]
  exact sum3_w_zero (s2 * s3) (s1 * s2) (s1 * s3)

private theorem sum3_s2w_eq_delta (s1 s2 s3 : Scalar q) :
    (s1 * s1) * (s2 - s3) + (s2 * s2) * (s3 - s1) + (s3 * s3) * (s1 - s2) =
    (s1 - s2) * (s1 - s3) * (s2 - s3) := by
  have h12 : (s1 - s2) * (s1 - s3) = s1 * s1 + (-(s1 * s3) + (-(s1 * s2) + s2 * s3)) := by
    rw [Scalar.sub_mul, Scalar.mul_sub, Scalar.mul_sub, Scalar.mul_comm s2 s1]
    rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
        Scalar.neg_add, Scalar.neg_neg, Scalar.add_assoc]
  rw [h12, Scalar.right_distrib, Scalar.right_distrib, Scalar.right_distrib,
      Scalar.add_assoc ((s1 * s1) * (s2 - s3))]
  congr 1
  rw [Scalar.mul_sub, Scalar.mul_sub, Scalar.neg_mul, Scalar.neg_mul,
      Scalar.mul_sub, Scalar.mul_sub, Scalar.mul_sub]
  have hp1 : (s1 * s3) * s2 = (s1 * s2) * s3 := by
    rw [Scalar.mul_assoc, Scalar.mul_comm s3 s2, ← Scalar.mul_assoc]
  have hp2 : (s1 * s3) * s3 = (s3 * s3) * s1 := by
    rw [Scalar.mul_assoc, Scalar.mul_comm s1 (s3 * s3)]
  have hp3 : (s1 * s2) * s2 = (s2 * s2) * s1 := by
    rw [Scalar.mul_assoc, Scalar.mul_comm s1 (s2 * s2)]
  have hp4 : (s2 * s3) * s2 = (s2 * s2) * s3 := by
    rw [Scalar.mul_comm s2 s3, Scalar.mul_assoc, Scalar.mul_comm s3 (s2 * s2)]
  have hp5 : (s2 * s3) * s3 = (s3 * s3) * s2 := by
    rw [Scalar.mul_assoc, Scalar.mul_comm s2 (s3 * s3)]
  rw [hp1, hp2, hp3, hp4, hp5]
  let A := (s2 * s2) * s3; let B := (s2 * s2) * s1
  let C := (s3 * s3) * s1; let D := (s3 * s3) * s2
  let E := (s1 * s2) * s3
  change (A - B) + (C - D) = -(E - C) + (-(B - E) + (A - D))
  rw [scalar_neg_sub E C, scalar_neg_sub B E,
      Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
      Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
      ← Scalar.add_assoc (C + -E) (E + -B) (A + -D),
      Scalar.add_assoc C (-E) (E + -B), ← Scalar.add_assoc (-E) E (-B),
      Scalar.add_left_neg, Scalar.zero_add,
      scalar_add4_swap C (-B) A (-D), Scalar.add_comm C A, scalar_add4_swap A (-B) C (-D)]

private theorem sum3_pair_w_eq_delta (s1 s2 s3 : Scalar q) :
    (s2 * s3) * (s2 - s3) + (s1 * s3) * (s3 - s1) + (s1 * s2) * (s1 - s2) =
    (s1 - s2) * (s1 - s3) * (s2 - s3) := by
  rw [← sum3_s2w_eq_delta,
      Scalar.mul_sub, Scalar.mul_sub, Scalar.mul_sub,
      Scalar.mul_sub, Scalar.mul_sub, Scalar.mul_sub]
  have h1 : (s2 * s3) * s2 = (s2 * s2) * s3 := by
    rw [Scalar.mul_comm s2 s3, Scalar.mul_assoc, Scalar.mul_comm s3 (s2 * s2)]
  have h2 : (s2 * s3) * s3 = (s3 * s3) * s2 := by
    rw [Scalar.mul_assoc, Scalar.mul_comm s2 (s3 * s3)]
  have h3 : (s1 * s3) * s3 = (s3 * s3) * s1 := by
    rw [Scalar.mul_assoc, Scalar.mul_comm s1 (s3 * s3)]
  have h4 : (s1 * s3) * s1 = (s1 * s1) * s3 := by
    rw [Scalar.mul_comm s1 s3, Scalar.mul_assoc, Scalar.mul_comm s3 (s1 * s1)]
  have h5 : (s1 * s2) * s1 = (s1 * s1) * s2 := by
    rw [Scalar.mul_comm s1 s2, Scalar.mul_assoc, Scalar.mul_comm s2 (s1 * s1)]
  have h6 : (s1 * s2) * s2 = (s2 * s2) * s1 := by
    rw [Scalar.mul_assoc, Scalar.mul_comm s1 (s2 * s2)]
  rw [h1, h2, h3, h4, h5, h6]
  let A1 := (s1 * s1) * s2; let A2 := (s1 * s1) * s3
  let B1 := (s2 * s2) * s3; let B2 := (s2 * s2) * s1
  let C1 := (s3 * s3) * s1; let C2 := (s3 * s3) * s2
  change (B1 - C2) + (C1 - A2) + (A1 - B2) = (A1 - A2) + (B1 - B2) + (C1 - C2)
  rw [scalar_sub3_group B1 C1 A1 C2 A2 B2, scalar_sub3_group A1 B1 C1 A2 B2 C2]
  congr 1
  · rw [Scalar.add_comm (B1 + C1) A1, ← Scalar.add_assoc]
  · rw [Scalar.add_comm C2 A2, Scalar.add_assoc A2 C2 B2, Scalar.add_comm C2 B2, ← Scalar.add_assoc]

private theorem cubic_root_id (t s1 s2 s3 : Scalar q) :
    (t - s1) * (t - s2) * (t - s3) =
    t * t * t - (s1 + s2 + s3) * (t * t) + (s1 * s2 + s1 * s3 + s2 * s3) * t - s1 * s2 * s3 := by
  have h1 : (t - s1) * (t - s2) = t * t - (s1 + s2) * t + s1 * s2 := by
    rw [Scalar.sub_mul, Scalar.mul_sub, Scalar.mul_sub, Scalar.right_distrib, Scalar.mul_comm t s2]
    rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
        Scalar.neg_add, Scalar.neg_add, Scalar.neg_neg,
        Scalar.add_assoc (t * t), Scalar.add_assoc (t * t),
        ← Scalar.add_assoc (-(s2 * t)) (-(s1 * t)) (s1 * s2),
        Scalar.add_comm (-(s2 * t)) (-(s1 * t))]
  rw [h1, Scalar.mul_sub, Scalar.right_distrib (t * t - (s1 + s2) * t),
      Scalar.right_distrib (t * t - (s1 + s2) * t),
      Scalar.sub_mul (t * t), Scalar.sub_mul (t * t)]
  have hm1 : (s1 + s2) * t * t = (s1 + s2) * (t * t) := Scalar.mul_assoc _ _ _
  have hm2 : (s1 + s2) * t * s3 = ((s1 + s2) * s3) * t := by
    rw [Scalar.mul_assoc, Scalar.mul_comm t s3, ← Scalar.mul_assoc]
  have hm4 : (t * t) * s3 = s3 * (t * t) := Scalar.mul_comm _ _
  rw [hm1, hm2, hm4,
      Scalar.right_distrib (s1 + s2) s3 (t * t),
      Scalar.right_distrib (s1 * s2 + s1 * s3) (s2 * s3) t,
      Scalar.right_distrib (s1 * s2) (s1 * s3) t,
      Scalar.right_distrib s1 s2 s3, Scalar.right_distrib (s1 * s3) (s2 * s3) t]
  let T3 := t * t * t
  let U1 := (s1 + s2) * (t * t); let U2 := s3 * (t * t)
  let V1 := (s1 * s2) * t; let V2 := (s1 * s3) * t; let V3 := (s2 * s3) * t
  let P := s1 * s2 * s3
  change (T3 - U1 + V1) - (U2 - (V2 + V3) + P) = T3 - (U1 + U2) + ((V1 + V2) + V3) - P
  simp only [Scalar.sub_eq_add_neg, Scalar.neg_add, Scalar.neg_neg]
  rw [← Scalar.add_assoc (T3 + -U1 + V1) (-U2 + (V2 + V3)) (-P)]
  congr 1
  rw [Scalar.add_assoc (T3 + -U1) V1 (-U2 + (V2 + V3)),
      Scalar.add_comm V1 (-U2 + (V2 + V3)),
      Scalar.add_assoc (-U2) (V2 + V3) V1,
      Scalar.add_comm (V2 + V3) V1, ← Scalar.add_assoc V1 V2 V3,
      ← Scalar.add_assoc (T3 + -U1) (-U2) (V1 + V2 + V3),
      Scalar.add_assoc T3 (-U1) (-U2)]

private theorem sum3_s3w_eq_sum_delta (s1 s2 s3 : Scalar q) :
    (s1 * s1 * s1) * (s2 - s3) + (s2 * s2 * s2) * (s3 - s1) + (s3 * s3 * s3) * (s1 - s2) =
    (s1 + s2 + s3) * ((s1 - s2) * (s1 - s3) * (s2 - s3)) := by
  let S := s1 + s2 + s3
  let E := s1 * s2 + s1 * s3 + s2 * s3
  let P := s1 * s2 * s3
  have hCubeEq : ∀ t : Scalar q, (t - s1) * (t - s2) * (t - s3) = 0 →
      t * t * t = S * (t * t) - E * t + P := by
    intro t hz
    rw [cubic_root_id t s1 s2 s3] at hz
    have h1 : t * t * t - S * (t * t) + E * t = P := Scalar.sub_eq_zero hz
    have h3 := congrArg (· + (S * (t * t) - E * t)) h1
    have hL : (t * t * t - S * (t * t) + E * t) + (S * (t * t) - E * t) = t * t * t := by
      rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
          Scalar.add_assoc (t * t * t + -(S * (t * t))) (E * t),
          Scalar.add_comm (E * t) (S * (t * t) + -(E * t)),
          Scalar.add_assoc (S * (t * t)) (-(E * t)) (E * t),
          Scalar.add_left_neg, Scalar.add_zero,
          Scalar.add_assoc (t * t * t), Scalar.add_left_neg, Scalar.add_zero]
    rw [hL, Scalar.add_comm P] at h3
    exact h3
  have hTerm : ∀ t w : Scalar q, (t - s1) * (t - s2) * (t - s3) = 0 →
      (t * t * t) * w = S * ((t * t) * w) - E * (t * w) + P * w := by
    intro t w hz
    rw [hCubeEq t hz, Scalar.right_distrib (S * (t * t) - E * t) P w,
        Scalar.sub_mul, Scalar.mul_assoc S, Scalar.mul_assoc E]
  have ht1 := hTerm s1 (s2 - s3) (by rw [Scalar.sub_self, Scalar.zero_mul, Scalar.zero_mul])
  have ht2 := hTerm s2 (s3 - s1) (by rw [Scalar.sub_self, Scalar.mul_zero, Scalar.zero_mul])
  have ht3 := hTerm s3 (s1 - s2) (by rw [Scalar.sub_self, Scalar.mul_zero])
  rw [ht1, ht2, ht3]
  let A1 := S * ((s1 * s1) * (s2 - s3)); let A2 := S * ((s2 * s2) * (s3 - s1)); let A3 := S * ((s3 * s3) * (s1 - s2))
  let B1 := E * (s1 * (s2 - s3)); let B2 := E * (s2 * (s3 - s1)); let B3 := E * (s3 * (s1 - s2))
  let C1 := P * (s2 - s3); let C2 := P * (s3 - s1); let C3 := P * (s1 - s2)
  have hGroup : (A1 - B1 + C1) + (A2 - B2 + C2) + (A3 - B3 + C3) =
      (A1 + A2 + A3) - (B1 + B2 + B3) + (C1 + C2 + C3) := by
    rw [scalar_add4_swap (A1 - B1) C1 (A2 - B2) C2,
        scalar_add4_swap ((A1 - B1) + (A2 - B2)) (C1 + C2) (A3 - B3) C3,
        scalar_sub3_group A1 A2 A3 B1 B2 B3]
  change (A1 - B1 + C1) + (A2 - B2 + C2) + (A3 - B3 + C3) =
    S * ((s1 - s2) * (s1 - s3) * (s2 - s3))
  rw [hGroup]
  have hA : A1 + A2 + A3 = S * ((s1 - s2) * (s1 - s3) * (s2 - s3)) := by
    dsimp only [A1, A2, A3]
    rw [← Scalar.left_distrib, ← Scalar.left_distrib, sum3_s2w_eq_delta]
  have hB : B1 + B2 + B3 = 0 := by
    dsimp only [B1, B2, B3]
    rw [← Scalar.left_distrib, ← Scalar.left_distrib, sum3_sw_zero, Scalar.mul_zero]
  have hC : C1 + C2 + C3 = 0 := by
    dsimp only [C1, C2, C3]
    rw [← Scalar.left_distrib, ← Scalar.left_distrib, sum3_w_zero, Scalar.mul_zero]
  rw [hA, hB, hC, Scalar.sub_eq_add_neg, scalar_neg_zero, Scalar.add_zero, Scalar.add_zero]

private theorem mul3_pair_cancel (a1 a2 a3 b1 b2 b3 : Scalar q)
    (h1 : a1 * b1 = 1) (h2 : a2 * b2 = 1) (h3 : a3 * b3 = 1) :
    (a1 * a2 * a3) * (b1 * b2 * b3) = 1 := by
  have hPair : ∀ x y u v : Scalar q, (x * y) * (u * v) = (x * u) * (y * v) := by
    intro x y u v
    rw [Scalar.mul_assoc x y (u * v), ← Scalar.mul_assoc y u v, Scalar.mul_comm y u,
        Scalar.mul_assoc u y v, ← Scalar.mul_assoc x u (y * v)]
  rw [hPair (a1 * a2) a3 (b1 * b2) b3, hPair a1 a2 b1 b2, h1, h2, h3, Scalar.one_mul, Scalar.one_mul]

/--
  **Theorem (Explicit 3×3 Laurent–Vandermonde Inversion):**
  Given three challenge squares `(s1, s2, s3)` with inverses `(s1Inv, s2Inv, s3Inv)`
  and pairwise difference inverses `d12 = (s1 - s2)^{-1}`, `d13 = (s1 - s3)^{-1}`,
  `d23 = (s2 - s3)^{-1}`, constructs an explicit `Vandermonde3Inv` satisfying all
  9 orthogonality equations.
-/
theorem vandermonde3_inv_exists
    (s1 s1Inv s2 s2Inv s3 s3Inv d12 d13 d23 : Scalar q)
    (hs1 : s1 * s1Inv = 1) (hs2 : s2 * s2Inv = 1) (hs3 : s3 * s3Inv = 1)
    (hd12 : (s1 - s2) * d12 = 1) (hd13 : (s1 - s3) * d13 = 1) (hd23 : (s2 - s3) * d23 = 1) :
    Nonempty (Vandermonde3Inv q s1 s1Inv s2 s2Inv s3 s3Inv) := by
  let delta : Scalar q := (s1 - s2) * (s1 - s3) * (s2 - s3)
  let deltaInv : Scalar q := d12 * d13 * d23
  have hDelta : delta * deltaInv = 1 := mul3_pair_cancel _ _ _ _ _ _ hd12 hd13 hd23
  have hDeltaL : deltaInv * delta = 1 := by rw [Scalar.mul_comm, hDelta]
  let w1 := s2 - s3; let w2 := s3 - s1; let w3 := s1 - s2
  let S := s1 + s2 + s3; let P3 := s1 * s2 * s3
  refine ⟨{
    cL1 := deltaInv * (s1 * w1)
    cL2 := deltaInv * (s2 * w2)
    cL3 := deltaInv * (s3 * w3)
    cP1 := deltaInv * (s1 * (s1 - S) * w1)
    cP2 := deltaInv * (s2 * (s2 - S) * w2)
    cP3 := deltaInv * (s3 * (s3 - S) * w3)
    cR1 := deltaInv * (P3 * w1)
    cR2 := deltaInv * (P3 * w2)
    cR3 := deltaInv * (P3 * w3)
    hL_s := by
      have hm : ∀ a b : Scalar q, deltaInv * (a * b) * a = deltaInv * ((a * a) * b) := by
        intro a b
        rw [Scalar.mul_assoc, Scalar.mul_comm (a * b) a, ← Scalar.mul_assoc a a b]
      rw [hm s1 w1, hm s2 w2, hm s3 w3, ← Scalar.left_distrib, ← Scalar.left_distrib,
          sum3_s2w_eq_delta, hDeltaL]
    hL_1 := by
      rw [← Scalar.left_distrib, ← Scalar.left_distrib, sum3_sw_zero, Scalar.mul_zero]
    hL_inv := by
      have hm : ∀ a aInv b : Scalar q, a * aInv = 1 →
          deltaInv * (a * b) * aInv = deltaInv * b := by
        intro a aInv b h
        rw [Scalar.mul_assoc, Scalar.mul_comm a b, Scalar.mul_assoc b a aInv, h, Scalar.mul_one]
      rw [hm s1 s1Inv w1 hs1, hm s2 s2Inv w2 hs2, hm s3 s3Inv w3 hs3,
          ← Scalar.left_distrib, ← Scalar.left_distrib, sum3_w_zero, Scalar.mul_zero]
    hP_s := by
      have hm : ∀ a b : Scalar q,
          deltaInv * (a * (a - S) * b) * a =
          deltaInv * ((a * a * a) * b - S * ((a * a) * b)) := by
        intro a b
        rw [Scalar.mul_assoc]
        congr 1
        rw [Scalar.mul_sub, Scalar.sub_mul, Scalar.sub_mul]
        congr 1
        · rw [Scalar.mul_comm ((a * a) * b) a, ← Scalar.mul_assoc, Scalar.mul_comm a (a * a)]
        · rw [Scalar.mul_assoc (a * S) b a, Scalar.mul_comm b a, ← Scalar.mul_assoc (a * S) a b,
              Scalar.mul_comm a S, Scalar.mul_assoc S a a, Scalar.mul_assoc S (a * a) b]
      rw [hm s1 w1, hm s2 w2, hm s3 w3, ← Scalar.left_distrib, ← Scalar.left_distrib,
          scalar_sub3_group, sum3_s3w_eq_sum_delta]
      have hB : S * ((s1 * s1) * w1) + S * ((s2 * s2) * w2) + S * ((s3 * s3) * w3) = S * delta := by
        rw [← Scalar.left_distrib, ← Scalar.left_distrib, sum3_s2w_eq_delta]
      rw [hB, Scalar.sub_self, Scalar.mul_zero]
    hP_1 := by
      have hm : ∀ a b : Scalar q, a * (a - S) * b = (a * a) * b - S * (a * b) := by
        intro a b
        rw [Scalar.mul_sub, Scalar.sub_mul, Scalar.mul_comm a S, Scalar.mul_assoc S a b]
      rw [hm s1 w1, hm s2 w2, hm s3 w3, ← Scalar.left_distrib, ← Scalar.left_distrib,
          scalar_sub3_group, sum3_s2w_eq_delta]
      have hB : S * (s1 * w1) + S * (s2 * w2) + S * (s3 * w3) = 0 := by
        rw [← Scalar.left_distrib, ← Scalar.left_distrib, sum3_sw_zero, Scalar.mul_zero]
      rw [hB, Scalar.sub_eq_add_neg, scalar_neg_zero, Scalar.add_zero, hDeltaL]
    hP_inv := by
      have hm : ∀ a aInv b : Scalar q, a * aInv = 1 →
          deltaInv * (a * (a - S) * b) * aInv = deltaInv * (a * b - S * b) := by
        intro a aInv b h
        rw [Scalar.mul_assoc]
        congr 1
        rw [Scalar.mul_assoc a (a - S) b, Scalar.mul_comm a ((a - S) * b),
            Scalar.mul_assoc ((a - S) * b) a aInv, h, Scalar.mul_one, Scalar.sub_mul]
      rw [hm s1 s1Inv w1 hs1, hm s2 s2Inv w2 hs2, hm s3 s3Inv w3 hs3,
          ← Scalar.left_distrib, ← Scalar.left_distrib, scalar_sub3_group, sum3_sw_zero]
      have hB : S * w1 + S * w2 + S * w3 = 0 := by
        rw [← Scalar.left_distrib, ← Scalar.left_distrib, sum3_w_zero, Scalar.mul_zero]
      rw [hB, Scalar.sub_self, Scalar.mul_zero]
    hR_s := by
      have hm : ∀ a b : Scalar q, deltaInv * (P3 * b) * a = (deltaInv * P3) * (a * b) := by
        intro a b
        rw [← Scalar.mul_assoc deltaInv P3 b, Scalar.mul_assoc (deltaInv * P3) b a, Scalar.mul_comm b a]
      rw [hm s1 w1, hm s2 w2, hm s3 w3, ← Scalar.left_distrib, ← Scalar.left_distrib,
          sum3_sw_zero, Scalar.mul_zero]
    hR_1 := by
      have hm : ∀ b : Scalar q, deltaInv * (P3 * b) = (deltaInv * P3) * b := fun b =>
        (Scalar.mul_assoc deltaInv P3 b).symm
      rw [hm w1, hm w2, hm w3, ← Scalar.left_distrib, ← Scalar.left_distrib,
          sum3_w_zero, Scalar.mul_zero]
    hR_inv := by
      have h1 : deltaInv * (P3 * w1) * s1Inv = deltaInv * ((s2 * s3) * w1) := by
        dsimp only [P3]
        rw [Scalar.mul_assoc deltaInv]
        congr 1
        rw [Scalar.mul_assoc s1 s2 s3, Scalar.mul_assoc s1 (s2 * s3) w1,
            Scalar.mul_comm s1 ((s2 * s3) * w1), Scalar.mul_assoc ((s2 * s3) * w1) s1 s1Inv,
            hs1, Scalar.mul_one]
      have h2 : deltaInv * (P3 * w2) * s2Inv = deltaInv * ((s1 * s3) * w2) := by
        dsimp only [P3]
        rw [Scalar.mul_assoc deltaInv]
        congr 1
        rw [Scalar.mul_comm s1 s2, Scalar.mul_assoc s2 s1 s3, Scalar.mul_assoc s2 (s1 * s3) w2,
            Scalar.mul_comm s2 ((s1 * s3) * w2), Scalar.mul_assoc ((s1 * s3) * w2) s2 s2Inv,
            hs2, Scalar.mul_one]
      have h3 : deltaInv * (P3 * w3) * s3Inv = deltaInv * ((s1 * s2) * w3) := by
        dsimp only [P3]
        rw [Scalar.mul_assoc deltaInv]
        congr 1
        rw [Scalar.mul_comm (s1 * s2) s3, Scalar.mul_assoc s3 (s1 * s2) w3,
            Scalar.mul_comm s3 ((s1 * s2) * w3), Scalar.mul_assoc ((s1 * s2) * w3) s3 s3Inv,
            hs3, Scalar.mul_one]
      rw [h1, h2, h3, ← Scalar.left_distrib, ← Scalar.left_distrib,
          sum3_pair_w_eq_delta, hDeltaL]
  }⟩

/-- Linear combination of three folded commitments `W_i = s_i * L + P + s_i^{-1} * R`
    weighted by any row `(c1, c2, c3)` separates cleanly into `(L, P, R)`. -/
theorem linear_comb_3_folded {G : Type} [PrimeGroup G q]
    (L P R : G) (s1 s1Inv s2 s2Inv s3 s3Inv c1 c2 c3 : Scalar q) :
    let W1 := add (add (smul s1 L) P) (smul s1Inv R)
    let W2 := add (add (smul s2 L) P) (smul s2Inv R)
    let W3 := add (add (smul s3 L) P) (smul s3Inv R)
    add (add (smul c1 W1) (smul c2 W2)) (smul c3 W3) =
    add (add (smul (c1 * s1 + c2 * s2 + c3 * s3) L) (smul (c1 + c2 + c3) P))
        (smul (c1 * s1Inv + c2 * s2Inv + c3 * s3Inv) R) := by
  dsimp only
  simp only [smul_add_point, ← smul_mul]
  have hAdd3 : ∀ a1 b1 c1 a2 b2 c2 : G,
      add (add (add a1 b1) c1) (add (add a2 b2) c2) =
      add (add (add a1 a2) (add b1 b2)) (add c1 c2) := by
    intro a1 b1 c1 a2 b2 c2
    rw [add4_pt_swap (add a1 b1) c1 (add a2 b2) c2, add4_pt_swap a1 b1 a2 b2]
  rw [hAdd3 (smul (c1 * s1) L) (smul c1 P) (smul (c1 * s1Inv) R)
            (smul (c2 * s2) L) (smul c2 P) (smul (c2 * s2Inv) R), hAdd3]
  rw [← smul_add_scalar, ← smul_add_scalar, ← smul_add_scalar,
      ← smul_add_scalar, ← smul_add_scalar, ← smul_add_scalar]

end Vandermonde3

/-! ### 4. Exact 1-Step 4-Branch IPA Tree-Extraction Dichotomy -/

section StepExtraction

variable {q : Nat} [PrimeOrder q] {G : Type} [PrimeGroup G q]

/-- Single accepting IPA branch `(x, xInv, a, b)` for folded commitment `x^2 * L + P + x^{-2} * R`. -/
structure IpaBranch (q : Nat) [ValidGroupOrder q] {G : Type} [PrimeGroup G q]
    (gL gR hL hR : List G) (P L R u : G) where
  x : Scalar q
  xInv : Scalar q
  a : List (Scalar q)
  b : List (Scalar q)
  hxInv : x * xInv = 1
  haLen : a.length = gL.length
  hbLen : b.length = hL.length
  hCommit :
    add (add (smul (x * x) L) P) (smul (xInv * xInv) R) =
    ipaCommit (foldGen x xInv gL gR) (foldGen xInv x hL hR) u a b

/-- Reusable per-coordinate degree-3 polynomial identity for a single branch:
    if `s * uL + uP + sInv * uR = xInv * v` and `s * wL + wP + sInv * wR = x * v`,
    then `uL * s^3 + (uP - wL) * s^2 + (uR - wP) * s + (-wR) = 0`. -/
private theorem branch_deg3_scalar
    (x xInv v uL uP uR wL wP wR : Scalar q) (hx : x * xInv = 1)
    (h1 : (x * x) * uL + uP + (xInv * xInv) * uR = xInv * v)
    (h2 : (x * x) * wL + wP + (xInv * xInv) * wR = x * v) :
    let s := x * x
    uL * (s * s * s) + (uP - wL) * (s * s) + (uR - wP) * s + (-wR) = 0 := by
  let s := x * x
  let sInv := xInv * xInv
  have hsInv : s * sInv = 1 := scalar_sq_inv hx
  have hLink : s * (s * (xInv * v)) = s * (x * v) := by
    congr 1
    dsimp only [s]
    rw [← Scalar.mul_assoc (x * x) xInv v, Scalar.mul_assoc x x xInv, hx, Scalar.mul_one]
  have hSub0 :
      s * (s * (s * uL + uP + sInv * uR)) - s * (s * wL + wP + sInv * wR) = 0 := by
    rw [h1, h2, hLink, Scalar.sub_self]
  have hExpL : s * (s * (s * uL + uP + sInv * uR)) = uL * (s * s * s) + uP * (s * s) + uR * s := by
    simp only [Scalar.left_distrib]
    congr 1
    · congr 1
      · rw [← Scalar.mul_assoc, ← Scalar.mul_assoc, Scalar.mul_comm (s * s * s)]
      · rw [← Scalar.mul_assoc, Scalar.mul_comm (s * s)]
    · rw [← Scalar.mul_assoc s sInv, hsInv, Scalar.one_mul, Scalar.mul_comm]
  have hExpR : s * (s * wL + wP + sInv * wR) = wL * (s * s) + wP * s + wR := by
    simp only [Scalar.left_distrib]
    congr 1
    · congr 1
      · rw [← Scalar.mul_assoc, Scalar.mul_comm (s * s)]
      · rw [Scalar.mul_comm]
    · rw [← Scalar.mul_assoc s sInv, hsInv, Scalar.one_mul]
  rw [hExpL, hExpR] at hSub0
  dsimp only
  change uL * (s * s * s) + (uP - wL) * (s * s) + (uR - wP) * s + (-wR) = 0
  rw [Scalar.sub_mul, Scalar.sub_mul]
  let X3 := uL * (s * s * s); let X2 := uP * (s * s); let X1 := uR * s
  let Y2 := wL * (s * s); let Y1 := wP * s
  change X3 + (X2 - Y2) + (X1 - Y1) + (-wR) = 0
  have hRearr : X3 + (X2 - Y2) + (X1 - Y1) + (-wR) = (X3 + X2 + X1) - (Y2 + Y1 + wR) := by
    rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
        Scalar.neg_add, Scalar.neg_add,
        ← Scalar.add_assoc X3 X2 (-Y2),
        scalar_add4_swap (X3 + X2) (-Y2) X1 (-Y1),
        Scalar.add_assoc (X3 + X2 + X1) ((-Y2) + (-Y1)) (-wR)]
  rwa [hRearr]

/-- Extract coordinate equality from `comb3 (x*x) 1 (xInv*xInv) vL vP vR = scaleVec sc a`. -/
private theorem comb3_eq_scaleVec_coord
    (s sInv sc : Scalar q) (vL vP vR a : List (Scalar q))
    (h1 : vL.length = vP.length) (h2 : vP.length = vR.length) (h3 : vL.length = a.length)
    (hEq : comb3 s 1 sInv vL vP vR = scaleVec sc a)
    (i : Nat) (hi : i < vL.length) :
    s * vL[i] + vP[i]'(h1 ▸ hi) + sInv * vR[i]'(h2 ▸ h1 ▸ hi) = sc * a[i]'(h3 ▸ hi) := by
  have hIdx := congrArg (fun xs => xs[i]?) hEq
  have hiL : i < (comb3 s 1 sInv vL vP vR).length := by rw [comb3_length _ _ _ _ _ _ h1 h2]; exact hi
  have hiR : i < (scaleVec sc a).length := by rw [scaleVec_length]; exact h3 ▸ hi
  rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiR] at hIdx
  injection hIdx with hV
  rw [getElem_comb3 s 1 sInv vL vP vR h1 h2 i hi, Scalar.one_mul,
      getElem_scaleVec sc a i (h3 ▸ hi)] at hV
  exact hV

/-- Given 4 branches matching `comb3` on both halves `(v1, v2)`, prove `v1L = 0`, `v1R = v2P`,
    and recover the exact folded vector `a = x * v1P + xInv * v2P` for each branch. -/
private theorem extract_folded_vec_4branch
    (x1 x1Inv x2 x2Inv x3 x3Inv x4 x4Inv : Scalar q)
    (hx1 : x1 * x1Inv = 1) (hx2 : x2 * x2Inv = 1) (hx3 : x3 * x3Inv = 1) (hx4 : x4 * x4Inv = 1)
    (h12 : x1 * x1 ≠ x2 * x2) (h13 : x1 * x1 ≠ x3 * x3) (h14 : x1 * x1 ≠ x4 * x4)
    (h23 : x2 * x2 ≠ x3 * x3) (h24 : x2 * x2 ≠ x4 * x4) (h34 : x3 * x3 ≠ x4 * x4)
    (uL uP uR wL wP wR a1 a2 a3 a4 : List (Scalar q)) (n : Nat)
    (huL : uL.length = n) (huP : uP.length = n) (huR : uR.length = n)
    (hwL : wL.length = n) (hwP : wP.length = n) (hwR : wR.length = n)
    (ha1 : a1.length = n) (ha2 : a2.length = n) (ha3 : a3.length = n) (ha4 : a4.length = n)
    (h1u : comb3 (x1 * x1) 1 (x1Inv * x1Inv) uL uP uR = scaleVec x1Inv a1)
    (h1w : comb3 (x1 * x1) 1 (x1Inv * x1Inv) wL wP wR = scaleVec x1 a1)
    (h2u : comb3 (x2 * x2) 1 (x2Inv * x2Inv) uL uP uR = scaleVec x2Inv a2)
    (h2w : comb3 (x2 * x2) 1 (x2Inv * x2Inv) wL wP wR = scaleVec x2 a2)
    (h3u : comb3 (x3 * x3) 1 (x3Inv * x3Inv) uL uP uR = scaleVec x3Inv a3)
    (h3w : comb3 (x3 * x3) 1 (x3Inv * x3Inv) wL wP wR = scaleVec x3 a3)
    (h4u : comb3 (x4 * x4) 1 (x4Inv * x4Inv) uL uP uR = scaleVec x4Inv a4)
    (h4w : comb3 (x4 * x4) 1 (x4Inv * x4Inv) wL wP wR = scaleVec x4 a4) :
    a1 = foldScalar x1 x1Inv uP wP ∧
    a2 = foldScalar x2 x2Inv uP wP ∧
    a3 = foldScalar x3 x3Inv uP wP := by
  have hCoeff : ∀ (i : Nat) (hi : i < n),
      uL[i]'(huL ▸ hi) = 0 ∧ uR[i]'(huR ▸ hi) = wP[i]'(hwP ▸ hi) := by
    intro i hi
    have hr1 := branch_deg3_scalar x1 x1Inv (a1[i]'(ha1 ▸ hi))
      (uL[i]'(huL ▸ hi)) (uP[i]'(huP ▸ hi)) (uR[i]'(huR ▸ hi))
      (wL[i]'(hwL ▸ hi)) (wP[i]'(hwP ▸ hi)) (wR[i]'(hwR ▸ hi)) hx1
      (comb3_eq_scaleVec_coord _ _ _ uL uP uR a1 (huL.trans huP.symm) (huP.trans huR.symm) (huL.trans ha1.symm) h1u i (huL ▸ hi))
      (comb3_eq_scaleVec_coord _ _ _ wL wP wR a1 (hwL.trans hwP.symm) (hwP.trans hwR.symm) (hwL.trans ha1.symm) h1w i (hwL ▸ hi))
    have hr2 := branch_deg3_scalar x2 x2Inv (a2[i]'(ha2 ▸ hi))
      (uL[i]'(huL ▸ hi)) (uP[i]'(huP ▸ hi)) (uR[i]'(huR ▸ hi))
      (wL[i]'(hwL ▸ hi)) (wP[i]'(hwP ▸ hi)) (wR[i]'(hwR ▸ hi)) hx2
      (comb3_eq_scaleVec_coord _ _ _ uL uP uR a2 (huL.trans huP.symm) (huP.trans huR.symm) (huL.trans ha2.symm) h2u i (huL ▸ hi))
      (comb3_eq_scaleVec_coord _ _ _ wL wP wR a2 (hwL.trans hwP.symm) (hwP.trans hwR.symm) (hwL.trans ha2.symm) h2w i (hwL ▸ hi))
    have hr3 := branch_deg3_scalar x3 x3Inv (a3[i]'(ha3 ▸ hi))
      (uL[i]'(huL ▸ hi)) (uP[i]'(huP ▸ hi)) (uR[i]'(huR ▸ hi))
      (wL[i]'(hwL ▸ hi)) (wP[i]'(hwP ▸ hi)) (wR[i]'(hwR ▸ hi)) hx3
      (comb3_eq_scaleVec_coord _ _ _ uL uP uR a3 (huL.trans huP.symm) (huP.trans huR.symm) (huL.trans ha3.symm) h3u i (huL ▸ hi))
      (comb3_eq_scaleVec_coord _ _ _ wL wP wR a3 (hwL.trans hwP.symm) (hwP.trans hwR.symm) (hwL.trans ha3.symm) h3w i (hwL ▸ hi))
    have hr4 := branch_deg3_scalar x4 x4Inv (a4[i]'(ha4 ▸ hi))
      (uL[i]'(huL ▸ hi)) (uP[i]'(huP ▸ hi)) (uR[i]'(huR ▸ hi))
      (wL[i]'(hwL ▸ hi)) (wP[i]'(hwP ▸ hi)) (wR[i]'(hwR ▸ hi)) hx4
      (comb3_eq_scaleVec_coord _ _ _ uL uP uR a4 (huL.trans huP.symm) (huP.trans huR.symm) (huL.trans ha4.symm) h4u i (huL ▸ hi))
      (comb3_eq_scaleVec_coord _ _ _ wL wP wR a4 (hwL.trans hwP.symm) (hwP.trans hwR.symm) (hwL.trans ha4.symm) h4w i (hwL ▸ hi))
    rcases deg3_four_roots_zero _ _ _ _ _ _ _ _ h12 h13 h14 h23 h24 h34 hr1 hr2 hr3 hr4 with ⟨hA, _, hC, _⟩
    exact ⟨hA, Scalar.sub_eq_zero hC⟩
  have hMkFold : ∀ (x xInv : Scalar q) (a : List (Scalar q)),
      x * xInv = 1 → a.length = n →
      comb3 (x * x) 1 (xInv * xInv) uL uP uR = scaleVec xInv a →
      a = foldScalar x xInv uP wP := by
    intro x xInv a hx ha hEq
    have hFLen : (foldScalar x xInv uP wP).length = n := by
      rw [foldScalar_length _ _ _ _ (huP.trans hwP.symm), huP]
    apply List.ext_getElem (ha.trans hFLen.symm)
    intro i h1 _
    have hi : i < n := ha ▸ h1
    rcases hCoeff i hi with ⟨hcL, hcR⟩
    have hV := comb3_eq_scaleVec_coord (x * x) (xInv * xInv) xInv uL uP uR a
      (huL.trans huP.symm) (huP.trans huR.symm) (huL.trans ha.symm) hEq i (huL ▸ hi)
    rw [hcL, hcR, Scalar.mul_zero, Scalar.zero_add] at hV
    have hMul := congrArg (fun z => x * z) hV
    rw [← Scalar.mul_assoc x xInv, hx, Scalar.one_mul,
        Scalar.left_distrib, ← Scalar.mul_assoc x (xInv * xInv),
        ← Scalar.mul_assoc x xInv xInv, hx, Scalar.one_mul] at hMul
    have hSLen : (scaleVec x uP).length = (scaleVec xInv wP).length := by
      rw [scaleVec_length, scaleVec_length, huP, hwP]
    have hGetFold : (foldScalar x xInv uP wP)[i]'(by rw [hFLen]; exact hi) =
        x * uP[i]'(huP ▸ hi) + xInv * wP[i]'(hwP ▸ hi) := by
      change (addVec (scaleVec x uP) (scaleVec xInv wP))[i]'(by rw [addVec_length _ _ hSLen, scaleVec_length, huP]; exact hi) = _
      rw [getElem_addVec _ _ hSLen i (by rw [scaleVec_length, huP]; exact hi),
          getElem_scaleVec x uP i (huP ▸ hi), getElem_scaleVec xInv wP i (hwP ▸ hi)]
    rw [hGetFold]
    exact hMul.symm
  exact ⟨hMkFold x1 x1Inv a1 hx1 ha1 h1u,
         hMkFold x2 x2Inv a2 hx2 ha2 h2u,
         hMkFold x3 x3Inv a3 hx3 ha3 h3u⟩

private theorem branch_deg2_u
    (x xInv uL uP uR vL vP vR : Scalar q) (hx : x * xInv = 1)
    (hEq : (x * x) * uL + uP + (xInv * xInv) * uR = (x * x) * vL + vP + (xInv * xInv) * vR) :
    let s := x * x
    (uL - vL) * (s * s) + (uP - vP) * s + (uR - vR) = 0 := by
  let s := x * x
  let sInv := xInv * xInv
  have hsInv : s * sInv = 1 := scalar_sq_inv hx
  have hSub0 : s * (s * uL + uP + sInv * uR) - s * (s * vL + vP + sInv * vR) = 0 := by
    rw [hEq, Scalar.sub_self]
  have hExp : ∀ cL cP cR : Scalar q, s * (s * cL + cP + sInv * cR) = cL * (s * s) + cP * s + cR := by
    intro cL cP cR
    simp only [Scalar.left_distrib]
    congr 1
    · congr 1
      · rw [← Scalar.mul_assoc, Scalar.mul_comm (s * s)]
      · rw [Scalar.mul_comm]
    · rw [← Scalar.mul_assoc, hsInv, Scalar.one_mul]
  rw [hExp uL uP uR, hExp vL vP vR] at hSub0
  dsimp only
  change (uL - vL) * (s * s) + (uP - vP) * s + (uR - vR) = 0
  rw [Scalar.sub_mul, Scalar.sub_mul, scalar_sub3_group]
  exact hSub0

private theorem comb3_5blocks
    (c1 c2 c3 : Scalar q)
    (a1 a2 a3 b1 b2 b3 d1 d2 d3 e1 e2 e3 : List (Scalar q))
    (u1 u2 u3 : Scalar q) (n : Nat)
    (ha1 : a1.length = n) (ha2 : a2.length = n) (ha3 : a3.length = n)
    (hb1 : b1.length = n) (hb2 : b2.length = n) (hb3 : b3.length = n)
    (hd1 : d1.length = n) (hd2 : d2.length = n) (hd3 : d3.length = n)
    (he1 : e1.length = n) (he2 : e2.length = n) (he3 : e3.length = n) :
    comb3 c1 c2 c3
      (a1 ++ b1 ++ d1 ++ e1 ++ [u1])
      (a2 ++ b2 ++ d2 ++ e2 ++ [u2])
      (a3 ++ b3 ++ d3 ++ e3 ++ [u3]) =
    comb3 c1 c2 c3 a1 a2 a3 ++
    comb3 c1 c2 c3 b1 b2 b3 ++
    comb3 c1 c2 c3 d1 d2 d3 ++
    comb3 c1 c2 c3 e1 e2 e3 ++
    [c1 * u1 + c2 * u2 + c3 * u3] := by
  rw [comb3_append _ _ _ _ [u1] _ [u2] _ [u3]
        (by simp [ha1, ha2, hb1, hb2, hd1, hd2, he1, he2])
        (by simp [ha2, ha3, hb2, hb3, hd2, hd3, he2, he3])]
  rw [comb3_append _ _ _ _ e1 _ e2 _ e3
        (by simp [ha1, ha2, hb1, hb2, hd1, hd2])
        (by simp [ha2, ha3, hb2, hb3, hd2, hd3])]
  rw [comb3_append _ _ _ _ d1 _ d2 _ d3
        (by simp [ha1, ha2, hb1, hb2])
        (by simp [ha2, ha3, hb2, hb3])]
  rw [comb3_append _ _ _ a1 b1 a2 b2 a3 b3
        (ha1.trans ha2.symm) (ha2.trans ha3.symm)]
  rw [comb3_singleton]

private theorem foldScalar_comm_pair (x xInv : Scalar q) (l r : List (Scalar q))
    (h : l.length = r.length) :
    foldScalar x xInv l r = foldScalar xInv x r l := by
  unfold foldScalar
  have hS : (scaleVec x l).length = (scaleVec xInv r).length := by
    rw [scaleVec_length, scaleVec_length, h]
  apply List.ext_getElem (by rw [addVec_length _ _ hS, addVec_length _ _ hS.symm, scaleVec_length, scaleVec_length, h])
  intro i h1 _
  have hi : i < l.length := by rw [addVec_length _ _ hS, scaleVec_length] at h1; exact h1
  rw [getElem_addVec _ _ hS i (by rw [scaleVec_length]; exact hi),
      getElem_addVec _ _ hS.symm i (by rw [scaleVec_length]; exact h ▸ hi),
      getElem_scaleVec x l i hi, getElem_scaleVec xInv r i (h ▸ hi), Scalar.add_comm]

/--
  **Theorem (Exact 1-Step 4-Branch IPA Tree-Extraction Dichotomy):**
  Given equal-length generator halves `(gL, gR, hL, hR)` of length `n`, commitment points
  `(P, L, R, u)`, 4 accepting folded branches `(br1, br2, br3, br4)` with pairwise-distinct
  challenge squares `x_i^2`, and a `Vandermonde3Inv` for the first 3 branches:
    EITHER there exist unfolded witnesses `(aFull, bFull)` of length `2 * n` satisfying
      `ipaCommit (gL ++ gR) (hL ++ hR) u aFull bFull = P`,
    OR there exists an explicit `NonTrivialDLogRel (gL ++ gR ++ hL ++ hR ++ [u]) coeffs`!
-/
theorem ipa_step_extract_or_dlog
    (gL gR hL hR : List G) (P L R u : G)
    (hg : gL.length = gR.length) (hh : hL.length = hR.length) (hgh : gL.length = hL.length)
    (br1 br2 br3 br4 : IpaBranch q gL gR hL hR P L R u)
    (h12 : br1.x * br1.x ≠ br2.x * br2.x)
    (h13 : br1.x * br1.x ≠ br3.x * br3.x)
    (h14 : br1.x * br1.x ≠ br4.x * br4.x)
    (h23 : br2.x * br2.x ≠ br3.x * br3.x)
    (h24 : br2.x * br2.x ≠ br4.x * br4.x)
    (h34 : br3.x * br3.x ≠ br4.x * br4.x)
    (vInv : Vandermonde3Inv q
      (br1.x * br1.x) (br1.xInv * br1.xInv)
      (br2.x * br2.x) (br2.xInv * br2.xInv)
      (br3.x * br3.x) (br3.xInv * br3.xInv)) :
    (∃ aFull bFull : List (Scalar q),
      aFull.length = (gL ++ gR).length ∧
      bFull.length = (hL ++ hR).length ∧
      ipaCommit (gL ++ gR) (hL ++ hR) u aFull bFull = P) ∨
    (∃ coeffs : List (Scalar q), NonTrivialDLogRel (gL ++ gR ++ hL ++ hR ++ [u]) coeffs) := by
  let B : List G := gL ++ gR ++ hL ++ hR ++ [u]
  let n : Nat := gL.length
  let mkVec (br : IpaBranch q gL gR hL hR P L R u) : List (Scalar q) :=
    scaleVec br.xInv br.a ++ scaleVec br.x br.a ++
    scaleVec br.x br.b ++ scaleVec br.xInv br.b ++ [innerProd br.a br.b]
  have hMkLen : ∀ br : IpaBranch q gL gR hL hR P L R u, (mkVec br).length = B.length := by
    intro br
    simp [mkVec, B, scaleVec_length, br.haLen, br.hbLen, hg, hh]
  have hMkMsm : ∀ br : IpaBranch q gL gR hL hR P L R u,
      msm B (mkVec br) = add (add (smul (br.x * br.x) L) P) (smul (br.xInv * br.xInv) R) := by
    intro br
    rw [br.hCommit]
    exact (ipaCommit_folded_eq_msm br.x br.xInv gL gR hL hR u br.a br.b hg hh br.haLen br.hbLen).symm
  -- Reconstructed openings of `L`, `P`, `R` via the 3×3 Vandermonde inverse
  let vL := comb3 vInv.cL1 vInv.cL2 vInv.cL3 (mkVec br1) (mkVec br2) (mkVec br3)
  let vP := comb3 vInv.cP1 vInv.cP2 vInv.cP3 (mkVec br1) (mkVec br2) (mkVec br3)
  let vR := comb3 vInv.cR1 vInv.cR2 vInv.cR3 (mkVec br1) (mkVec br2) (mkVec br3)
  have hvL_len : vL.length = B.length := by
    rw [comb3_length _ _ _ _ _ _ ((hMkLen br1).trans (hMkLen br2).symm) ((hMkLen br2).trans (hMkLen br3).symm), hMkLen br1]
  have hvP_len : vP.length = B.length := by
    rw [comb3_length _ _ _ _ _ _ ((hMkLen br1).trans (hMkLen br2).symm) ((hMkLen br2).trans (hMkLen br3).symm), hMkLen br1]
  have hvR_len : vR.length = B.length := by
    rw [comb3_length _ _ _ _ _ _ ((hMkLen br1).trans (hMkLen br2).symm) ((hMkLen br2).trans (hMkLen br3).symm), hMkLen br1]
  have hvL_msm : msm B vL = L := by
    rw [msm_comb3 B _ _ _ _ _ _ (hMkLen br1) (hMkLen br2) (hMkLen br3),
        hMkMsm br1, hMkMsm br2, hMkMsm br3,
        linear_comb_3_folded, vInv.hL_s, vInv.hL_1, vInv.hL_inv,
        smul_one, smul_zero, smul_zero, add_zero, add_zero]
  have hvP_msm : msm B vP = P := by
    rw [msm_comb3 B _ _ _ _ _ _ (hMkLen br1) (hMkLen br2) (hMkLen br3),
        hMkMsm br1, hMkMsm br2, hMkMsm br3,
        linear_comb_3_folded, vInv.hP_s, vInv.hP_1, vInv.hP_inv,
        smul_zero, smul_one, smul_zero, zero_add, add_zero]
  have hvR_msm : msm B vR = R := by
    rw [msm_comb3 B _ _ _ _ _ _ (hMkLen br1) (hMkLen br2) (hMkLen br3),
        hMkMsm br1, hMkMsm br2, hMkMsm br3,
        linear_comb_3_folded, vInv.hR_s, vInv.hR_1, vInv.hR_inv,
        smul_zero, smul_zero, smul_one, zero_add, zero_add]
  let expVec (br : IpaBranch q gL gR hL hR P L R u) : List (Scalar q) :=
    comb3 (br.x * br.x) 1 (br.xInv * br.xInv) vL vP vR
  have hExpLen : ∀ br, (expVec br).length = B.length := by
    intro br
    rw [comb3_length _ _ _ _ _ _ (hvL_len.trans hvP_len.symm) (hvP_len.trans hvR_len.symm), hvL_len]
  have hExpMsm : ∀ br, msm B (expVec br) = msm B (mkVec br) := by
    intro br
    rw [msm_comb3 B _ _ _ _ _ _ hvL_len hvP_len hvR_len, hvL_msm, hvP_msm, hvR_msm, smul_one, hMkMsm br]

  -- Dichotomy across all 4 branches: any disagreement produces an explicit `NonTrivialDLogRel`
  by_cases hEq1 : expVec br1 = mkVec br1
  · by_cases hEq2 : expVec br2 = mkVec br2
    · by_cases hEq3 : expVec br3 = mkVec br3
      · by_cases hEq4 : expVec br4 = mkVec br4
        · left
          -- Named blocks of `vL`, `vP`, `vR`
          let aL_L := comb3 vInv.cL1 vInv.cL2 vInv.cL3 (scaleVec br1.xInv br1.a) (scaleVec br2.xInv br2.a) (scaleVec br3.xInv br3.a)
          let aR_L := comb3 vInv.cL1 vInv.cL2 vInv.cL3 (scaleVec br1.x br1.a) (scaleVec br2.x br2.a) (scaleVec br3.x br3.a)
          let bL_L := comb3 vInv.cL1 vInv.cL2 vInv.cL3 (scaleVec br1.x br1.b) (scaleVec br2.x br2.b) (scaleVec br3.x br3.b)
          let bR_L := comb3 vInv.cL1 vInv.cL2 vInv.cL3 (scaleVec br1.xInv br1.b) (scaleVec br2.xInv br2.b) (scaleVec br3.xInv br3.b)
          let u_L := vInv.cL1 * innerProd br1.a br1.b + vInv.cL2 * innerProd br2.a br2.b + vInv.cL3 * innerProd br3.a br3.b

          let aL_P := comb3 vInv.cP1 vInv.cP2 vInv.cP3 (scaleVec br1.xInv br1.a) (scaleVec br2.xInv br2.a) (scaleVec br3.xInv br3.a)
          let aR_P := comb3 vInv.cP1 vInv.cP2 vInv.cP3 (scaleVec br1.x br1.a) (scaleVec br2.x br2.a) (scaleVec br3.x br3.a)
          let bL_P := comb3 vInv.cP1 vInv.cP2 vInv.cP3 (scaleVec br1.x br1.b) (scaleVec br2.x br2.b) (scaleVec br3.x br3.b)
          let bR_P := comb3 vInv.cP1 vInv.cP2 vInv.cP3 (scaleVec br1.xInv br1.b) (scaleVec br2.xInv br2.b) (scaleVec br3.xInv br3.b)
          let u_P := vInv.cP1 * innerProd br1.a br1.b + vInv.cP2 * innerProd br2.a br2.b + vInv.cP3 * innerProd br3.a br3.b

          let aL_R := comb3 vInv.cR1 vInv.cR2 vInv.cR3 (scaleVec br1.xInv br1.a) (scaleVec br2.xInv br2.a) (scaleVec br3.xInv br3.a)
          let aR_R := comb3 vInv.cR1 vInv.cR2 vInv.cR3 (scaleVec br1.x br1.a) (scaleVec br2.x br2.a) (scaleVec br3.x br3.a)
          let bL_R := comb3 vInv.cR1 vInv.cR2 vInv.cR3 (scaleVec br1.x br1.b) (scaleVec br2.x br2.b) (scaleVec br3.x br3.b)
          let bR_R := comb3 vInv.cR1 vInv.cR2 vInv.cR3 (scaleVec br1.xInv br1.b) (scaleVec br2.xInv br2.b) (scaleVec br3.xInv br3.b)
          let u_R := vInv.cR1 * innerProd br1.a br1.b + vInv.cR2 * innerProd br2.a br2.b + vInv.cR3 * innerProd br3.a br3.b

          have hb1n : br1.b.length = n := br1.hbLen.trans hgh.symm
          have hb2n : br2.b.length = n := br2.hbLen.trans hgh.symm
          have hb3n : br3.b.length = n := br3.hbLen.trans hgh.symm
          have hb4n : br4.b.length = n := br4.hbLen.trans hgh.symm

          have hLenAL_L : aL_L.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, br1.haLen, br2.haLen]) (by simp [scaleVec_length, br2.haLen, br3.haLen]), scaleVec_length, br1.haLen]
          have hLenAR_L : aR_L.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, br1.haLen, br2.haLen]) (by simp [scaleVec_length, br2.haLen, br3.haLen]), scaleVec_length, br1.haLen]
          have hLenBL_L : bL_L.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, hb1n, hb2n]) (by simp [scaleVec_length, hb2n, hb3n]), scaleVec_length, hb1n]
          have hLenBR_L : bR_L.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, hb1n, hb2n]) (by simp [scaleVec_length, hb2n, hb3n]), scaleVec_length, hb1n]
          have hLenAL_P : aL_P.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, br1.haLen, br2.haLen]) (by simp [scaleVec_length, br2.haLen, br3.haLen]), scaleVec_length, br1.haLen]
          have hLenAR_P : aR_P.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, br1.haLen, br2.haLen]) (by simp [scaleVec_length, br2.haLen, br3.haLen]), scaleVec_length, br1.haLen]
          have hLenBL_P : bL_P.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, hb1n, hb2n]) (by simp [scaleVec_length, hb2n, hb3n]), scaleVec_length, hb1n]
          have hLenBR_P : bR_P.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, hb1n, hb2n]) (by simp [scaleVec_length, hb2n, hb3n]), scaleVec_length, hb1n]
          have hLenAL_R : aL_R.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, br1.haLen, br2.haLen]) (by simp [scaleVec_length, br2.haLen, br3.haLen]), scaleVec_length, br1.haLen]
          have hLenAR_R : aR_R.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, br1.haLen, br2.haLen]) (by simp [scaleVec_length, br2.haLen, br3.haLen]), scaleVec_length, br1.haLen]
          have hLenBL_R : bL_R.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, hb1n, hb2n]) (by simp [scaleVec_length, hb2n, hb3n]), scaleVec_length, hb1n]
          have hLenBR_R : bR_R.length = n := by
            rw [comb3_length _ _ _ _ _ _ (by simp [scaleVec_length, hb1n, hb2n]) (by simp [scaleVec_length, hb2n, hb3n]), scaleVec_length, hb1n]

          have hvL_blk : vL = aL_L ++ aR_L ++ bL_L ++ bR_L ++ [u_L] :=
            comb3_5blocks vInv.cL1 vInv.cL2 vInv.cL3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n
              (by rw [scaleVec_length, br1.haLen]) (by rw [scaleVec_length, br2.haLen]) (by rw [scaleVec_length, br3.haLen])
              (by rw [scaleVec_length, br1.haLen]) (by rw [scaleVec_length, br2.haLen]) (by rw [scaleVec_length, br3.haLen])
              (by rw [scaleVec_length, hb1n]) (by rw [scaleVec_length, hb2n]) (by rw [scaleVec_length, hb3n])
              (by rw [scaleVec_length, hb1n]) (by rw [scaleVec_length, hb2n]) (by rw [scaleVec_length, hb3n])
          have hvP_blk : vP = aL_P ++ aR_P ++ bL_P ++ bR_P ++ [u_P] :=
            comb3_5blocks vInv.cP1 vInv.cP2 vInv.cP3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n
              (by rw [scaleVec_length, br1.haLen]) (by rw [scaleVec_length, br2.haLen]) (by rw [scaleVec_length, br3.haLen])
              (by rw [scaleVec_length, br1.haLen]) (by rw [scaleVec_length, br2.haLen]) (by rw [scaleVec_length, br3.haLen])
              (by rw [scaleVec_length, hb1n]) (by rw [scaleVec_length, hb2n]) (by rw [scaleVec_length, hb3n])
              (by rw [scaleVec_length, hb1n]) (by rw [scaleVec_length, hb2n]) (by rw [scaleVec_length, hb3n])
          have hvR_blk : vR = aL_R ++ aR_R ++ bL_R ++ bR_R ++ [u_R] :=
            comb3_5blocks vInv.cR1 vInv.cR2 vInv.cR3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n
              (by rw [scaleVec_length, br1.haLen]) (by rw [scaleVec_length, br2.haLen]) (by rw [scaleVec_length, br3.haLen])
              (by rw [scaleVec_length, br1.haLen]) (by rw [scaleVec_length, br2.haLen]) (by rw [scaleVec_length, br3.haLen])
              (by rw [scaleVec_length, hb1n]) (by rw [scaleVec_length, hb2n]) (by rw [scaleVec_length, hb3n])
              (by rw [scaleVec_length, hb1n]) (by rw [scaleVec_length, hb2n]) (by rw [scaleVec_length, hb3n])

          have hDecomp : ∀ br : IpaBranch q gL gR hL hR P L R u, expVec br = mkVec br →
              comb3 (br.x * br.x) 1 (br.xInv * br.xInv) aL_L aL_P aL_R = scaleVec br.xInv br.a ∧
              comb3 (br.x * br.x) 1 (br.xInv * br.xInv) aR_L aR_P aR_R = scaleVec br.x br.a ∧
              comb3 (br.x * br.x) 1 (br.xInv * br.xInv) bL_L bL_P bL_R = scaleVec br.x br.b ∧
              comb3 (br.x * br.x) 1 (br.xInv * br.xInv) bR_L bR_P bR_R = scaleVec br.xInv br.b ∧
              (br.x * br.x) * u_L + u_P + (br.xInv * br.xInv) * u_R = innerProd br.a br.b := by
            intro br hEq
            have hExpBlk : expVec br =
                comb3 (br.x * br.x) 1 (br.xInv * br.xInv) aL_L aL_P aL_R ++
                comb3 (br.x * br.x) 1 (br.xInv * br.xInv) aR_L aR_P aR_R ++
                comb3 (br.x * br.x) 1 (br.xInv * br.xInv) bL_L bL_P bL_R ++
                comb3 (br.x * br.x) 1 (br.xInv * br.xInv) bR_L bR_P bR_R ++
                [(br.x * br.x) * u_L + 1 * u_P + (br.xInv * br.xInv) * u_R] := by
              dsimp only [expVec]
              rw [hvL_blk, hvP_blk, hvR_blk]
              exact comb3_5blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n
                hLenAL_L hLenAL_P hLenAL_R hLenAR_L hLenAR_P hLenAR_R
                hLenBL_L hLenBL_P hLenBL_R hLenBR_L hLenBR_P hLenBR_R
            rw [hExpBlk] at hEq
            have hbrB : br.b.length = n := br.hbLen.trans hgh.symm
            have hlAL : (comb3 (br.x * br.x) 1 (br.xInv * br.xInv) aL_L aL_P aL_R).length = (scaleVec br.xInv br.a).length := by
              rw [comb3_length _ _ _ _ _ _ (hLenAL_L.trans hLenAL_P.symm) (hLenAL_P.trans hLenAL_R.symm), hLenAL_L, scaleVec_length, br.haLen]
            have hlAR : (comb3 (br.x * br.x) 1 (br.xInv * br.xInv) aR_L aR_P aR_R).length = (scaleVec br.x br.a).length := by
              rw [comb3_length _ _ _ _ _ _ (hLenAR_L.trans hLenAR_P.symm) (hLenAR_P.trans hLenAR_R.symm), hLenAR_L, scaleVec_length, br.haLen]
            have hlBL : (comb3 (br.x * br.x) 1 (br.xInv * br.xInv) bL_L bL_P bL_R).length = (scaleVec br.x br.b).length := by
              rw [comb3_length _ _ _ _ _ _ (hLenBL_L.trans hLenBL_P.symm) (hLenBL_P.trans hLenBL_R.symm), hLenBL_L, scaleVec_length, hbrB]
            have hlBR : (comb3 (br.x * br.x) 1 (br.xInv * br.xInv) bR_L bR_P bR_R).length = (scaleVec br.xInv br.b).length := by
              rw [comb3_length _ _ _ _ _ _ (hLenBR_L.trans hLenBR_P.symm) (hLenBR_P.trans hLenBR_R.symm), hLenBR_L, scaleVec_length, hbrB]
            have ⟨h1234, hU⟩ := List.append_inj hEq (by simp [hlAL, hlAR, hlBL, hlBR])
            have ⟨h123, hBR⟩ := List.append_inj h1234 (by simp [hlAL, hlAR, hlBL])
            have ⟨h12', hBL⟩ := List.append_inj h123 (by simp [hlAL, hlAR])
            have ⟨hAL, hAR⟩ := List.append_inj h12' hlAL
            have hU' : (br.x * br.x) * u_L + u_P + (br.xInv * br.xInv) * u_R = innerProd br.a br.b := by
              injection hU with hUval
              rwa [Scalar.one_mul] at hUval
            exact ⟨hAL, hAR, hBL, hBR, hU'⟩

          rcases hDecomp br1 hEq1 with ⟨h1AL, h1AR, h1BL, h1BR, h1U⟩
          rcases hDecomp br2 hEq2 with ⟨h2AL, h2AR, h2BL, h2BR, h2U⟩
          rcases hDecomp br3 hEq3 with ⟨h3AL, h3AR, h3BL, h3BR, h3U⟩
          rcases hDecomp br4 hEq4 with ⟨h4AL, h4AR, h4BL, h4BR, h4U⟩

          -- Recover exact folded `a_1, a_2, a_3` and `b_1, b_2, b_3` via our 4-branch degree-3 lemma!
          rcases extract_folded_vec_4branch
            br1.x br1.xInv br2.x br2.xInv br3.x br3.xInv br4.x br4.xInv
            br1.hxInv br2.hxInv br3.hxInv br4.hxInv h12 h13 h14 h23 h24 h34
            aL_L aL_P aL_R aR_L aR_P aR_R br1.a br2.a br3.a br4.a n
            hLenAL_L hLenAL_P hLenAL_R hLenAR_L hLenAR_P hLenAR_R
            br1.haLen br2.haLen br3.haLen br4.haLen
            h1AL h1AR h2AL h2AR h3AL h3AR h4AL h4AR with ⟨haF1, haF2, haF3⟩
          rcases extract_folded_vec_4branch
            br1.x br1.xInv br2.x br2.xInv br3.x br3.xInv br4.x br4.xInv
            br1.hxInv br2.hxInv br3.hxInv br4.hxInv h12 h13 h14 h23 h24 h34
            bR_L bR_P bR_R bL_L bL_P bL_R br1.b br2.b br3.b br4.b n
            hLenBR_L hLenBR_P hLenBR_R hLenBL_L hLenBL_P hLenBL_R
            hb1n hb2n hb3n hb4n
            h1BR h1BL h2BR h2BL h3BR h3BL h4BR h4BL with ⟨hbF1, hbF2, hbF3⟩
          rw [foldScalar_comm_pair br1.x br1.xInv bR_P bL_P (hLenBR_P.trans hLenBL_P.symm)] at hbF1
          rw [foldScalar_comm_pair br2.x br2.xInv bR_P bL_P (hLenBR_P.trans hLenBL_P.symm)] at hbF2
          rw [foldScalar_comm_pair br3.x br3.xInv bR_P bL_P (hLenBR_P.trans hLenBL_P.symm)] at hbF3

          -- Apply degree-2 3-root lemma to `u_P`
          have hUR1 : (br1.x * br1.x) * u_L + u_P + (br1.xInv * br1.xInv) * u_R =
              (br1.x * br1.x) * innerProd aL_P bR_P + (innerProd aL_P bL_P + innerProd aR_P bR_P) +
              (br1.xInv * br1.xInv) * innerProd aR_P bL_P := by
            rw [h1U, haF1, hbF1]
            exact innerProd_foldScalar br1.x br1.xInv br1.hxInv aL_P aR_P bL_P bR_P
              (hLenAL_P.trans hLenAR_P.symm) (hLenAL_P.trans hLenBL_P.symm) (hLenAL_P.trans hLenBR_P.symm)
          have hUR2 : (br2.x * br2.x) * u_L + u_P + (br2.xInv * br2.xInv) * u_R =
              (br2.x * br2.x) * innerProd aL_P bR_P + (innerProd aL_P bL_P + innerProd aR_P bR_P) +
              (br2.xInv * br2.xInv) * innerProd aR_P bL_P := by
            rw [h2U, haF2, hbF2]
            exact innerProd_foldScalar br2.x br2.xInv br2.hxInv aL_P aR_P bL_P bR_P
              (hLenAL_P.trans hLenAR_P.symm) (hLenAL_P.trans hLenBL_P.symm) (hLenAL_P.trans hLenBR_P.symm)
          have hUR3 : (br3.x * br3.x) * u_L + u_P + (br3.xInv * br3.xInv) * u_R =
              (br3.x * br3.x) * innerProd aL_P bR_P + (innerProd aL_P bL_P + innerProd aR_P bR_P) +
              (br3.xInv * br3.xInv) * innerProd aR_P bL_P := by
            rw [h3U, haF3, hbF3]
            exact innerProd_foldScalar br3.x br3.xInv br3.hxInv aL_P aR_P bL_P bR_P
              (hLenAL_P.trans hLenAR_P.symm) (hLenAL_P.trans hLenBL_P.symm) (hLenAL_P.trans hLenBR_P.symm)
          have hURoots := deg2_three_roots_zero _ _ _ _ _ _ h12 h13 h23
            (branch_deg2_u br1.x br1.xInv u_L u_P u_R _ _ _ br1.hxInv hUR1)
            (branch_deg2_u br2.x br2.xInv u_L u_P u_R _ _ _ br2.hxInv hUR2)
            (branch_deg2_u br3.x br3.xInv u_L u_P u_R _ _ _ br3.hxInv hUR3)
          have huP_eq : u_P = innerProd aL_P bL_P + innerProd aR_P bR_P :=
            Scalar.sub_eq_zero hURoots.2.1

          -- Assemble exact unfolded witness `(aL_P ++ aR_P, bL_P ++ bR_P)` for `P`!
          refine ⟨aL_P ++ aR_P, bL_P ++ bR_P, ?_, ?_, ?_⟩
          · simp [hLenAL_P, hLenAR_P, hg, n]
          · simp [hLenBL_P, hLenBR_P, hh, hgh, n]
          · unfold ipaCommit
            rw [innerProd_append aL_P aR_P bL_P bR_P (hLenAL_P.trans hLenBL_P.symm), ← huP_eq,
                msm_append gL gR aL_P aR_P hLenAL_P.symm,
                msm_append hL hR bL_P bR_P (by rw [hLenBL_P]; exact hgh.symm),
                ← hvP_msm, hvP_blk]
            have hl1 : gL.length = aL_P.length := hLenAL_P.symm
            have hl2 : (gL ++ gR).length = (aL_P ++ aR_P).length := by
              simp only [List.length_append, hLenAL_P, hLenAR_P]; omega
            have hl3 : (gL ++ gR ++ hL).length = (aL_P ++ aR_P ++ bL_P).length := by
              simp only [List.length_append, hLenAL_P, hLenAR_P, hLenBL_P]; omega
            have hl4 : (gL ++ gR ++ hL ++ hR).length = (aL_P ++ aR_P ++ bL_P ++ bR_P).length := by
              simp only [List.length_append, hLenAL_P, hLenAR_P, hLenBL_P, hLenBR_P]; omega
            dsimp only [B]
            rw [msm_append _ [u] _ [u_P] hl4, msm_singleton,
                msm_append _ hR _ bR_P hl3, msm_append _ hL _ bL_P hl2,
                msm_append gL gR aL_P aR_P hl1,
                add_assoc (add (msm gL aL_P) (msm gR aR_P)) (msm hL bL_P) (msm hR bR_P)]
        · right; exact ⟨subVec (expVec br4) (mkVec br4),
            dlog_rel_from_two_openings B _ _ (hExpLen br4) (hMkLen br4) (hExpMsm br4) hEq4⟩
      · right; exact ⟨subVec (expVec br3) (mkVec br3),
          dlog_rel_from_two_openings B _ _ (hExpLen br3) (hMkLen br3) (hExpMsm br3) hEq3⟩
    · right; exact ⟨subVec (expVec br2) (mkVec br2),
        dlog_rel_from_two_openings B _ _ (hExpLen br2) (hMkLen br2) (hExpMsm br2) hEq2⟩
  · right; exact ⟨subVec (expVec br1) (mkVec br1),
      dlog_rel_from_two_openings B _ _ (hExpLen br1) (hMkLen br1) (hExpMsm br1) hEq1⟩

end StepExtraction

/-! ### 5. Full Inductive `k`-Round 4-Ary IPA Tree-Extraction Soundness -/

section TreeExtraction

variable {q : Nat} [PrimeOrder q] {G : Type} [PrimeGroup G q]

/-- Recursive 4-ary IPA accepting transcript tree of depth `k` for `(gVec, hVec, u, P)`
    with `gVec.length = 2^k` and `hVec.length = 2^k`. -/
inductive IpaForkTree (q : Nat) [ValidGroupOrder q] {G : Type} [PrimeGroup G q] :
    (k : Nat) → List G → List G → G → G → Type where
  | leaf (g h u P : G) (a0 b0 : Scalar q)
      (hCommit : ipaCommit [g] [h] u [a0] [b0] = P) :
      IpaForkTree q 0 [g] [h] u P
  | node {k : Nat} {gVec hVec : List G} {u P : G}
      (L R : G)
      (x1 x1Inv x2 x2Inv x3 x3Inv x4 x4Inv : Scalar q)
      (hx1 : x1 * x1Inv = 1) (hx2 : x2 * x2Inv = 1)
      (hx3 : x3 * x3Inv = 1) (hx4 : x4 * x4Inv = 1)
      (h12 : x1 * x1 ≠ x2 * x2) (h13 : x1 * x1 ≠ x3 * x3) (h14 : x1 * x1 ≠ x4 * x4)
      (h23 : x2 * x2 ≠ x3 * x3) (h24 : x2 * x2 ≠ x4 * x4) (h34 : x3 * x3 ≠ x4 * x4)
      (t1 : IpaForkTree q k
        (foldGen x1 x1Inv (gVec.take (2 ^ k)) (gVec.drop (2 ^ k)))
        (foldGen x1Inv x1 (hVec.take (2 ^ k)) (hVec.drop (2 ^ k)))
        u (add (add (smul (x1 * x1) L) P) (smul (x1Inv * x1Inv) R)))
      (t2 : IpaForkTree q k
        (foldGen x2 x2Inv (gVec.take (2 ^ k)) (gVec.drop (2 ^ k)))
        (foldGen x2Inv x2 (hVec.take (2 ^ k)) (hVec.drop (2 ^ k)))
        u (add (add (smul (x2 * x2) L) P) (smul (x2Inv * x2Inv) R)))
      (t3 : IpaForkTree q k
        (foldGen x3 x3Inv (gVec.take (2 ^ k)) (gVec.drop (2 ^ k)))
        (foldGen x3Inv x3 (hVec.take (2 ^ k)) (hVec.drop (2 ^ k)))
        u (add (add (smul (x3 * x3) L) P) (smul (x3Inv * x3Inv) R)))
      (t4 : IpaForkTree q k
        (foldGen x4 x4Inv (gVec.take (2 ^ k)) (gVec.drop (2 ^ k)))
        (foldGen x4Inv x4 (hVec.take (2 ^ k)) (hVec.drop (2 ^ k)))
        u (add (add (smul (x4 * x4) L) P) (smul (x4Inv * x4Inv) R))) :
      IpaForkTree q (k + 1) gVec hVec u P

/--
  **Theorem (Full Inductive `k`-Round Bulletproofs IPA Tree-Extraction Soundness):**
  For arbitrary `k : Nat`, over ANY `[PrimeOrder q]` and `[PrimeGroup G q]`,
  given ANY valid 4-ary accepting transcript tree `IpaForkTree q k gVec hVec u P`
  with `gVec.length = 2^k` and `hVec.length = 2^k`:
    - EITHER there exist witness vectors `(a, b)` of length `2^k` satisfying
      `ipaCommit gVec hVec u a b = P`,
    - OR there exists an explicit `NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs`!
-/
theorem ipa_k_round_tree_extraction :
    ∀ (k : Nat) (gVec hVec : List G) (u P : G),
      gVec.length = 2 ^ k →
      hVec.length = 2 ^ k →
      IpaForkTree q k gVec hVec u P →
      (∃ a b : List (Scalar q),
        a.length = 2 ^ k ∧ b.length = 2 ^ k ∧ ipaCommit gVec hVec u a b = P) ∨
      (∃ coeffs : List (Scalar q), NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs)
  | 0, gVec, hVec, u, P, _, _, tree => by
    cases tree with
    | leaf g h u P a0 b0 hCommit =>
      left
      exact ⟨[a0], [b0], rfl, rfl, hCommit⟩
  | k + 1, gVec, hVec, u, P, hgLen, hhLen, tree => by
    cases tree with
    | node L R x1 x1Inv x2 x2Inv x3 x3Inv x4 x4Inv hx1 hx2 hx3 hx4
           h12 h13 h14 h23 h24 h34 t1 t2 t3 t4 =>
      let gL := gVec.take (2 ^ k)
      let gR := gVec.drop (2 ^ k)
      let hL := hVec.take (2 ^ k)
      let hR := hVec.drop (2 ^ k)
      have hPow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hgL_len : gL.length = 2 ^ k := by simp [gL, hgLen, hPow]
      have hgR_len : gR.length = 2 ^ k := by simp [gR, hgLen, hPow]
      have hhL_len : hL.length = 2 ^ k := by simp [hL, hhLen, hPow]
      have hhR_len : hR.length = 2 ^ k := by simp [hR, hhLen, hPow]
      have hgLR : gL.length = gR.length := hgL_len.trans hgR_len.symm
      have hhLR : hL.length = hR.length := hhL_len.trans hhR_len.symm
      have hgh : gL.length = hL.length := hgL_len.trans hhL_len.symm
      have hgSplit : gL ++ gR = gVec := List.take_append_drop (2 ^ k) gVec
      have hhSplit : hL ++ hR = hVec := List.take_append_drop (2 ^ k) hVec
      have hBasisEq : gL ++ gR ++ hL ++ hR ++ [u] = gVec ++ hVec ++ [u] := by
        rw [← hgSplit, ← hhSplit]
        simp only [List.append_assoc]
      have hLift : ∀ (x xInv : Scalar q), x * xInv = 1 →
          (∃ coeffs', NonTrivialDLogRel (foldGen x xInv gL gR ++ foldGen xInv x hL hR ++ [u]) coeffs') →
          ∃ coeffs, NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs := by
        intro x xInv hX ⟨coeffs', hRel⟩
        rcases dlog_rel_lift_fold x xInv hX gL gR hL hR u hgLR hhLR coeffs' hRel with ⟨c, hc⟩
        exact ⟨c, hBasisEq ▸ hc⟩
      rcases ipa_k_round_tree_extraction k _ _ u _
          (by rw [foldGen_length _ _ _ _ hgLR, hgL_len])
          (by rw [foldGen_length _ _ _ _ hhLR, hhL_len]) t1 with ⟨a1, b1, ha1, hb1, hc1⟩ | hD1
      · rcases ipa_k_round_tree_extraction k _ _ u _
            (by rw [foldGen_length _ _ _ _ hgLR, hgL_len])
            (by rw [foldGen_length _ _ _ _ hhLR, hhL_len]) t2 with ⟨a2, b2, ha2, hb2, hc2⟩ | hD2
        · rcases ipa_k_round_tree_extraction k _ _ u _
              (by rw [foldGen_length _ _ _ _ hgLR, hgL_len])
              (by rw [foldGen_length _ _ _ _ hhLR, hhL_len]) t3 with ⟨a3, b3, ha3, hb3, hc3⟩ | hD3
          · rcases ipa_k_round_tree_extraction k _ _ u _
                (by rw [foldGen_length _ _ _ _ hgLR, hgL_len])
                (by rw [foldGen_length _ _ _ _ hhLR, hhL_len]) t4 with ⟨a4, b4, ha4, hb4, hc4⟩ | hD4
            · have hd12_ne : x1 * x1 - x2 * x2 ≠ 0 := fun h => h12 (Scalar.sub_eq_zero h)
              have hd13_ne : x1 * x1 - x3 * x3 ≠ 0 := fun h => h13 (Scalar.sub_eq_zero h)
              have hd23_ne : x2 * x2 - x3 * x3 ≠ 0 := fun h => h23 (Scalar.sub_eq_zero h)
              rcases scalar_exists_inv (x1 * x1 - x2 * x2) hd12_ne with ⟨d12, hd12⟩
              rcases scalar_exists_inv (x1 * x1 - x3 * x3) hd13_ne with ⟨d13, hd13⟩
              rcases scalar_exists_inv (x2 * x2 - x3 * x3) hd23_ne with ⟨d23, hd23⟩
              rcases vandermonde3_inv_exists
                (x1 * x1) (x1Inv * x1Inv) (x2 * x2) (x2Inv * x2Inv) (x3 * x3) (x3Inv * x3Inv)
                d12 d13 d23 (scalar_sq_inv hx1) (scalar_sq_inv hx2) (scalar_sq_inv hx3)
                hd12 hd13 hd23 with ⟨vInv⟩
              let br1 : IpaBranch q gL gR hL hR P L R u :=
                ⟨x1, x1Inv, a1, b1, hx1, ha1.trans hgL_len.symm, hb1.trans hhL_len.symm, hc1.symm⟩
              let br2 : IpaBranch q gL gR hL hR P L R u :=
                ⟨x2, x2Inv, a2, b2, hx2, ha2.trans hgL_len.symm, hb2.trans hhL_len.symm, hc2.symm⟩
              let br3 : IpaBranch q gL gR hL hR P L R u :=
                ⟨x3, x3Inv, a3, b3, hx3, ha3.trans hgL_len.symm, hb3.trans hhL_len.symm, hc3.symm⟩
              let br4 : IpaBranch q gL gR hL hR P L R u :=
                ⟨x4, x4Inv, a4, b4, hx4, ha4.trans hgL_len.symm, hb4.trans hhL_len.symm, hc4.symm⟩
              rcases ipa_step_extract_or_dlog gL gR hL hR P L R u hgLR hhLR hgh
                  br1 br2 br3 br4 h12 h13 h14 h23 h24 h34 vInv with
                  ⟨aFull, bFull, haFull, hbFull, hComm⟩ | ⟨coeffs, hDLog⟩
              · left
                rw [hgSplit] at haFull hComm
                rw [hhSplit] at hbFull hComm
                exact ⟨aFull, bFull, haFull.trans hgLen, hbFull.trans hhLen, hComm⟩
              · right
                exact ⟨coeffs, hBasisEq ▸ hDLog⟩
            · right; exact hLift x4 x4Inv hx4 hD4
          · right; exact hLift x3 x3Inv hx3 hD3
        · right; exact hLift x2 x2Inv hx2 hD2
      · right; exact hLift x1 x1Inv hx1 hD1

/-! ### 6. Concrete Instantiations for `m = 1` (`k = 6`), `m = 2` (`k = 7`), and `m = 4` (`k = 8`) -/

/-- **Concrete Instantiation 1 (`k = 6`, `n = 64`):** Single 51-bit padded Bulletproof IPA extraction. -/
theorem ipa_6round_bp51_extraction
    (gVec hVec : List G) (u P : G)
    (hgLen : gVec.length = 64) (hhLen : hVec.length = 64)
    (tree : IpaForkTree q 6 gVec hVec u P) :
    (∃ a b : List (Scalar q),
      a.length = 64 ∧ b.length = 64 ∧ ipaCommit gVec hVec u a b = P) ∨
    (∃ coeffs : List (Scalar q), NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs) :=
  ipa_k_round_tree_extraction 6 gVec hVec u P hgLen hhLen tree

/-- **Concrete Instantiation 2 (`k = 7`, `n = 128`):** `m = 2` aggregated Bulletproof IPA extraction. -/
theorem ipa_7round_agg2_extraction
    (gVec hVec : List G) (u P : G)
    (hgLen : gVec.length = 128) (hhLen : hVec.length = 128)
    (tree : IpaForkTree q 7 gVec hVec u P) :
    (∃ a b : List (Scalar q),
      a.length = 128 ∧ b.length = 128 ∧ ipaCommit gVec hVec u a b = P) ∨
    (∃ coeffs : List (Scalar q), NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs) :=
  ipa_k_round_tree_extraction 7 gVec hVec u P hgLen hhLen tree

/-- **Concrete Instantiation 3 (`k = 8`, `n = 256`):** `m = 4` aggregated Bulletproof IPA extraction. -/
theorem ipa_8round_agg4_extraction
    (gVec hVec : List G) (u P : G)
    (hgLen : gVec.length = 256) (hhLen : hVec.length = 256)
    (tree : IpaForkTree q 8 gVec hVec u P) :
    (∃ a b : List (Scalar q),
      a.length = 256 ∧ b.length = 256 ∧ ipaCommit gVec hVec u a b = P) ∨
    (∃ coeffs : List (Scalar q), NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs) :=
  ipa_k_round_tree_extraction 8 gVec hVec u P hgLen hhLen tree

end TreeExtraction

end ArkPrivacy.IpaExt
