/-
  ArkPrivacyLean.CmzAgmUnforgeability
  ===================================
  Pure Lean 4 Finite Schwartz–Zippel Lemma and Static Non-Adaptive Algebraic Group
  Model (AGM) EUF-CMA Unforgeability Reduction for CMZ14 / WabiSabi `MAC_GGM` over
  ANY prime-order group `[PrimeOrder q]` and `[PrimeGroup G q]` (covering both
  `secp256k1` and `NIST P-521` uniformly).

  Scope (honest modeling boundary):
    - Formalizes the **static non-adaptive AGM polynomial representation** (`AgmForgeryRep q Q`),
      in which the `Q` queried attribute pairs `(m1_i, m2_i)` and the adversary's AGM
      linear-combination coefficients for `(U*, V*)` are fixed prior to sampling the
      secret keys and issuance nonces `(x0, x1, x2, x0_blind, h_dlog, b_0..b_{Q-1})`.
    - Does NOT formalize a fully adaptive interactive AGM game with dynamic oracle
      scheduling or transcript-dependent query selection.

  Proved theorems (pure Lean 4, zero Mathlib, zero `sorry`, zero `native_decide`):
    1. **Finite Univariate Root Bounds** over `[PrimeOrder q]` (using `Scalar.mul_eq_zero_iff`):
       - `univariate_root_count_le_deg`: any degree-`d` univariate polynomial with
         nonzero leading coefficient has `≤ d` roots in `Scalar q`.
       - `deg1_root_count_le_one`: `a * x + b = 0` (`a ≠ 0`) has `≤ 1` root.
       - `deg2_root_count_le_two`: `a * x^2 + b * x + c = 0` (`a ≠ 0`) has `≤ 2` roots.
    2. **Finite Multivariate Schwartz–Zippel Lemmas:**
       - `schwartz_zippel_deg1`: any nonzero affine-linear form in `m` variables has
         `count * q ≤ q ^ m` (at most `q ^ (m - 1)` roots).
       - `schwartz_zippel_deg2`: any nonzero quadratic polynomial `QuadPoly q m` of
         total degree `≤ 2` in `m` variables has `count * q ≤ 2 * q ^ m`
         (at most `2 * q ^ (m - 1)` roots).
       - `schwartz_zippel_affine_quad`: any nonzero polynomial `P_0(x) + ∑_j P_j(x) * y_j`
         (quadratic in `x`, affine in `y`, total degree `≤ 3`) has `count * q ≤ 3 * q ^ (n + k)`
         (and `≤ 2 * q ^ (n + k)` whenever every `P_j` is degree `≤ 1` in `x`).
    3. **CMZ14 `MAC_GGM` AGM EUF-CMA Unforgeability Reduction:**
       - `agm_forgery_group_eq_iff`: exact equivalence between the group MAC equation
         `V* = (x0 + x1 * m1* + x2 * m2*) * U*` in ANY `PrimeGroup G q` and vanishing
         of the formal exponent polynomial `forgeryPoly rep` in `(x0, x1, x2, x0_blind, h_dlog, b_i)`.
       - `cmz14_forgery_poly_nonzero`: whenever `U*` has a nonzero AGM representation
         and `(m1*, m2*)` is strictly fresh (`∀ i, m1* ≠ m1_i ∨ m2* ≠ m2_i`),
         `forgeryPoly rep` is formally NOT identically zero.
       - `cmz14_agm_euf_cma_bound`: over random `(x0, x1, x2, x0_blind, h_dlog, b_0..b_{Q-1})`,
         the exact forgery root count is `≤ 3 * q ^ (4 + Q)` out of `q ^ (5 + Q)` (`≤ 3 / q` —
         exact sharp degree-3 CMZ14 GGM/AGM bound since `V_i`, `cX0`, `x1Pub`, `x2Pub` have
         degree 2 in secret variables and `S* * U*` has degree 3).
       - `cmz14_agm_euf_cma_bound_deg2`: when `U*` is degree `≤ 1` in secret variables
         (`uC = uX1 = uX2 = 0 ∧ ∀ i, uV_i = 0`, so `forgeryPoly` has total degree `≤ 2`),
         the exact forgery count is `≤ 2 * q ^ (4 + Q)` (`≤ 2 / q`).
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.KvacSoundness

namespace ArkPrivacy.CmzAgm

open PrimeGroup

/-! ### 1. Elementary Field & List Counting Utilities -/

section Helpers

variable {q : Nat} [ValidGroupOrder q]

private theorem scalar_neg_zero : -(0 : Scalar q) = 0 := by
  have h := Scalar.add_left_neg (0 : Scalar q)
  rwa [Scalar.add_zero] at h

private theorem scalar_neg_eq_zero_iff (a : Scalar q) : -a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun x => -x) h
    rw [Scalar.neg_neg, scalar_neg_zero] at h1
    exact h1
  · intro h; subst h; exact scalar_neg_zero

private theorem scalar_add4_swap (a b c d : Scalar q) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Scalar.add_assoc, ← Scalar.add_assoc b c d, Scalar.add_comm b c,
      Scalar.add_assoc c b d, ← Scalar.add_assoc]

/-- Canonical duplicate-free enumeration of all `q` elements of `Scalar q`. -/
def allScalars (q : Nat) : List (Scalar q) :=
  (List.finRange q).map (fun i => ⟨i.val, i.isLt⟩)

theorem allScalars_length (q : Nat) : (allScalars q).length = q := by
  simp [allScalars]

theorem mem_allScalars (q : Nat) (x : Scalar q) : x ∈ allScalars q := by
  unfold allScalars
  refine List.mem_map.mpr ⟨⟨x.val, x.isLt⟩, List.mem_finRange _, ?_⟩
  cases x; rfl

private theorem nodup_map_inj {α β : Type} (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) :
    ∀ (l : List α), l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hN => by
    rw [List.map_cons, List.nodup_cons]
    rcases List.nodup_cons.mp hN with ⟨ha, has⟩
    refine ⟨?_, nodup_map_inj f hf as has⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨b, hb, hEq⟩
    exact ha (hf a b hEq.symm ▸ hb)

theorem allScalars_nodup (q : Nat) : (allScalars q).Nodup := by
  unfold allScalars
  refine nodup_map_inj (fun i : Fin q => (⟨i.val, i.isLt⟩ : Scalar q)) ?_ (List.finRange q) (List.nodup_finRange q)
  intro x y h
  cases x; cases y
  injection h with hv
  congr

/-- Exact count of scalars `x : Scalar q` satisfying a Boolean predicate `P`. -/
def countScalars (q : Nat) (P : Scalar q → Bool) : Nat :=
  ((allScalars q).filter P).length

private theorem filter_length_le {α : Type} (l : List α) (P : α → Bool) :
    (l.filter P).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases P a <;> simp <;> omega

theorem countScalars_le_q (q : Nat) (P : Scalar q → Bool) :
    countScalars q P ≤ q := by
  unfold countScalars
  calc ((allScalars q).filter P).length
      ≤ (allScalars q).length := filter_length_le _ _
    _ = q := allScalars_length q

private theorem filter_length_mono {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hPa : P a
    · cases Q a <;> simp <;> omega
    · have hQa : Q a = true := h a hPa
      rw [hQa]; simp; omega

theorem countScalars_mono (q : Nat) (P Q : Scalar q → Bool)
    (h : ∀ x, P x = true → Q x = true) :
    countScalars q P ≤ countScalars q Q :=
  filter_length_mono (allScalars q) P Q h

private theorem filter_length_zero {α : Type} (l : List α) (P : α → Bool)
    (h : ∀ x ∈ l, P x = false) :
    (l.filter P).length = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem filter_length_true {α : Type} (l : List α) :
    (l.filter (fun _ => true)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem countScalars_eq_zero (q : Nat) (P : Scalar q → Bool)
    (h : ∀ x, P x = false) :
    countScalars q P = 0 :=
  filter_length_zero (allScalars q) P (fun x _ => h x)

private theorem filter_length_or_le {α : Type} (l : List α) (P Q : α → Bool) :
    (l.filter (fun x => P x || Q x)).length ≤ (l.filter P).length + (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases P a <;> cases Q a <;> simp <;> omega

theorem countScalars_or_le (q : Nat) (P Q : Scalar q → Bool) :
    countScalars q (fun x => P x || Q x) ≤ countScalars q P + countScalars q Q :=
  filter_length_or_le (allScalars q) P Q

private theorem filter_eq_singleton_le_one {α : Type} [DecidableEq α] (r : α) :
    ∀ (l : List α), l.Nodup → (l.filter (fun x => decide (x = r))).length ≤ 1
  | [], _ => by simp
  | a :: as, hN => by
    rcases List.nodup_cons.mp hN with ⟨haNotIn, hasNodup⟩
    simp only [List.filter_cons]
    by_cases hEq : a = r
    · subst hEq
      simp only [decide_true, ↓reduceIte, List.length_cons]
      have hRest0 : (as.filter (fun x => decide (x = a))).length = 0 := by
        apply filter_length_zero
        intro x hx
        simp only [decide_eq_false_iff_not]
        intro hxa
        exact haNotIn (hxa ▸ hx)
      rw [hRest0]
      exact Nat.le_refl 1
    · simp only [decide_eq_false hEq]
      exact filter_eq_singleton_le_one r as hasNodup

theorem countScalars_eq_le_one (q : Nat) (r : Scalar q) :
    countScalars q (fun x => decide (x = r)) ≤ 1 :=
  filter_eq_singleton_le_one r (allScalars q) (allScalars_nodup q)

end Helpers

/-! ### 2. Univariate Polynomials & Finite Root Count Bounds over `[PrimeOrder q]` -/

section UnivariateRoots

variable {q : Nat} [PrimeOrder q]

/-- LSB-first evaluation of a univariate polynomial `c_0 + c_1*x + c_2*x^2 + ...`. -/
def evalPoly : List (Scalar q) → Scalar q → Scalar q
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Synthetic linear division quotient `(p(x) - p(r)) / (x - r)`. -/
def polyQuot : List (Scalar q) → Scalar q → List (Scalar q)
  | [], _ => []
  | [_], _ => []
  | _ :: cs, r => evalPoly cs r :: polyQuot cs r

theorem evalPoly_sub_eq_mul_polyQuot (p : List (Scalar q)) (r x : Scalar q) :
    evalPoly p x - evalPoly p r = (x - r) * evalPoly (polyQuot p r) x := by
  induction p with
  | nil => simp [evalPoly, polyQuot, Scalar.sub_self, Scalar.mul_zero]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [evalPoly, polyQuot, Scalar.mul_zero, Scalar.add_zero, Scalar.sub_self]
    | cons c1 rest =>
      change (c + x * evalPoly (c1 :: rest) x) - (c + r * evalPoly (c1 :: rest) r) =
        (x - r) * (evalPoly (c1 :: rest) r + x * evalPoly (polyQuot (c1 :: rest) r) x)
      have hCancelC : ∀ u v : Scalar q, (c + u) - (c + v) = u - v := by
        intro u v
        rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.neg_add,
            Scalar.add_comm c u, Scalar.add_assoc u c ((-c) + (-v)),
            ← Scalar.add_assoc c (-c) (-v), Scalar.add_right_neg, Scalar.zero_add]
      rw [hCancelC, Scalar.left_distrib]
      have hSwapX : (x - r) * (x * evalPoly (polyQuot (c1 :: rest) r) x) =
          x * ((x - r) * evalPoly (polyQuot (c1 :: rest) r) x) := by
        rw [← Scalar.mul_assoc, Scalar.mul_comm (x - r) x, Scalar.mul_assoc]
      rw [hSwapX, ← ih, Scalar.mul_sub, Scalar.sub_mul]
      let A := x * evalPoly (c1 :: rest) x
      let B := x * evalPoly (c1 :: rest) r
      let C := r * evalPoly (c1 :: rest) r
      change A - C = (B - C) + (A - B)
      rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
          Scalar.add_comm (B + -C) (A + -B),
          Scalar.add_assoc A (-B) (B + -C), ← Scalar.add_assoc (-B) B (-C),
          Scalar.add_left_neg, Scalar.zero_add]

private theorem polyQuot_length :
    ∀ (p : List (Scalar q)) (r : Scalar q), p ≠ [] → (polyQuot p r).length = p.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | _ :: c1 :: rest, r, _ => by
    simp only [polyQuot, List.length_cons]
    have ih := polyQuot_length (c1 :: rest) r (by simp)
    simp only [List.length_cons] at ih
    omega

private theorem polyQuot_ne_nil :
    ∀ (p : List (Scalar q)) (r : Scalar q), 2 ≤ p.length → polyQuot p r ≠ []
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | _ :: _ :: _, _, _ => by simp [polyQuot]

private theorem polyQuot_getLast :
    ∀ (p : List (Scalar q)) (r : Scalar q) (h2 : 2 ≤ p.length),
      (polyQuot p r).getLast (polyQuot_ne_nil p r h2) = p.getLast (by intro h; subst h; simp at h2)
  | [], _, h2 => by simp at h2
  | [_], _, h2 => by simp at h2
  | [_, c1], r, _ => by
    simp [polyQuot, evalPoly, Scalar.mul_zero, Scalar.add_zero]
  | _ :: c1 :: c2 :: rest, r, _ => by
    have ih := polyQuot_getLast (c1 :: c2 :: rest) r (by simp)
    simpa [polyQuot] using ih

/--
  **Theorem (Finite Univariate Root Count Bound over `[PrimeOrder q]`):**
  Every univariate polynomial `p` of degree `d = p.length - 1` with nonzero leading
  coefficient has at most `d` roots in `Scalar q`.
-/
theorem univariate_root_count_le_deg :
    ∀ (d : Nat) (p : List (Scalar q)) (hNe : p ≠ []),
      p.length - 1 = d →
      p.getLast hNe ≠ 0 →
      countScalars q (fun x => decide (evalPoly p x = 0)) ≤ d
  | 0, p, hNe, hDeg, hLead => by
    cases p with
    | nil => exact absurd rfl hNe
    | cons c cs =>
      cases cs with
      | nil =>
        have hc : c ≠ 0 := by simpa using hLead
        have hZero : countScalars q (fun x => decide (evalPoly [c] x = 0)) = 0 := by
          apply countScalars_eq_zero
          intro x
          simp [evalPoly, Scalar.mul_zero, Scalar.add_zero, hc]
        omega
      | cons _ _ => simp at hDeg
  | d + 1, p, hNe, hDeg, hLead => by
    by_cases hHasRoot : ∃ r : Scalar q, evalPoly p r = 0
    · rcases hHasRoot with ⟨r, hr⟩
      have hLen2 : 2 ≤ p.length := by
        cases p with
        | nil => exact absurd rfl hNe
        | cons _ cs =>
          cases cs with
          | nil => simp at hDeg
          | cons _ _ => simp
      let qPoly := polyQuot p r
      have hqNe : qPoly ≠ [] := polyQuot_ne_nil p r hLen2
      have hqDeg : qPoly.length - 1 = d := by
        have hql := polyQuot_length p r hNe
        dsimp only [qPoly]
        omega
      have hqLead : qPoly.getLast hqNe ≠ 0 := by
        rw [polyQuot_getLast p r hLen2]
        exact hLead
      have hSub : ∀ x : Scalar q,
          decide (evalPoly p x = 0) = true →
          (decide (x = r) || decide (evalPoly qPoly x = 0)) = true := by
        intro x hx
        simp only [decide_eq_true_eq] at hx
        have hFac := evalPoly_sub_eq_mul_polyQuot p r x
        rw [hx, hr, Scalar.sub_self] at hFac
        rcases (Scalar.mul_eq_zero_iff (x - r) (evalPoly qPoly x)).mp hFac.symm with h1 | h2
        · simp [Scalar.sub_eq_zero h1]
        · simp [h2]
      have hMono := countScalars_mono q
        (fun x => decide (evalPoly p x = 0))
        (fun x => decide (x = r) || decide (evalPoly qPoly x = 0))
        hSub
      have hOr := countScalars_or_le q
        (fun x => decide (x = r))
        (fun x => decide (evalPoly qPoly x = 0))
      have h1 := countScalars_eq_le_one q r
      have hIH := univariate_root_count_le_deg d qPoly hqNe hqDeg hqLead
      omega
    · have hZero : countScalars q (fun x => decide (evalPoly p x = 0)) = 0 := by
        apply countScalars_eq_zero
        intro x
        simp only [decide_eq_false_iff_not]
        intro hx
        exact hHasRoot ⟨x, hx⟩
      omega

/-- **Corollary (Degree-1 Root Bound):** For `a ≠ 0`, `a * x + b = 0` has at most `1` root in `Scalar q`. -/
theorem deg1_root_count_le_one (a b : Scalar q) (ha : a ≠ 0) :
    countScalars q (fun x => decide (a * x + b = 0)) ≤ 1 := by
  have h := univariate_root_count_le_deg 1 [b, a] (by simp) (by simp) (by simpa using ha)
  have hEq : (fun x : Scalar q => decide (a * x + b = 0)) =
      (fun x : Scalar q => decide (evalPoly [b, a] x = 0)) := by
    funext x
    congr 1
    simp only [evalPoly, Scalar.mul_zero, Scalar.add_zero, Scalar.mul_comm a x, Scalar.add_comm]
  rw [hEq]
  exact h

/-- **Corollary (Degree-2 Root Bound):** For `a ≠ 0`, `a * x^2 + b * x + c = 0` has at most `2` roots in `Scalar q`. -/
theorem deg2_root_count_le_two (a b c : Scalar q) (ha : a ≠ 0) :
    countScalars q (fun x => decide (a * (x * x) + b * x + c = 0)) ≤ 2 := by
  have h := univariate_root_count_le_deg 2 [c, b, a] (by simp) (by simp) (by simpa using ha)
  have hEq : (fun x : Scalar q => decide (a * (x * x) + b * x + c = 0)) =
      (fun x : Scalar q => decide (evalPoly [c, b, a] x = 0)) := by
    funext x
    congr 1
    simp only [evalPoly, Scalar.mul_zero, Scalar.add_zero]
    rw [Scalar.left_distrib, Scalar.mul_comm x b, Scalar.mul_comm x a,
        Scalar.mul_comm x (a * x), Scalar.mul_assoc a x x, Scalar.add_comm c, Scalar.add_comm (b * x)]
  rw [hEq]
  exact h

end UnivariateRoots

/-! ### 3. Multivariate Degree-≤2 & Affine-Quadratic Schwartz–Zippel Lemmas -/

section TupleSums

/-- Prepend a head value `x` to a tuple `xs : Fin m → α`. -/
def consVec {α : Type} {m : Nat} (x : α) (xs : Fin m → α) : Fin (m + 1) → α :=
  fun i => Fin.cases x xs i

/-- Tail of a tuple `v : Fin (m + 1) → α`, dropping coordinate `0`. -/
def tailVec {α : Type} {m : Nat} (v : Fin (m + 1) → α) : Fin m → α :=
  fun i => v i.succ

/-- Sum of a `List Nat`. -/
def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

private theorem sumNatList_const {q : Nat} (l : List (Scalar q)) (c : Nat) :
    sumNatList (l.map (fun _ => c)) = c * l.length := by
  induction l with
  | nil => simp [sumNatList]
  | cons _ xs ih =>
    simp only [List.map_cons, sumNatList, List.length_cons, ih, Nat.mul_succ]
    omega

private theorem sumNatList_add {q : Nat} (l : List (Scalar q)) (f g : Scalar q → Nat) :
    sumNatList (l.map (fun x => f x + g x)) = sumNatList (l.map f) + sumNatList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumNatList, ih]
    omega

private theorem sumNatList_scale {q : Nat} (l : List (Scalar q)) (c : Nat) (f : Scalar q → Nat) :
    sumNatList (l.map (fun x => c * f x)) = c * sumNatList (l.map f) := by
  induction l with
  | nil => simp [sumNatList]
  | cons x xs ih =>
    simp only [List.map_cons, sumNatList, ih, Nat.mul_add]

private theorem sumNatList_mono {q : Nat} (l : List (Scalar q)) (f g : Scalar q → Nat)
    (h : ∀ x, f x ≤ g x) :
    sumNatList (l.map f) ≤ sumNatList (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, sumNatList]
    have hx := h x
    omega

private theorem sumNatList_indicator_eq_filter {q : Nat} (l : List (Scalar q)) (P : Scalar q → Bool) :
    sumNatList (l.map (fun x => if P x then 1 else 0)) = (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumNatList, List.filter_cons, ih]
    cases P x <;> simp <;> omega

/-- Exact finite sum of `f : (Fin m → Scalar q) → Nat` over all `q^m` assignments in `(Scalar q)^m`. -/
def sumTuples (q : Nat) : (m : Nat) → ((Fin m → Scalar q) → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | m + 1, f =>
      sumTuples q m (fun vTail =>
        sumNatList ((allScalars q).map (fun v0 => f (consVec v0 vTail))))

theorem sumTuples_const (q : Nat) :
    ∀ (m c : Nat), sumTuples q m (fun _ => c) = c * q ^ m
  | 0, c => by simp [sumTuples]
  | m + 1, c => by
    dsimp only [sumTuples]
    have hMap : (fun (_ : Fin m → Scalar q) => sumNatList ((allScalars q).map (fun _ => c))) =
        (fun _ => c * q) := by
      funext _
      rw [sumNatList_const, allScalars_length]
    rw [hMap, sumTuples_const q m (c * q), Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm q (q ^ m), ← Nat.mul_assoc]

theorem sumTuples_add (q : Nat) :
    ∀ (m : Nat) (f g : (Fin m → Scalar q) → Nat),
      sumTuples q m (fun v => f v + g v) = sumTuples q m f + sumTuples q m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    dsimp only [sumTuples]
    have hEq : (fun vTail => sumNatList ((allScalars q).map (fun v0 => f (consVec v0 vTail) + g (consVec v0 vTail)))) =
        (fun vTail => sumNatList ((allScalars q).map (fun v0 => f (consVec v0 vTail))) +
                      sumNatList ((allScalars q).map (fun v0 => g (consVec v0 vTail)))) := by
      funext vTail
      exact sumNatList_add (allScalars q) (fun v0 => f (consVec v0 vTail)) (fun v0 => g (consVec v0 vTail))
    rw [hEq, sumTuples_add q m]

theorem sumTuples_scale (q : Nat) :
    ∀ (m c : Nat) (f : (Fin m → Scalar q) → Nat),
      sumTuples q m (fun v => c * f v) = c * sumTuples q m f
  | 0, _, _ => rfl
  | m + 1, c, f => by
    dsimp only [sumTuples]
    have hEq : (fun vTail => sumNatList ((allScalars q).map (fun v0 => c * f (consVec v0 vTail)))) =
        (fun vTail => c * sumNatList ((allScalars q).map (fun v0 => f (consVec v0 vTail)))) := by
      funext vTail
      exact sumNatList_scale (allScalars q) c (fun v0 => f (consVec v0 vTail))
    rw [hEq, sumTuples_scale q m]

theorem sumTuples_mono (q : Nat) :
    ∀ (m : Nat) (f g : (Fin m → Scalar q) → Nat),
      (∀ v, f v ≤ g v) → sumTuples q m f ≤ sumTuples q m g
  | 0, f, g, h => h _
  | m + 1, f, g, h => by
    dsimp only [sumTuples]
    apply sumTuples_mono q m
    intro vTail
    apply sumNatList_mono
    intro v0
    exact h (consVec v0 vTail)

/-- Exact count of assignments `v : Fin m → Scalar q` satisfying Boolean predicate `P`. -/
def countTuple (q : Nat) (m : Nat) (P : (Fin m → Scalar q) → Bool) : Nat :=
  sumTuples q m (fun v => if P v then 1 else 0)

theorem countTuple_le_pow (q : Nat) (m : Nat) (P : (Fin m → Scalar q) → Bool) :
    countTuple q m P ≤ q ^ m := by
  unfold countTuple
  calc sumTuples q m (fun v => if P v then 1 else 0)
      ≤ sumTuples q m (fun _ => 1) := by
        apply sumTuples_mono; intro v; cases P v <;> simp
    _ = 1 * q ^ m := sumTuples_const q m 1
    _ = q ^ m := Nat.one_mul _

theorem countTuple_succ (q : Nat) (m : Nat) (P : (Fin (m + 1) → Scalar q) → Bool) :
    countTuple q (m + 1) P =
    sumTuples q m (fun vTail => countScalars q (fun v0 => P (consVec v0 vTail))) := by
  unfold countTuple
  change sumTuples q m (fun vTail => sumNatList ((allScalars q).map (fun v0 => if P (consVec v0 vTail) then 1 else 0))) = _
  congr 1
  funext vTail
  exact sumNatList_indicator_eq_filter (allScalars q) (fun v0 => P (consVec v0 vTail))

end TupleSums

section MultivariateSZ

variable {q : Nat} [ValidGroupOrder q]

/-- Canonical upper-triangular representation of a multivariate polynomial of total degree `≤ 2`
    in `m` variables: `const + ∑_i lin i * v_i + ∑_{i ≤ j} quad i j * v_i * v_j`. -/
structure QuadPoly (q : Nat) (m : Nat) where
  const : Scalar q
  lin   : Fin m → Scalar q
  quad  : Fin m → Fin m → Scalar q

/-- A `QuadPoly` is formally zero iff its constant, linear, and upper-triangular quadratic coefficients vanish. -/
def QuadPoly.isZero {m : Nat} (P : QuadPoly q m) : Prop :=
  P.const = 0 ∧ (∀ i : Fin m, P.lin i = 0) ∧ (∀ i j : Fin m, i.val ≤ j.val → P.quad i j = 0)

/-- A `QuadPoly` is formally nonzero iff it is not `isZero`. -/
def QuadPoly.NonZero {m : Nat} (P : QuadPoly q m) : Prop := ¬ P.isZero

/-- A `QuadPoly` has total degree `≤ 1` (purely affine-linear). -/
def QuadPoly.isDeg1 {m : Nat} (P : QuadPoly q m) : Prop :=
  ∀ i j : Fin m, i.val ≤ j.val → P.quad i j = 0

/-- Restrict a `QuadPoly q (m + 1)` to its remaining `m` variables (setting `v_0 = 0`). -/
def QuadPoly.tail {m : Nat} (P : QuadPoly q (m + 1)) : QuadPoly q m where
  const := P.const
  lin   := fun i => P.lin i.succ
  quad  := fun i j => P.quad i.succ j.succ

/-- Linear coefficient of `v_0` as a degree-`≤ 1` `QuadPoly q m`: `lin 0 + ∑_j quad 0 (j+1) * v_{j+1}`. -/
def QuadPoly.linCoeff0 {m : Nat} (P : QuadPoly q (m + 1)) : QuadPoly q m where
  const := P.lin ⟨0, Nat.zero_lt_succ m⟩
  lin   := fun j => P.quad ⟨0, Nat.zero_lt_succ m⟩ j.succ
  quad  := fun _ _ => 0

theorem QuadPoly.linCoeff0_isDeg1 {m : Nat} (P : QuadPoly q (m + 1)) :
    P.linCoeff0.isDeg1 :=
  fun _ _ _ => rfl

/-- Recursive Horner evaluation of `QuadPoly q m` splitting off variable `0`:
    `eval P (v0, vTail) = Q_{0,0} * v0^2 + linCoeff0(vTail) * v0 + tail(vTail)`. -/
def QuadPoly.eval : {m : Nat} → QuadPoly q m → (Fin m → Scalar q) → Scalar q
  | 0, P, _ => P.const
  | m + 1, P, v =>
      let v0 := v ⟨0, Nat.zero_lt_succ m⟩
      let vT := tailVec v
      P.quad ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ * (v0 * v0) +
      P.linCoeff0.eval vT * v0 +
      P.tail.eval vT

theorem QuadPoly.eval_cons {m : Nat} (P : QuadPoly q (m + 1)) (v0 : Scalar q) (vT : Fin m → Scalar q) :
    P.eval (consVec v0 vT) =
    P.quad ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ * (v0 * v0) +
    P.linCoeff0.eval vT * v0 +
    P.tail.eval vT := rfl

theorem QuadPoly.eval_eq_zero_of_isZero :
    ∀ {m : Nat} (P : QuadPoly q m), P.isZero → ∀ v, P.eval v = 0
  | 0, P, hZ, _ => hZ.1
  | m + 1, P, hZ, v => by
    rcases hZ with ⟨hC, hL, hQ⟩
    change P.quad ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ * _ +
           P.linCoeff0.eval (tailVec v) * _ + P.tail.eval (tailVec v) = 0
    have hQ00 : P.quad ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = 0 :=
      hQ ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ (Nat.le_refl 0)
    have hLCZ : P.linCoeff0.isZero :=
      ⟨hL ⟨0, Nat.zero_lt_succ m⟩, fun j => hQ ⟨0, Nat.zero_lt_succ m⟩ j.succ (Nat.zero_le _), fun _ _ _ => rfl⟩
    have hTZ : P.tail.isZero :=
      ⟨hC, fun i => hL i.succ, fun i j hij => hQ i.succ j.succ (Nat.succ_le_succ hij)⟩
    rw [hQ00, QuadPoly.eval_eq_zero_of_isZero P.linCoeff0 hLCZ,
        QuadPoly.eval_eq_zero_of_isZero P.tail hTZ,
        Scalar.zero_mul, Scalar.zero_mul, Scalar.zero_add, Scalar.zero_add]

theorem QuadPoly.tail_nonzero_of_head_zero {m : Nat} (P : QuadPoly q (m + 1))
    (hNZ : P.NonZero)
    (hQ00 : P.quad ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = 0)
    (hLCZ : P.linCoeff0.isZero) :
    P.tail.NonZero := by
  intro hTZ
  apply hNZ
  refine ⟨hTZ.1, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact hLCZ.1
    · intro k; exact hTZ.2.1 k
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact hQ00
      | succ k => exact hLCZ.2.1 k
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        have hij' : i'.val ≤ j'.val := Nat.le_of_succ_le_succ hij
        exact hTZ.2.2 i' j' hij'

end MultivariateSZ

section PrimeSZ

variable {q : Nat} [PrimeOrder q]

/--
  **Theorem (Finite Multivariate Degree-≤1 Schwartz–Zippel Lemma):**
  Any nonzero affine-linear form `P : QuadPoly q m` (`P.isDeg1 ∧ P.NonZero`) satisfies
  `countTuple q m (fun v => decide (P.eval v = 0)) * q ≤ q ^ m`.
-/
theorem schwartz_zippel_deg1 :
    ∀ (m : Nat) (P : QuadPoly q m),
      P.isDeg1 → P.NonZero →
      countTuple q m (fun v => decide (P.eval v = 0)) * q ≤ q ^ m
  | 0, P, _, hNZ => by
    have hc : P.const ≠ 0 := by
      intro h0
      exact hNZ ⟨h0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [countTuple, sumTuples, QuadPoly.eval, hc]
  | m + 1, P, hDeg1, hNZ => by
    have hQ00 : P.quad ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = 0 :=
      hDeg1 ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ (Nat.le_refl 0)
    have hQ0s : ∀ j : Fin m, P.quad ⟨0, Nat.zero_lt_succ m⟩ j.succ = 0 :=
      fun j => hDeg1 ⟨0, Nat.zero_lt_succ m⟩ j.succ (Nat.zero_le _)
    have hLinEval : ∀ vT, P.linCoeff0.eval vT = P.lin ⟨0, Nat.zero_lt_succ m⟩ := by
      intro vT
      let c0 := P.lin ⟨0, Nat.zero_lt_succ m⟩
      have hSub : ∀ {k : Nat} (Q : QuadPoly q k),
          (∀ i, Q.lin i = 0) → (∀ i j, i.val ≤ j.val → Q.quad i j = 0) →
          ∀ v, Q.eval v = Q.const := by
        intro k
        induction k with
        | zero => intro Q _ _ _; rfl
        | succ k ih =>
          intro Q hL hQ v
          change Q.quad ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ * _ +
                 Q.linCoeff0.eval (tailVec v) * _ + Q.tail.eval (tailVec v) = Q.const
          have hLCZ : Q.linCoeff0.isZero :=
            ⟨hL ⟨0, Nat.zero_lt_succ k⟩, fun j => hQ ⟨0, Nat.zero_lt_succ k⟩ j.succ (Nat.zero_le _), fun _ _ _ => rfl⟩
          rw [hQ ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ (Nat.le_refl 0),
              QuadPoly.eval_eq_zero_of_isZero Q.linCoeff0 hLCZ,
              ih Q.tail (fun i => hL i.succ) (fun i j hij => hQ i.succ j.succ (Nat.succ_le_succ hij)),
              Scalar.zero_mul, Scalar.zero_mul, Scalar.zero_add, Scalar.zero_add]
          rfl
      exact hSub P.linCoeff0 hQ0s (fun _ _ _ => rfl) vT
    by_cases hL0 : P.lin ⟨0, Nat.zero_lt_succ m⟩ = 0
    · -- `v_0` does not appear: recurse on `P.tail`!
      have hLCZ : P.linCoeff0.isZero := ⟨hL0, hQ0s, fun _ _ _ => rfl⟩
      have hTailNZ : P.tail.NonZero := P.tail_nonzero_of_head_zero hNZ hQ00 hLCZ
      have hTailDeg1 : P.tail.isDeg1 := fun i j hij => hDeg1 i.succ j.succ (Nat.succ_le_succ hij)
      have hEvalDrop : ∀ v0 vT, P.eval (consVec v0 vT) = P.tail.eval vT := by
        intro v0 vT
        rw [QuadPoly.eval_cons, hQ00, hLinEval vT, hL0,
            Scalar.zero_mul, Scalar.zero_mul, Scalar.zero_add, Scalar.zero_add]
      have hCountEq : countTuple q (m + 1) (fun v => decide (P.eval v = 0)) =
          q * countTuple q m (fun vT => decide (P.tail.eval vT = 0)) := by
        rw [countTuple_succ]
        have hInner : ∀ vT,
            countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0)) =
            q * (if decide (P.tail.eval vT = 0) then 1 else 0) := by
          intro vT
          have hP : (fun v0 => decide (P.eval (consVec v0 vT) = 0)) =
              (fun _ => decide (P.tail.eval vT = 0)) := by
            funext v0; rw [hEvalDrop v0 vT]
          rw [hP]
          unfold countScalars
          by_cases ht : P.tail.eval vT = 0
          · simp only [ht, decide_true, ↓reduceIte, Nat.mul_one, filter_length_true, allScalars_length]
          · simp [ht]
        have hFn : (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) =
            (fun vT => q * (if decide (P.tail.eval vT = 0) then 1 else 0)) := funext hInner
        rw [hFn, sumTuples_scale]
        rfl
      rw [hCountEq]
      have hIH := schwartz_zippel_deg1 m P.tail hTailDeg1 hTailNZ
      calc q * countTuple q m (fun vT => decide (P.tail.eval vT = 0)) * q
          = q * (countTuple q m (fun vT => decide (P.tail.eval vT = 0)) * q) := Nat.mul_assoc _ _ _
        _ ≤ q * q ^ m := Nat.mul_le_mul_left q hIH
        _ = q ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    · -- `P.lin 0 ≠ 0`: for every `vTail`, at most 1 root `v_0`!
      rw [countTuple_succ]
      have hBound : sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) ≤ q ^ m := by
        calc sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0)))
            ≤ sumTuples q m (fun _ => 1) := by
              apply sumTuples_mono
              intro vT
              have hEq : (fun v0 => decide (P.eval (consVec v0 vT) = 0)) =
                  (fun v0 => decide (P.lin ⟨0, Nat.zero_lt_succ m⟩ * v0 + P.tail.eval vT = 0)) := by
                funext v0
                rw [QuadPoly.eval_cons, hQ00, hLinEval vT, Scalar.zero_mul, Scalar.zero_add]
              rw [hEq]
              exact deg1_root_count_le_one _ _ hL0
          _ = 1 * q ^ m := sumTuples_const q m 1
          _ = q ^ m := Nat.one_mul _
      calc sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) * q
          ≤ q ^ m * q := Nat.mul_le_mul_right q hBound
        _ = q ^ (m + 1) := (Nat.pow_succ q m).symm

/--
  **Theorem (Finite Multivariate Degree-≤2 Schwartz–Zippel Lemma):**
  For ANY nonzero quadratic polynomial `P : QuadPoly q m` of total degree `≤ 2` in `m`
  variables over `[PrimeOrder q]`:
    `countTuple q m (fun v => decide (P.eval v = 0)) * q ≤ 2 * q ^ m`
  (equivalently, for `m ≥ 1`, at most `2 * q ^ (m - 1)` roots out of `q ^ m` assignments!).
-/
theorem schwartz_zippel_deg2 :
    ∀ (m : Nat) (P : QuadPoly q m),
      P.NonZero →
      countTuple q m (fun v => decide (P.eval v = 0)) * q ≤ 2 * q ^ m
  | 0, P, hNZ => by
    have hc : P.const ≠ 0 := by
      intro h0
      exact hNZ ⟨h0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [countTuple, sumTuples, QuadPoly.eval, hc]
  | m + 1, P, hNZ => by
    by_cases hQ00 : P.quad ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = 0
    · by_cases hLCZ : P.linCoeff0.isZero
      · -- Case C: `v_0` does not appear at all; recurse on `P.tail`!
        have hTailNZ : P.tail.NonZero := P.tail_nonzero_of_head_zero hNZ hQ00 hLCZ
        have hEvalDrop : ∀ v0 vT, P.eval (consVec v0 vT) = P.tail.eval vT := by
          intro v0 vT
          rw [QuadPoly.eval_cons, hQ00, QuadPoly.eval_eq_zero_of_isZero P.linCoeff0 hLCZ vT,
              Scalar.zero_mul, Scalar.zero_mul, Scalar.zero_add, Scalar.zero_add]
        have hCountEq : countTuple q (m + 1) (fun v => decide (P.eval v = 0)) =
            q * countTuple q m (fun vT => decide (P.tail.eval vT = 0)) := by
          rw [countTuple_succ]
          have hInner : ∀ vT,
              countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0)) =
              q * (if decide (P.tail.eval vT = 0) then 1 else 0) := by
            intro vT
            have hP : (fun v0 => decide (P.eval (consVec v0 vT) = 0)) =
                (fun _ => decide (P.tail.eval vT = 0)) := by
              funext v0; rw [hEvalDrop v0 vT]
            rw [hP]
            unfold countScalars
            by_cases ht : P.tail.eval vT = 0
            · simp only [ht, decide_true, ↓reduceIte, Nat.mul_one, filter_length_true, allScalars_length]
            · simp [ht]
          have hFn : (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) =
              (fun vT => q * (if decide (P.tail.eval vT = 0) then 1 else 0)) := funext hInner
          rw [hFn, sumTuples_scale]
          rfl
        rw [hCountEq]
        have hIH := schwartz_zippel_deg2 m P.tail hTailNZ
        calc q * countTuple q m (fun vT => decide (P.tail.eval vT = 0)) * q
            = q * (countTuple q m (fun vT => decide (P.tail.eval vT = 0)) * q) := Nat.mul_assoc _ _ _
          _ ≤ q * (2 * q ^ m) := Nat.mul_le_mul_left q hIH
          _ = 2 * q ^ (m + 1) := by
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc, Nat.mul_comm q (q ^ m)]
      · -- Case B: `P.quad 0 0 = 0` and `P.linCoeff0` is a nonzero degree-≤1 polynomial in `m` vars!
        have hLCNZ : P.linCoeff0.NonZero := hLCZ
        have hDeg1Bound := schwartz_zippel_deg1 m P.linCoeff0 P.linCoeff0_isDeg1 hLCNZ
        rw [countTuple_succ]
        have hBound : sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) ≤
            q * countTuple q m (fun vT => decide (P.linCoeff0.eval vT = 0)) + q ^ m := by
          have hStep : sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) ≤
              sumTuples q m (fun vT => q * (if decide (P.linCoeff0.eval vT = 0) then 1 else 0) + 1) := by
            apply sumTuples_mono
            intro vT
            by_cases hL : P.linCoeff0.eval vT = 0
            · simp only [hL, decide_true, ↓reduceIte, Nat.mul_one]
              exact Nat.le_trans (countScalars_le_q q _) (Nat.le_succ q)
            · simp only [decide_eq_false hL, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
              have hEq : (fun v0 => decide (P.eval (consVec v0 vT) = 0)) =
                  (fun v0 => decide (P.linCoeff0.eval vT * v0 + P.tail.eval vT = 0)) := by
                funext v0
                rw [QuadPoly.eval_cons, hQ00, Scalar.zero_mul, Scalar.zero_add]
              rw [hEq]
              exact deg1_root_count_le_one _ _ hL
          rw [sumTuples_add, sumTuples_scale, sumTuples_const, Nat.one_mul] at hStep
          exact hStep
        have hBound2 : sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) ≤ 2 * q ^ m := by
          have hSwap : q * countTuple q m (fun vT => decide (P.linCoeff0.eval vT = 0)) ≤ q ^ m := by
            rw [Nat.mul_comm]; exact hDeg1Bound
          omega
        calc sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) * q
            ≤ (2 * q ^ m) * q := Nat.mul_le_mul_right q hBound2
          _ = 2 * q ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
    · -- Case A: `P.quad 0 0 ≠ 0`: for every `vTail`, at most `2` roots `v_0`!
      rw [countTuple_succ]
      have hBound : sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) ≤ 2 * q ^ m := by
        calc sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0)))
            ≤ sumTuples q m (fun _ => 2) := by
              apply sumTuples_mono
              intro vT
              have hEq : (fun v0 => decide (P.eval (consVec v0 vT) = 0)) =
                  (fun v0 => decide (P.quad ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ * (v0 * v0) +
                                     P.linCoeff0.eval vT * v0 + P.tail.eval vT = 0)) := by
                funext v0; rw [QuadPoly.eval_cons]
              rw [hEq]
              exact deg2_root_count_le_two _ _ _ hQ00
          _ = 2 * q ^ m := sumTuples_const q m 2
      calc sumTuples q m (fun vT => countScalars q (fun v0 => decide (P.eval (consVec v0 vT) = 0))) * q
          ≤ (2 * q ^ m) * q := Nat.mul_le_mul_right q hBound
        _ = 2 * q ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- Direct `(m ≥ 1)` form of `schwartz_zippel_deg2`: root count `≤ 2 * q ^ (m - 1)`. -/
theorem schwartz_zippel_deg2_count {m : Nat} (hm : 1 ≤ m) (P : QuadPoly q m) (hNZ : P.NonZero) :
    countTuple q m (fun v => decide (P.eval v = 0)) ≤ 2 * q ^ (m - 1) := by
  have h := schwartz_zippel_deg2 m P hNZ
  have hPow : q ^ m = q ^ (m - 1) * q := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  rw [hPow, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (ValidGroupOrder.pos q)

/-! ### 4. Affine-Quadratic Polynomials (`P_0(x) + ∑_j P_j(x) * y_j`, Total Degree `≤ 3`) -/

/-- Exact dot product `∑_{i < k} f i * y i` over `Fin k`. -/
def finDot : {k : Nat} → (Fin k → Scalar q) → (Fin k → Scalar q) → Scalar q
  | 0, _, _ => 0
  | _ + 1, f, y => f ⟨0, Nat.zero_lt_succ _⟩ * y ⟨0, Nat.zero_lt_succ _⟩ + finDot (tailVec f) (tailVec y)

/-- A multivariate polynomial of the form `P(x, y) = base(x) + ∑_{j < k} coeffY j (x) * y_j`
    where `base` and each `coeffY j` are `QuadPoly q n` (degree `≤ 2` in `x`, affine-linear in `y`,
    hence total degree `≤ 3` in `(x, y)`, and total degree `≤ 2` when each `coeffY j` is degree `≤ 1`). -/
structure AffineQuadPoly (q : Nat) (n k : Nat) where
  base   : QuadPoly q n
  coeffY : Fin k → QuadPoly q n

def AffineQuadPoly.isZero {n k : Nat} (P : AffineQuadPoly q n k) : Prop :=
  P.base.isZero ∧ ∀ j : Fin k, (P.coeffY j).isZero

def AffineQuadPoly.NonZero {n k : Nat} (P : AffineQuadPoly q n k) : Prop := ¬ P.isZero

def AffineQuadPoly.eval {n k : Nat} (P : AffineQuadPoly q n k)
    (x : Fin n → Scalar q) (y : Fin k → Scalar q) : Scalar q :=
  P.base.eval x + finDot (fun j => (P.coeffY j).eval x) y

/-- Exact count of root pairs `(x, y) ∈ (Scalar q)^n × (Scalar q)^k` where `P.eval x y = 0`. -/
def countAffineQuad (q : Nat) [PrimeOrder q] (n k : Nat) (P : AffineQuadPoly q n k) : Nat :=
  sumTuples q n (fun x => countTuple q k (fun y => decide (P.eval x y = 0)))

/-- Auxiliary: for a fixed `x`, `y ↦ P.eval x y` equals evaluating a degree-`≤ 1` `QuadPoly q k`. -/
def AffineQuadPoly.asLinearInY {n k : Nat} (P : AffineQuadPoly q n k) (x : Fin n → Scalar q) :
    QuadPoly q k where
  const := P.base.eval x
  lin   := fun j => (P.coeffY j).eval x
  quad  := fun _ _ => 0

private theorem quadPoly_deg1_eval_eq_finDot :
    ∀ {k : Nat} (c : Scalar q) (f y : Fin k → Scalar q),
      (QuadPoly.mk c f (fun _ _ => 0)).eval y = c + finDot f y
  | 0, c, _, _ => by simp [QuadPoly.eval, finDot, Scalar.add_zero]
  | k + 1, c, f, y => by
    change 0 * _ + (QuadPoly.mk (f ⟨0, Nat.zero_lt_succ k⟩) (fun _ => 0) (fun _ _ => 0)).eval (tailVec y) * _ +
           (QuadPoly.mk c (tailVec f) (fun _ _ => 0)).eval (tailVec y) =
           c + (f ⟨0, Nat.zero_lt_succ k⟩ * y ⟨0, Nat.zero_lt_succ k⟩ + finDot (tailVec f) (tailVec y))
    have hConstEval : ∀ {m : Nat} (a : Scalar q) (v : Fin m → Scalar q),
        (QuadPoly.mk a (fun _ => 0) (fun _ _ => 0)).eval v = a := by
      intro m
      induction m with
      | zero => intro a _; rfl
      | succ m ih =>
        intro a v
        change 0 * _ + (QuadPoly.mk 0 (fun _ => 0) (fun _ _ => 0)).eval (tailVec v) * _ +
               (QuadPoly.mk a (fun _ => 0) (fun _ _ => 0)).eval (tailVec v) = a
        rw [ih 0, ih a, Scalar.zero_mul, Scalar.zero_mul, Scalar.zero_add, Scalar.zero_add]
    rw [hConstEval, quadPoly_deg1_eval_eq_finDot c (tailVec f) (tailVec y),
        Scalar.zero_mul, Scalar.zero_add,
        Scalar.add_comm (f ⟨0, Nat.zero_lt_succ k⟩ * y ⟨0, Nat.zero_lt_succ k⟩) (c + finDot (tailVec f) (tailVec y)),
        Scalar.add_assoc c (finDot (tailVec f) (tailVec y)),
        Scalar.add_comm (finDot (tailVec f) (tailVec y))]

theorem AffineQuadPoly.eval_eq_asLinearInY {n k : Nat} (P : AffineQuadPoly q n k)
    (x : Fin n → Scalar q) (y : Fin k → Scalar q) :
    P.eval x y = (P.asLinearInY x).eval y :=
  (quadPoly_deg1_eval_eq_finDot (P.base.eval x) (fun j => (P.coeffY j).eval x) y).symm

/--
  **Theorem (Affine-Quadratic Schwartz–Zippel Bound — Total Degree `≤ 3`):**
  For any nonzero `P : AffineQuadPoly q n k`, the exact root count in `(Scalar q)^{n+k}` satisfies
    `countAffineQuad q n k P * q ≤ 3 * q ^ (n + k)` (probability `≤ 3 / q`).
-/
theorem schwartz_zippel_affine_quad {n k : Nat} (P : AffineQuadPoly q n k) (hNZ : P.NonZero) :
    countAffineQuad q n k P * q ≤ 3 * q ^ (n + k) := by
  by_cases hAllY : ∀ j : Fin k, (P.coeffY j).isZero
  · -- `y` does not appear: `P(x, y) = P.base.eval x` with `P.base.NonZero`!
    have hBaseNZ : P.base.NonZero := fun hBZ => hNZ ⟨hBZ, hAllY⟩
    have hEvalDrop : ∀ x y, P.eval x y = P.base.eval x := by
      intro x y
      unfold AffineQuadPoly.eval
      have hDot0 : ∀ {m : Nat} (f g : Fin m → Scalar q), (∀ i, f i = 0) → finDot f g = 0 := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ih =>
          intro f g hf
          simp only [finDot, hf ⟨0, Nat.zero_lt_succ m⟩, Scalar.zero_mul, Scalar.zero_add]
          exact ih (tailVec f) (tailVec g) (fun i => hf i.succ)
      rw [hDot0 _ _ (fun j => QuadPoly.eval_eq_zero_of_isZero (P.coeffY j) (hAllY j) x), Scalar.add_zero]
    have hCountEq : countAffineQuad q n k P =
        q ^ k * countTuple q n (fun x => decide (P.base.eval x = 0)) := by
      unfold countAffineQuad
      have hInner : ∀ x, countTuple q k (fun y => decide (P.eval x y = 0)) =
          q ^ k * (if decide (P.base.eval x = 0) then 1 else 0) := by
        intro x
        have hP : (fun y => decide (P.eval x y = 0)) = (fun _ => decide (P.base.eval x = 0)) := by
          funext y; rw [hEvalDrop x y]
        rw [hP]
        unfold countTuple
        by_cases hx : P.base.eval x = 0
        · simp [hx, sumTuples_const]
        · simp [hx, sumTuples_const]
      have hFn : (fun x => countTuple q k (fun y => decide (P.eval x y = 0))) =
          (fun x => q ^ k * (if decide (P.base.eval x = 0) then 1 else 0)) := funext hInner
      rw [hFn, sumTuples_scale]
      rfl
    rw [hCountEq]
    have hSZ := schwartz_zippel_deg2 n P.base hBaseNZ
    calc q ^ k * countTuple q n (fun x => decide (P.base.eval x = 0)) * q
        = q ^ k * (countTuple q n (fun x => decide (P.base.eval x = 0)) * q) := Nat.mul_assoc _ _ _
      _ ≤ q ^ k * (2 * q ^ n) := Nat.mul_le_mul_left _ hSZ
      _ = 2 * q ^ (n + k) := by
        rw [Nat.pow_add, Nat.mul_comm (q ^ k) (2 * q ^ n), Nat.mul_assoc]
      _ ≤ 3 * q ^ (n + k) := Nat.mul_le_mul_right _ (by decide)
  · -- Some `j0 : Fin k` has `(P.coeffY j0).NonZero`!
    have hEx : ∃ j0 : Fin k, (P.coeffY j0).NonZero := by
      by_cases hE : ∃ j0 : Fin k, ¬ (P.coeffY j0).isZero
      · exact hE
      · exfalso; apply hAllY; intro j
        by_cases hj : (P.coeffY j).isZero
        · exact hj
        · exact absurd ⟨j, hj⟩ hE
    rcases hEx with ⟨j0, hj0NZ⟩
    have hPerX : ∀ x : Fin n → Scalar q,
        countTuple q k (fun y => decide (P.eval x y = 0)) * q ≤
        q ^ k + (q ^ k * q) * (if decide ((P.coeffY j0).eval x = 0) then 1 else 0) := by
      intro x
      by_cases hx : (P.coeffY j0).eval x = 0
      · simp only [hx, decide_true, ↓reduceIte, Nat.mul_one]
        have hLe := countTuple_le_pow q k (fun y => decide (P.eval x y = 0))
        have hMul := Nat.mul_le_mul_right q hLe
        omega
      · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        have hLinNZ : (P.asLinearInY x).NonZero := by
          intro hZ
          exact hx (hZ.2.1 j0)
        have hEq : (fun y => decide (P.eval x y = 0)) =
            (fun y => decide ((P.asLinearInY x).eval y = 0)) := by
          funext y; rw [P.eval_eq_asLinearInY x y]
        rw [hEq]
        exact schwartz_zippel_deg1 k (P.asLinearInY x) (fun _ _ _ => rfl) hLinNZ
    have hSum : countAffineQuad q n k P * q ≤
        q ^ k * q ^ n + q ^ k * (countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) * q) := by
      unfold countAffineQuad
      have hMulIn : sumTuples q n (fun x => countTuple q k (fun y => decide (P.eval x y = 0))) * q =
          sumTuples q n (fun x => countTuple q k (fun y => decide (P.eval x y = 0)) * q) := by
        rw [Nat.mul_comm, ← sumTuples_scale]
        congr 1; funext x; rw [Nat.mul_comm]
      rw [hMulIn]
      have hStep := sumTuples_mono q n _ _ hPerX
      rw [sumTuples_add, sumTuples_const, sumTuples_scale] at hStep
      change _ ≤ q ^ k * q ^ n + (q ^ k * q) * countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) at hStep
      have hAssoc : (q ^ k * q) * countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) =
          q ^ k * (countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) * q) := by
        rw [Nat.mul_assoc, Nat.mul_comm q]
      rwa [hAssoc] at hStep
    have hSZ := schwartz_zippel_deg2 n (P.coeffY j0) hj0NZ
    calc countAffineQuad q n k P * q
        ≤ q ^ k * q ^ n + q ^ k * (countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) * q) := hSum
      _ ≤ q ^ k * q ^ n + q ^ k * (2 * q ^ n) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hSZ) _
      _ = 3 * q ^ (n + k) := by
        rw [Nat.pow_add, Nat.mul_comm (q ^ k) (q ^ n), Nat.mul_comm (q ^ k) (2 * q ^ n),
            Nat.mul_assoc 2 (q ^ n) (q ^ k)]
        omega

/--
  **Theorem (Affine-Quadratic Degree-≤2 Tight Bound):**
  When every `P.coeffY j` has degree `≤ 1` in `x` (so `P(x, y)` has total degree `≤ 2`),
  the exact root count satisfies `countAffineQuad q n k P * q ≤ 2 * q ^ (n + k)` (probability `≤ 2 / q`)!
-/
theorem schwartz_zippel_affine_quad_deg2 {n k : Nat} (P : AffineQuadPoly q n k) (hNZ : P.NonZero)
    (hLinY : ∀ j : Fin k, (P.coeffY j).isDeg1) :
    countAffineQuad q n k P * q ≤ 2 * q ^ (n + k) := by
  by_cases hAllY : ∀ j : Fin k, (P.coeffY j).isZero
  · have hBaseNZ : P.base.NonZero := fun hBZ => hNZ ⟨hBZ, hAllY⟩
    have hEvalDrop : ∀ x y, P.eval x y = P.base.eval x := by
      intro x y
      unfold AffineQuadPoly.eval
      have hDot0 : ∀ {m : Nat} (f g : Fin m → Scalar q), (∀ i, f i = 0) → finDot f g = 0 := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ih =>
          intro f g hf
          simp only [finDot, hf ⟨0, Nat.zero_lt_succ m⟩, Scalar.zero_mul, Scalar.zero_add]
          exact ih (tailVec f) (tailVec g) (fun i => hf i.succ)
      rw [hDot0 _ _ (fun j => QuadPoly.eval_eq_zero_of_isZero (P.coeffY j) (hAllY j) x), Scalar.add_zero]
    have hCountEq : countAffineQuad q n k P =
        q ^ k * countTuple q n (fun x => decide (P.base.eval x = 0)) := by
      unfold countAffineQuad
      have hInner : ∀ x, countTuple q k (fun y => decide (P.eval x y = 0)) =
          q ^ k * (if decide (P.base.eval x = 0) then 1 else 0) := by
        intro x
        have hP : (fun y => decide (P.eval x y = 0)) = (fun _ => decide (P.base.eval x = 0)) := by
          funext y; rw [hEvalDrop x y]
        rw [hP]
        unfold countTuple
        by_cases hx : P.base.eval x = 0 <;> simp [hx, sumTuples_const]
      have hFn : (fun x => countTuple q k (fun y => decide (P.eval x y = 0))) =
          (fun x => q ^ k * (if decide (P.base.eval x = 0) then 1 else 0)) := funext hInner
      rw [hFn, sumTuples_scale]
      rfl
    rw [hCountEq]
    have hSZ := schwartz_zippel_deg2 n P.base hBaseNZ
    calc q ^ k * countTuple q n (fun x => decide (P.base.eval x = 0)) * q
        = q ^ k * (countTuple q n (fun x => decide (P.base.eval x = 0)) * q) := Nat.mul_assoc _ _ _
      _ ≤ q ^ k * (2 * q ^ n) := Nat.mul_le_mul_left _ hSZ
      _ = 2 * q ^ (n + k) := by
        rw [Nat.pow_add, Nat.mul_comm (q ^ k) (2 * q ^ n), Nat.mul_assoc]
  · have hEx : ∃ j0 : Fin k, (P.coeffY j0).NonZero := by
      by_cases hE : ∃ j0 : Fin k, ¬ (P.coeffY j0).isZero
      · exact hE
      · exfalso; apply hAllY; intro j
        by_cases hj : (P.coeffY j).isZero
        · exact hj
        · exact absurd ⟨j, hj⟩ hE
    rcases hEx with ⟨j0, hj0NZ⟩
    have hPerX : ∀ x : Fin n → Scalar q,
        countTuple q k (fun y => decide (P.eval x y = 0)) * q ≤
        q ^ k + (q ^ k * q) * (if decide ((P.coeffY j0).eval x = 0) then 1 else 0) := by
      intro x
      by_cases hx : (P.coeffY j0).eval x = 0
      · simp only [hx, decide_true, ↓reduceIte, Nat.mul_one]
        have hMul := Nat.mul_le_mul_right q (countTuple_le_pow q k (fun y => decide (P.eval x y = 0)))
        omega
      · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        have hLinNZ : (P.asLinearInY x).NonZero := fun hZ => hx (hZ.2.1 j0)
        have hEq : (fun y => decide (P.eval x y = 0)) =
            (fun y => decide ((P.asLinearInY x).eval y = 0)) := by
          funext y; rw [P.eval_eq_asLinearInY x y]
        rw [hEq]
        exact schwartz_zippel_deg1 k (P.asLinearInY x) (fun _ _ _ => rfl) hLinNZ
    have hSum : countAffineQuad q n k P * q ≤
        q ^ k * q ^ n + q ^ k * (countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) * q) := by
      unfold countAffineQuad
      have hMulIn : sumTuples q n (fun x => countTuple q k (fun y => decide (P.eval x y = 0))) * q =
          sumTuples q n (fun x => countTuple q k (fun y => decide (P.eval x y = 0)) * q) := by
        rw [Nat.mul_comm, ← sumTuples_scale]
        congr 1; funext x; rw [Nat.mul_comm]
      rw [hMulIn]
      have hStep := sumTuples_mono q n _ _ hPerX
      rw [sumTuples_add, sumTuples_const, sumTuples_scale] at hStep
      change _ ≤ q ^ k * q ^ n + (q ^ k * q) * countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) at hStep
      have hAssoc : (q ^ k * q) * countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) =
          q ^ k * (countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) * q) := by
        rw [Nat.mul_assoc, Nat.mul_comm q]
      rwa [hAssoc] at hStep
    have hSZ := schwartz_zippel_deg1 n (P.coeffY j0) (hLinY j0) hj0NZ
    calc countAffineQuad q n k P * q
        ≤ q ^ k * q ^ n + q ^ k * (countTuple q n (fun x => decide ((P.coeffY j0).eval x = 0)) * q) := hSum
      _ ≤ q ^ k * q ^ n + q ^ k * q ^ n := Nat.add_le_add_left (Nat.mul_le_mul_left _ hSZ) _
      _ = 2 * q ^ (n + k) := by
        rw [Nat.pow_add, Nat.mul_comm (q ^ k) (q ^ n)]
        omega

end PrimeSZ

/-! ### 5. CMZ14 `MAC_GGM` Algebraic Group Model (AGM) EUF-CMA Unforgeability -/

section CmzAgmReduction

variable {q : Nat} [PrimeOrder q]

/-- A single CMZ14 MAC oracle query `(m1, m2)`. -/
structure CmzQuery (q : Nat) where
  m1 : Scalar q
  m2 : Scalar q

/--
  Algebraic Group Model (AGM) forgery representation after `Q` MAC queries:
  expresses the forged tag `(U*, V*)` as explicit linear combinations of all
  group elements seen by the adversary `{G, H, cX0, x1Pub, x2Pub} ∪ {U_i, V_i}_{i < Q}`,
  together with claimed fresh attributes `(m1Star, m2Star)`.
-/
structure AgmForgeryRep (q : Nat) (Q : Nat) where
  queries : Fin Q → CmzQuery q
  m1Star  : Scalar q
  m2Star  : Scalar q
  uG      : Scalar q
  uH      : Scalar q
  uC      : Scalar q
  uX1     : Scalar q
  uX2     : Scalar q
  uU      : Fin Q → Scalar q
  uV      : Fin Q → Scalar q
  vG      : Scalar q
  vH      : Scalar q
  vC      : Scalar q
  vX1     : Scalar q
  vX2     : Scalar q
  vU      : Fin Q → Scalar q
  vV      : Fin Q → Scalar q

/-- Non-triviality condition: `U*` has at least one nonzero AGM basis coefficient. -/
def AgmForgeryRep.uNonZero {Q : Nat} (rep : AgmForgeryRep q Q) : Prop :=
  rep.uG ≠ 0 ∨ rep.uH ≠ 0 ∨ rep.uC ≠ 0 ∨ rep.uX1 ≠ 0 ∨ rep.uX2 ≠ 0 ∨
  (∃ i : Fin Q, rep.uU i ≠ 0) ∨ (∃ i : Fin Q, rep.uV i ≠ 0)

/-- Freshness condition: `(m1Star, m2Star)` differs from every queried pair `(m1_i, m2_i)`. -/
def AgmForgeryRep.isFresh {Q : Nat} (rep : AgmForgeryRep q Q) : Prop :=
  ∀ i : Fin Q, rep.m1Star ≠ (rep.queries i).m1 ∨ rep.m2Star ≠ (rep.queries i).m2

/-- Degree-≤1 `U*` condition (uses only `{G, H, U_i}` so `forgeryPoly` has total degree `≤ 2`). -/
def AgmForgeryRep.uDeg1InKey {Q : Nat} (rep : AgmForgeryRep q Q) : Prop :=
  rep.uC = 0 ∧ rep.uX1 = 0 ∧ rep.uX2 = 0 ∧ ∀ i : Fin Q, rep.uV i = 0

/-- Pack secret key `(x0, x1, x2, x0_blind)` into `Fin 4 → Scalar q`. -/
def packKey (x0 x1 x2 x0b : Scalar q) : Fin 4 → Scalar q
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x0b

/-- Pack generator discrete log `h_dlog` and `Q` MAC nonces `b_0..b_{Q-1}` into `Fin (1 + Q) → Scalar q`. -/
def packRand {Q : Nat} (hDlog : Scalar q) (b : Fin Q → Scalar q) : Fin (1 + Q) → Scalar q :=
  fun j => Fin.cases hDlog b (j.cast (Nat.add_comm 1 Q))

/-- Constant (`h = 0, b = 0`) slice of `forgeryPoly`: `vG + vC*x0 - S* * (uG + uC*x0)`. -/
def forgeryPolyBase {Q : Nat} (rep : AgmForgeryRep q Q) : QuadPoly q 4 where
  const := rep.vG
  lin
    | ⟨0, _⟩ => rep.vC - rep.uG
    | ⟨1, _⟩ => -(rep.m1Star * rep.uG)
    | ⟨2, _⟩ => -(rep.m2Star * rep.uG)
    | ⟨3, _⟩ => 0
  quad
    | ⟨0, _⟩, ⟨0, _⟩ => -rep.uC
    | ⟨0, _⟩, ⟨1, _⟩ => -(rep.m1Star * rep.uC)
    | ⟨0, _⟩, ⟨2, _⟩ => -(rep.m2Star * rep.uC)
    | _, _ => 0

/-- `h_dlog`-coefficient slice of `forgeryPoly`:
    `vH + vC*x0b + vX1*x1 + vX2*x2 - S* * (uH + uC*x0b + uX1*x1 + uX2*x2)`. -/
def forgeryPolyH {Q : Nat} (rep : AgmForgeryRep q Q) : QuadPoly q 4 where
  const := rep.vH
  lin
    | ⟨0, _⟩ => -rep.uH
    | ⟨1, _⟩ => rep.vX1 - rep.m1Star * rep.uH
    | ⟨2, _⟩ => rep.vX2 - rep.m2Star * rep.uH
    | ⟨3, _⟩ => rep.vC
  quad i j :=
    match i.val, j.val with
    | 0, 1 => -rep.uX1
    | 0, 2 => -rep.uX2
    | 0, 3 => -rep.uC
    | 1, 1 => -(rep.m1Star * rep.uX1)
    | 1, 2 => -(rep.m1Star * rep.uX2 + rep.m2Star * rep.uX1)
    | 1, 3 => -(rep.m1Star * rep.uC)
    | 2, 2 => -(rep.m2Star * rep.uX2)
    | 2, 3 => -(rep.m2Star * rep.uC)
    | _, _ => 0

/-- `b_i`-coefficient slice of `forgeryPoly`:
    `vU_i + vV_i * M_i - S* * (uU_i + uV_i * M_i)`. -/
def forgeryPolyBi {Q : Nat} (rep : AgmForgeryRep q Q) (i : Fin Q) : QuadPoly q 4 where
  const := rep.vU i
  lin
    | ⟨0, _⟩ => rep.vV i - rep.uU i
    | ⟨1, _⟩ => rep.vV i * (rep.queries i).m1 - rep.m1Star * rep.uU i
    | ⟨2, _⟩ => rep.vV i * (rep.queries i).m2 - rep.m2Star * rep.uU i
    | ⟨3, _⟩ => 0
  quad a b :=
    match a.val, b.val with
    | 0, 0 => -(rep.uV i)
    | 0, 1 => -(rep.uV i * (rep.queries i).m1 + rep.m1Star * rep.uV i)
    | 0, 2 => -(rep.uV i * (rep.queries i).m2 + rep.m2Star * rep.uV i)
    | 1, 1 => -(rep.m1Star * (rep.uV i * (rep.queries i).m1))
    | 1, 2 => -(rep.m1Star * (rep.uV i * (rep.queries i).m2) + rep.m2Star * (rep.uV i * (rep.queries i).m1))
    | 2, 2 => -(rep.m2Star * (rep.uV i * (rep.queries i).m2))
    | _, _ => 0

/-- Full CMZ14 AGM forgery polynomial `V* - (x0 + x1*m1* + x2*m2*) * U*` in the exponent,
    expressed cleanly as an `AffineQuadPoly q 4 (Q + 1)` over keys `(x0, x1, x2, x0_blind)`
    and randomness `(h_dlog, b_0, ..., b_{Q-1})`. -/
def forgeryPoly {Q : Nat} (rep : AgmForgeryRep q Q) : AffineQuadPoly q 4 (Q + 1) where
  base := forgeryPolyBase rep
  coeffY := fun j => Fin.cases (forgeryPolyH rep) (forgeryPolyBi rep) j

/-- Exact group sum `∑_{i < k} f i` in `PrimeGroup G q`. -/
def finPtSum {G : Type} [PrimeGroup G q] : {k : Nat} → (Fin k → G) → G
  | 0, _ => zero
  | _ + 1, f => add (f ⟨0, Nat.zero_lt_succ _⟩) (finPtSum (tailVec f))

private theorem smul_finDot_gen {G : Type} [PrimeGroup G q] :
    ∀ {k : Nat} (f y : Fin k → Scalar q),
      smul (finDot f y) (gen : G) = finPtSum (fun i => smul (f i * y i) gen)
  | 0, _, _ => smul_zero gen
  | k + 1, f, y => by
    simp only [finDot, finPtSum, smul_add_scalar]
    rw [smul_finDot_gen (tailVec f) (tailVec y)]
    rfl

private theorem finPtSum_add {G : Type} [PrimeGroup G q] :
    ∀ {k : Nat} (f g : Fin k → G),
      finPtSum (fun i => add (f i) (g i)) = add (finPtSum f) (finPtSum g)
  | 0, _, _ => (zero_add zero).symm
  | k + 1, f, g => by
    change add (add (f ⟨0, Nat.zero_lt_succ k⟩) (g ⟨0, Nat.zero_lt_succ k⟩))
           (finPtSum (fun i => add (tailVec f i) (tailVec g i))) =
           add (add (f ⟨0, Nat.zero_lt_succ k⟩) (finPtSum (tailVec f)))
               (add (g ⟨0, Nat.zero_lt_succ k⟩) (finPtSum (tailVec g)))
    rw [finPtSum_add (tailVec f) (tailVec g)]
    rw [add_assoc, ← add_assoc (g ⟨0, Nat.zero_lt_succ k⟩),
        add_comm (g ⟨0, Nat.zero_lt_succ k⟩), add_assoc (finPtSum (tailVec f)), ← add_assoc]

private theorem smul_finPtSum {G : Type} [PrimeGroup G q] (c : Scalar q) :
    ∀ {k : Nat} (f : Fin k → G),
      smul c (finPtSum f) = finPtSum (fun i => smul c (f i))
  | 0, _ => smul_point_zero c
  | k + 1, f => by
    simp only [finPtSum, smul_add_point, smul_finPtSum c (tailVec f)]
    rfl

/-- Group element `U*` reconstructed from AGM coefficients `rep` in `PrimeGroup G q`. -/
def evalAgmU {G : Type} [PrimeGroup G q] {Q : Nat} (rep : AgmForgeryRep q Q)
    (sk : Kvac.IssuerSecretKey q) (hDlog : Scalar q) (b : Fin Q → Scalar q) : G :=
  let hPt : G := smul hDlog gen
  let pp := Kvac.derivePublicParams ⟨hPt, hPt⟩ sk
  let macU (i : Fin Q) : G := smul (b i) gen
  let macV (i : Fin Q) : G := smul ((sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) * b i) gen
  add (add (add (add (smul rep.uG gen) (smul rep.uH hPt))
                (add (smul rep.uC pp.cX0) (add (smul rep.uX1 pp.x1Pub) (smul rep.uX2 pp.x2Pub))))
           (finPtSum (fun i => smul (rep.uU i) (macU i))))
      (finPtSum (fun i => smul (rep.uV i) (macV i)))

/-- Group element `V*` reconstructed from AGM coefficients `rep` in `PrimeGroup G q`. -/
def evalAgmV {G : Type} [PrimeGroup G q] {Q : Nat} (rep : AgmForgeryRep q Q)
    (sk : Kvac.IssuerSecretKey q) (hDlog : Scalar q) (b : Fin Q → Scalar q) : G :=
  let hPt : G := smul hDlog gen
  let pp := Kvac.derivePublicParams ⟨hPt, hPt⟩ sk
  let macU (i : Fin Q) : G := smul (b i) gen
  let macV (i : Fin Q) : G := smul ((sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) * b i) gen
  add (add (add (add (smul rep.vG gen) (smul rep.vH hPt))
                (add (smul rep.vC pp.cX0) (add (smul rep.vX1 pp.x1Pub) (smul rep.vX2 pp.x2Pub))))
           (finPtSum (fun i => smul (rep.vU i) (macU i))))
      (finPtSum (fun i => smul (rep.vV i) (macV i)))

private theorem eval_quad4_explicit (P : QuadPoly q 4) (x0 x1 x2 x0b : Scalar q) :
    P.eval (packKey x0 x1 x2 x0b) =
    P.quad ⟨0, by omega⟩ ⟨0, by omega⟩ * (x0 * x0) +
    (P.quad ⟨0, by omega⟩ ⟨1, by omega⟩ * x1 +
     P.quad ⟨0, by omega⟩ ⟨2, by omega⟩ * x2 +
     P.quad ⟨0, by omega⟩ ⟨3, by omega⟩ * x0b +
     P.lin ⟨0, by omega⟩) * x0 +
    (P.quad ⟨1, by omega⟩ ⟨1, by omega⟩ * (x1 * x1) +
     (P.quad ⟨1, by omega⟩ ⟨2, by omega⟩ * x2 +
      P.quad ⟨1, by omega⟩ ⟨3, by omega⟩ * x0b +
      P.lin ⟨1, by omega⟩) * x1 +
     (P.quad ⟨2, by omega⟩ ⟨2, by omega⟩ * (x2 * x2) +
      (P.quad ⟨2, by omega⟩ ⟨3, by omega⟩ * x0b +
       P.lin ⟨2, by omega⟩) * x2 +
      (P.quad ⟨3, by omega⟩ ⟨3, by omega⟩ * (x0b * x0b) +
       P.lin ⟨3, by omega⟩ * x0b +
       P.const))) := by
  simp only [QuadPoly.eval, QuadPoly.linCoeff0, QuadPoly.tail, tailVec, packKey, Fin.succ_mk,
    Scalar.zero_mul, Scalar.zero_add, Scalar.add_zero]
  congr 1
  · congr 1
    congr 1
    rw [← Scalar.add_assoc, ← Scalar.add_assoc]
  · congr 1
    · congr 1
      rw [← Scalar.add_assoc]

private theorem forgeryPolyBase_eval {Q : Nat} (rep : AgmForgeryRep q Q) (x0 x1 x2 x0b : Scalar q) :
    (forgeryPolyBase rep).eval (packKey x0 x1 x2 x0b) =
    (rep.vG + rep.vC * x0) - (x0 + x1 * rep.m1Star + x2 * rep.m2Star) * (rep.uG + rep.uC * x0) := by
  rw [eval_quad4_explicit]
  dsimp only [forgeryPolyBase]
  simp only [Scalar.zero_mul, Scalar.zero_add, Scalar.add_zero]
  rw [Scalar.left_distrib, Scalar.right_distrib, Scalar.right_distrib,
      Scalar.right_distrib, Scalar.right_distrib]
  simp only [Scalar.neg_mul, Scalar.sub_eq_add_neg, Scalar.neg_add, Scalar.right_distrib]
  -- Normalize every product cleanly
  have h1 : -(rep.m1Star * rep.uC * x1 * x0) = -(x1 * rep.m1Star * (rep.uC * x0)) := by
    congr 1
    rw [Scalar.mul_comm x1 rep.m1Star, ← Scalar.mul_assoc (rep.m1Star * x1) rep.uC x0,
        Scalar.mul_assoc rep.m1Star x1 rep.uC, Scalar.mul_comm x1 rep.uC, ← Scalar.mul_assoc]
  have h2 : -(rep.m2Star * rep.uC * x2 * x0) = -(x2 * rep.m2Star * (rep.uC * x0)) := by
    congr 1
    rw [Scalar.mul_comm x2 rep.m2Star, ← Scalar.mul_assoc (rep.m2Star * x2) rep.uC x0,
        Scalar.mul_assoc rep.m2Star x2 rep.uC, Scalar.mul_comm x2 rep.uC, ← Scalar.mul_assoc]
  have h3 : -(rep.uC * (x0 * x0)) = -(x0 * (rep.uC * x0)) := by
    congr 1
    calc rep.uC * (x0 * x0)
        = (rep.uC * x0) * x0 := (Scalar.mul_assoc _ _ _).symm
      _ = x0 * (rep.uC * x0) := Scalar.mul_comm _ _
  have h4 : -(rep.uG * x0) = -(x0 * rep.uG) := by congr 1; exact Scalar.mul_comm _ _
  have h5 : -(rep.m1Star * rep.uG * x1) = -(x1 * rep.m1Star * rep.uG) := by
    congr 1; rw [Scalar.mul_comm x1 rep.m1Star, Scalar.mul_assoc, Scalar.mul_comm rep.uG x1, ← Scalar.mul_assoc]
  have h6 : -(rep.m2Star * rep.uG * x2) = -(x2 * rep.m2Star * rep.uG) := by
    congr 1; rw [Scalar.mul_comm x2 rep.m2Star, Scalar.mul_assoc, Scalar.mul_comm rep.uG x2, ← Scalar.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6]
  let A0 := rep.vG; let A1 := rep.vC * x0
  let B0 := -(x0 * rep.uG); let B1 := -(x1 * rep.m1Star * rep.uG); let B2 := -(x2 * rep.m2Star * rep.uG)
  let C0 := -(x0 * (rep.uC * x0)); let C1 := -(x1 * rep.m1Star * (rep.uC * x0)); let C2 := -(x2 * rep.m2Star * (rep.uC * x0))
  change C0 + (C1 + C2 + (A1 + B0)) + (B1 + (B2 + A0)) = A0 + A1 + (B0 + B1 + B2 + (C0 + C1 + C2))
  have hL : C0 + (C1 + C2 + (A1 + B0)) + (B1 + (B2 + A0)) =
      (A0 + A1) + ((B0 + B1 + B2) + (C0 + C1 + C2)) := by
    rw [← Scalar.add_assoc (C1 + C2) A1 B0, ← Scalar.add_assoc C0 ((C1 + C2) + A1) B0,
        ← Scalar.add_assoc C0 (C1 + C2) A1, ← Scalar.add_assoc C0 C1 C2]
    let CC := C0 + C1 + C2
    change CC + A1 + B0 + (B1 + (B2 + A0)) = A0 + A1 + (B0 + B1 + B2 + CC)
    rw [Scalar.add_comm B2 A0, ← Scalar.add_assoc B1 A0 B2, Scalar.add_comm B1 A0,
        Scalar.add_assoc A0 B1 B2,
        Scalar.add_assoc (CC + A1) B0 (A0 + (B1 + B2)),
        Scalar.add_comm B0 (A0 + (B1 + B2)),
        Scalar.add_assoc A0 (B1 + B2) B0,
        Scalar.add_comm (B1 + B2) B0, ← Scalar.add_assoc B0 B1 B2]
    let BB := B0 + B1 + B2
    change CC + A1 + (A0 + BB) = A0 + A1 + (BB + CC)
    rw [Scalar.add_comm CC A1, scalar_add4_swap A1 CC A0 BB, Scalar.add_comm A1 A0, Scalar.add_comm CC BB]
  exact hL

private theorem forgeryPolyH_eval {Q : Nat} (rep : AgmForgeryRep q Q) (x0 x1 x2 x0b : Scalar q) :
    (forgeryPolyH rep).eval (packKey x0 x1 x2 x0b) =
    (rep.vH + rep.vC * x0b + rep.vX1 * x1 + rep.vX2 * x2) -
    (x0 + x1 * rep.m1Star + x2 * rep.m2Star) * (rep.uH + rep.uC * x0b + rep.uX1 * x1 + rep.uX2 * x2) := by
  rw [eval_quad4_explicit]
  dsimp only [forgeryPolyH]
  simp only [Scalar.zero_mul, Scalar.zero_add]
  simp only [Scalar.left_distrib, Scalar.right_distrib, Scalar.sub_eq_add_neg,
    Scalar.neg_mul, Scalar.neg_add]
  -- Normalize products to canonical `(coeff * var)` form
  have m1 : rep.uX1 * x1 * x0 = x0 * (rep.uX1 * x1) := Scalar.mul_comm _ _
  have m2 : rep.uX2 * x2 * x0 = x0 * (rep.uX2 * x2) := Scalar.mul_comm _ _
  have m3 : rep.uC * x0b * x0 = x0 * (rep.uC * x0b) := Scalar.mul_comm _ _
  have m4 : rep.uH * x0 = x0 * rep.uH := Scalar.mul_comm _ _
  have m5 : rep.m1Star * rep.uX1 * (x1 * x1) = x1 * rep.m1Star * (rep.uX1 * x1) := by
    rw [Scalar.mul_comm x1 rep.m1Star, Scalar.mul_assoc rep.m1Star x1 (rep.uX1 * x1),
        ← Scalar.mul_assoc x1 rep.uX1 x1, Scalar.mul_comm x1 rep.uX1,
        Scalar.mul_assoc rep.uX1 x1 x1, Scalar.mul_assoc rep.m1Star rep.uX1 (x1 * x1)]
  have m6 : rep.m1Star * rep.uX2 * x2 * x1 = x1 * rep.m1Star * (rep.uX2 * x2) := by
    rw [Scalar.mul_comm x1 rep.m1Star, Scalar.mul_assoc rep.m1Star x1 (rep.uX2 * x2),
        Scalar.mul_comm x1 (rep.uX2 * x2), ← Scalar.mul_assoc, ← Scalar.mul_assoc]
  have m7 : rep.m2Star * rep.uX1 * x2 * x1 = x2 * rep.m2Star * (rep.uX1 * x1) := by
    rw [Scalar.mul_comm x2 rep.m2Star, Scalar.mul_assoc rep.m2Star x2 (rep.uX1 * x1),
        ← Scalar.mul_assoc x2 rep.uX1 x1, Scalar.mul_comm x2 rep.uX1,
        ← Scalar.mul_assoc, ← Scalar.mul_assoc]
  have m8 : rep.m1Star * rep.uC * x0b * x1 = x1 * rep.m1Star * (rep.uC * x0b) := by
    rw [Scalar.mul_comm x1 rep.m1Star, Scalar.mul_assoc rep.m1Star x1 (rep.uC * x0b),
        Scalar.mul_comm x1 (rep.uC * x0b), ← Scalar.mul_assoc, ← Scalar.mul_assoc]
  have m9 : rep.m1Star * rep.uH * x1 = x1 * rep.m1Star * rep.uH := by
    rw [Scalar.mul_comm x1 rep.m1Star, Scalar.mul_assoc, Scalar.mul_comm rep.uH x1, ← Scalar.mul_assoc]
  have m10 : rep.m2Star * rep.uX2 * (x2 * x2) = x2 * rep.m2Star * (rep.uX2 * x2) := by
    rw [Scalar.mul_comm x2 rep.m2Star, Scalar.mul_assoc rep.m2Star x2 (rep.uX2 * x2),
        ← Scalar.mul_assoc x2 rep.uX2 x2, Scalar.mul_comm x2 rep.uX2,
        Scalar.mul_assoc rep.uX2 x2 x2, Scalar.mul_assoc rep.m2Star rep.uX2 (x2 * x2)]
  have m11 : rep.m2Star * rep.uC * x0b * x2 = x2 * rep.m2Star * (rep.uC * x0b) := by
    rw [Scalar.mul_comm x2 rep.m2Star, Scalar.mul_assoc rep.m2Star x2 (rep.uC * x0b),
        Scalar.mul_comm x2 (rep.uC * x0b), ← Scalar.mul_assoc, ← Scalar.mul_assoc]
  have m12 : rep.m2Star * rep.uH * x2 = x2 * rep.m2Star * rep.uH := by
    rw [Scalar.mul_comm x2 rep.m2Star, Scalar.mul_assoc, Scalar.mul_comm rep.uH x2, ← Scalar.mul_assoc]
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12]
  -- Group into `V`-terms (4) + `x0`-terms (4) + `x1`-terms (4) + `x2`-terms (4)
  let V0 := rep.vH; let Vc := rep.vC * x0b; let V1 := rep.vX1 * x1; let V2 := rep.vX2 * x2
  let P0 := -(x0 * rep.uH); let Pc := -(x0 * (rep.uC * x0b)); let P1 := -(x0 * (rep.uX1 * x1)); let P2 := -(x0 * (rep.uX2 * x2))
  let Q0 := -(x1 * rep.m1Star * rep.uH); let Qc := -(x1 * rep.m1Star * (rep.uC * x0b))
  let Q1 := -(x1 * rep.m1Star * (rep.uX1 * x1)); let Q2 := -(x1 * rep.m1Star * (rep.uX2 * x2))
  let R0 := -(x2 * rep.m2Star * rep.uH); let Rc := -(x2 * rep.m2Star * (rep.uC * x0b))
  let R1 := -(x2 * rep.m2Star * (rep.uX1 * x1)); let R2 := -(x2 * rep.m2Star * (rep.uX2 * x2))
  change (P1 + P2 + Pc + P0) + (Q1 + (Q2 + R1 + Qc + (V1 + Q0)) + (R2 + (Rc + (V2 + R0)) + (Vc + V0))) =
         (V0 + Vc + V1 + V2) + (((P0 + Q0 + R0) + (Pc + Qc + Rc) + (P1 + Q1 + R1)) + (P2 + Q2 + R2))
  -- Normalize both sides into `(V0 + Vc + V1 + V2) + (P0 + Pc + P1 + P2) + (Q0 + Qc + Q1 + Q2) + (R0 + Rc + R1 + R2)`
  have hSwap4 : ∀ a b c d : Scalar q, (a + b) + (c + d) = (a + c) + (b + d) := scalar_add4_swap
  have hRHS : ((P0 + Q0 + R0) + (Pc + Qc + Rc) + (P1 + Q1 + R1)) + (P2 + Q2 + R2) =
      (P0 + Pc + P1 + P2) + (Q0 + Qc + Q1 + Q2) + (R0 + Rc + R1 + R2) := by
    have h12 : (P0 + Q0 + R0) + (Pc + Qc + Rc) = (P0 + Pc) + (Q0 + Qc) + (R0 + Rc) := by
      rw [hSwap4 (P0 + Q0) R0 (Pc + Qc) Rc, hSwap4 P0 Q0 Pc Qc]
    have h34 : (P1 + Q1 + R1) + (P2 + Q2 + R2) = (P1 + P2) + (Q1 + Q2) + (R1 + R2) := by
      rw [hSwap4 (P1 + Q1) R1 (P2 + Q2) R2, hSwap4 P1 Q1 P2 Q2]
    rw [Scalar.add_assoc ((P0 + Q0 + R0) + (Pc + Qc + Rc)), h12, h34]
    rw [hSwap4 ((P0 + Pc) + (Q0 + Qc)) (R0 + Rc) ((P1 + P2) + (Q1 + Q2)) (R1 + R2),
        hSwap4 (P0 + Pc) (Q0 + Qc) (P1 + P2) (Q1 + Q2)]
    simp only [Scalar.add_assoc]
  rw [hRHS]
  have hP : P1 + P2 + Pc + P0 = P0 + Pc + P1 + P2 := by
    rw [Scalar.add_comm (P1 + P2 + Pc) P0, Scalar.add_comm (P1 + P2) Pc,
        ← Scalar.add_assoc P0 Pc (P1 + P2), ← Scalar.add_assoc]
  have hQ : Q1 + (Q2 + R1 + Qc + (V1 + Q0)) = (Q0 + Qc + Q1 + Q2) + (V1 + R1) := by
    rw [Scalar.add_comm Q2 R1, Scalar.add_assoc (R1 + Q2) Qc (V1 + Q0),
        Scalar.add_comm Qc (V1 + Q0), Scalar.add_assoc V1 Q0 Qc, Scalar.add_comm Q0 Qc,
        ← Scalar.add_assoc (R1 + Q2) V1 (Qc + Q0),
        Scalar.add_assoc R1 Q2 V1, Scalar.add_comm Q2 V1, ← Scalar.add_assoc R1 V1 Q2,
        Scalar.add_assoc (R1 + V1) Q2 (Qc + Q0),
        Scalar.add_comm (R1 + V1) (Q2 + (Qc + Q0)),
        ← Scalar.add_assoc Q1 (Q2 + (Qc + Q0)) (R1 + V1)]
    congr 1
    · rw [Scalar.add_comm Qc Q0, Scalar.add_comm Q2 (Q0 + Qc),
          Scalar.add_comm Q1 ((Q0 + Qc) + Q2), Scalar.add_assoc (Q0 + Qc) Q2 Q1,
          Scalar.add_comm Q2 Q1, ← Scalar.add_assoc]
    · exact Scalar.add_comm R1 V1
  have hR : R2 + (Rc + (V2 + R0)) + (Vc + V0) = (R0 + Rc + R2) + (V0 + Vc + V2) := by
    rw [Scalar.add_comm V2 R0, ← Scalar.add_assoc Rc R0 V2, Scalar.add_comm Rc R0,
        Scalar.add_comm Vc V0, ← Scalar.add_assoc R2 (R0 + Rc) V2,
        Scalar.add_comm R2 (R0 + Rc),
        Scalar.add_assoc (R0 + Rc + R2) V2 (V0 + Vc), Scalar.add_comm V2 (V0 + Vc)]
  rw [hP, hQ, hR]
  let PP := P0 + Pc + P1 + P2
  let QQ := Q0 + Qc + Q1 + Q2
  change PP + ((QQ + (V1 + R1)) + ((R0 + Rc + R2) + (V0 + Vc + V2))) =
         (V0 + Vc + V1 + V2) + (PP + QQ + (R0 + Rc + R1 + R2))
  have hVR : (QQ + (V1 + R1)) + ((R0 + Rc + R2) + (V0 + Vc + V2)) =
      (V0 + Vc + V1 + V2) + (QQ + (R0 + Rc + R1 + R2)) := by
    rw [hSwap4 QQ (V1 + R1) (R0 + Rc + R2) (V0 + Vc + V2)]
    rw [Scalar.add_comm (QQ + (R0 + Rc + R2))]
    have hV : (V1 + R1) + (V0 + Vc + V2) = (V0 + Vc + V1 + V2) + R1 := by
      rw [Scalar.add_comm V1 R1, Scalar.add_assoc R1 V1 (V0 + Vc + V2), Scalar.add_comm R1,
          Scalar.add_comm V1 (V0 + Vc + V2), Scalar.add_assoc (V0 + Vc) V2 V1,
          Scalar.add_comm V2 V1, ← Scalar.add_assoc]
    rw [hV, Scalar.add_assoc (V0 + Vc + V1 + V2) R1 (QQ + (R0 + Rc + R2))]
    congr 1
    rw [Scalar.add_comm R1 (QQ + (R0 + Rc + R2)), Scalar.add_assoc QQ (R0 + Rc + R2) R1]
    congr 1
    rw [Scalar.add_assoc (R0 + Rc) R2 R1, Scalar.add_comm R2 R1, ← Scalar.add_assoc]
  rw [hVR, Scalar.add_comm PP, Scalar.add_assoc (V0 + Vc + V1 + V2),
      Scalar.add_comm (QQ + (R0 + Rc + R1 + R2)) PP, ← Scalar.add_assoc PP QQ]

private theorem forgeryPolyBi_eval {Q : Nat} (rep : AgmForgeryRep q Q) (i : Fin Q) (x0 x1 x2 x0b : Scalar q) :
    (forgeryPolyBi rep i).eval (packKey x0 x1 x2 x0b) =
    (rep.vU i + rep.vV i * (x0 + x1 * (rep.queries i).m1 + x2 * (rep.queries i).m2)) -
    (x0 + x1 * rep.m1Star + x2 * rep.m2Star) *
      (rep.uU i + rep.uV i * (x0 + x1 * (rep.queries i).m1 + x2 * (rep.queries i).m2)) := by
  let m1 := (rep.queries i).m1
  let m2 := (rep.queries i).m2
  let m1s := rep.m1Star
  let m2s := rep.m2Star
  let uU := rep.uU i; let uV := rep.uV i
  let vU := rep.vU i; let vV := rep.vV i
  rw [eval_quad4_explicit]
  dsimp only [forgeryPolyBi]
  change (-uV) * (x0 * x0) +
      ((-(uV * m1 + m1s * uV)) * x1 + (-(uV * m2 + m2s * uV)) * x2 + 0 * x0b + (vV - uU)) * x0 +
      ((-(m1s * (uV * m1))) * (x1 * x1) +
       ((-(m1s * (uV * m2) + m2s * (uV * m1))) * x2 + 0 * x0b + (vV * m1 - m1s * uU)) * x1 +
       ((-(m2s * (uV * m2))) * (x2 * x2) + (0 * x0b + (vV * m2 - m2s * uU)) * x2 + (0 * (x0b * x0b) + 0 * x0b + vU))) =
    (vU + vV * (x0 + x1 * m1 + x2 * m2)) - (x0 + x1 * m1s + x2 * m2s) * (uU + uV * (x0 + x1 * m1 + x2 * m2))
  simp only [Scalar.zero_mul, Scalar.zero_add, Scalar.add_zero, Scalar.left_distrib,
    Scalar.right_distrib, Scalar.sub_eq_add_neg, Scalar.neg_mul, Scalar.neg_add]
  -- Normalize all 16 monomials
  have h1 : vV * m1 * x1 = vV * (x1 * m1) := by
    rw [Scalar.mul_assoc, Scalar.mul_comm m1 x1]
  have h2 : vV * m2 * x2 = vV * (x2 * m2) := by
    rw [Scalar.mul_assoc, Scalar.mul_comm m2 x2]
  have h3 : uU * x0 = x0 * uU := Scalar.mul_comm _ _
  have h4 : m1s * uU * x1 = x1 * m1s * uU := by
    rw [Scalar.mul_comm x1 m1s, Scalar.mul_assoc, Scalar.mul_comm uU x1, ← Scalar.mul_assoc]
  have h5 : m2s * uU * x2 = x2 * m2s * uU := by
    rw [Scalar.mul_comm x2 m2s, Scalar.mul_assoc, Scalar.mul_comm uU x2, ← Scalar.mul_assoc]
  have h6 : uV * (x0 * x0) = x0 * (uV * x0) := by
    calc uV * (x0 * x0)
        = (uV * x0) * x0 := (Scalar.mul_assoc _ _ _).symm
      _ = x0 * (uV * x0) := Scalar.mul_comm _ _
  have h7 : uV * m1 * x1 * x0 = x0 * (uV * (x1 * m1)) := by
    rw [Scalar.mul_comm _ x0, Scalar.mul_assoc uV m1 x1, Scalar.mul_comm m1 x1]
  have h8 : m1s * uV * x1 * x0 = x1 * m1s * (uV * x0) := by
    rw [Scalar.mul_comm x1 m1s, Scalar.mul_assoc m1s x1 (uV * x0), ← Scalar.mul_assoc x1 uV x0,
        Scalar.mul_comm x1 uV, Scalar.mul_assoc uV x1 x0, ← Scalar.mul_assoc, ← Scalar.mul_assoc]
  have h9 : uV * m2 * x2 * x0 = x0 * (uV * (x2 * m2)) := by
    rw [Scalar.mul_comm _ x0, Scalar.mul_assoc uV m2 x2, Scalar.mul_comm m2 x2]
  have h10 : m2s * uV * x2 * x0 = x2 * m2s * (uV * x0) := by
    rw [Scalar.mul_comm x2 m2s, Scalar.mul_assoc m2s x2 (uV * x0), ← Scalar.mul_assoc x2 uV x0,
        Scalar.mul_comm x2 uV, Scalar.mul_assoc uV x2 x0, ← Scalar.mul_assoc, ← Scalar.mul_assoc]
  have h11 : m1s * (uV * m1) * (x1 * x1) = x1 * m1s * (uV * (x1 * m1)) := by
    rw [Scalar.mul_comm x1 m1s, Scalar.mul_assoc m1s x1 (uV * (x1 * m1)),
        ← Scalar.mul_assoc x1 uV (x1 * m1), Scalar.mul_comm x1 uV,
        Scalar.mul_assoc uV x1 (x1 * m1), ← Scalar.mul_assoc x1 x1 m1,
        Scalar.mul_comm (x1 * x1) m1, ← Scalar.mul_assoc uV m1 (x1 * x1),
        Scalar.mul_assoc m1s (uV * m1) (x1 * x1)]
  have h12 : m1s * (uV * m2) * x2 * x1 = x1 * m1s * (uV * (x2 * m2)) := by
    rw [Scalar.mul_comm x1 m1s, Scalar.mul_assoc m1s x1 (uV * (x2 * m2)),
        Scalar.mul_comm x1 (uV * (x2 * m2)), Scalar.mul_assoc m1s (uV * m2) x2,
        Scalar.mul_assoc uV m2 x2, Scalar.mul_comm m2 x2, Scalar.mul_assoc m1s (uV * (x2 * m2)) x1]
  have h13 : m2s * (uV * m1) * x2 * x1 = x2 * m2s * (uV * (x1 * m1)) := by
    rw [Scalar.mul_comm x2 m2s, Scalar.mul_assoc m2s x2 (uV * (x1 * m1)),
        ← Scalar.mul_assoc x2 uV (x1 * m1), Scalar.mul_comm x2 uV,
        Scalar.mul_assoc uV x2 (x1 * m1), Scalar.mul_comm x2 (x1 * m1),
        Scalar.mul_comm x1 m1, Scalar.mul_assoc m1 x1 x2, Scalar.mul_comm x1 x2,
        ← Scalar.mul_assoc m1 x2 x1, ← Scalar.mul_assoc uV (m1 * x2) x1,
        ← Scalar.mul_assoc uV m1 x2, ← Scalar.mul_assoc m2s (uV * m1 * x2) x1,
        ← Scalar.mul_assoc m2s (uV * m1) x2]
  have h14 : m2s * (uV * m2) * (x2 * x2) = x2 * m2s * (uV * (x2 * m2)) := by
    rw [Scalar.mul_comm x2 m2s, Scalar.mul_assoc m2s x2 (uV * (x2 * m2)),
        ← Scalar.mul_assoc x2 uV (x2 * m2), Scalar.mul_comm x2 uV,
        Scalar.mul_assoc uV x2 (x2 * m2), ← Scalar.mul_assoc x2 x2 m2,
        Scalar.mul_comm (x2 * x2) m2, ← Scalar.mul_assoc uV m2 (x2 * x2),
        Scalar.mul_assoc m2s (uV * m2) (x2 * x2)]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  let A0 := vU; let A1 := vV * x0; let A2 := vV * (x1 * m1); let A3 := vV * (x2 * m2)
  let P0 := -(x0 * uU); let P1 := -(x0 * (uV * x0)); let P2 := -(x0 * (uV * (x1 * m1))); let P3 := -(x0 * (uV * (x2 * m2)))
  let Q0 := -(x1 * m1s * uU); let Q1 := -(x1 * m1s * (uV * x0)); let Q2 := -(x1 * m1s * (uV * (x1 * m1))); let Q3 := -(x1 * m1s * (uV * (x2 * m2)))
  let R0 := -(x2 * m2s * uU); let R1 := -(x2 * m2s * (uV * x0)); let R2 := -(x2 * m2s * (uV * (x1 * m1))); let R3 := -(x2 * m2s * (uV * (x2 * m2)))
  change P1 + (P2 + Q1 + (P3 + R1) + (A1 + P0)) + (Q2 + (Q3 + R2 + (A2 + Q0)) + (R3 + (A3 + R0) + A0)) =
         A0 + (A1 + A2 + A3) + ((P0 + Q0 + R0) + ((P1 + Q1 + R1) + (P2 + Q2 + R2) + (P3 + Q3 + R3)))
  have hSwap4 := scalar_add4_swap (q := q)
  have hRHS : (P0 + Q0 + R0) + ((P1 + Q1 + R1) + (P2 + Q2 + R2) + (P3 + Q3 + R3)) =
      (P0 + P1 + P2 + P3) + (Q0 + Q1 + Q2 + Q3) + (R0 + R1 + R2 + R3) := by
    have h01 : (P0 + Q0 + R0) + (P1 + Q1 + R1) = (P0 + P1) + (Q0 + Q1) + (R0 + R1) := by
      rw [hSwap4 (P0 + Q0) R0 (P1 + Q1) R1, hSwap4 P0 Q0 P1 Q1]
    have h23 : (P2 + Q2 + R2) + (P3 + Q3 + R3) = (P2 + P3) + (Q2 + Q3) + (R2 + R3) := by
      rw [hSwap4 (P2 + Q2) R2 (P3 + Q3) R3, hSwap4 P2 Q2 P3 Q3]
    rw [← Scalar.add_assoc (P0 + Q0 + R0), ← Scalar.add_assoc (P0 + Q0 + R0),
        Scalar.add_assoc ((P0 + Q0 + R0) + (P1 + Q1 + R1)), h01, h23]
    rw [hSwap4 ((P0 + P1) + (Q0 + Q1)) (R0 + R1) ((P2 + P3) + (Q2 + Q3)) (R2 + R3),
        hSwap4 (P0 + P1) (Q0 + Q1) (P2 + P3) (Q2 + Q3)]
    simp only [Scalar.add_assoc]
  rw [hRHS]
  have hGrp1 : P1 + (P2 + Q1 + (P3 + R1) + (A1 + P0)) = (P0 + P1 + P2 + P3) + A1 + (Q1 + R1) := by
    rw [hSwap4 P2 Q1 P3 R1, Scalar.add_assoc (P2 + P3) (Q1 + R1) (A1 + P0),
        Scalar.add_comm (Q1 + R1) (A1 + P0), ← Scalar.add_assoc (P2 + P3) (A1 + P0) (Q1 + R1),
        ← Scalar.add_assoc P1 ((P2 + P3) + (A1 + P0)) (Q1 + R1)]
    congr 1
    rw [Scalar.add_comm A1 P0, ← Scalar.add_assoc (P2 + P3) P0 A1,
        Scalar.add_comm (P2 + P3) P0, ← Scalar.add_assoc P1 (P0 + (P2 + P3)) A1]
    congr 1
    rw [← Scalar.add_assoc P1 P0 (P2 + P3), Scalar.add_comm P1 P0, ← Scalar.add_assoc]
  have hGrp2 : Q2 + (Q3 + R2 + (A2 + Q0)) = (Q0 + Q2 + Q3) + A2 + R2 := by
    rw [Scalar.add_comm Q3 R2, Scalar.add_comm A2 Q0,
        ← Scalar.add_assoc (R2 + Q3) Q0 A2, Scalar.add_assoc R2 Q3 Q0, Scalar.add_comm R2 (Q3 + Q0),
        Scalar.add_assoc (Q3 + Q0) R2 A2, Scalar.add_comm R2 A2, ← Scalar.add_assoc (Q3 + Q0) A2 R2,
        ← Scalar.add_assoc Q2 ((Q3 + Q0) + A2) R2, ← Scalar.add_assoc Q2 (Q3 + Q0) A2]
    congr 2
    rw [Scalar.add_comm Q3 Q0, ← Scalar.add_assoc Q2 Q0 Q3, Scalar.add_comm Q2 Q0]
  have hGrp3 : R3 + (A3 + R0) + A0 = (R0 + R3) + (A0 + A3) := by
    rw [Scalar.add_comm A3 R0, ← Scalar.add_assoc R3 R0 A3, Scalar.add_comm R3 R0,
        Scalar.add_assoc (R0 + R3) A3 A0, Scalar.add_comm A3 A0]
  rw [hGrp1, hGrp2, hGrp3]
  let PP := P0 + P1 + P2 + P3
  change (PP + A1 + (Q1 + R1)) + (((Q0 + Q2 + Q3) + A2 + R2) + ((R0 + R3) + (A0 + A3))) =
         A0 + (A1 + A2 + A3) + (PP + (Q0 + Q1 + Q2 + Q3) + (R0 + R1 + R2 + R3))
  have hRight2 : ((Q0 + Q2 + Q3) + A2 + R2) + ((R0 + R3) + (A0 + A3)) =
      (Q0 + Q2 + Q3) + (R0 + R2 + R3) + (A0 + A2 + A3) := by
    rw [hSwap4 ((Q0 + Q2 + Q3) + A2) R2 (R0 + R3) (A0 + A3)]
    rw [Scalar.add_assoc (Q0 + Q2 + Q3) A2 (R0 + R3), Scalar.add_comm A2 (R0 + R3),
        ← Scalar.add_assoc (Q0 + Q2 + Q3) (R0 + R3) A2,
        hSwap4 (Q0 + Q2 + Q3 + (R0 + R3)) A2 R2 (A0 + A3),
        Scalar.add_assoc (Q0 + Q2 + Q3) (R0 + R3) R2]
    congr 1
    · congr 1
      rw [Scalar.add_assoc R0 R3 R2, Scalar.add_comm R3 R2, ← Scalar.add_assoc]
    · rw [Scalar.add_comm A2 (A0 + A3), Scalar.add_assoc A0 A3 A2, Scalar.add_comm A3 A2, ← Scalar.add_assoc]
  rw [hRight2]
  rw [hSwap4 (PP + A1) (Q1 + R1) ((Q0 + Q2 + Q3) + (R0 + R2 + R3)) (A0 + A2 + A3)]
  have hMid1 : (PP + A1) + ((Q0 + Q2 + Q3) + (R0 + R2 + R3)) =
      PP + ((Q0 + Q2 + Q3) + (R0 + R2 + R3)) + A1 := by
    rw [Scalar.add_assoc PP A1, Scalar.add_comm A1, ← Scalar.add_assoc]
  rw [hMid1, hSwap4 (PP + ((Q0 + Q2 + Q3) + (R0 + R2 + R3))) A1 (Q1 + R1) (A0 + A2 + A3)]
  have hA : A1 + (A0 + A2 + A3) = A0 + (A1 + A2 + A3) := by
    rw [Scalar.add_comm A1 (A0 + A2 + A3), Scalar.add_assoc (A0 + A2) A3 A1,
        Scalar.add_comm A3 A1, ← Scalar.add_assoc (A0 + A2) A1 A3,
        Scalar.add_assoc A0 A2 A1, Scalar.add_comm A2 A1, ← Scalar.add_assoc A0 A1 A2,
        Scalar.add_assoc A0 A1 A2, Scalar.add_assoc A0 (A1 + A2) A3]
  have hPQR : PP + ((Q0 + Q2 + Q3) + (R0 + R2 + R3)) + (Q1 + R1) =
      PP + (Q0 + Q1 + Q2 + Q3) + (R0 + R1 + R2 + R3) := by
    rw [Scalar.add_assoc PP ((Q0 + Q2 + Q3) + (R0 + R2 + R3)) (Q1 + R1),
        hSwap4 (Q0 + Q2 + Q3) (R0 + R2 + R3) Q1 R1, ← Scalar.add_assoc]
    congr 1
    · congr 1
      rw [Scalar.add_assoc (Q0 + Q2) Q3 Q1, Scalar.add_comm Q3 Q1, ← Scalar.add_assoc (Q0 + Q2) Q1 Q3,
          Scalar.add_assoc Q0 Q2 Q1, Scalar.add_comm Q2 Q1, ← Scalar.add_assoc]
    · rw [Scalar.add_assoc (R0 + R2) R3 R1, Scalar.add_comm R3 R1, ← Scalar.add_assoc (R0 + R2) R1 R3,
          Scalar.add_assoc R0 R2 R1, Scalar.add_comm R2 R1, ← Scalar.add_assoc]
  rw [hA, hPQR, Scalar.add_comm]

/--
  **Theorem (Exact Group-to-Exponent AGM Bridge):**
  In ANY `PrimeGroup G q`, the forged group elements `(U*, V*)` satisfy the CMZ14 MAC
  verification equation `V* = (x0 + x1 * m1* + x2 * m2*) * U*` IF AND ONLY IF the
  explicit formal exponent polynomial `(forgeryPoly rep).eval` vanishes at `(sk, hDlog, b)`.
-/
theorem agm_forgery_group_eq_iff {G : Type} [PrimeGroup G q] {Q : Nat}
    (rep : AgmForgeryRep q Q) (sk : Kvac.IssuerSecretKey q)
    (hDlog : Scalar q) (b : Fin Q → Scalar q) :
    evalAgmV (G := G) rep sk hDlog b =
      smul (sk.x0 + sk.x1 * rep.m1Star + sk.x2 * rep.m2Star) (evalAgmU (G := G) rep sk hDlog b) ↔
    (forgeryPoly rep).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) (consVec hDlog b) = 0 := by
  let S : Scalar q := sk.x0 + sk.x1 * rep.m1Star + sk.x2 * rep.m2Star
  have hS : S = sk.x0 + sk.x1 * rep.m1Star + sk.x2 * rep.m2Star := rfl
  -- Collapse `evalAgmU` and `evalAgmV` to `smul (expU) gen` and `smul (expV) gen`
  have hCollapse : ∀ (cG cH cC cX1 cX2 : Scalar q) (cU cV : Fin Q → Scalar q),
      let hPt : G := smul hDlog gen
      let pp := Kvac.derivePublicParams ⟨hPt, hPt⟩ sk
      let macU (i : Fin Q) : G := smul (b i) gen
      let macV (i : Fin Q) : G := smul ((sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) * b i) gen
      add (add (add (add (smul cG gen) (smul cH hPt))
                    (add (smul cC pp.cX0) (add (smul cX1 pp.x1Pub) (smul cX2 pp.x2Pub))))
               (finPtSum (fun i => smul (cU i) (macU i))))
          (finPtSum (fun i => smul (cV i) (macV i))) =
      smul ((cG + cC * sk.x0) +
            (cH + cC * sk.x0Blind + cX1 * sk.x1 + cX2 * sk.x2) * hDlog +
            finDot (fun i => cU i + cV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b)
           gen := by
    intro cG cH cC cX1 cX2 cU cV
    dsimp only [Kvac.derivePublicParams]
    simp only [smul_add_point, ← smul_mul]
    rw [add_assoc (add (add (smul cG gen) (smul (cH * hDlog) gen)) _)]
    rw [← finPtSum_add]
    have hSumMac : finPtSum (fun i : Fin Q =>
          add (smul (cU i * b i) (gen : G))
              (smul (cV i * ((sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) * b i)) gen)) =
        smul (finDot (fun i => cU i + cV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b) gen := by
      rw [smul_finDot_gen]
      congr 1; funext i
      rw [← smul_add_scalar, Scalar.right_distrib (cU i), ← Scalar.mul_assoc (cV i)]
    rw [hSumMac]
    simp only [← smul_add_scalar]
    congr 1
    congr 1
    simp only [Scalar.right_distrib, Scalar.mul_assoc]
    let tG := cG; let tH := cH * hDlog; let tC0 := cC * sk.x0
    let tCb := cC * (sk.x0Blind * hDlog); let tX1 := cX1 * (sk.x1 * hDlog); let tX2 := cX2 * (sk.x2 * hDlog)
    change tG + tH + (tC0 + tCb + (tX1 + tX2)) = tG + tC0 + (tH + tCb + tX1 + tX2)
    rw [Scalar.add_assoc tC0 tCb (tX1 + tX2),
        scalar_add4_swap tG tH tC0 (tCb + (tX1 + tX2)),
        ← Scalar.add_assoc tH tCb (tX1 + tX2), ← Scalar.add_assoc (tH + tCb) tX1 tX2]
  have hU := hCollapse rep.uG rep.uH rep.uC rep.uX1 rep.uX2 rep.uU rep.uV
  have hV := hCollapse rep.vG rep.vH rep.vC rep.vX1 rep.vX2 rep.vU rep.vV
  change _ = smul S _ ↔ _
  rw [show evalAgmU rep sk hDlog b = _ from hU, show evalAgmV rep sk hDlog b = _ from hV, ← smul_mul]
  have hPolyEq :
      (forgeryPoly rep).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) (consVec hDlog b) =
      ((rep.vG + rep.vC * sk.x0) +
        (rep.vH + rep.vC * sk.x0Blind + rep.vX1 * sk.x1 + rep.vX2 * sk.x2) * hDlog +
        finDot (fun i => rep.vU i + rep.vV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b) -
      S * ((rep.uG + rep.uC * sk.x0) +
        (rep.uH + rep.uC * sk.x0Blind + rep.uX1 * sk.x1 + rep.uX2 * sk.x2) * hDlog +
        finDot (fun i => rep.uU i + rep.uV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b) := by
    change (forgeryPolyBase rep).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) +
      ((forgeryPolyH rep).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) * hDlog +
       finDot (fun i => (forgeryPolyBi rep i).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind)) b) = _
    rw [forgeryPolyBase_eval, forgeryPolyH_eval]
    have hBiDot : finDot (fun i : Fin Q => (forgeryPolyBi rep i).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind)) b =
        finDot (fun i => rep.vU i + rep.vV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b -
        S * finDot (fun i => rep.uU i + rep.uV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b := by
      have hGen : ∀ {m : Nat} (f g y : Fin m → Scalar q),
          finDot (fun i => f i - S * g i) y = finDot f y - S * finDot g y := by
        intro m
        induction m with
        | zero => intro _ _ _; simp [finDot, Scalar.mul_zero, Scalar.sub_self]
        | succ m ih =>
          intro f g y
          change (f ⟨0, Nat.zero_lt_succ m⟩ - S * g ⟨0, Nat.zero_lt_succ m⟩) * y ⟨0, Nat.zero_lt_succ m⟩ +
                 finDot (fun i => tailVec f i - S * tailVec g i) (tailVec y) =
                 (f ⟨0, Nat.zero_lt_succ m⟩ * y ⟨0, Nat.zero_lt_succ m⟩ + finDot (tailVec f) (tailVec y)) -
                 S * (g ⟨0, Nat.zero_lt_succ m⟩ * y ⟨0, Nat.zero_lt_succ m⟩ + finDot (tailVec g) (tailVec y))
          rw [ih (tailVec f) (tailVec g) (tailVec y), Scalar.sub_mul, Scalar.left_distrib,
              Scalar.mul_assoc S, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
              Scalar.sub_eq_add_neg, Scalar.neg_add]
          exact scalar_add4_swap _ _ _ _
      have hEqFn : (fun i : Fin Q => (forgeryPolyBi rep i).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind)) =
          (fun i : Fin Q => (rep.vU i + rep.vV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) -
                            S * (rep.uU i + rep.uV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2))) := by
        funext i; exact forgeryPolyBi_eval rep i sk.x0 sk.x1 sk.x2 sk.x0Blind
      rw [hEqFn]
      exact hGen _ _ b
    rw [hBiDot, Scalar.sub_mul, Scalar.mul_assoc S _ hDlog]
    rw [Scalar.left_distrib S ((rep.uG + rep.uC * sk.x0) + (rep.uH + rep.uC * sk.x0Blind + rep.uX1 * sk.x1 + rep.uX2 * sk.x2) * hDlog),
        Scalar.left_distrib S (rep.uG + rep.uC * sk.x0)]
    let A1 := rep.vG + rep.vC * sk.x0
    let B1 := S * (rep.uG + rep.uC * sk.x0)
    let A2 := (rep.vH + rep.vC * sk.x0Blind + rep.vX1 * sk.x1 + rep.vX2 * sk.x2) * hDlog
    let B2 := S * ((rep.uH + rep.uC * sk.x0Blind + rep.uX1 * sk.x1 + rep.uX2 * sk.x2) * hDlog)
    let A3 := finDot (fun i => rep.vU i + rep.vV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b
    let B3 := S * finDot (fun i => rep.uU i + rep.uV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b
    change (A1 - B1) + ((A2 - B2) + (A3 - B3)) = (A1 + A2 + A3) - (B1 + B2 + B3)
    rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
        Scalar.neg_add, Scalar.neg_add,
        scalar_add4_swap A2 (-B2) A3 (-B3),
        scalar_add4_swap A1 (-B1) (A2 + A3) ((-B2) + (-B3)),
        ← Scalar.add_assoc A1 A2 A3, ← Scalar.add_assoc (-B1) (-B2) (-B3)]
  constructor
  · intro hPtEq
    have hScEq := gen_inj _ _ hPtEq
    rw [hPolyEq, hScEq, Scalar.sub_self]
  · intro hPoly0
    rw [hPolyEq] at hPoly0
    have hScEq := Scalar.sub_eq_zero hPoly0
    rw [hScEq]

/--
  **Theorem (CMZ14 AGM Forgery Polynomial Non-Vanishing):**
  Whenever the AGM adversary outputs a nontrivial `U*` (`rep.uNonZero`) and strictly fresh
  attributes `(m1*, m2*)` (`rep.isFresh`), the formal verification polynomial `forgeryPoly rep`
  is **NOT identically zero** in `(x0, x1, x2, x0_blind, h_dlog, b_0..b_{Q-1})`.
-/
theorem cmz14_forgery_poly_nonzero {Q : Nat} (rep : AgmForgeryRep q Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) :
    (forgeryPoly rep).NonZero := by
  intro hZero
  rcases hZero with ⟨hBaseZ, hCoeffYZ⟩
  have hHZ : (forgeryPolyH rep).isZero := hCoeffYZ ⟨0, Nat.zero_lt_succ Q⟩
  have hBiZ : ∀ i : Fin Q, (forgeryPolyBi rep i).isZero := fun i => hCoeffYZ i.succ
  -- 1. Coefficient of `x0^2` in `P_0` is `-uC = 0` -> `uC = 0`
  have huC : rep.uC = 0 := (scalar_neg_eq_zero_iff rep.uC).mp (hBaseZ.2.2 ⟨0, by omega⟩ ⟨0, by omega⟩ (by decide))
  -- 2. Coefficient of `x0` in `P_h` is `-uH = 0` -> `uH = 0`
  have huH : rep.uH = 0 := (scalar_neg_eq_zero_iff rep.uH).mp (hHZ.2.1 ⟨0, by omega⟩)
  -- 3. Coefficient of `x0 * x1` in `P_h` is `-uX1 = 0` -> `uX1 = 0`
  have huX1 : rep.uX1 = 0 := by
    have h := hHZ.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
    dsimp [forgeryPolyH] at h
    exact (scalar_neg_eq_zero_iff rep.uX1).mp h
  -- 4. Coefficient of `x0 * x2` in `P_h` is `-uX2 = 0` -> `uX2 = 0`
  have huX2 : rep.uX2 = 0 := by
    have h := hHZ.2.2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    dsimp [forgeryPolyH] at h
    exact (scalar_neg_eq_zero_iff rep.uX2).mp h
  -- 5. Coefficient of `x0_blind` in `P_h` is `vC = 0` -> from `P_0`'s `x0` coeff `vC - uG = 0`, `uG = 0`!
  have hvC : rep.vC = 0 := hHZ.2.1 ⟨3, by omega⟩
  have huG : rep.uG = 0 := by
    have h0 : rep.vC - rep.uG = 0 := hBaseZ.2.1 ⟨0, by omega⟩
    rw [hvC, Scalar.sub_eq_add_neg, Scalar.zero_add] at h0
    exact (scalar_neg_eq_zero_iff rep.uG).mp h0
  -- 6. For every query `i : Fin Q`: `uV_i = 0` (from `x0^2`) and `uU_i = 0` (from freshness)!
  have huV : ∀ i : Fin Q, rep.uV i = 0 := fun i => by
    have h := (hBiZ i).2.2 ⟨0, by omega⟩ ⟨0, by omega⟩ (by decide)
    dsimp [forgeryPolyBi] at h
    exact (scalar_neg_eq_zero_iff (rep.uV i)).mp h
  have huU : ∀ i : Fin Q, rep.uU i = 0 := by
    intro i
    have hEq0 : rep.vV i - rep.uU i = 0 := (hBiZ i).2.1 ⟨0, by omega⟩
    have hvVeq : rep.vV i = rep.uU i := Scalar.sub_eq_zero hEq0
    have hEq1 : rep.vV i * (rep.queries i).m1 - rep.m1Star * rep.uU i = 0 := (hBiZ i).2.1 ⟨1, by omega⟩
    have hEq2 : rep.vV i * (rep.queries i).m2 - rep.m2Star * rep.uU i = 0 := (hBiZ i).2.1 ⟨2, by omega⟩
    rw [hvVeq, Scalar.mul_comm rep.m1Star (rep.uU i), ← Scalar.mul_sub] at hEq1
    rw [hvVeq, Scalar.mul_comm rep.m2Star (rep.uU i), ← Scalar.mul_sub] at hEq2
    rcases hFresh i with hNe1 | hNe2
    · rcases (Scalar.mul_eq_zero_iff (rep.uU i) _).mp hEq1 with h0 | h1
      · exact h0
      · exact absurd (Scalar.sub_eq_zero h1).symm hNe1
    · rcases (Scalar.mul_eq_zero_iff (rep.uU i) _).mp hEq2 with h0 | h1
      · exact h0
      · exact absurd (Scalar.sub_eq_zero h1).symm hNe2
  -- Contradicts `rep.uNonZero`!
  rcases hUNZ with h | h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩
  · exact h huG
  · exact h huH
  · exact h huC
  · exact h huX1
  · exact h huX2
  · exact h (huU i)
  · exact h (huV i)

/--
  **Theorem (CMZ14 `MAC_GGM` Static Non-Adaptive AGM EUF-CMA Unforgeability Bound — Arbitrary `Q` Queries):**
  Over random secret keys `(x0, x1, x2, x0_blind)`, generator discrete log `h_dlog`, and
  fresh MAC randomness `b_0..b_{Q-1}` in `(Scalar q)^{5 + Q}`, ANY static non-adaptive AGM
  adversary representation `rep : AgmForgeryRep q Q` (with queries and AGM coefficients fixed
  prior to key/nonce sampling) outputting a nontrivial `U*` (`rep.uNonZero`) on strictly fresh
  attributes (`rep.isFresh`) succeeds with probability strictly bounded by `≤ 3 / q`:
    - `countAffineQuad q 4 (Q + 1) (forgeryPoly rep) * q ≤ 3 * q ^ (5 + Q)`
    - `countAffineQuad q 4 (Q + 1) (forgeryPoly rep) ≤ 3 * q ^ (4 + Q)`.
  (Exact sharp CMZ14 GGM/AGM bound: `V_i`, `cX0`, `x1Pub`, `x2Pub` have degree 2 in the
   secret variables, so `V* - (x0 + x1*m1* + x2*m2*) * U*` has total degree `≤ 3`.
   Scope: static non-adaptive AGM polynomial representation, not a fully adaptive oracle game.)
-/
theorem cmz14_agm_euf_cma_bound {Q : Nat} (rep : AgmForgeryRep q Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) :
    countAffineQuad q 4 (Q + 1) (forgeryPoly rep) * q ≤ 3 * q ^ (5 + Q) ∧
    countAffineQuad q 4 (Q + 1) (forgeryPoly rep) ≤ 3 * q ^ (4 + Q) := by
  have hNZ := cmz14_forgery_poly_nonzero rep hUNZ hFresh
  have hBound := schwartz_zippel_affine_quad (forgeryPoly rep) hNZ
  have hExp : 4 + (Q + 1) = 5 + Q := by omega
  rw [hExp] at hBound
  refine ⟨hBound, ?_⟩
  have hPow : q ^ (5 + Q) = q ^ (4 + Q) * q := by
    have : 5 + Q = (4 + Q) + 1 := by omega
    rw [this, Nat.pow_succ]
  rw [hPow, ← Nat.mul_assoc] at hBound
  exact Nat.le_of_mul_le_mul_right hBound (ValidGroupOrder.pos q)

/--
  **Theorem (CMZ14 AGM EUF-CMA Tight `≤ 2 / q` Bound for Degree-≤2 Forgery Polynomials):**
  Whenever `U*` is a linear combination of `{G, H, U_i}` (`rep.uDeg1InKey`, so `forgeryPoly rep`
  has total degree `≤ 2` in `(x0, x1, x2, x0_blind, h_dlog, b_i)`), the exact forgery count is
  bounded by `≤ 2 * q ^ (4 + Q)` out of `q ^ (5 + Q)` (strictly `≤ 2 / q`).
-/
theorem cmz14_agm_euf_cma_bound_deg2 {Q : Nat} (rep : AgmForgeryRep q Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) (hDeg1 : rep.uDeg1InKey) :
    countAffineQuad q 4 (Q + 1) (forgeryPoly rep) * q ≤ 2 * q ^ (5 + Q) ∧
    countAffineQuad q 4 (Q + 1) (forgeryPoly rep) ≤ 2 * q ^ (4 + Q) := by
  have hNZ := cmz14_forgery_poly_nonzero rep hUNZ hFresh
  rcases hDeg1 with ⟨huC, huX1, huX2, huV⟩
  have hLinY : ∀ j : Fin (Q + 1), ((forgeryPoly rep).coeffY j).isDeg1 := by
    intro j
    refine Fin.cases ?_ ?_ j
    · intro a b _
      change (forgeryPolyH rep).quad a b = 0
      rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
      match va, vb with
      | 0, 1 => simp [forgeryPolyH, huX1, scalar_neg_zero]
      | 0, 2 => simp [forgeryPolyH, huX2, scalar_neg_zero]
      | 0, 3 => change -rep.uC = 0; rw [huC, scalar_neg_zero]
      | 1, 1 => dsimp [forgeryPolyH]; simp [huX1, Scalar.mul_zero, scalar_neg_zero]
      | 1, 2 => dsimp [forgeryPolyH]; simp [huX1, huX2, Scalar.mul_zero, Scalar.zero_add, scalar_neg_zero]
      | 1, 3 => change -(rep.m1Star * rep.uC) = 0; rw [huC, Scalar.mul_zero, scalar_neg_zero]
      | 2, 2 => dsimp [forgeryPolyH]; simp [huX2, Scalar.mul_zero, scalar_neg_zero]
      | 2, 3 => change -(rep.m2Star * rep.uC) = 0; rw [huC, Scalar.mul_zero, scalar_neg_zero]
      | 0, 0 => rfl
      | 1, 0 => rfl
      | 2, 0 => rfl
      | 2, 1 => rfl
      | 3, 0 => rfl
      | 3, 1 => rfl
      | 3, 2 => rfl
      | 3, 3 => rfl
      | _ + 4, _ => omega
      | _, _ + 4 => omega
    · intro i a b _
      change (forgeryPolyBi rep i).quad a b = 0
      have hui := huV i
      rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
      match va, vb with
      | 0, 0 => simp [forgeryPolyBi, hui, scalar_neg_zero]
      | 0, 1 => simp [forgeryPolyBi, hui, Scalar.zero_mul, Scalar.mul_zero, Scalar.zero_add, scalar_neg_zero]
      | 0, 2 => simp [forgeryPolyBi, hui, Scalar.zero_mul, Scalar.mul_zero, Scalar.zero_add, scalar_neg_zero]
      | 1, 1 => simp [forgeryPolyBi, hui, Scalar.zero_mul, Scalar.mul_zero, scalar_neg_zero]
      | 1, 2 => simp [forgeryPolyBi, hui, Scalar.zero_mul, Scalar.mul_zero, Scalar.zero_add, scalar_neg_zero]
      | 2, 2 => simp [forgeryPolyBi, hui, Scalar.zero_mul, Scalar.mul_zero, scalar_neg_zero]
      | 0, 3 => rfl
      | 1, 0 => rfl
      | 1, 3 => rfl
      | 2, 0 => rfl
      | 2, 1 => rfl
      | 2, 3 => rfl
      | 3, 0 => rfl
      | 3, 1 => rfl
      | 3, 2 => rfl
      | 3, 3 => rfl
      | _ + 4, _ => omega
      | _, _ + 4 => omega
  have hBound := schwartz_zippel_affine_quad_deg2 (forgeryPoly rep) hNZ hLinY
  have hExp : 4 + (Q + 1) = 5 + Q := by omega
  rw [hExp] at hBound
  refine ⟨hBound, ?_⟩
  have hPow : q ^ (5 + Q) = q ^ (4 + Q) * q := by
    have : 5 + Q = (4 + Q) + 1 := by omega
    rw [this, Nat.pow_succ]
  rw [hPow, ← Nat.mul_assoc] at hBound
  exact Nat.le_of_mul_le_mul_right hBound (ValidGroupOrder.pos q)

end CmzAgmReduction

/-! ### 6. Full `BlindIssueResponse` AGM Reduction (`E_{1,i}`, `P_{cx0,i}`, `P_{x1,i}`, `P_{x2,i}`) & `r_iss = 0` Counterexample -/

section FullBlindIssueAgmReduction

variable {q : Nat} [PrimeOrder q]

/--
  **Theorem (Constructive Counterexample — Missing `r_iss` Enables Unlimited Linear Forgery):**
  If an issuer omits fresh ElGamal re-randomization (`r_iss = 0`), then `e1Unblinded` equals
  `b * (x1 * r1 + x2 * r2) * G`. For ANY valid MAC `(u = b*G, uPrime)` on `(m1, m2)` and
  ANY scalar `lam`, the tuple `(u, uPrime + lam * e1Unblinded)` is a valid MAC on the
  forged attributes `(m1 + lam * r1, m2 + lam * r2)`.
  (Constructive: depends on zero classical axioms.)
-/
theorem cmz14_missing_r_iss_forgery_exists {G : Type} [PrimeGroup G q]
    (sk : Kvac.IssuerSecretKey q) (b m1 m2 r1 r2 lam : Scalar q)
    (mac : Kvac.Mac G)
    (hU : mac.u = smul b gen)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let e1Unblinded : G := smul b (add (smul (sk.x1 * r1) gen) (smul (sk.x2 * r2) gen))
    let forgedMac : Kvac.Mac G := { u := mac.u, uPrime := add mac.uPrime (smul lam e1Unblinded) }
    Kvac.validMac sk (m1 + lam * r1) (m2 + lam * r2) forgedMac := by
  dsimp only [Kvac.validMac]
  refine ⟨hValid.1, ?_⟩
  rw [hValid.2, hU]
  have hE1 : smul lam (smul b (add (smul (sk.x1 * r1) (gen : G)) (smul (sk.x2 * r2) gen))) =
      smul (sk.x1 * (lam * r1) + sk.x2 * (lam * r2)) (smul b gen) := by
    rw [smul_add_point, smul_add_point, smul_add_scalar]
    congr 1
    · rw [← smul_mul, ← smul_mul, ← smul_mul]
      congr 1
      rw [Scalar.mul_comm lam b, Scalar.mul_assoc b lam (sk.x1 * r1),
          Scalar.mul_comm lam (sk.x1 * r1), Scalar.mul_assoc sk.x1 r1 lam,
          Scalar.mul_comm r1 lam, Scalar.mul_comm b]
    · rw [← smul_mul, ← smul_mul, ← smul_mul]
      congr 1
      rw [Scalar.mul_comm lam b, Scalar.mul_assoc b lam (sk.x2 * r2),
          Scalar.mul_comm lam (sk.x2 * r2), Scalar.mul_assoc sk.x2 r2 lam,
          Scalar.mul_comm r2 lam, Scalar.mul_comm b]
  rw [hE1, ← smul_add_scalar]
  congr 1
  rw [Scalar.left_distrib sk.x1 m1 (lam * r1), Scalar.left_distrib sk.x2 m2 (lam * r2)]
  have hSwap := scalar_add4_swap (sk.x1 * m1) (sk.x2 * m2) (sk.x1 * (lam * r1)) (sk.x2 * (lam * r2))
  calc sk.x0 + sk.x1 * m1 + sk.x2 * m2 + (sk.x1 * (lam * r1) + sk.x2 * (lam * r2))
      = sk.x0 + (sk.x1 * m1 + sk.x2 * m2) + (sk.x1 * (lam * r1) + sk.x2 * (lam * r2)) := by
        rw [Scalar.add_assoc sk.x0]
    _ = sk.x0 + ((sk.x1 * m1 + sk.x2 * m2) + (sk.x1 * (lam * r1) + sk.x2 * (lam * r2))) := by
        rw [Scalar.add_assoc]
    _ = sk.x0 + ((sk.x1 * m1 + sk.x1 * (lam * r1)) + (sk.x2 * m2 + sk.x2 * (lam * r2))) := by
        rw [hSwap]
    _ = sk.x0 + (sk.x1 * m1 + sk.x1 * (lam * r1)) + (sk.x2 * m2 + sk.x2 * (lam * r2)) := by
        rw [← Scalar.add_assoc]

private theorem scalar_add_left_comm (a b c : Scalar q) : a + (b + c) = b + (a + c) := by
  rw [← Scalar.add_assoc, Scalar.add_comm a b, Scalar.add_assoc]

/-- Vector concatenation `Fin n → α` ++ `Fin m → α`. -/
def appendVec {α : Type} {n m : Nat} (a : Fin n → α) (b : Fin m → α) : Fin (n + m) → α :=
  fun i => if h : i.val < n then a ⟨i.val, h⟩ else b ⟨i.val - n, by omega⟩

private theorem finDot_cast {n m : Nat} (h : n = m) (f g : Fin n → Scalar q) :
    finDot f g = finDot (fun i : Fin m => f (i.cast h.symm)) (fun i : Fin m => g (i.cast h.symm)) := by
  subst h; rfl

private theorem finDot_appendVec {m : Nat} :
    ∀ {n : Nat} (f1 g1 : Fin n → Scalar q) (f2 g2 : Fin m → Scalar q),
      finDot (appendVec f1 f2) (appendVec g1 g2) = finDot f1 g1 + finDot f2 g2
  | 0, f1, g1, f2, g2 => by
    have h0 : finDot f1 g1 = 0 := rfl
    rw [h0, Scalar.zero_add]
    rw [finDot_cast (Nat.zero_add m) (appendVec f1 f2) (appendVec g1 g2)]
    congr 1 <;> (funext i; dsimp [appendVec]; simp)
  | n + 1, f1, g1, f2, g2 => by
    have hCast : n + 1 + m = (n + m) + 1 := by omega
    rw [finDot_cast hCast (appendVec f1 f2) (appendVec g1 g2)]
    have hHeadF : appendVec f1 f2 ((⟨0, Nat.zero_lt_succ (n + m)⟩ : Fin ((n + m) + 1)).cast hCast.symm) =
        f1 ⟨0, Nat.zero_lt_succ n⟩ := by
      dsimp [appendVec]
    have hHeadG : appendVec g1 g2 ((⟨0, Nat.zero_lt_succ (n + m)⟩ : Fin ((n + m) + 1)).cast hCast.symm) =
        g1 ⟨0, Nat.zero_lt_succ n⟩ := by
      dsimp [appendVec]
    have hTailF : tailVec (fun i : Fin ((n + m) + 1) => appendVec f1 f2 (i.cast hCast.symm)) =
        appendVec (tailVec f1) f2 := by
      funext i; dsimp [tailVec, appendVec]
      by_cases h : i.val < n
      · have h' : i.val + 1 < n + 1 := by omega
        simp [h, h']
      · have h' : ¬ (i.val + 1 < n + 1) := by omega
        have hSub : i.val + 1 - (n + 1) = i.val - n := by omega
        simp [h, h', hSub]
    have hTailG : tailVec (fun i : Fin ((n + m) + 1) => appendVec g1 g2 (i.cast hCast.symm)) =
        appendVec (tailVec g1) g2 := by
      funext i; dsimp [tailVec, appendVec]
      by_cases h : i.val < n
      · have h' : i.val + 1 < n + 1 := by omega
        simp [h, h']
      · have h' : ¬ (i.val + 1 < n + 1) := by omega
        have hSub : i.val + 1 - (n + 1) = i.val - n := by omega
        simp [h, h', hSub]
    change appendVec f1 f2 ((⟨0, _⟩ : Fin ((n + m) + 1)).cast hCast.symm) *
           appendVec g1 g2 ((⟨0, _⟩ : Fin ((n + m) + 1)).cast hCast.symm) +
           finDot (tailVec (fun i : Fin ((n + m) + 1) => appendVec f1 f2 (i.cast hCast.symm)))
                  (tailVec (fun i : Fin ((n + m) + 1) => appendVec g1 g2 (i.cast hCast.symm))) =
           (f1 ⟨0, Nat.zero_lt_succ n⟩ * g1 ⟨0, Nat.zero_lt_succ n⟩ +
            finDot (tailVec f1) (tailVec g1)) + finDot f2 g2
    rw [hHeadF, hHeadG, hTailF, hTailG, finDot_appendVec (tailVec f1) (tailVec g1) f2 g2,
        Scalar.add_assoc]

omit [PrimeOrder q] in
private theorem sumTuples_cast {n m : Nat} (h : n = m) (f : (Fin n → Scalar q) → Nat) :
    sumTuples q n f = sumTuples q m (fun v => f (fun i => v (i.cast h))) := by
  subst h; rfl

omit [PrimeOrder q] in
private theorem sumTuples_appendVec (m : Nat) :
    ∀ (n : Nat) (f : (Fin (n + m) → Scalar q) → Nat),
      sumTuples q (n + m) f =
      sumTuples q n (fun a => sumTuples q m (fun b => f (appendVec a b)))
  | 0, f => by
    rw [sumTuples_cast (Nat.zero_add m) f]
    dsimp [sumTuples]
    apply congrArg (sumTuples q m)
    funext b
    apply congrArg f
    funext i
    dsimp [appendVec]
    rfl
  | n + 1, f => by
    have hCast : n + 1 + m = (n + m) + 1 := by omega
    rw [sumTuples_cast hCast f]
    change sumTuples q (n + m) (fun tail =>
        sumNatList ((allScalars q).map (fun v0 => f (fun i => consVec v0 tail (i.cast hCast))))) =
      sumTuples q n (fun aTail =>
        sumNatList ((allScalars q).map (fun v0 =>
          sumTuples q m (fun b => f (appendVec (consVec v0 aTail) b)))))
    rw [sumTuples_appendVec m n (fun tail =>
      sumNatList ((allScalars q).map (fun v0 => f (fun i => consVec v0 tail (i.cast hCast)))))]
    congr 1; funext aTail
    have hComm : ∀ (k : Nat) (g : Scalar q → (Fin k → Scalar q) → Nat),
        sumTuples q k (fun b => sumNatList ((allScalars q).map (fun v0 => g v0 b))) =
        sumNatList ((allScalars q).map (fun v0 => sumTuples q k (fun b => g v0 b))) := by
      intro k g
      induction k with
      | zero => rfl
      | succ k ihk =>
        dsimp [sumTuples]
        have hInner : (fun bTail =>
            sumNatList ((allScalars q).map (fun b0 =>
              sumNatList ((allScalars q).map (fun v0 => g v0 (consVec b0 bTail)))))) =
            (fun bTail =>
              sumNatList ((allScalars q).map (fun v0 =>
                sumNatList ((allScalars q).map (fun b0 => g v0 (consVec b0 bTail)))))) := by
          funext bTail
          have hSwapList : ∀ (l1 l2 : List (Scalar q)) (h : Scalar q → Scalar q → Nat),
              sumNatList (l1.map (fun a => sumNatList (l2.map (fun b => h a b)))) =
              sumNatList (l2.map (fun b => sumNatList (l1.map (fun a => h a b)))) := by
            intro l1 l2 h
            induction l1 with
            | nil =>
              induction l2 with
              | nil => rfl
              | cons b bs ihb => simp [sumNatList, sumNatList_const]
            | cons a as iha =>
              simp only [List.map_cons, sumNatList, iha]
              rw [← sumNatList_add]
          exact hSwapList (allScalars q) (allScalars q) (fun b0 v0 => g v0 (consVec b0 bTail))
        rw [hInner, ihk (fun v0 bTail => sumNatList ((allScalars q).map (fun b0 => g v0 (consVec b0 bTail))))]
    have hEqCons : ∀ (v0 : Scalar q) (b : Fin m → Scalar q),
        (fun i : Fin (n + 1 + m) => consVec v0 (appendVec aTail b) (i.cast hCast)) =
        appendVec (consVec v0 aTail) b := by
      intro v0 b; funext i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => dsimp [consVec, appendVec]
      | succ j =>
        dsimp [consVec, appendVec]
        by_cases h : j < n
        · have h' : j + 1 < n + 1 := by omega
          simp [h, h']
        · have h' : ¬ (j + 1 < n + 1) := by omega
          have hSub : j + 1 - (n + 1) = j - n := by omega
          simp [h, h', hSub]
    calc sumTuples q m (fun b =>
            sumNatList ((allScalars q).map (fun v0 => f (fun i => consVec v0 (appendVec aTail b) (i.cast hCast)))))
        = sumNatList ((allScalars q).map (fun v0 =>
            sumTuples q m (fun b => f (fun i => consVec v0 (appendVec aTail b) (i.cast hCast))))) :=
          hComm m (fun v0 b => f (fun i => consVec v0 (appendVec aTail b) (i.cast hCast)))
      _ = sumNatList ((allScalars q).map (fun v0 =>
            sumTuples q m (fun b => f (appendVec (consVec v0 aTail) b)))) := by
          congr 1; apply List.map_congr_left; intro v0 _
          congr 1; funext b; rw [hEqCons v0 b]

/-- A single CMZ14 blind-issuance query `(m1, m2, r1, r2)` (with user-chosen ElGamal randomness). -/
structure CmzBlindQuery (q : Nat) where
  m1 : Scalar q
  m2 : Scalar q
  r1 : Scalar q
  r2 : Scalar q

/--
  Full `BlindIssueResponse` AGM forgery representation after `Q` blind-issuance queries.
  Covers EVERY group element returned by `issuer_blind_issue`:
    `{G, H, cX0, x1Pub, x2Pub} ∪ {U_i, V_i, E_{1,i}, P_{cx0,i}, P_{x1,i}, P_{x2,i}}_{i < Q}`.
  Note: `E_{2,i} = V_i + k_i * E_{1,i}` is already in the linear span of `{V_i, E_{1,i}}` for
  adversary-known `k_i`, so representing `E_{2,i}` adds no extra basis dimension.
-/
structure FullBlindIssueAgmRep (q : Nat) (Q : Nat) where
  queries : Fin Q → CmzBlindQuery q
  m1Star  : Scalar q
  m2Star  : Scalar q
  uG      : Scalar q
  uH      : Scalar q
  uC      : Scalar q
  uX1     : Scalar q
  uX2     : Scalar q
  uU      : Fin Q → Scalar q
  uV      : Fin Q → Scalar q
  uE1     : Fin Q → Scalar q
  uP0     : Fin Q → Scalar q
  uP1     : Fin Q → Scalar q
  uP2     : Fin Q → Scalar q
  vG      : Scalar q
  vH      : Scalar q
  vC      : Scalar q
  vX1     : Scalar q
  vX2     : Scalar q
  vU      : Fin Q → Scalar q
  vV      : Fin Q → Scalar q
  vE1     : Fin Q → Scalar q
  vP0     : Fin Q → Scalar q
  vP1     : Fin Q → Scalar q
  vP2     : Fin Q → Scalar q

def FullBlindIssueAgmRep.uNonZero {Q : Nat} (rep : FullBlindIssueAgmRep q Q) : Prop :=
  rep.uG ≠ 0 ∨ rep.uH ≠ 0 ∨ rep.uC ≠ 0 ∨ rep.uX1 ≠ 0 ∨ rep.uX2 ≠ 0 ∨
  (∃ i : Fin Q, rep.uU i ≠ 0) ∨ (∃ i : Fin Q, rep.uV i ≠ 0) ∨
  (∃ i : Fin Q, rep.uE1 i ≠ 0) ∨
  (∃ i : Fin Q, rep.uP0 i ≠ 0) ∨ (∃ i : Fin Q, rep.uP1 i ≠ 0) ∨ (∃ i : Fin Q, rep.uP2 i ≠ 0)

def FullBlindIssueAgmRep.isFresh {Q : Nat} (rep : FullBlindIssueAgmRep q Q) : Prop :=
  ∀ i : Fin Q, rep.m1Star ≠ (rep.queries i).m1 ∨ rep.m2Star ≠ (rep.queries i).m2

/-- Forget the extra blind-issuance basis fields to reuse `forgeryPolyBase` and `forgeryPolyH`. -/
def FullBlindIssueAgmRep.toCore {Q : Nat} (rep : FullBlindIssueAgmRep q Q) : AgmForgeryRep q Q where
  queries := fun i => ⟨(rep.queries i).m1, (rep.queries i).m2⟩
  m1Star := rep.m1Star; m2Star := rep.m2Star
  uG := rep.uG; uH := rep.uH; uC := rep.uC; uX1 := rep.uX1; uX2 := rep.uX2
  uU := rep.uU; uV := rep.uV
  vG := rep.vG; vH := rep.vH; vC := rep.vC; vX1 := rep.vX1; vX2 := rep.vX2
  vU := rep.vU; vV := rep.vV

/-- `b_i` coefficient slice (constant in `h_dlog`): adds `E1_i`'s `b_i` part and `P0_i`'s `x0` part. -/
def fullBlindPolyBiA {Q : Nat} (rep : FullBlindIssueAgmRep q Q) (i : Fin Q) : QuadPoly q 4 where
  const := rep.vU i
  lin
    | ⟨0, _⟩ => (rep.vV i + rep.vP0 i) - rep.uU i
    | ⟨1, _⟩ => (rep.vV i * (rep.queries i).m1 + rep.vE1 i * (rep.queries i).r1) - rep.m1Star * rep.uU i
    | ⟨2, _⟩ => (rep.vV i * (rep.queries i).m2 + rep.vE1 i * (rep.queries i).r2) - rep.m2Star * rep.uU i
    | ⟨3, _⟩ => 0
  quad a b :=
    match a.val, b.val with
    | 0, 0 => -(rep.uV i + rep.uP0 i)
    | 0, 1 => -((rep.uV i * (rep.queries i).m1 + rep.uE1 i * (rep.queries i).r1) +
                rep.m1Star * (rep.uV i + rep.uP0 i))
    | 0, 2 => -((rep.uV i * (rep.queries i).m2 + rep.uE1 i * (rep.queries i).r2) +
                rep.m2Star * (rep.uV i + rep.uP0 i))
    | 1, 1 => -(rep.m1Star * (rep.uV i * (rep.queries i).m1 + rep.uE1 i * (rep.queries i).r1))
    | 1, 2 => -(rep.m1Star * (rep.uV i * (rep.queries i).m2 + rep.uE1 i * (rep.queries i).r2) +
                rep.m2Star * (rep.uV i * (rep.queries i).m1 + rep.uE1 i * (rep.queries i).r1))
    | 2, 2 => -(rep.m2Star * (rep.uV i * (rep.queries i).m2 + rep.uE1 i * (rep.queries i).r2))
    | _, _ => 0

/-- `rIss_i` coefficient slice (purely `vE1_i - S* * uE1_i`). -/
def fullBlindPolyRIss {Q : Nat} (rep : FullBlindIssueAgmRep q Q) (i : Fin Q) : QuadPoly q 4 where
  const := rep.vE1 i
  lin
    | ⟨0, _⟩ => -rep.uE1 i
    | ⟨1, _⟩ => -(rep.m1Star * rep.uE1 i)
    | ⟨2, _⟩ => -(rep.m2Star * rep.uE1 i)
    | ⟨3, _⟩ => 0
  quad _ _ := 0

/-- `b_i * h_dlog` coefficient slice: isolates `uP0_i, uP1_i, uP2_i, vP0_i, vP1_i, vP2_i`! -/
def fullBlindPolyBiH {Q : Nat} (rep : FullBlindIssueAgmRep q Q) (i : Fin Q) : QuadPoly q 4 where
  const := 0
  lin
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => rep.vP1 i
    | ⟨2, _⟩ => rep.vP2 i
    | ⟨3, _⟩ => rep.vP0 i
  quad a b :=
    match a.val, b.val with
    | 0, 1 => -rep.uP1 i
    | 0, 2 => -rep.uP2 i
    | 0, 3 => -rep.uP0 i
    | 1, 1 => -(rep.m1Star * rep.uP1 i)
    | 1, 2 => -(rep.m1Star * rep.uP2 i + rep.m2Star * rep.uP1 i)
    | 1, 3 => -(rep.m1Star * rep.uP0 i)
    | 2, 2 => -(rep.m2Star * rep.uP2 i)
    | 2, 3 => -(rep.m2Star * rep.uP0 i)
    | _, _ => 0

/-- `h_dlog`-free part `A(x, (b, rIss))` of the full blind-issuance AGM forgery polynomial. -/
def fullBlindPolyA {Q : Nat} (rep : FullBlindIssueAgmRep q Q) : AffineQuadPoly q 4 (Q + Q) where
  base := forgeryPolyBase rep.toCore
  coeffY j :=
    if h : j.val < Q then fullBlindPolyBiA rep ⟨j.val, h⟩
    else fullBlindPolyRIss rep ⟨j.val - Q, by omega⟩

/-- `h_dlog`-linear part `B(x, b)` of the full blind-issuance AGM forgery polynomial. -/
def fullBlindPolyB {Q : Nat} (rep : FullBlindIssueAgmRep q Q) : AffineQuadPoly q 4 Q where
  base := forgeryPolyH rep.toCore
  coeffY i := fullBlindPolyBiH rep i

/-- Group element `U*` reconstructed from full `BlindIssueResponse` AGM basis. -/
def evalFullBlindAgmU {G : Type} [PrimeGroup G q] {Q : Nat} (rep : FullBlindIssueAgmRep q Q)
    (sk : Kvac.IssuerSecretKey q) (hDlog : Scalar q) (b rIss : Fin Q → Scalar q) : G :=
  let hPt : G := smul hDlog gen
  let pp := Kvac.derivePublicParams ⟨hPt, hPt⟩ sk
  let e1Pt (i : Fin Q) : G :=
    smul (rIss i + (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2) * b i) gen
  let p0Pt (i : Fin Q) : G := smul (b i) pp.cX0
  let p1Pt (i : Fin Q) : G := smul (b i) pp.x1Pub
  let p2Pt (i : Fin Q) : G := smul (b i) pp.x2Pub
  add (add (evalAgmU rep.toCore sk hDlog b) (finPtSum (fun i => smul (rep.uE1 i) (e1Pt i))))
      (finPtSum (fun i =>
        add (smul (rep.uP0 i) (p0Pt i))
            (add (smul (rep.uP1 i) (p1Pt i)) (smul (rep.uP2 i) (p2Pt i)))))

/-- Group element `V*` reconstructed from full `BlindIssueResponse` AGM basis. -/
def evalFullBlindAgmV {G : Type} [PrimeGroup G q] {Q : Nat} (rep : FullBlindIssueAgmRep q Q)
    (sk : Kvac.IssuerSecretKey q) (hDlog : Scalar q) (b rIss : Fin Q → Scalar q) : G :=
  let hPt : G := smul hDlog gen
  let pp := Kvac.derivePublicParams ⟨hPt, hPt⟩ sk
  let e1Pt (i : Fin Q) : G :=
    smul (rIss i + (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2) * b i) gen
  let p0Pt (i : Fin Q) : G := smul (b i) pp.cX0
  let p1Pt (i : Fin Q) : G := smul (b i) pp.x1Pub
  let p2Pt (i : Fin Q) : G := smul (b i) pp.x2Pub
  add (add (evalAgmV rep.toCore sk hDlog b) (finPtSum (fun i => smul (rep.vE1 i) (e1Pt i))))
      (finPtSum (fun i =>
        add (smul (rep.vP0 i) (p0Pt i))
            (add (smul (rep.vP1 i) (p1Pt i)) (smul (rep.vP2 i) (p2Pt i)))))

/-- Exact root count of `A(x, (b, rIss)) + B(x, b) * h_dlog = 0` over `(Scalar q)^{5 + 2Q}`. -/
def countFullBlindRoots (q Q : Nat) [PrimeOrder q]
    (A : AffineQuadPoly q 4 (Q + Q)) (B : AffineQuadPoly q 4 Q) : Nat :=
  sumTuples q 4 (fun x =>
    sumTuples q Q (fun b =>
      sumTuples q Q (fun rIss =>
        countScalars q (fun hDlog =>
          decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0)))))

private theorem fullBlindPolyBiA_eval {Q : Nat} (rep : FullBlindIssueAgmRep q Q) (i : Fin Q)
    (x0 x1 x2 x0b : Scalar q) :
    let S := x0 + x1 * rep.m1Star + x2 * rep.m2Star
    let vLin := rep.vU i + (rep.vV i + rep.vP0 i) * x0 +
                (rep.vV i * (rep.queries i).m1 + rep.vE1 i * (rep.queries i).r1) * x1 +
                (rep.vV i * (rep.queries i).m2 + rep.vE1 i * (rep.queries i).r2) * x2
    let uLin := rep.uU i + (rep.uV i + rep.uP0 i) * x0 +
                (rep.uV i * (rep.queries i).m1 + rep.uE1 i * (rep.queries i).r1) * x1 +
                (rep.uV i * (rep.queries i).m2 + rep.uE1 i * (rep.queries i).r2) * x2
    (fullBlindPolyBiA rep i).eval (packKey x0 x1 x2 x0b) = vLin - S * uLin := by
  haveI : Std.Associative (α := Scalar q) (· + ·) := ⟨Scalar.add_assoc⟩
  haveI : Std.Commutative (α := Scalar q) (· + ·) := ⟨Scalar.add_comm⟩
  haveI : Std.Associative (α := Scalar q) (· * ·) := ⟨Scalar.mul_assoc⟩
  haveI : Std.Commutative (α := Scalar q) (· * ·) := ⟨Scalar.mul_comm⟩
  dsimp only
  rw [eval_quad4_explicit]
  dsimp only [fullBlindPolyBiA]
  generalize rep.uV i + rep.uP0 i = c0
  generalize rep.uV i * (rep.queries i).m1 + rep.uE1 i * (rep.queries i).r1 = c1
  generalize rep.uV i * (rep.queries i).m2 + rep.uE1 i * (rep.queries i).r2 = c2
  generalize rep.vV i + rep.vP0 i = d0
  generalize rep.vV i * (rep.queries i).m1 + rep.vE1 i * (rep.queries i).r1 = d1
  generalize rep.vV i * (rep.queries i).m2 + rep.vE1 i * (rep.queries i).r2 = d2
  simp only [Scalar.sub_eq_add_neg, Scalar.zero_mul, Scalar.zero_add, Scalar.add_zero,
             Scalar.neg_mul, Scalar.left_distrib, Scalar.right_distrib,
             Scalar.neg_add]
  have hNorm : ∀ (a b c : Scalar q), a * (b * c) = (a * b) * c := fun a b c => (Scalar.mul_assoc a b c).symm
  simp only [hNorm]
  ac_rfl

private theorem fullBlindPolyRIss_eval {Q : Nat} (rep : FullBlindIssueAgmRep q Q) (i : Fin Q)
    (x0 x1 x2 x0b : Scalar q) :
    let S := x0 + x1 * rep.m1Star + x2 * rep.m2Star
    (fullBlindPolyRIss rep i).eval (packKey x0 x1 x2 x0b) = rep.vE1 i - S * rep.uE1 i := by
  haveI : Std.Associative (α := Scalar q) (· + ·) := ⟨Scalar.add_assoc⟩
  haveI : Std.Commutative (α := Scalar q) (· + ·) := ⟨Scalar.add_comm⟩
  haveI : Std.Associative (α := Scalar q) (· * ·) := ⟨Scalar.mul_assoc⟩
  haveI : Std.Commutative (α := Scalar q) (· * ·) := ⟨Scalar.mul_comm⟩
  dsimp only
  rw [eval_quad4_explicit]
  dsimp only [fullBlindPolyRIss]
  simp only [Scalar.sub_eq_add_neg, Scalar.zero_mul, Scalar.zero_add, Scalar.add_zero,
             Scalar.neg_mul, Scalar.right_distrib, Scalar.neg_add]
  have h1 : -(x1 * rep.m1Star * rep.uE1 i) = -(rep.m1Star * rep.uE1 i * x1) := by congr 1; ac_rfl
  have h2 : -(x2 * rep.m2Star * rep.uE1 i) = -(rep.m2Star * rep.uE1 i * x2) := by congr 1; ac_rfl
  have h3 : -(x0 * rep.uE1 i) = -(rep.uE1 i * x0) := by congr 1; ac_rfl
  rw [h1, h2, h3]
  ac_rfl

private theorem fullBlindPolyBiH_eval {Q : Nat} (rep : FullBlindIssueAgmRep q Q) (i : Fin Q)
    (x0 x1 x2 x0b : Scalar q) :
    let S := x0 + x1 * rep.m1Star + x2 * rep.m2Star
    (fullBlindPolyBiH rep i).eval (packKey x0 x1 x2 x0b) =
    (rep.vP0 i * x0b + rep.vP1 i * x1 + rep.vP2 i * x2) -
    S * (rep.uP0 i * x0b + rep.uP1 i * x1 + rep.uP2 i * x2) := by
  haveI : Std.Associative (α := Scalar q) (· + ·) := ⟨Scalar.add_assoc⟩
  haveI : Std.Commutative (α := Scalar q) (· + ·) := ⟨Scalar.add_comm⟩
  haveI : Std.Associative (α := Scalar q) (· * ·) := ⟨Scalar.mul_assoc⟩
  haveI : Std.Commutative (α := Scalar q) (· * ·) := ⟨Scalar.mul_comm⟩
  dsimp only
  rw [eval_quad4_explicit]
  dsimp only [fullBlindPolyBiH]
  simp only [Scalar.sub_eq_add_neg, Scalar.zero_mul, Scalar.zero_add, Scalar.add_zero,
             Scalar.neg_mul, Scalar.right_distrib, Scalar.left_distrib, Scalar.neg_add]
  have h1 : -(rep.uP1 i * x1 * x0) = -(x0 * (rep.uP1 i * x1)) := by congr 1; ac_rfl
  have h2 : -(rep.uP2 i * x2 * x0) = -(x0 * (rep.uP2 i * x2)) := by congr 1; ac_rfl
  have h3 : -(rep.uP0 i * x0b * x0) = -(x0 * (rep.uP0 i * x0b)) := by congr 1; ac_rfl
  have h4 : -(rep.m1Star * rep.uP1 i * (x1 * x1)) = -(x1 * rep.m1Star * (rep.uP1 i * x1)) := by congr 1; ac_rfl
  have h5 : -(rep.m1Star * rep.uP2 i * x2 * x1) = -(x1 * rep.m1Star * (rep.uP2 i * x2)) := by congr 1; ac_rfl
  have h6 : -(rep.m2Star * rep.uP1 i * x2 * x1) = -(x2 * rep.m2Star * (rep.uP1 i * x1)) := by congr 1; ac_rfl
  have h7 : -(rep.m1Star * rep.uP0 i * x0b * x1) = -(x1 * rep.m1Star * (rep.uP0 i * x0b)) := by congr 1; ac_rfl
  have h8 : -(rep.m2Star * rep.uP2 i * (x2 * x2)) = -(x2 * rep.m2Star * (rep.uP2 i * x2)) := by congr 1; ac_rfl
  have h9 : -(rep.m2Star * rep.uP0 i * x0b * x2) = -(x2 * rep.m2Star * (rep.uP0 i * x0b)) := by congr 1; ac_rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ac_rfl

private theorem finDot_sub_mul {m : Nat} (S : Scalar q) (f g y : Fin m → Scalar q) :
    finDot (fun i => f i - S * g i) y = finDot f y - S * finDot g y := by
  induction m with
  | zero => simp [finDot, Scalar.mul_zero, Scalar.sub_self]
  | succ m ih =>
    change (f ⟨0, Nat.zero_lt_succ m⟩ - S * g ⟨0, Nat.zero_lt_succ m⟩) * y ⟨0, Nat.zero_lt_succ m⟩ +
           finDot (fun i => tailVec f i - S * tailVec g i) (tailVec y) =
           (f ⟨0, Nat.zero_lt_succ m⟩ * y ⟨0, Nat.zero_lt_succ m⟩ + finDot (tailVec f) (tailVec y)) -
           S * (g ⟨0, Nat.zero_lt_succ m⟩ * y ⟨0, Nat.zero_lt_succ m⟩ + finDot (tailVec g) (tailVec y))
    rw [ih (tailVec f) (tailVec g) (tailVec y), Scalar.sub_mul, Scalar.left_distrib,
        Scalar.mul_assoc S, Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
        Scalar.sub_eq_add_neg, Scalar.neg_add]
    exact scalar_add4_swap _ _ _ _

/--
  **Theorem (Full `BlindIssueResponse` AGM Group-Equation Bridge):**
  For ANY `FullBlindIssueAgmRep` covering `{G, H, cX0, x1Pub, x2Pub} ∪ {U_i, V_i, E1_i, P0_i, P1_i, P2_i}`,
  the group-level CMZ14 forgery equation `V* = (x0 + x1*m1* + x2*m2*) * U*` holds in `PrimeGroup G q`
  **if and only if** the formal polynomial `A(x, (b, rIss)) + B(x, b) * h_dlog = 0` in `Scalar q`.
-/
theorem cmz14_full_blind_issue_agm_bridge {G : Type} [PrimeGroup G q] {Q : Nat}
    (rep : FullBlindIssueAgmRep q Q)
    (sk : Kvac.IssuerSecretKey q) (hDlog : Scalar q) (b rIss : Fin Q → Scalar q) :
    let S := sk.x0 + sk.x1 * rep.m1Star + sk.x2 * rep.m2Star
    evalFullBlindAgmV (G := G) rep sk hDlog b rIss =
      smul S (evalFullBlindAgmU (G := G) rep sk hDlog b rIss) ↔
    (fullBlindPolyA rep).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) (appendVec b rIss) +
    (fullBlindPolyB rep).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) b * hDlog = 0 := by
  haveI : Std.Associative (α := Scalar q) (· + ·) := ⟨Scalar.add_assoc⟩
  haveI : Std.Commutative (α := Scalar q) (· + ·) := ⟨Scalar.add_comm⟩
  haveI : Std.Associative (α := Scalar q) (· * ·) := ⟨Scalar.mul_assoc⟩
  haveI : Std.Commutative (α := Scalar q) (· * ·) := ⟨Scalar.mul_comm⟩
  dsimp only
  let S := sk.x0 + sk.x1 * rep.m1Star + sk.x2 * rep.m2Star
  have hCoreCollapse : ∀ (cG cH cC cX1 cX2 : Scalar q) (cU cV : Fin Q → Scalar q),
      let hPt : G := smul hDlog gen
      let pp := Kvac.derivePublicParams ⟨hPt, hPt⟩ sk
      let macU (i : Fin Q) : G := smul (b i) gen
      let macV (i : Fin Q) : G :=
        smul ((sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) * b i) gen
      add (add (add (add (smul cG gen) (smul cH hPt))
                    (add (smul cC pp.cX0) (add (smul cX1 pp.x1Pub) (smul cX2 pp.x2Pub))))
               (finPtSum (fun i => smul (cU i) (macU i))))
          (finPtSum (fun i => smul (cV i) (macV i))) =
      smul ((cG + cC * sk.x0) +
            (cH + cC * sk.x0Blind + cX1 * sk.x1 + cX2 * sk.x2) * hDlog +
            finDot (fun i => cU i + cV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b)
           gen := by
    intro cG cH cC cX1 cX2 cU cV
    dsimp only [Kvac.derivePublicParams]
    simp only [smul_add_point, ← smul_mul]
    rw [add_assoc (add (add (smul cG gen) (smul (cH * hDlog) gen)) _)]
    rw [← finPtSum_add]
    have hSumMac : finPtSum (fun i : Fin Q =>
          add (smul (cU i * b i) (gen : G))
              (smul (cV i * ((sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) * b i)) gen)) =
        smul (finDot (fun i => cU i + cV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2)) b) gen := by
      rw [smul_finDot_gen]; congr 1; funext i
      rw [← smul_add_scalar, Scalar.right_distrib (cU i), ← Scalar.mul_assoc (cV i)]
    rw [hSumMac]
    simp only [← smul_add_scalar]
    congr 1; congr 1
    simp only [Scalar.right_distrib, Scalar.mul_assoc]
    let tG := cG; let tH := cH * hDlog; let tC0 := cC * sk.x0
    let tCb := cC * (sk.x0Blind * hDlog); let tX1 := cX1 * (sk.x1 * hDlog); let tX2 := cX2 * (sk.x2 * hDlog)
    change tG + tH + (tC0 + tCb + (tX1 + tX2)) = tG + tC0 + (tH + tCb + tX1 + tX2)
    rw [Scalar.add_assoc tC0 tCb (tX1 + tX2),
        scalar_add4_swap tG tH tC0 (tCb + (tX1 + tX2)),
        ← Scalar.add_assoc tH tCb (tX1 + tX2), ← Scalar.add_assoc (tH + tCb) tX1 tX2]
  have hExtraCollapse : ∀ (cG cH cC cX1 cX2 : Scalar q) (cU cV cE1 cP0 cP1 cP2 : Fin Q → Scalar q),
      let hPt : G := smul hDlog gen
      let pp := Kvac.derivePublicParams ⟨hPt, hPt⟩ sk
      let macU (i : Fin Q) : G := smul (b i) gen
      let macV (i : Fin Q) : G :=
        smul ((sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) * b i) gen
      let e1Pt (i : Fin Q) : G :=
        smul (rIss i + (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2) * b i) gen
      let p0Pt (i : Fin Q) : G := smul (b i) pp.cX0
      let p1Pt (i : Fin Q) : G := smul (b i) pp.x1Pub
      let p2Pt (i : Fin Q) : G := smul (b i) pp.x2Pub
      add (add (add (add (add (smul cG gen) (smul cH hPt))
                         (add (smul cC pp.cX0) (add (smul cX1 pp.x1Pub) (smul cX2 pp.x2Pub))))
                    (finPtSum (fun i => smul (cU i) (macU i))))
               (finPtSum (fun i => smul (cV i) (macV i))))
          (finPtSum (fun i => smul (cE1 i) (e1Pt i))) =
      smul ((cG + cC * sk.x0) +
            (cH + cC * sk.x0Blind + cX1 * sk.x1 + cX2 * sk.x2) * hDlog +
            finDot (fun i => cU i + cV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) +
                             cE1 i * (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2)) b +
            finDot cE1 rIss) gen := by
    intro cG cH cC cX1 cX2 cU cV cE1 _ _ _
    dsimp only
    rw [hCoreCollapse cG cH cC cX1 cX2 cU cV]
    have hE1Sum : finPtSum (fun i : Fin Q =>
          smul (cE1 i) (smul (rIss i + (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2) * b i) (gen : G))) =
        smul (finDot (fun i => cE1 i * (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2)) b +
              finDot cE1 rIss) gen := by
      rw [smul_add_scalar, smul_finDot_gen, smul_finDot_gen, ← finPtSum_add]
      congr 1; funext i
      rw [← smul_mul, ← smul_add_scalar, Scalar.left_distrib (cE1 i), Scalar.mul_assoc (cE1 i), Scalar.add_comm]
    rw [hE1Sum, ← smul_add_scalar]
    congr 1
    have hDotAdd : ∀ {m : Nat} (f g y : Fin m → Scalar q),
        finDot f y + finDot g y = finDot (fun i => f i + g i) y := by
      intro m
      induction m with
      | zero => intro _ _ _; exact Scalar.zero_add 0
      | succ m ih =>
        intro f g y
        change (f ⟨0, _⟩ * y ⟨0, _⟩ + finDot (tailVec f) (tailVec y)) +
               (g ⟨0, _⟩ * y ⟨0, _⟩ + finDot (tailVec g) (tailVec y)) =
               (f ⟨0, _⟩ + g ⟨0, _⟩) * y ⟨0, _⟩ +
               finDot (fun i => tailVec f i + tailVec g i) (tailVec y)
        rw [Scalar.right_distrib, ← ih (tailVec f) (tailVec g) (tailVec y)]
        exact scalar_add4_swap _ _ _ _
    rw [Scalar.add_assoc, ← Scalar.add_assoc (finDot _ b), hDotAdd, ← Scalar.add_assoc]
  have hPCollapse : ∀ (cP0 cP1 cP2 : Fin Q → Scalar q),
      let hPt : G := smul hDlog gen
      let pp := Kvac.derivePublicParams ⟨hPt, hPt⟩ sk
      finPtSum (fun i : Fin Q =>
        add (smul (cP0 i) (smul (b i) pp.cX0))
            (add (smul (cP1 i) (smul (b i) pp.x1Pub)) (smul (cP2 i) (smul (b i) pp.x2Pub)))) =
      smul (finDot (fun i => cP0 i * sk.x0) b +
            finDot (fun i => cP0 i * sk.x0Blind + cP1 i * sk.x1 + cP2 i * sk.x2) b * hDlog) gen := by
    intro cP0 cP1 cP2
    haveI : Std.Associative (α := Scalar q) (· + ·) := ⟨Scalar.add_assoc⟩
    haveI : Std.Commutative (α := Scalar q) (· + ·) := ⟨Scalar.add_comm⟩
    haveI : Std.Associative (α := Scalar q) (· * ·) := ⟨Scalar.mul_assoc⟩
    haveI : Std.Commutative (α := Scalar q) (· * ·) := ⟨Scalar.mul_comm⟩
    dsimp only [Kvac.derivePublicParams]
    have hDist : smul (finDot (fun i => cP0 i * sk.x0Blind + cP1 i * sk.x1 + cP2 i * sk.x2) b * hDlog) (gen : G) =
        finPtSum (fun i => smul ((cP0 i * sk.x0Blind + cP1 i * sk.x1 + cP2 i * sk.x2) * hDlog * b i) gen) := by
      have hMulDot : ∀ {m : Nat} (f y : Fin m → Scalar q),
          finDot f y * hDlog = finDot (fun i => f i * hDlog) y := by
        intro m
        induction m with
        | zero => intro _ _; exact Scalar.zero_mul hDlog
        | succ m ih =>
          intro f y
          change (f ⟨0, _⟩ * y ⟨0, _⟩ + finDot (tailVec f) (tailVec y)) * hDlog =
                 f ⟨0, _⟩ * hDlog * y ⟨0, _⟩ + finDot (fun i => tailVec f i * hDlog) (tailVec y)
          rw [Scalar.right_distrib, ih, Scalar.mul_assoc (f ⟨0, _⟩), Scalar.mul_comm (y ⟨0, _⟩) hDlog,
              ← Scalar.mul_assoc (f ⟨0, _⟩)]
      rw [hMulDot, smul_finDot_gen]
    rw [smul_add_scalar _ _ (gen : G), smul_finDot_gen, hDist, ← finPtSum_add]
    congr 1; funext i
    simp only [← smul_mul, ← smul_add_scalar]
    congr 1
    simp only [Scalar.left_distrib, Scalar.right_distrib]
    ac_rfl
  have hU : evalFullBlindAgmU rep sk hDlog b rIss =
      smul ((rep.uG + rep.uC * sk.x0) +
            (rep.uH + rep.uC * sk.x0Blind + rep.uX1 * sk.x1 + rep.uX2 * sk.x2) * hDlog +
            finDot (fun i => rep.uU i + (rep.uV i + rep.uP0 i) * sk.x0 +
                             (rep.uV i * (rep.queries i).m1 + rep.uE1 i * (rep.queries i).r1) * sk.x1 +
                             (rep.uV i * (rep.queries i).m2 + rep.uE1 i * (rep.queries i).r2) * sk.x2) b +
            finDot rep.uE1 rIss +
            finDot (fun i => rep.uP0 i * sk.x0Blind + rep.uP1 i * sk.x1 + rep.uP2 i * sk.x2) b * hDlog) (gen : G) := by
    unfold evalFullBlindAgmU evalAgmU
    dsimp only [FullBlindIssueAgmRep.toCore]
    rw [hExtraCollapse rep.uG rep.uH rep.uC rep.uX1 rep.uX2 rep.uU rep.uV rep.uE1 rep.uP0 rep.uP1 rep.uP2,
        hPCollapse rep.uP0 rep.uP1 rep.uP2, ← smul_add_scalar]
    congr 1
    have hDotAdd : ∀ {m : Nat} (f g y : Fin m → Scalar q),
        finDot f y + finDot g y = finDot (fun i => f i + g i) y := by
      intro m
      induction m with
      | zero => intro _ _ _; exact Scalar.zero_add 0
      | succ m ih =>
        intro f g y
        change (f ⟨0, _⟩ * y ⟨0, _⟩ + finDot (tailVec f) (tailVec y)) +
               (g ⟨0, _⟩ * y ⟨0, _⟩ + finDot (tailVec g) (tailVec y)) =
               (f ⟨0, _⟩ + g ⟨0, _⟩) * y ⟨0, _⟩ +
               finDot (fun i => tailVec f i + tailVec g i) (tailVec y)
        rw [Scalar.right_distrib, ← ih (tailVec f) (tailVec g) (tailVec y)]
        exact scalar_add4_swap _ _ _ _
    have hFnEq : (fun i => (rep.uU i + rep.uV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) +
                            rep.uE1 i * (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2)) +
                           rep.uP0 i * sk.x0) =
                 (fun i => rep.uU i + (rep.uV i + rep.uP0 i) * sk.x0 +
                           (rep.uV i * (rep.queries i).m1 + rep.uE1 i * (rep.queries i).r1) * sk.x1 +
                           (rep.uV i * (rep.queries i).m2 + rep.uE1 i * (rep.queries i).r2) * sk.x2) := by
      funext i
      simp only [Scalar.left_distrib, Scalar.right_distrib]
      have h1 : rep.uV i * (sk.x1 * (rep.queries i).m1) = rep.uV i * (rep.queries i).m1 * sk.x1 := by ac_rfl
      have h2 : rep.uV i * (sk.x2 * (rep.queries i).m2) = rep.uV i * (rep.queries i).m2 * sk.x2 := by ac_rfl
      have h3 : rep.uE1 i * (sk.x1 * (rep.queries i).r1) = rep.uE1 i * (rep.queries i).r1 * sk.x1 := by ac_rfl
      have h4 : rep.uE1 i * (sk.x2 * (rep.queries i).r2) = rep.uE1 i * (rep.queries i).r2 * sk.x2 := by ac_rfl
      rw [h1, h2, h3, h4]
      ac_rfl
    rw [← hFnEq, ← hDotAdd (fun i => rep.uU i + rep.uV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) +
                                     rep.uE1 i * (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2))
                            (fun i => rep.uP0 i * sk.x0) b]
    ac_rfl
  have hV : evalFullBlindAgmV rep sk hDlog b rIss =
      smul ((rep.vG + rep.vC * sk.x0) +
            (rep.vH + rep.vC * sk.x0Blind + rep.vX1 * sk.x1 + rep.vX2 * sk.x2) * hDlog +
            finDot (fun i => rep.vU i + (rep.vV i + rep.vP0 i) * sk.x0 +
                             (rep.vV i * (rep.queries i).m1 + rep.vE1 i * (rep.queries i).r1) * sk.x1 +
                             (rep.vV i * (rep.queries i).m2 + rep.vE1 i * (rep.queries i).r2) * sk.x2) b +
            finDot rep.vE1 rIss +
            finDot (fun i => rep.vP0 i * sk.x0Blind + rep.vP1 i * sk.x1 + rep.vP2 i * sk.x2) b * hDlog) (gen : G) := by
    unfold evalFullBlindAgmV evalAgmV
    dsimp only [FullBlindIssueAgmRep.toCore]
    rw [hExtraCollapse rep.vG rep.vH rep.vC rep.vX1 rep.vX2 rep.vU rep.vV rep.vE1 rep.vP0 rep.vP1 rep.vP2,
        hPCollapse rep.vP0 rep.vP1 rep.vP2, ← smul_add_scalar]
    congr 1
    have hDotAdd : ∀ {m : Nat} (f g y : Fin m → Scalar q),
        finDot f y + finDot g y = finDot (fun i => f i + g i) y := by
      intro m
      induction m with
      | zero => intro _ _ _; exact Scalar.zero_add 0
      | succ m ih =>
        intro f g y
        change (f ⟨0, _⟩ * y ⟨0, _⟩ + finDot (tailVec f) (tailVec y)) +
               (g ⟨0, _⟩ * y ⟨0, _⟩ + finDot (tailVec g) (tailVec y)) =
               (f ⟨0, _⟩ + g ⟨0, _⟩) * y ⟨0, _⟩ +
               finDot (fun i => tailVec f i + tailVec g i) (tailVec y)
        rw [Scalar.right_distrib, ← ih (tailVec f) (tailVec g) (tailVec y)]
        exact scalar_add4_swap _ _ _ _
    have hFnEq : (fun i => (rep.vU i + rep.vV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) +
                            rep.vE1 i * (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2)) +
                           rep.vP0 i * sk.x0) =
                 (fun i => rep.vU i + (rep.vV i + rep.vP0 i) * sk.x0 +
                           (rep.vV i * (rep.queries i).m1 + rep.vE1 i * (rep.queries i).r1) * sk.x1 +
                           (rep.vV i * (rep.queries i).m2 + rep.vE1 i * (rep.queries i).r2) * sk.x2) := by
      funext i
      simp only [Scalar.left_distrib, Scalar.right_distrib]
      have h1 : rep.vV i * (sk.x1 * (rep.queries i).m1) = rep.vV i * (rep.queries i).m1 * sk.x1 := by ac_rfl
      have h2 : rep.vV i * (sk.x2 * (rep.queries i).m2) = rep.vV i * (rep.queries i).m2 * sk.x2 := by ac_rfl
      have h3 : rep.vE1 i * (sk.x1 * (rep.queries i).r1) = rep.vE1 i * (rep.queries i).r1 * sk.x1 := by ac_rfl
      have h4 : rep.vE1 i * (sk.x2 * (rep.queries i).r2) = rep.vE1 i * (rep.queries i).r2 * sk.x2 := by ac_rfl
      rw [h1, h2, h3, h4]
      ac_rfl
    rw [← hFnEq, ← hDotAdd (fun i => rep.vU i + rep.vV i * (sk.x0 + sk.x1 * (rep.queries i).m1 + sk.x2 * (rep.queries i).m2) +
                                     rep.vE1 i * (sk.x1 * (rep.queries i).r1 + sk.x2 * (rep.queries i).r2))
                            (fun i => rep.vP0 i * sk.x0) b]
    ac_rfl
  rw [hU, hV, ← smul_mul]
  let uLinB (i : Fin Q) := rep.uU i + (rep.uV i + rep.uP0 i) * sk.x0 +
                           (rep.uV i * (rep.queries i).m1 + rep.uE1 i * (rep.queries i).r1) * sk.x1 +
                           (rep.uV i * (rep.queries i).m2 + rep.uE1 i * (rep.queries i).r2) * sk.x2
  let vLinB (i : Fin Q) := rep.vU i + (rep.vV i + rep.vP0 i) * sk.x0 +
                           (rep.vV i * (rep.queries i).m1 + rep.vE1 i * (rep.queries i).r1) * sk.x1 +
                           (rep.vV i * (rep.queries i).m2 + rep.vE1 i * (rep.queries i).r2) * sk.x2
  let uPB (i : Fin Q) := rep.uP0 i * sk.x0Blind + rep.uP1 i * sk.x1 + rep.uP2 i * sk.x2
  let vPB (i : Fin Q) := rep.vP0 i * sk.x0Blind + rep.vP1 i * sk.x1 + rep.vP2 i * sk.x2
  have hPolyEq :
      (fullBlindPolyA rep).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) (appendVec b rIss) +
      (fullBlindPolyB rep).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) b * hDlog =
      ((rep.vG + rep.vC * sk.x0) +
       (rep.vH + rep.vC * sk.x0Blind + rep.vX1 * sk.x1 + rep.vX2 * sk.x2) * hDlog +
       finDot vLinB b + finDot rep.vE1 rIss + finDot vPB b * hDlog) -
      S * ((rep.uG + rep.uC * sk.x0) +
           (rep.uH + rep.uC * sk.x0Blind + rep.uX1 * sk.x1 + rep.uX2 * sk.x2) * hDlog +
           finDot uLinB b + finDot rep.uE1 rIss + finDot uPB b * hDlog) := by
    change (forgeryPolyBase rep.toCore).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) +
           finDot (fun j : Fin (Q + Q) =>
             ((fullBlindPolyA rep).coeffY j).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind)) (appendVec b rIss) +
           ((forgeryPolyH rep.toCore).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind) +
            finDot (fun i : Fin Q => (fullBlindPolyBiH rep i).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind)) b) * hDlog = _
    have hCoeffA : (fun j : Fin (Q + Q) =>
          ((fullBlindPolyA rep).coeffY j).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind)) =
        appendVec (fun i => vLinB i - S * uLinB i) (fun i => rep.vE1 i - S * rep.uE1 i) := by
      funext j
      dsimp only [fullBlindPolyA, appendVec]
      by_cases h : j.val < Q
      · simp only [h, ↓reduceDIte]
        exact fullBlindPolyBiA_eval rep ⟨j.val, h⟩ sk.x0 sk.x1 sk.x2 sk.x0Blind
      · simp only [h, ↓reduceDIte]
        exact fullBlindPolyRIss_eval rep ⟨j.val - Q, by omega⟩ sk.x0 sk.x1 sk.x2 sk.x0Blind
    have hCoeffB : (fun i : Fin Q => (fullBlindPolyBiH rep i).eval (packKey sk.x0 sk.x1 sk.x2 sk.x0Blind)) =
        (fun i => vPB i - S * uPB i) := by
      funext i; exact fullBlindPolyBiH_eval rep i sk.x0 sk.x1 sk.x2 sk.x0Blind
    rw [hCoeffA, hCoeffB, finDot_appendVec, finDot_sub_mul, finDot_sub_mul, finDot_sub_mul,
        forgeryPolyBase_eval, forgeryPolyH_eval]
    dsimp only [FullBlindIssueAgmRep.toCore]
    let a1 := rep.vG + rep.vC * sk.x0
    let a2 := rep.vH + rep.vC * sk.x0Blind + rep.vX1 * sk.x1 + rep.vX2 * sk.x2
    let a3 := finDot vLinB b
    let a4 := finDot rep.vE1 rIss
    let a5 := finDot vPB b
    let b1 := rep.uG + rep.uC * sk.x0
    let b2 := rep.uH + rep.uC * sk.x0Blind + rep.uX1 * sk.x1 + rep.uX2 * sk.x2
    let b3 := finDot uLinB b
    let b4 := finDot rep.uE1 rIss
    let b5 := finDot uPB b
    change (a1 - S * b1) + ((a3 - S * b3) + (a4 - S * b4)) + ((a2 - S * b2) + (a5 - S * b5)) * hDlog =
           (a1 + a2 * hDlog + a3 + a4 + a5 * hDlog) - S * (b1 + b2 * hDlog + b3 + b4 + b5 * hDlog)
    have hDist5 : ∀ x y z w v : Scalar q,
        S * (x + y + z + w + v) = S * x + S * y + S * z + S * w + S * v := by
      intro x y z w v; simp only [Scalar.left_distrib]
    rw [hDist5, Scalar.right_distrib (a2 - S * b2) (a5 - S * b5) hDlog,
        Scalar.sub_mul a2 (S * b2) hDlog, Scalar.sub_mul a5 (S * b5) hDlog,
        Scalar.mul_assoc S b2 hDlog, Scalar.mul_assoc S b5 hDlog]
    simp only [Scalar.sub_eq_add_neg, Scalar.neg_add]
    ac_rfl
  constructor
  · intro hPtEq
    have hScEq := gen_inj _ _ hPtEq
    rw [hPolyEq, hScEq, Scalar.sub_self]
  · intro hPoly0
    rw [hPolyEq] at hPoly0
    have hScEq := Scalar.sub_eq_zero hPoly0
    rw [hScEq]

/--
  **Theorem (Full `BlindIssueResponse` AGM Forgery Polynomial Non-Vanishing):**
  Whenever the adversary outputs a nontrivial `U*` (`rep.uNonZero`) over the full
  `BlindIssueResponse` basis `{G, H, cX0, x1Pub, x2Pub} ∪ {U_i, V_i, E1_i, P0_i, P1_i, P2_i}`
  and strictly fresh attributes `(m1*, m2*)` (`rep.isFresh`), `(fullBlindPolyA rep, fullBlindPolyB rep)`
  is **NOT identically zero**.
-/
theorem cmz14_full_blind_issue_forgery_poly_nonzero {Q : Nat} (rep : FullBlindIssueAgmRep q Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) :
    ¬ ((fullBlindPolyA rep).isZero ∧ (fullBlindPolyB rep).isZero) := by
  intro ⟨hAZ, hBZ⟩
  have hBaseZ : (forgeryPolyBase rep.toCore).isZero := hAZ.1
  have hHZ : (forgeryPolyH rep.toCore).isZero := hBZ.1
  have hBiHZ : ∀ i : Fin Q, (fullBlindPolyBiH rep i).isZero := hBZ.2
  have hBiAZ : ∀ i : Fin Q, (fullBlindPolyBiA rep i).isZero := fun i => by
    have h := hAZ.2 ⟨i.val, by omega⟩
    dsimp [fullBlindPolyA] at h
    simpa [i.isLt] using h
  have hRIssZ : ∀ i : Fin Q, (fullBlindPolyRIss rep i).isZero := fun i => by
    have h := hAZ.2 ⟨Q + i.val, by omega⟩
    dsimp [fullBlindPolyA] at h
    have hNot : ¬ (Q + i.val < Q) := by omega
    have hSub : Q + i.val - Q = i.val := by omega
    simpa [hNot, hSub] using h
  -- 1. `rIss_i` slices force `uE1_i = 0` and `vE1_i = 0`.
  have huE1 : ∀ i : Fin Q, rep.uE1 i = 0 := fun i =>
    (scalar_neg_eq_zero_iff (rep.uE1 i)).mp ((hRIssZ i).2.1 ⟨0, by omega⟩)
  have hvE1 : ∀ i : Fin Q, rep.vE1 i = 0 := fun i => (hRIssZ i).1
  -- 2. `b_i * h_dlog` slices force `uP0_i = uP1_i = uP2_i = 0` and `vP0_i = vP1_i = vP2_i = 0`.
  have huP0 : ∀ i : Fin Q, rep.uP0 i = 0 := fun i => by
    have h := (hBiHZ i).2.2 ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide)
    dsimp [fullBlindPolyBiH] at h
    exact (scalar_neg_eq_zero_iff (rep.uP0 i)).mp h
  have huP1 : ∀ i : Fin Q, rep.uP1 i = 0 := fun i => by
    have h := (hBiHZ i).2.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
    dsimp [fullBlindPolyBiH] at h
    exact (scalar_neg_eq_zero_iff (rep.uP1 i)).mp h
  have huP2 : ∀ i : Fin Q, rep.uP2 i = 0 := fun i => by
    have h := (hBiHZ i).2.2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    dsimp [fullBlindPolyBiH] at h
    exact (scalar_neg_eq_zero_iff (rep.uP2 i)).mp h
  have hvP0 : ∀ i : Fin Q, rep.vP0 i = 0 := fun i => (hBiHZ i).2.1 ⟨3, by omega⟩
  -- 3. Remaining static key/generator coefficients vanish exactly as in `cmz14_forgery_poly_nonzero`.
  have huC : rep.uC = 0 :=
    (scalar_neg_eq_zero_iff rep.uC).mp (hBaseZ.2.2 ⟨0, by omega⟩ ⟨0, by omega⟩ (by decide))
  have huH : rep.uH = 0 := (scalar_neg_eq_zero_iff rep.uH).mp (hHZ.2.1 ⟨0, by omega⟩)
  have huX1 : rep.uX1 = 0 := by
    have h := hHZ.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
    dsimp [forgeryPolyH, FullBlindIssueAgmRep.toCore] at h
    exact (scalar_neg_eq_zero_iff rep.uX1).mp h
  have huX2 : rep.uX2 = 0 := by
    have h := hHZ.2.2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    dsimp [forgeryPolyH, FullBlindIssueAgmRep.toCore] at h
    exact (scalar_neg_eq_zero_iff rep.uX2).mp h
  have hvC : rep.vC = 0 := hHZ.2.1 ⟨3, by omega⟩
  have huG : rep.uG = 0 := by
    have h0 : rep.vC - rep.uG = 0 := hBaseZ.2.1 ⟨0, by omega⟩
    rw [hvC, Scalar.sub_eq_add_neg, Scalar.zero_add] at h0
    exact (scalar_neg_eq_zero_iff rep.uG).mp h0
  -- 4. Remaining `b_i` coefficients `uV_i` and `uU_i` vanish by freshness.
  have huV : ∀ i : Fin Q, rep.uV i = 0 := fun i => by
    have h := (hBiAZ i).2.2 ⟨0, by omega⟩ ⟨0, by omega⟩ (by decide)
    dsimp [fullBlindPolyBiA] at h
    rw [huP0 i, Scalar.add_zero] at h
    exact (scalar_neg_eq_zero_iff (rep.uV i)).mp h
  have huU : ∀ i : Fin Q, rep.uU i = 0 := by
    intro i
    have hEq0 : (rep.vV i + rep.vP0 i) - rep.uU i = 0 := (hBiAZ i).2.1 ⟨0, by omega⟩
    rw [hvP0 i, Scalar.add_zero] at hEq0
    have hvVeq : rep.vV i = rep.uU i := Scalar.sub_eq_zero hEq0
    have hEq1 : (rep.vV i * (rep.queries i).m1 + rep.vE1 i * (rep.queries i).r1) -
                rep.m1Star * rep.uU i = 0 := (hBiAZ i).2.1 ⟨1, by omega⟩
    have hEq2 : (rep.vV i * (rep.queries i).m2 + rep.vE1 i * (rep.queries i).r2) -
                rep.m2Star * rep.uU i = 0 := (hBiAZ i).2.1 ⟨2, by omega⟩
    rw [hvE1 i, Scalar.zero_mul, Scalar.add_zero, hvVeq, Scalar.mul_comm rep.m1Star (rep.uU i),
        ← Scalar.mul_sub] at hEq1
    rw [hvE1 i, Scalar.zero_mul, Scalar.add_zero, hvVeq, Scalar.mul_comm rep.m2Star (rep.uU i),
        ← Scalar.mul_sub] at hEq2
    rcases hFresh i with hNe1 | hNe2
    · rcases (Scalar.mul_eq_zero_iff (rep.uU i) _).mp hEq1 with h0 | h1
      · exact h0
      · exact absurd (Scalar.sub_eq_zero h1).symm hNe1
    · rcases (Scalar.mul_eq_zero_iff (rep.uU i) _).mp hEq2 with h0 | h1
      · exact h0
      · exact absurd (Scalar.sub_eq_zero h1).symm hNe2
  rcases hUNZ with h | h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · exact h huG
  · exact h huH
  · exact h huC
  · exact h huX1
  · exact h huX2
  · exact h (huU i)
  · exact h (huV i)
  · exact h (huE1 i)
  · exact h (huP0 i)
  · exact h (huP1 i)
  · exact h (huP2 i)

private theorem affineQuad_eval_eq_zero_of_isZero {n k : Nat}
    (P : AffineQuadPoly q n k) (hZ : P.isZero) (x : Fin n → Scalar q) (y : Fin k → Scalar q) :
    P.eval x y = 0 := by
  unfold AffineQuadPoly.eval
  rw [QuadPoly.eval_eq_zero_of_isZero P.base hZ.1 x, Scalar.zero_add]
  have hDot0 : ∀ {m : Nat} (f g : Fin m → Scalar q), (∀ i, f i = 0) → finDot f g = 0 := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro f g hf
      simp only [finDot, hf ⟨0, Nat.zero_lt_succ m⟩, Scalar.zero_mul, Scalar.zero_add]
      exact ih (tailVec f) (tailVec g) (fun i => hf i.succ)
  exact hDot0 _ _ (fun j => QuadPoly.eval_eq_zero_of_isZero (P.coeffY j) (hZ.2 j) x)

private theorem countScalars_affine_le_one (a c : Scalar q) (hc : c ≠ 0) :
    countScalars q (fun h => decide (a + c * h = 0)) ≤ 1 := by
  have hUniq : ∀ h1 h2 : Scalar q, a + c * h1 = 0 → a + c * h2 = 0 → h1 = h2 := by
    intro h1 h2 hh1 hh2
    have hEq : c * h1 = c * h2 := by
      have hSub : (a + c * h1) - (a + c * h2) = 0 := by rw [hh1, hh2, Scalar.sub_self]
      have hCancel : (a + c * h1) - (a + c * h2) = c * h1 - c * h2 := by
        simp only [Scalar.sub_eq_add_neg, Scalar.neg_add]
        rw [scalar_add4_swap a (c * h1) (-a) (-(c * h2)), Scalar.add_right_neg, Scalar.zero_add]
      rw [hCancel] at hSub
      exact Scalar.sub_eq_zero hSub
    have hMul0 : c * (h1 - h2) = 0 := by rw [Scalar.mul_sub, hEq, Scalar.sub_self]
    rcases (Scalar.mul_eq_zero_iff c (h1 - h2)).mp hMul0 with hc0 | hd0
    · exact absurd hc0 hc
    · exact Scalar.sub_eq_zero hd0
  unfold countScalars
  have hCard : ∀ (l : List (Scalar q)),
      l.Nodup → (l.filter (fun h => decide (a + c * h = 0))).length ≤ 1 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndXs⟩
      simp only [List.filter_cons]
      by_cases hx : a + c * x = 0
      · have hNil : xs.filter (fun h => decide (a + c * h = 0)) = [] :=
          List.filter_eq_nil_iff.mpr (fun y hy hyP => by
            have hyEq : a + c * y = 0 := of_decide_eq_true hyP
            exact hNotMem (hUniq x y hx hyEq ▸ hy))
        simp [hx, hNil]
      · simp [hx]; exact ih hndXs
  exact hCard (allScalars q) (allScalars_nodup q)

/--
  **Theorem (Full `BlindIssueResponse` CMZ14 AGM EUF-CMA Bound `≤ 4 / q`):**
  Over uniform `(x0, x1, x2, x0_blind, b_0..b_{Q-1}, r_iss_0..r_iss_{Q-1}, h_dlog) ∈ (Scalar q)^{5 + 2Q}`,
  ANY static non-adaptive AGM adversary with basis `{G, H, cX0, x1Pub, x2Pub} ∪ {U_i, V_i, E1_i, P0_i, P1_i, P2_i}`
  outputting a nontrivial `U*` on fresh `(m1*, m2*)` succeeds with probability strictly `≤ 4 / q`:
    - `countFullBlindRoots q Q (fullBlindPolyA rep) (fullBlindPolyB rep) * q ≤ 4 * q ^ (5 + 2 * Q)`
    - `countFullBlindRoots q Q (fullBlindPolyA rep) (fullBlindPolyB rep) ≤ 4 * q ^ (4 + 2 * Q)`.
  (The fresh `r_iss_i` ElGamal re-randomization closes the `E_{1,i}` linear-inflation attack!)
-/
theorem cmz14_full_blind_issue_agm_euf_cma_bound {Q : Nat} (rep : FullBlindIssueAgmRep q Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) :
    countFullBlindRoots q Q (fullBlindPolyA rep) (fullBlindPolyB rep) * q ≤
      4 * q ^ (5 + 2 * Q) ∧
    countFullBlindRoots q Q (fullBlindPolyA rep) (fullBlindPolyB rep) ≤
      4 * q ^ (4 + 2 * Q) := by
  have hNZ := cmz14_full_blind_issue_forgery_poly_nonzero rep hUNZ hFresh
  have hBound : countFullBlindRoots q Q (fullBlindPolyA rep) (fullBlindPolyB rep) * q ≤
      4 * q ^ (5 + 2 * Q) := by
    let A := fullBlindPolyA rep
    let B := fullBlindPolyB rep
    by_cases hBZero : B.isZero
    · -- Case 1: `B` is identically zero, so `A` is nonzero!
      have hANZ : A.NonZero := fun hAZ => hNZ ⟨hAZ, hBZero⟩
      have hEq : countFullBlindRoots q Q A B = q * countAffineQuad q 4 (Q + Q) A := by
        unfold countFullBlindRoots countAffineQuad countTuple
        have hInner : ∀ x b rIss,
            countScalars q (fun hDlog => decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0)) =
            q * (if decide (A.eval x (appendVec b rIss) = 0) then 1 else 0) := by
          intro x b rIss
          have hB0 : B.eval x b = 0 := affineQuad_eval_eq_zero_of_isZero B hBZero x b
          simp only [hB0, Scalar.zero_mul, Scalar.add_zero]
          by_cases hA0 : A.eval x (appendVec b rIss) = 0
          · simp only [hA0, decide_true, ↓reduceIte, Nat.mul_one, countScalars]
            have hFilt : List.filter (fun (_ : Scalar q) => true) (allScalars q) = allScalars q :=
              List.filter_eq_self.mpr (fun _ _ => rfl)
            rw [hFilt, allScalars_length]
          · simp [hA0, countScalars]
        have hEq1 : (fun x => sumTuples q Q (fun b => sumTuples q Q (fun rIss =>
              countScalars q (fun hDlog => decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0))))) =
            (fun x => q * sumTuples q (Q + Q) (fun y => if decide (A.eval x y = 0) then 1 else 0)) := by
          funext x
          rw [sumTuples_appendVec Q Q]
          rw [← sumTuples_scale q Q q]
          congr 1; funext b
          rw [← sumTuples_scale q Q q]
          congr 1; funext rIss
          exact hInner x b rIss
        rw [hEq1, sumTuples_scale q 4 q]
      rw [hEq]
      have hSZ := schwartz_zippel_affine_quad A hANZ
      calc q * countAffineQuad q 4 (Q + Q) A * q
          = q * (countAffineQuad q 4 (Q + Q) A * q) := Nat.mul_assoc _ _ _
        _ ≤ q * (3 * q ^ (4 + (Q + Q))) := Nat.mul_le_mul_left q hSZ
        _ = 3 * q ^ (5 + 2 * Q) := by
            have hExp1 : 4 + (Q + Q) = 4 + 2 * Q := by omega
            have hExp2 : 5 + 2 * Q = (4 + 2 * Q) + 1 := by omega
            rw [hExp1, hExp2, Nat.pow_succ]
            rw [Nat.mul_comm q (3 * q ^ (4 + 2 * Q)), Nat.mul_assoc]
        _ ≤ 4 * q ^ (5 + 2 * Q) := Nat.mul_le_mul_right _ (by decide)
    · -- Case 2: `B` is nonzero → `B.eval x b = 0` with prob ≤ 3/q; otherwise `h_dlog` fixes uniquely!
      have hBNZ : B.NonZero := hBZero
      have hPerXB : ∀ (x : Fin 4 → Scalar q) (b : Fin Q → Scalar q),
          sumTuples q Q (fun rIss =>
            countScalars q (fun hDlog => decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0))) * q ≤
          q ^ (Q + 1) + q ^ (Q + 1) * (q * (if decide (B.eval x b = 0) then 1 else 0)) := by
        intro x b
        by_cases hb : B.eval x b = 0
        · have hLe : sumTuples q Q (fun rIss =>
                countScalars q (fun hDlog => decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0))) ≤
              q * q ^ Q := by
            have h1 := sumTuples_mono q Q
              (fun rIss => countScalars q (fun hDlog => decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0)))
              (fun _ => q) (fun _ => countScalars_le_q q _)
            rwa [sumTuples_const] at h1
          have hMul := Nat.mul_le_mul_right q hLe
          have hPow : q * q ^ Q * q = q ^ (Q + 1) * q := by rw [Nat.pow_succ, Nat.mul_comm q (q ^ Q)]
          rw [hPow] at hMul
          simp only [hb] at hMul
          simp only [hb, decide_true, ↓reduceIte, Nat.mul_one]
          exact Nat.le_trans hMul (Nat.le_add_left _ _)
        · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
          have hLe : sumTuples q Q (fun rIss =>
                countScalars q (fun hDlog => decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0))) ≤
              1 * q ^ Q := by
            have h1 := sumTuples_mono q Q _ (fun _ => 1)
              (fun rIss => countScalars_affine_le_one (A.eval x (appendVec b rIss)) (B.eval x b) hb)
            rwa [sumTuples_const] at h1
          rw [Nat.one_mul] at hLe
          have hMul := Nat.mul_le_mul_right q hLe
          rwa [← Nat.pow_succ] at hMul
      have hMulIn : countFullBlindRoots q Q A B * q =
          sumTuples q 4 (fun x => sumTuples q Q (fun b =>
            sumTuples q Q (fun rIss =>
              countScalars q (fun hDlog => decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0))) * q)) := by
        unfold countFullBlindRoots
        rw [Nat.mul_comm, ← sumTuples_scale]
        congr 1; funext x
        rw [← sumTuples_scale]
        congr 1; funext b
        exact Nat.mul_comm _ _
      rw [hMulIn]
      have hStep := sumTuples_mono q 4 _ _ (fun x => sumTuples_mono q Q _ _ (hPerXB x))
      simp only [sumTuples_add, sumTuples_const, sumTuples_scale] at hStep
      have hBCount : sumTuples q 4 (fun x => sumTuples q Q (fun b => if decide (B.eval x b = 0) then 1 else 0)) =
          countAffineQuad q 4 Q B := rfl
      rw [hBCount] at hStep
      have hSZ := schwartz_zippel_affine_quad B hBNZ
      calc sumTuples q 4 (fun x => sumTuples q Q (fun b =>
              sumTuples q Q (fun rIss =>
                countScalars q (fun hDlog => decide (A.eval x (appendVec b rIss) + B.eval x b * hDlog = 0))) * q))
          ≤ q ^ (Q + 1) * q ^ Q * q ^ 4 + q ^ (Q + 1) * (q * countAffineQuad q 4 Q B) := hStep
        _ = q ^ (5 + 2 * Q) + q ^ (Q + 1) * (countAffineQuad q 4 Q B * q) := by
            rw [Nat.mul_comm q (countAffineQuad q 4 Q B)]
            congr 1
            rw [← Nat.pow_add, ← Nat.pow_add]
            congr 1; omega
        _ ≤ q ^ (5 + 2 * Q) + q ^ (Q + 1) * (3 * q ^ (4 + Q)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hSZ) _
        _ = 4 * q ^ (5 + 2 * Q) := by
            have hT : q ^ (Q + 1) * (3 * q ^ (4 + Q)) = 3 * q ^ (5 + 2 * Q) := by
              rw [Nat.mul_comm (q ^ (Q + 1)) (3 * q ^ (4 + Q)), Nat.mul_assoc, ← Nat.pow_add]
              congr 1; congr 1; omega
            rw [hT]; omega
  refine ⟨hBound, ?_⟩
  have hPow : q ^ (5 + 2 * Q) = q ^ (4 + 2 * Q) * q := by
    have : 5 + 2 * Q = (4 + 2 * Q) + 1 := by omega
    rw [this, Nat.pow_succ]
  rw [hPow, ← Nat.mul_assoc] at hBound
  exact Nat.le_of_mul_le_mul_right hBound (ValidGroupOrder.pos q)

end FullBlindIssueAgmReduction

end ArkPrivacy.CmzAgm
