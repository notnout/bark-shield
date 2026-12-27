import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import VCVio.Foundations
import VCVio.CryptoFoundations.Rewinding.ThresholdFinder
import BarkShieldVcv.AdaptiveSchnorrAndAdaptor

/-!
  BarkShieldVcv.BulletproofMiddleFork
  ===================================
  Algebraic `(y, z, x)` tree-fork extraction for `BP51` (`n = 64`, `m = 1`) and
  `AggBP51` (`n = 256`, `m = 4`), plus abstract ACK `thresholdFinder` knowledge-error
  bounds over field challenge schedules.

  **Honest scope boundary (`O_BP` remains partially OPEN):**
  - Section 4 computes `Rewinding.thresholdError` on abstract `C := fun _ => F`
    schedules (modeling `k_z = m + 2` and `k_u = 8` for 4 distinct nonzero squares
    accounting for `u^2 = (-u)^2`). Note: `bulletproof.rs` also samples an extra
    `u_chal` challenge and random verifier MSM combiner `w` (`+ 1/(|F| - 1)`).
  - Section 5 proves deterministic algebraic extraction from a full `(y, z, x)`
    challenge tree — NOT yet wired end-to-end into a ROM Fiat–Shamir extractor
    composing `VectorPedersen` binding with `IpaExtraction`.

  Key theorems:
  1. `deg2_poly_zero_of_three_roots` & `poly_coeffs_zero_of_distinct_roots`
  2. `eight_distinct_has_four_nonzero_distinct_squares` (handles `±u` square collisions)
  3. `bp_x_fork_to_constant_term` (arbitrary `t0 : F`)
  4. `bp_z_fork_extract` (`m = 1`, `k_z = 3`) & `bp_agg4_z_fork_extract` (`m = 4`, `k_z = 6`)
  5. `bp_y_fork_extract_boolean`
  6. `bp51_middle_fork_range_bound` (`n = 64`) & `aggbp51_m4_middle_fork_range_bound` (`n = 256`)
  7. `thresholdError_le_sum`, `bp51_rewinding_knowledge_error_le` (`≤ 109 / |F|`),
     `aggbp51_m4_rewinding_knowledge_error_le` (`≤ 318 / |F|`), plus concrete
     `ZMod SECP_N` and `ZMod P521_N` instantiations.
  8. `bp51_full_xyz_fork_range_bound` & `aggbp51_m4_full_xyz_fork_range_bound`
     (binding all 4 committed values `vs : Fin 4 → F`).
-/

namespace BarkShieldVcv.BulletproofMiddleFork

open OracleComp OracleSpec Rewinding
open scoped ENNReal BigOperators

/-! ### 1. Polynomial Root-Vanishing Lemmas Over Any Field -/

/-- A quadratic polynomial `c0 + c1*x + c2*x^2` vanishing at 3 distinct field points is zero. -/
theorem deg2_poly_zero_of_three_roots {F : Type} [Field F] {c0 c1 c2 x0 x1 x2 : F}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (e0 : c0 + c1 * x0 + c2 * x0 ^ 2 = 0)
    (e1 : c0 + c1 * x1 + c2 * x1 ^ 2 = 0)
    (e2 : c0 + c1 * x2 + c2 * x2 ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hd01 : x0 - x1 ≠ 0 := sub_ne_zero.mpr h01
  have hd02 : x0 - x2 ≠ 0 := sub_ne_zero.mpr h02
  have hd12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have s01 : (x0 - x1) * (c1 + c2 * (x0 + x1)) = 0 := by
    have : (c0 + c1 * x0 + c2 * x0 ^ 2) - (c0 + c1 * x1 + c2 * x1 ^ 2) = 0 := by
      rw [e0, e1, sub_self]
    calc (x0 - x1) * (c1 + c2 * (x0 + x1))
        = (c0 + c1 * x0 + c2 * x0 ^ 2) - (c0 + c1 * x1 + c2 * x1 ^ 2) := by ring
      _ = 0 := this
  have s02 : (x0 - x2) * (c1 + c2 * (x0 + x2)) = 0 := by
    have : (c0 + c1 * x0 + c2 * x0 ^ 2) - (c0 + c1 * x2 + c2 * x2 ^ 2) = 0 := by
      rw [e0, e2, sub_self]
    calc (x0 - x2) * (c1 + c2 * (x0 + x2))
        = (c0 + c1 * x0 + c2 * x0 ^ 2) - (c0 + c1 * x2 + c2 * x2 ^ 2) := by ring
      _ = 0 := this
  have l01 : c1 + c2 * (x0 + x1) = 0 := (mul_eq_zero.mp s01).resolve_left hd01
  have l02 : c1 + c2 * (x0 + x2) = 0 := (mul_eq_zero.mp s02).resolve_left hd02
  have sc2 : (x1 - x2) * c2 = 0 := by
    calc (x1 - x2) * c2
        = (c1 + c2 * (x0 + x1)) - (c1 + c2 * (x0 + x2)) := by ring
      _ = 0 := by rw [l01, l02, sub_self]
  have hc2 : c2 = 0 := (mul_eq_zero.mp sc2).resolve_left hd12
  have hc1 : c1 = 0 := by simpa [hc2] using l01
  have hc0 : c0 = 0 := by simpa [hc1, hc2] using e0
  exact ⟨hc0, hc1, hc2⟩

/-- A degree `< n` polynomial `∑ i : Fin n, c i * y^i` vanishing at `n` distinct points
    has all coefficients zero. -/
theorem poly_coeffs_zero_of_distinct_roots {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (c : Fin n → F) (ys : Fin n → F) (hInj : Function.Injective ys)
    (hZero : ∀ k : Fin n, (∑ i : Fin n, c i * ys k ^ (i : ℕ)) = 0) :
    ∀ i : Fin n, c i = 0 := by
  by_cases hn : n = 0
  · subst hn; intro i; exact Fin.elim0 i
  · let p : Polynomial F := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    have hDeg : p.natDegree < n := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero hn, fun i _ => ?_⟩
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (c i) (i : ℕ)) i.isLt
    have hEval : ∀ y : F, p.eval y = ∑ i : Fin n, c i * y ^ (i : ℕ) := by
      intro y
      dsimp only [p]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hpZero : p = 0 := by
      by_contra hNe
      let S : Finset F := Finset.univ.image ys
      have hCardS : S.card = n := by
        rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
      have hSub : S ⊆ p.roots.toFinset := by
        intro y hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hNe, Polynomial.IsRoot.def, hEval]
        exact hZero k
      have hLe : S.card ≤ p.natDegree :=
        calc S.card
            ≤ p.roots.toFinset.card := Finset.card_le_card hSub
          _ ≤ p.roots.card := Multiset.toFinset_card_le _
          _ ≤ p.natDegree := Polynomial.card_roots' p
      omega
    intro i
    have hCoeff : p.coeff (i : ℕ) = c i := by
      have hSumCoeff : ∀ (s : Finset (Fin n)) (f : Fin n → Polynomial F) (d : ℕ),
          (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
        intro s f d
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      simp only [p, hSumCoeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hValNe : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
        simp [hValNe]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [← hCoeff, hpZero, Polynomial.coeff_zero]

/-! ### 2. Bulletproofs Middle `(x, z, y)` Fork Extraction & Square Collision Handling -/

/-- Any `8` distinct elements of a field `F` contain `4` nonzero elements with
    pairwise-distinct squares (handling `u^2 = (-u)^2` collisions required by `IpaExtraction`). -/
theorem eight_distinct_has_four_nonzero_distinct_squares {F : Type} [Field F] [DecidableEq F]
    (u : Fin 8 → F) (hInj : Function.Injective u) :
    ∃ idx : Fin 4 → Fin 8,
      (∀ a : Fin 4, u (idx a) ≠ 0) ∧
      Function.Injective (fun a : Fin 4 => (u (idx a)) ^ 2) := by
  let S : Finset F := (Finset.univ.image u).erase 0
  have hCardImg : (Finset.univ.image u).card = 8 := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have hCardS : 7 ≤ S.card := by
    dsimp only [S]
    by_cases h0 : (0 : F) ∈ Finset.univ.image u
    · rw [Finset.card_erase_of_mem h0, hCardImg]
    · rw [Finset.erase_eq_of_notMem h0, hCardImg]; decide
  let Q : Finset F := S.image (fun x => x ^ 2)
  have hFiberLe : ∀ y ∈ Q, (S.filter (fun x => x ^ 2 = y)).card ≤ 2 := by
    intro y hy
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    have hSub : S.filter (fun x => x ^ 2 = r ^ 2) ⊆ ({r, -r} : Finset F) := by
      intro x hx
      have hSq : x ^ 2 = r ^ 2 := (Finset.mem_filter.mp hx).2
      have hMul : (x - r) * (x + r) = 0 := by
        calc (x - r) * (x + r) = x ^ 2 - r ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr hSq
      rcases mul_eq_zero.mp hMul with h | h
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h)))
    exact (Finset.card_le_card hSub).trans Finset.card_le_two
  have hSLe2Q : S.card ≤ 2 * Q.card := by
    calc S.card
        = ∑ y ∈ Q, (S.filter (fun x => x ^ 2 = y)).card :=
          Finset.card_eq_sum_card_fiberwise (f := fun x => x ^ 2)
            (fun x hx => Finset.mem_image_of_mem _ hx)
      _ ≤ ∑ _y ∈ Q, 2 := Finset.sum_le_sum hFiberLe
      _ = 2 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hCardQ : 4 ≤ Q.card := by omega
  obtain ⟨Q4, hQ4Sub, hQ4Card⟩ := Finset.exists_subset_card_eq hCardQ
  let e : Fin 4 ≃ Q4 := (Fintype.equivFinOfCardEq (by simp [hQ4Card])).symm
  have hPick : ∀ a : Fin 4, ∃ i : Fin 8, u i ≠ 0 ∧ (u i) ^ 2 = (e a).val := by
    intro a
    have hMemQ : (e a).val ∈ Q := hQ4Sub (e a).property
    obtain ⟨x, hxS, hxSq⟩ := Finset.mem_image.mp hMemQ
    have hxNe0 : x ≠ 0 := (Finset.mem_erase.mp hxS).1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hxS)
    exact ⟨i, hxNe0, hxSq⟩
  choose idx hNe0 hSq using hPick
  refine ⟨idx, hNe0, fun a b hab => ?_⟩
  dsimp only at hab
  have hValEq : (e a).val = (e b).val := by rw [← hSq a, ← hSq b, hab]
  exact e.injective (Subtype.ext hValEq)

/-- **Step A (`x`-fork):** Given 3 distinct challenges `x0, x1, x2` for which the inner-product
    polynomial `⟨l(x), r(x)⟩` matches the committed quadratic `t0 + t1*x + t2*x^2` for ANY
    target constant term `t0 : F` (generalizing both `BP51` `m=1` and `AggBP51` `m=4`). -/
theorem bp_x_fork_to_constant_term {F : Type} [Field F] {n : ℕ}
    (aL aR sL sR w : Fin n → F) (y z t0 t1 t2 x0 x1 x2 : F)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (hEq : ∀ x ∈ ({x0, x1, x2} : Set F),
      (∑ i : Fin n, (aL i - z + x * sL i) * (y ^ (i : ℕ) * (aR i + z + x * sR i) + w i)) =
        t0 + t1 * x + t2 * x ^ 2) :
    (∑ i : Fin n, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + w i)) = t0 := by
  let c0 : F := (∑ i : Fin n, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + w i)) - t0
  let c1 : F :=
    (∑ i : Fin n, (sL i * (y ^ (i : ℕ) * (aR i + z) + w i) +
      (aL i - z) * (y ^ (i : ℕ) * sR i))) - t1
  let c2 : F := (∑ i : Fin n, sL i * (y ^ (i : ℕ) * sR i)) - t2
  have hExpand : ∀ x : F,
      (∑ i : Fin n, (aL i - z + x * sL i) * (y ^ (i : ℕ) * (aR i + z + x * sR i) + w i)) -
        (t0 + t1 * x + t2 * x ^ 2) = c0 + c1 * x + c2 * x ^ 2 := by
    intro x
    simp only [c0, c1, c2]
    have hSum :
        (∑ i : Fin n, (aL i - z + x * sL i) * (y ^ (i : ℕ) * (aR i + z + x * sR i) + w i)) =
        (∑ i : Fin n, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + w i)) +
        (∑ i : Fin n, (sL i * (y ^ (i : ℕ) * (aR i + z) + w i) +
          (aL i - z) * (y ^ (i : ℕ) * sR i))) * x +
        (∑ i : Fin n, sL i * (y ^ (i : ℕ) * sR i)) * x ^ 2 := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hSum]; ring
  have h0 : c0 + c1 * x0 + c2 * x0 ^ 2 = 0 := by rw [← hExpand x0, hEq x0 (by simp), sub_self]
  have h1 : c0 + c1 * x1 + c2 * x1 ^ 2 = 0 := by rw [← hExpand x1, hEq x1 (by simp), sub_self]
  have h2 : c0 + c1 * x2 + c2 * x2 ^ 2 = 0 := by rw [← hExpand x2, hEq x2 (by simp), sub_self]
  have hc0 : c0 = 0 := (deg2_poly_zero_of_three_roots h01 h02 h12 h0 h1 h2).1
  exact sub_eq_zero.mp hc0

/-- **Step B (`z`-fork):** Because `z^3` cancels identically between `⟨l(0), r(0)⟩` and `t_0(y, z)`,
    holding at 3 distinct `z0, z1, z2` forces exact value conservation and both `y`-constraints. -/
theorem bp_z_fork_extract {F : Type} [Field F] {n : ℕ}
    (aL aR w : Fin n → F) (y v z0 z1 z2 : F)
    (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2)
    (hEq : ∀ z ∈ ({z0, z1, z2} : Set F),
      (∑ i : Fin n, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + z ^ 2 * w i)) =
        z ^ 2 * v + (z - z ^ 2) * (∑ i : Fin n, y ^ (i : ℕ)) - z ^ 3 * (∑ i : Fin n, w i)) :
    (∑ i : Fin n, (aL i * aR i) * y ^ (i : ℕ)) = 0 ∧
    (∑ i : Fin n, (aL i - 1 - aR i) * y ^ (i : ℕ)) = 0 ∧
    v = ∑ i : Fin n, aL i * w i := by
  let c0 : F := ∑ i : Fin n, (aL i * aR i) * y ^ (i : ℕ)
  let c1 : F := ∑ i : Fin n, (aL i - 1 - aR i) * y ^ (i : ℕ)
  let c2 : F := (∑ i : Fin n, aL i * w i) - v
  have hExpand : ∀ z : F,
      (∑ i : Fin n, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + z ^ 2 * w i)) -
        (z ^ 2 * v + (z - z ^ 2) * (∑ i : Fin n, y ^ (i : ℕ)) - z ^ 3 * (∑ i : Fin n, w i)) =
      c0 + c1 * z + c2 * z ^ 2 := by
    intro z
    have hLhs :
        (∑ i : Fin n, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + z ^ 2 * w i)) =
        (∑ i : Fin n, (aL i * aR i) * y ^ (i : ℕ)) +
        (∑ i : Fin n, (aL i - aR i) * y ^ (i : ℕ)) * z +
        ((∑ i : Fin n, aL i * w i) - (∑ i : Fin n, y ^ (i : ℕ))) * z ^ 2 -
        (∑ i : Fin n, w i) * z ^ 3 := by
      simp only [Finset.sum_mul, sub_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hC1 :
        (∑ i : Fin n, (aL i - 1 - aR i) * y ^ (i : ℕ)) =
        (∑ i : Fin n, (aL i - aR i) * y ^ (i : ℕ)) - (∑ i : Fin n, y ^ (i : ℕ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [c0, c1, c2, hLhs, hC1]
    ring
  have h0 : c0 + c1 * z0 + c2 * z0 ^ 2 = 0 := by rw [← hExpand z0, hEq z0 (by simp), sub_self]
  have h1 : c0 + c1 * z1 + c2 * z1 ^ 2 = 0 := by rw [← hExpand z1, hEq z1 (by simp), sub_self]
  have h2 : c0 + c1 * z2 + c2 * z2 ^ 2 = 0 := by rw [← hExpand z2, hEq z2 (by simp), sub_self]
  have ⟨hc0, hc1, hc2⟩ := deg2_poly_zero_of_three_roots h01 h02 h12 h0 h1 h2
  exact ⟨hc0, hc1, (sub_eq_zero.mp hc2).symm⟩

/-- **Step B2 (`AggBP51 m = 4` `z`-fork, `k_z = 6`):** Matches `bulletproof.rs:342-359, 613-635`.
    Four committed values `vs : Fin 4 → F` are weighted by `z^{2 + j}` on each 64-slot block;
    all `z^{3 + j}` terms cancel identically, yielding a degree-5 polynomial in `z`. Six distinct
    `z` challenges extract both `y`-constraints AND all four value equations `vs j = ⟨aL, w_j⟩`. -/
def aggbp51BlockWeight (F : Type) [Field F] (j : Fin 4) (i : Fin 256) : F :=
  if j.val * 64 ≤ i.val ∧ i.val < j.val * 64 + 51 then (2 : F) ^ (i.val - j.val * 64) else 0

def aggbp51WeightAtZ (F : Type) [Field F] (z : F) (i : Fin 256) : F :=
  ∑ j : Fin 4, z ^ (2 + j.val) * aggbp51BlockWeight F j i

theorem bp_agg4_z_fork_extract {F : Type} [Field F] [DecidableEq F]
    (aL aR : Fin 256 → F) (y : F) (vs : Fin 4 → F) (zs : Fin 6 → F)
    (hInjZ : Function.Injective zs)
    (hEq : ∀ k : Fin 6,
      let z := zs k
      (∑ i : Fin 256, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + aggbp51WeightAtZ F z i)) =
        (∑ j : Fin 4, z ^ (2 + j.val) * vs j) +
        (z - z ^ 2) * (∑ i : Fin 256, y ^ (i : ℕ)) -
        (∑ j : Fin 4, z ^ (3 + j.val) * (∑ i : Fin 256, aggbp51BlockWeight F j i))) :
    (∑ i : Fin 256, (aL i * aR i) * y ^ (i : ℕ)) = 0 ∧
    (∑ i : Fin 256, (aL i - 1 - aR i) * y ^ (i : ℕ)) = 0 ∧
    (∀ j : Fin 4, vs j = ∑ i : Fin 256, aL i * aggbp51BlockWeight F j i) := by
  let w := aggbp51BlockWeight F
  let c : Fin 6 → F := ![
    ∑ i : Fin 256, (aL i * aR i) * y ^ (i : ℕ),
    ∑ i : Fin 256, (aL i - 1 - aR i) * y ^ (i : ℕ),
    (∑ i : Fin 256, aL i * w 0 i) - vs 0,
    (∑ i : Fin 256, aL i * w 1 i) - vs 1,
    (∑ i : Fin 256, aL i * w 2 i) - vs 2,
    (∑ i : Fin 256, aL i * w 3 i) - vs 3 ]
  have hExpand : ∀ z : F,
      (∑ i : Fin 256, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + aggbp51WeightAtZ F z i)) -
        ((∑ j : Fin 4, z ^ (2 + j.val) * vs j) +
         (z - z ^ 2) * (∑ i : Fin 256, y ^ (i : ℕ)) -
         (∑ j : Fin 4, z ^ (3 + j.val) * (∑ i : Fin 256, w j i))) =
      ∑ k : Fin 6, c k * z ^ (k : ℕ) := by
    intro z
    have hLhs :
        (∑ i : Fin 256, (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + aggbp51WeightAtZ F z i)) =
        (∑ i : Fin 256, (aL i * aR i) * y ^ (i : ℕ)) +
        (∑ i : Fin 256, (aL i - aR i) * y ^ (i : ℕ)) * z -
        (∑ i : Fin 256, y ^ (i : ℕ)) * z ^ 2 +
        (∑ j : Fin 4, z ^ (2 + j.val) * (∑ i : Fin 256, aL i * w j i)) -
        (∑ j : Fin 4, z ^ (3 + j.val) * (∑ i : Fin 256, w j i)) := by
      have hSplit : ∀ i : Fin 256,
          (aL i - z) * (y ^ (i : ℕ) * (aR i + z) + aggbp51WeightAtZ F z i) =
          (aL i * aR i) * y ^ (i : ℕ) +
          (aL i - aR i) * y ^ (i : ℕ) * z -
          y ^ (i : ℕ) * z ^ 2 +
          (∑ j : Fin 4, z ^ (2 + j.val) * (aL i * w j i)) -
          (∑ j : Fin 4, z ^ (3 + j.val) * w j i) := by
        intro i
        have hW : (aL i - z) * aggbp51WeightAtZ F z i =
            (∑ j : Fin 4, z ^ (2 + j.val) * (aL i * w j i)) -
            (∑ j : Fin 4, z ^ (3 + j.val) * w j i) := by
          dsimp only [aggbp51WeightAtZ, w]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hExp : 3 + j.val = (2 + j.val) + 1 := by omega
          rw [hExp, pow_succ]; ring
        have hBase : (aL i - z) * (y ^ (i : ℕ) * (aR i + z)) =
            (aL i * aR i) * y ^ (i : ℕ) + (aL i - aR i) * y ^ (i : ℕ) * z -
            y ^ (i : ℕ) * z ^ 2 := by ring
        rw [mul_add, hBase, hW]; ring
      simp_rw [hSplit]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun i j => z ^ (2 + j.val) * (aL i * w j i)),
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun i j => z ^ (3 + j.val) * w j i)]
      simp_rw [← Finset.mul_sum]
    have hC1 :
        (∑ i : Fin 256, (aL i - 1 - aR i) * y ^ (i : ℕ)) =
        (∑ i : Fin 256, (aL i - aR i) * y ^ (i : ℕ)) - (∑ i : Fin 256, y ^ (i : ℕ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hc0 : c 0 = ∑ i : Fin 256, (aL i * aR i) * y ^ (i : ℕ) := rfl
    have hc1 : c 1 = ∑ i : Fin 256, (aL i - 1 - aR i) * y ^ (i : ℕ) := rfl
    have hc2 : c 2 = (∑ i : Fin 256, aL i * w 0 i) - vs 0 := rfl
    have hc3 : c 3 = (∑ i : Fin 256, aL i * w 1 i) - vs 1 := rfl
    have hc4 : c 4 = (∑ i : Fin 256, aL i * w 2 i) - vs 2 := rfl
    have hc5 : c 5 = (∑ i : Fin 256, aL i * w 3 i) - vs 3 := rfl
    rw [hLhs, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
        hc0, hc1, hc2, hc3, hc4, hc5, hC1]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl]
    ring
  have hZero : ∀ k : Fin 6, (∑ i : Fin 6, c i * zs k ^ (i : ℕ)) = 0 := by
    intro k
    rw [← hExpand (zs k), hEq k, sub_self]
  have hc0 := poly_coeffs_zero_of_distinct_roots c zs hInjZ hZero
  refine ⟨by simpa [c] using hc0 0, by simpa [c] using hc0 1, fun j => ?_⟩
  fin_cases j
  · exact (sub_eq_zero.mp (by simpa [c] using hc0 2)).symm
  · exact (sub_eq_zero.mp (by simpa [c] using hc0 3)).symm
  · exact (sub_eq_zero.mp (by simpa [c] using hc0 4)).symm
  · exact (sub_eq_zero.mp (by simpa [c] using hc0 5)).symm

/-- **Step C (`y`-fork):** Given `n` distinct `y` challenges, all slots are boolean
    (`aR i = aL i - 1` and `aL i = 0 ∨ aL i = 1`). -/
theorem bp_y_fork_extract_boolean {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (aL aR w : Fin n → F) (v : F) (ys : Fin n → F) (hInj : Function.Injective ys)
    (hLin : ∀ k : Fin n, (∑ i : Fin n, (aL i - 1 - aR i) * ys k ^ (i : ℕ)) = 0)
    (hQuad : ∀ k : Fin n, (∑ i : Fin n, (aL i * aR i) * ys k ^ (i : ℕ)) = 0)
    (hVal : v = ∑ i : Fin n, aL i * w i) :
    v = ∑ i : Fin n, aL i * w i ∧
    ∀ i : Fin n, aR i = aL i - 1 ∧ (aL i = 0 ∨ aL i = 1) := by
  have hL0 := poly_coeffs_zero_of_distinct_roots (fun i => aL i - 1 - aR i) ys hInj hLin
  have hQ0 := poly_coeffs_zero_of_distinct_roots (fun i => aL i * aR i) ys hInj hQuad
  refine ⟨hVal, fun i => ?_⟩
  have hR : aR i = aL i - 1 := (sub_eq_zero.mp (hL0 i)).symm
  have hB : aL i * (aL i - 1) = 0 := by rw [← hR]; exact hQ0 i
  refine ⟨hR, ?_⟩
  rcases mul_eq_zero.mp hB with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-! ### 3. Concrete `BP51` (`n = 64`) & `AggBP51 m = 4` (`n = 256`) 51-Bit Range Bounds -/

/-- Padded 64-slot weight vector for Bark-Shield's 51-bit range check (`2^i` for `i < 51`, `0` otherwise). -/
def bp51Weight (F : Type) [Field F] (i : Fin 64) : F :=
  if i.val < 51 then (2 : F) ^ i.val else 0

/-- 51-bit `ℕ` value reconstructed from boolean slot bits (`0` or `1`). -/
def evalBits51 {n : ℕ} (bits : Fin n → ℕ) (start : ℕ) (hEnd : start + 51 ≤ n) : ℕ :=
  ∑ j : Fin 51, bits ⟨start + j.val, by omega⟩ * 2 ^ j.val

theorem evalBits51_lt_pow51 {n : ℕ} (bits : Fin n → ℕ) (start : ℕ) (hEnd : start + 51 ≤ n)
    (hBool : ∀ j : Fin 51, bits ⟨start + j.val, by omega⟩ ≤ 1) :
    evalBits51 bits start hEnd < 2 ^ 51 := by
  have hAux : ∀ k : ℕ, (hk : start + k ≤ n) →
      (∀ j : Fin k, bits ⟨start + j.val, by omega⟩ ≤ 1) →
      (∑ j : Fin k, bits ⟨start + j.val, by omega⟩ * 2 ^ j.val) < 2 ^ k := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hk hb
      rw [Fin.sum_univ_castSucc]
      have hPre := ih (by omega) (fun j => hb j.castSucc)
      have hLast := hb (Fin.last k)
      simp only [Fin.val_castSucc, Fin.val_last] at hPre hLast ⊢
      have hMul : bits ⟨start + k, by omega⟩ * 2 ^ k ≤ 2 ^ k := by
        simpa using Nat.mul_le_mul_right (2 ^ k) hLast
      rw [pow_succ]
      omega
  exact hAux 51 hEnd hBool

/-- **Concrete `BP51` (`n = 64`) Middle-Fork Range Soundness:**
    From 64 distinct `y` challenges, each paired with 3 distinct `z` and 3 distinct `x`
    challenges, every slot is boolean and `v` equals a natural number `< 2^51` mod `char F`. -/
theorem bp51_middle_fork_range_bound {F : Type} [Field F] [DecidableEq F]
    (aL aR : Fin 64 → F) (v : F) (ys : Fin 64 → F) (hInj : Function.Injective ys)
    (hLin : ∀ k : Fin 64, (∑ i : Fin 64, (aL i - 1 - aR i) * ys k ^ (i : ℕ)) = 0)
    (hQuad : ∀ k : Fin 64, (∑ i : Fin 64, (aL i * aR i) * ys k ^ (i : ℕ)) = 0)
    (hVal : v = ∑ i : Fin 64, aL i * bp51Weight F i) :
    ∃ val : ℕ, val < 2 ^ 51 ∧ v = (val : F) := by
  have ⟨_, hBool⟩ := bp_y_fork_extract_boolean aL aR (bp51Weight F) v ys hInj hLin hQuad hVal
  let bits : Fin 64 → ℕ := fun i => if aL i = 1 then 1 else 0
  have hBitsLe : ∀ j : Fin 51, bits ⟨0 + j.val, by omega⟩ ≤ 1 := by
    intro j; dsimp [bits]; split <;> omega
  refine ⟨evalBits51 bits 0 (by omega), evalBits51_lt_pow51 bits 0 (by omega) hBitsLe, ?_⟩
  rw [hVal]
  have hCast : ∀ i : Fin 64, aL i = (bits i : F) := by
    intro i
    rcases (hBool i).2 with h0 | h1
    · simp [bits, h0]
    · simp [bits, h1]
  have hSum64 :
      (∑ i : Fin 64, aL i * bp51Weight F i) =
      ∑ j : Fin 51, (bits ⟨0 + j.val, by omega⟩ : F) * (2 : F) ^ j.val := by
    have hTerm : ∀ i : Fin 64,
        aL i * bp51Weight F i = if i.val < 51 then (bits i : F) * (2 : F) ^ i.val else 0 := by
      intro i
      rw [hCast i]
      dsimp only [bp51Weight]
      split_ifs <;> ring
    simp_rw [hTerm, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun (j : Fin 51) => (⟨j.val, by omega⟩ : Fin 64))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin 64 → ℕ) h))
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun j _ => by simp only [Nat.zero_add])
  rw [hSum64]
  simp only [evalBits51, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Concrete `AggBP51 m = 4` (`n = 256`) Middle-Fork Range Soundness:**
    Four aggregated 64-slot output windows inside a 256-slot vector all extract to
    natural numbers `< 2^51`. -/
theorem aggbp51_m4_middle_fork_range_bound {F : Type} [Field F] [DecidableEq F]
    (aL aR : Fin 256 → F) (ys : Fin 256 → F) (hInj : Function.Injective ys)
    (hLin : ∀ k : Fin 256, (∑ i : Fin 256, (aL i - 1 - aR i) * ys k ^ (i : ℕ)) = 0)
    (hQuad : ∀ k : Fin 256, (∑ i : Fin 256, (aL i * aR i) * ys k ^ (i : ℕ)) = 0) :
    ∀ m : Fin 4, ∃ val : ℕ, val < 2 ^ 51 ∧
      (∑ j : Fin 51, aL ⟨m.val * 64 + j.val, by omega⟩ * (2 : F) ^ j.val) = (val : F) := by
  have hL0 := poly_coeffs_zero_of_distinct_roots (fun i => aL i - 1 - aR i) ys hInj hLin
  have hQ0 := poly_coeffs_zero_of_distinct_roots (fun i => aL i * aR i) ys hInj hQuad
  have hBool : ∀ i : Fin 256, aL i = 0 ∨ aL i = 1 := by
    intro i
    have hR : aR i = aL i - 1 := (sub_eq_zero.mp (hL0 i)).symm
    have hB : aL i * (aL i - 1) = 0 := by rw [← hR]; exact hQ0 i
    rcases mul_eq_zero.mp hB with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  intro m
  let bits : Fin 256 → ℕ := fun i => if aL i = 1 then 1 else 0
  have hBitsLe : ∀ j : Fin 51, bits ⟨m.val * 64 + j.val, by omega⟩ ≤ 1 := by
    intro j; dsimp [bits]; split <;> omega
  refine ⟨evalBits51 bits (m.val * 64) (by omega),
    evalBits51_lt_pow51 bits (m.val * 64) (by omega) hBitsLe, ?_⟩
  simp only [evalBits51, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rcases hBool ⟨m.val * 64 + j.val, by omega⟩ with h0 | h1
  · simp [bits, h0]
  · simp [bits, h1]

/-! ### 4. VCV-io Attema–Cramer–Kohl Black-Box Tree Rewinding Bounds -/

/-- Additive upper bound on `Rewinding.thresholdError`:
    `1 - ∏ r, (1 - (k r - 1) / |C r|) ≤ ∑ r, (k r - 1) / |C r|`. -/
theorem thresholdError_le_sum {n : ℕ} (C : Fin n → Type)
    [∀ i, Fintype (C i)] (k : Fin n → ℕ)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ Fintype.card (C i)) :
    thresholdError C k ≤ ∑ i : Fin n, ((k i - 1 : ℕ) : ℝ≥0∞) / Fintype.card (C i) := by
  induction n with
  | zero => simp [thresholdError]
  | succ n ih =>
    rw [thresholdError_cons C k (hk 0).1 (hk 0).2, Fin.sum_univ_succ]
    refine add_le_add le_rfl ?_
    calc (1 - ((k 0 - 1 : ℕ) : ℝ≥0∞) / Fintype.card (C 0)) *
            thresholdError (fun i : Fin n => C i.succ) (fun i => k i.succ)
        ≤ 1 * thresholdError (fun i : Fin n => C i.succ) (fun i => k i.succ) :=
          mul_le_mul_of_nonneg_right tsub_le_self zero_le
      _ = thresholdError (fun i : Fin n => C i.succ) (fun i => k i.succ) := one_mul _
      _ ≤ ∑ i : Fin n, ((k i.succ - 1 : ℕ) : ℝ≥0∞) / Fintype.card (C i.succ) :=
          ih _ _ (fun i => hk i.succ)

/-- **9-Round `BP51` Abstract Fork Schedule (`k = [64, 3, 3, 8, 8, 8, 8, 8, 8]`):**
    Instantiates `Rewinding.isTreeFinder_thresholdFinder` over `F`, yielding knowledge error
    `≤ 109 / |F|` (`63 + 2 + 2 + 6 * 7 = 109`, accounting for `±u` IPA square collisions
    via `eight_distinct_has_four_nonzero_distinct_squares`). -/
def bp51ForkSchedule : Fin 9 → ℕ := ![64, 3, 3, 8, 8, 8, 8, 8, 8]

theorem bp51_rewinding_knowledge_error_le {F : Type} [Fintype F] [SampleableType F] [DecidableEq F]
    (hCard : 64 ≤ Fintype.card F) :
    let C : Fin 9 → Type := fun _ => F
    IsTreeFinder bp51ForkSchedule (fun _ ch => Function.Injective ch)
      (thresholdFinder C bp51ForkSchedule)
      (thresholdError C bp51ForkSchedule)
      (∏ i : Fin 9, (bp51ForkSchedule i : ℝ≥0∞)) ∧
    thresholdError C bp51ForkSchedule ≤ (109 : ℝ≥0∞) / Fintype.card F := by
  intro C
  have hk : ∀ i : Fin 9, 1 ≤ bp51ForkSchedule i ∧ bp51ForkSchedule i ≤ Fintype.card F := by
    intro i; fin_cases i <;> dsimp [bp51ForkSchedule] <;> omega
  refine ⟨isTreeFinder_thresholdFinder C bp51ForkSchedule hk, ?_⟩
  refine (thresholdError_le_sum C bp51ForkSchedule hk).trans_eq ?_
  have hSum : (∑ i : Fin 9, ((bp51ForkSchedule i - 1 : ℕ) : ℝ≥0∞)) = 109 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, bp51ForkSchedule]
    norm_num
  dsimp only [C]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hSum]

/-- **11-Round `AggBP51 m = 4` Abstract Fork Schedule (`k = [256, 6, 3, 8, 8, 8, 8, 8, 8, 8, 8]`):**
    Instantiates `Rewinding.isTreeFinder_thresholdFinder` over `F`, yielding knowledge error
    `≤ 318 / |F|` (`255 + 5 + 2 + 8 * 7 = 318`, accounting for `k_z = m + 2 = 6` and `±u`
    IPA square collisions). -/
def aggbp51M4ForkSchedule : Fin 11 → ℕ := ![256, 6, 3, 8, 8, 8, 8, 8, 8, 8, 8]

theorem aggbp51_m4_rewinding_knowledge_error_le {F : Type} [Fintype F] [SampleableType F] [DecidableEq F]
    (hCard : 256 ≤ Fintype.card F) :
    let C : Fin 11 → Type := fun _ => F
    IsTreeFinder aggbp51M4ForkSchedule (fun _ ch => Function.Injective ch)
      (thresholdFinder C aggbp51M4ForkSchedule)
      (thresholdError C aggbp51M4ForkSchedule)
      (∏ i : Fin 11, (aggbp51M4ForkSchedule i : ℝ≥0∞)) ∧
    thresholdError C aggbp51M4ForkSchedule ≤ (318 : ℝ≥0∞) / Fintype.card F := by
  intro C
  have hk : ∀ i : Fin 11, 1 ≤ aggbp51M4ForkSchedule i ∧ aggbp51M4ForkSchedule i ≤ Fintype.card F := by
    intro i; fin_cases i <;> dsimp [aggbp51M4ForkSchedule] <;> omega
  refine ⟨isTreeFinder_thresholdFinder C aggbp51M4ForkSchedule hk, ?_⟩
  refine (thresholdError_le_sum C aggbp51M4ForkSchedule hk).trans_eq ?_
  have hSum : (∑ i : Fin 11, ((aggbp51M4ForkSchedule i - 1 : ℕ) : ℝ≥0∞)) = 318 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, aggbp51M4ForkSchedule]
    norm_num
  dsimp only [C]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hSum]

/-- Concrete `secp256k1` (`ZMod SECP_N`) `BP51` abstract rewinding error `≤ 109 / SECP_N`. -/
theorem secp256k1_bp51_rewinding_knowledge_error_le :
    thresholdError (fun _ : Fin 9 => ZMod ArkPrivacy.SECP_N) bp51ForkSchedule ≤
      (109 : ℝ≥0∞) / ArkPrivacy.SECP_N := by
  have hCard : Fintype.card (ZMod ArkPrivacy.SECP_N) = ArkPrivacy.SECP_N := ZMod.card _
  have h := (bp51_rewinding_knowledge_error_le (F := ZMod ArkPrivacy.SECP_N)
    (by rw [hCard]; unfold ArkPrivacy.SECP_N; norm_num)).2
  simpa [hCard] using h

/-- Concrete NIST `P-521` (`ZMod P521_N`) `BP51` abstract rewinding error `≤ 109 / P521_N`. -/
theorem p521_bp51_rewinding_knowledge_error_le :
    thresholdError (fun _ : Fin 9 => ZMod ArkPrivacy.P521_N) bp51ForkSchedule ≤
      (109 : ℝ≥0∞) / ArkPrivacy.P521_N := by
  have hCard : Fintype.card (ZMod ArkPrivacy.P521_N) = ArkPrivacy.P521_N := ZMod.card _
  have h := (bp51_rewinding_knowledge_error_le (F := ZMod ArkPrivacy.P521_N)
    (by rw [hCard]; unfold ArkPrivacy.P521_N; norm_num)).2
  simpa [hCard] using h

/-- Concrete `secp256k1` (`ZMod SECP_N`) `AggBP51 m = 4` abstract rewinding error `≤ 318 / SECP_N`. -/
theorem secp256k1_aggbp51_m4_rewinding_knowledge_error_le :
    thresholdError (fun _ : Fin 11 => ZMod ArkPrivacy.SECP_N) aggbp51M4ForkSchedule ≤
      (318 : ℝ≥0∞) / ArkPrivacy.SECP_N := by
  have hCard : Fintype.card (ZMod ArkPrivacy.SECP_N) = ArkPrivacy.SECP_N := ZMod.card _
  have h := (aggbp51_m4_rewinding_knowledge_error_le (F := ZMod ArkPrivacy.SECP_N)
    (by rw [hCard]; unfold ArkPrivacy.SECP_N; norm_num)).2
  simpa [hCard] using h

/-- Concrete NIST `P-521` (`ZMod P521_N`) `AggBP51 m = 4` abstract rewinding error `≤ 318 / P521_N`. -/
theorem p521_aggbp51_m4_rewinding_knowledge_error_le :
    thresholdError (fun _ : Fin 11 => ZMod ArkPrivacy.P521_N) aggbp51M4ForkSchedule ≤
      (318 : ℝ≥0∞) / ArkPrivacy.P521_N := by
  have hCard : Fintype.card (ZMod ArkPrivacy.P521_N) = ArkPrivacy.P521_N := ZMod.card _
  have h := (aggbp51_m4_rewinding_knowledge_error_le (F := ZMod ArkPrivacy.P521_N)
    (by rw [hCard]; unfold ArkPrivacy.P521_N; norm_num)).2
  simpa [hCard] using h

/-! ### 5. Composed Algebraic `(y, z, x)` Tree-Fork Range Bounds -/

/-- **Algebraic `BP51` (`n = 64`) Full `(y, z, x)` Tree-Fork Range Bound:**
    Chains `bp_x_fork_to_constant_term` → `bp_z_fork_extract` → `bp51_middle_fork_range_bound`
    directly from a full `(64 × 3 × 3)` challenge tree transcript. -/
theorem bp51_full_xyz_fork_range_bound {F : Type} [Field F] [DecidableEq F]
    (aL aR sL sR : Fin 64 → F) (v : F)
    (ys : Fin 64 → F) (hInjY : Function.Injective ys)
    (zs : Fin 64 → Fin 3 → F) (hInjZ : ∀ ky, Function.Injective (zs ky))
    (xs : Fin 64 → Fin 3 → Fin 3 → F) (hInjX : ∀ ky kz, Function.Injective (xs ky kz))
    (t1 t2 : Fin 64 → Fin 3 → F)
    (hTree : ∀ ky kz kx,
      let y := ys ky; let z := zs ky kz; let x := xs ky kz kx
      let w := bp51Weight F
      let t0 := z ^ 2 * v + (z - z ^ 2) * (∑ i : Fin 64, y ^ (i : ℕ)) - z ^ 3 * (∑ i : Fin 64, w i)
      (∑ i : Fin 64, (aL i - z + x * sL i) * (y ^ (i : ℕ) * (aR i + z + x * sR i) + z ^ 2 * w i)) =
        t0 + t1 ky kz * x + t2 ky kz * x ^ 2) :
    ∃ val : ℕ, val < 2 ^ 51 ∧ v = (val : F) := by
  have hZ : ∀ ky kz,
      (∑ i : Fin 64, (aL i - zs ky kz) * (ys ky ^ (i : ℕ) * (aR i + zs ky kz) +
        zs ky kz ^ 2 * bp51Weight F i)) =
      zs ky kz ^ 2 * v + (zs ky kz - zs ky kz ^ 2) * (∑ i : Fin 64, ys ky ^ (i : ℕ)) -
        zs ky kz ^ 3 * (∑ i : Fin 64, bp51Weight F i) := by
    intro ky kz
    have hx := hInjX ky kz
    refine bp_x_fork_to_constant_term aL aR sL sR (fun i => zs ky kz ^ 2 * bp51Weight F i)
      (ys ky) (zs ky kz) _ (t1 ky kz) (t2 ky kz) (xs ky kz 0) (xs ky kz 1) (xs ky kz 2)
      (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide)) ?_
    rintro x (rfl | rfl | rfl)
    · exact hTree ky kz 0
    · exact hTree ky kz 1
    · exact hTree ky kz 2
  have hY : ∀ ky,
      (∑ i : Fin 64, (aL i * aR i) * ys ky ^ (i : ℕ)) = 0 ∧
      (∑ i : Fin 64, (aL i - 1 - aR i) * ys ky ^ (i : ℕ)) = 0 ∧
      v = ∑ i : Fin 64, aL i * bp51Weight F i := by
    intro ky
    have hz := hInjZ ky
    refine bp_z_fork_extract aL aR (bp51Weight F) (ys ky) v (zs ky 0) (zs ky 1) (zs ky 2)
      (hz.ne (by decide)) (hz.ne (by decide)) (hz.ne (by decide)) ?_
    rintro z (rfl | rfl | rfl)
    · exact hZ ky 0
    · exact hZ ky 1
    · exact hZ ky 2
  exact bp51_middle_fork_range_bound aL aR v ys hInjY
    (fun ky => (hY ky).2.1) (fun ky => (hY ky).1) (hY 0).2.2

/-- **Algebraic `AggBP51 m = 4` (`n = 256`) Full `(y, z, x)` Tree-Fork Range Bound:**
    Chains `bp_x_fork_to_constant_term` → `bp_agg4_z_fork_extract` → `aggbp51_m4_middle_fork_range_bound`
    over a `(256 × 6 × 3)` challenge tree transcript, binding ALL 4 committed values `vs : Fin 4 → F`
    to natural numbers `< 2^51`. -/
theorem aggbp51_m4_full_xyz_fork_range_bound {F : Type} [Field F] [DecidableEq F]
    (aL aR sL sR : Fin 256 → F) (vs : Fin 4 → F)
    (ys : Fin 256 → F) (hInjY : Function.Injective ys)
    (zs : Fin 256 → Fin 6 → F) (hInjZ : ∀ ky, Function.Injective (zs ky))
    (xs : Fin 256 → Fin 6 → Fin 3 → F) (hInjX : ∀ ky kz, Function.Injective (xs ky kz))
    (t1 t2 : Fin 256 → Fin 6 → F)
    (hTree : ∀ ky kz kx,
      let y := ys ky; let z := zs ky kz; let x := xs ky kz kx
      let t0 := (∑ j : Fin 4, z ^ (2 + j.val) * vs j) +
        (z - z ^ 2) * (∑ i : Fin 256, y ^ (i : ℕ)) -
        (∑ j : Fin 4, z ^ (3 + j.val) * (∑ i : Fin 256, aggbp51BlockWeight F j i))
      (∑ i : Fin 256, (aL i - z + x * sL i) * (y ^ (i : ℕ) * (aR i + z + x * sR i) +
        aggbp51WeightAtZ F z i)) =
        t0 + t1 ky kz * x + t2 ky kz * x ^ 2) :
    ∀ j : Fin 4, ∃ val : ℕ, val < 2 ^ 51 ∧ vs j = (val : F) := by
  have hZ : ∀ ky kz,
      (∑ i : Fin 256, (aL i - zs ky kz) * (ys ky ^ (i : ℕ) * (aR i + zs ky kz) +
        aggbp51WeightAtZ F (zs ky kz) i)) =
      (∑ j : Fin 4, zs ky kz ^ (2 + j.val) * vs j) +
      (zs ky kz - zs ky kz ^ 2) * (∑ i : Fin 256, ys ky ^ (i : ℕ)) -
      (∑ j : Fin 4, zs ky kz ^ (3 + j.val) * (∑ i : Fin 256, aggbp51BlockWeight F j i)) := by
    intro ky kz
    have hx := hInjX ky kz
    refine bp_x_fork_to_constant_term aL aR sL sR (aggbp51WeightAtZ F (zs ky kz))
      (ys ky) (zs ky kz) _ (t1 ky kz) (t2 ky kz) (xs ky kz 0) (xs ky kz 1) (xs ky kz 2)
      (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide)) ?_
    rintro x (rfl | rfl | rfl)
    · exact hTree ky kz 0
    · exact hTree ky kz 1
    · exact hTree ky kz 2
  have hY : ∀ ky,
      (∑ i : Fin 256, (aL i * aR i) * ys ky ^ (i : ℕ)) = 0 ∧
      (∑ i : Fin 256, (aL i - 1 - aR i) * ys ky ^ (i : ℕ)) = 0 ∧
      (∀ j : Fin 4, vs j = ∑ i : Fin 256, aL i * aggbp51BlockWeight F j i) := by
    intro ky
    exact bp_agg4_z_fork_extract aL aR (ys ky) vs (zs ky) (hInjZ ky) (fun kz => hZ ky kz)
  have hRange := aggbp51_m4_middle_fork_range_bound aL aR ys hInjY
    (fun ky => (hY ky).2.1) (fun ky => (hY ky).1)
  intro j
  obtain ⟨val, hLt, hSum⟩ := hRange j
  refine ⟨val, hLt, ?_⟩
  rw [(hY 0).2.2 j, ← hSum]
  have hTerm : ∀ i : Fin 256,
      aL i * aggbp51BlockWeight F j i =
      if j.val * 64 ≤ i.val ∧ i.val < j.val * 64 + 51
      then aL i * (2 : F) ^ (i.val - j.val * 64) else 0 := by
    intro i; dsimp only [aggbp51BlockWeight]; split_ifs <;> ring
  simp_rw [hTerm, ← Finset.sum_filter]
  refine Finset.sum_nbij
    (fun (i : Fin 256) =>
      if h : j.val * 64 ≤ i.val ∧ i.val < j.val * 64 + 51
      then (⟨i.val - j.val * 64, by omega⟩ : Fin 51)
      else (0 : Fin 51)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro a ha b hb hEq
    have hBa : j.val * 64 ≤ a.val ∧ a.val < j.val * 64 + 51 := (Finset.mem_filter.mp ha).2
    have hBb : j.val * 64 ≤ b.val ∧ b.val < j.val * 64 + 51 := (Finset.mem_filter.mp hb).2
    simp only [dite_eq_left hBa, dite_eq_left hBb] at hEq
    have hV : a.val - j.val * 64 = b.val - j.val * 64 := congrArg Fin.val hEq
    exact Fin.ext (by omega)
  · intro k _
    have hB : j.val * 64 ≤ j.val * 64 + k.val ∧ j.val * 64 + k.val < j.val * 64 + 51 := by omega
    refine ⟨⟨j.val * 64 + k.val, by omega⟩,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩), ?_⟩
    simp only [dite_eq_left hB]
    exact Fin.ext (by dsimp; omega)
  · intro i hi
    have hB : j.val * 64 ≤ i.val ∧ i.val < j.val * 64 + 51 := (Finset.mem_filter.mp hi).2
    simp only [dite_eq_left hB]
    congr 2; exact Fin.ext (by dsimp; omega)

end BarkShieldVcv.BulletproofMiddleFork
