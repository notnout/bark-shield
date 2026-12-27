import Mathlib.Data.Fintype.BigOperators
import VCVio.Foundations
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.MeasureTVDist.Basic
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import BarkShieldVcv.AdaptiveSchnorrAndAdaptor

/-!
  BarkShieldVcv.AdaptiveStealthGapDh
  ==================================
  Closes the `StealthAddress.lean` amber boundary in `lean-vcv/` with genuine,
  non-tautological VCV-io security reductions (zero hypothesis wrappers):

  1. **Exact Nonzero-Scalar Rejection-Sampling TVD (`O(1/|F|)` Rust Bridge):**
     - `measureETVDist_unif_vs_nonzero_le`: direct `Measure.statEDist` (`iSup_le`) proof
       that `measureETVDist ($ᵗ F) (nonzeroUniform F) ≤ (Fintype.card F : ℝ≥0∞)⁻¹`.
     - `stealth_nonzero_sample_adv_le`: single-sample distinguishing advantage bound.
     - `stealth_nonzero_k_samples_tvd_le`: `k`-sample subadditivity `≤ k / |F|`.
  2. **Adaptive Two-Address ROM Stealth Unlinkability (`List (G × F)` Lazy RO):**
     - `stealthTwoAddr_ideal_zero_adv`: exact probability `1 / 2` in the ideal game.
     - `stealthTwoAddr_real_sub_ideal_le_bad`: genuine VCV-io Identical-Until-Bad coupling
       (`OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run'_le_prEvent_bad`)
       bounding `|Pr[Real = true] - 1/2| ≤ Pr[Bad]`.
     - `stealthToGapDhRed` & `stealthTwoAddr_rom_le_gapdh`: explicit Gap-DH reduction
       scanning the lazy RO log with the DDH oracle (zero `q_H` loss!).
     - `stealthToCdhRed` & `stealthTwoAddr_rom_le_cdh`: explicit pure-CDH reduction
       guessing a random query index `i ← Fin q_H` (`≤ q_H * Pr[CDH]`).
     - `stealthTwoAddr_nonzero_rust_bridge` + concrete `ZMod SECP_N` and `ZMod P521_N`
       Gap-DH theorems incorporating Rust's `PrimeScalar::random` + `is_zero()` checks
       for all 6 scalars `(s₀, b₀, s₁, b₁, r, t)` (`+ 6 / |F|`; note rejecting `P = O` adds
       at most `1 / |F|`, and the RO model simplifies `wallet_policy.rs`'s framed
       `(G::NAME, compressed(shared), ephemeral_pk, spend_pk, idx)` input to `G →ₒ F`).
     - `stealthToGapDhRed_ddhQueryBound`: proves `≤ q_H` DDH oracle queries.
-/

namespace BarkShieldVcv.AdaptiveStealthGapDh

open OracleComp OracleSpec DiffieHellman MeasureTheory
open scoped ENNReal BigOperators

/-! ### 1. Exact Nonzero-Scalar Rejection-Sampling TVD -/

/-- Uniform distribution over nonzero field elements `{x : F // x ≠ 0}`. -/
noncomputable def nonzeroUniform (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ProbComp F :=
  haveI : Nonempty {x : F // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  letI : SampleableType {x : F // x ≠ 0} := SampleableType.ofFintype {x : F // x ≠ 0}
  Subtype.val <$> ($ᵗ {x : F // x ≠ 0})

theorem card_nonzero_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
  have h := Fintype.card_subtype_compl (fun x : F => x = 0)
  simp [h]

/-- **Exact Single-Sample Rejection-Sampling TVD (`measureETVDist ($ᵗ F) (nonzeroUniform F) ≤ 1 / |F|`):**
    Proved directly from `Measure.statEDist = ⨆ s, ENNReal.absDiff (μ s) (ν s)` by splitting
    each subset `s : Set F` on `0 ∈ s` vs `0 ∉ s`. -/
theorem measureETVDist_unif_vs_nonzero_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] :
    letI : MeasurableSpace F := ⊤
    measureETVDist ($ᵗ F) (nonzeroUniform F) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let : MeasurableSpace F := ⊤
  let N : ℕ := Fintype.card F
  let M : ℕ := N - 1
  have hPos : 0 < N := Fintype.card_pos
  have hGt1 : 1 < N := Fintype.one_lt_card
  have hMPos : 0 < M := by omega
  have hCardNz : Fintype.card {x : F // x ≠ 0} = M := card_nonzero_eq
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hPos.ne'
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hMPos.ne'
  have hNT : (N : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hMT : (M : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hUnifSet : ∀ s : Set F,
      𝒟[$ᵗ F] s = ((s.toFinset.card : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    intro s
    rw [← prEvent_eq_evalDist_of_discrete, OracleComp.prEvent_eq_tsum_ite, tsum_fintype]
    have hS : ∀ x : F, Pr{let y ← $ᵗ F}[y = x] = (N : ℝ≥0∞)⁻¹ :=
      fun x => SampleableType.prEvent_uniformSample_eq_singleton x
    calc (∑ x : F, if x ∈ s then Pr{let y ← $ᵗ F}[y = x] else 0)
        = ∑ x : F, if x ∈ s.toFinset then (N : ℝ≥0∞)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ s
          · rw [ite_eq_left hx, ite_eq_left (Set.mem_toFinset.mpr hx), hS x]
          · rw [ite_eq_right hx, ite_eq_right (fun h => hx (Set.mem_toFinset.mp h))]
      _ = ((s.toFinset.card : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
  have hNzSet : ∀ s : Set F,
      𝒟[nonzeroUniform F] s =
        (((s.toFinset.erase (0 : F)).card : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
    intro s
    have : Nonempty {x : F // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    let : SampleableType {x : F // x ≠ 0} := SampleableType.ofFintype {x : F // x ≠ 0}
    rw [← prEvent_eq_evalDist_of_discrete, nonzeroUniform, prEvent_map,
      OracleComp.prEvent_eq_tsum_ite, tsum_fintype]
    have hS : ∀ y : {x : F // x ≠ 0},
        Pr{let z ← $ᵗ {x : F // x ≠ 0}}[z = y] = (M : ℝ≥0∞)⁻¹ := fun y => by
      simpa [hCardNz] using SampleableType.prEvent_uniformSample_eq_singleton y
    have hCardEq :
        (Finset.univ.filter fun y : {x : F // x ≠ 0} => y.1 ∈ s).card =
        (s.toFinset.erase (0 : F)).card := by
      refine Finset.card_nbij (fun y : {x : F // x ≠ 0} => y.1) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨y.2, Set.mem_toFinset.mpr hy⟩)
      · intro a _ b _ h; exact Subtype.ext h
      · intro x hx
        have ⟨hxNe, hxS⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
        exact ⟨⟨x, hxNe⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.mp hxS⟩),
          rfl⟩
    calc (∑ y : {x : F // x ≠ 0}, if y.1 ∈ s then Pr{let z ← $ᵗ {x : F // x ≠ 0}}[z = y] else 0)
        = ∑ y : {x : F // x ≠ 0}, if y.1 ∈ s then (M : ℝ≥0∞)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y.1 ∈ s
          · rw [ite_eq_left hy, ite_eq_left hy, hS y]
          · rw [ite_eq_right hy, ite_eq_right hy]
      _ = ((Finset.univ.filter fun y : {x : F // x ≠ 0} => y.1 ∈ s).card : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (((s.toFinset.erase (0 : F)).card : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by rw [hCardEq]
  refine iSup_le fun s => ?_
  rw [hUnifSet s.1, hNzSet s.1]
  set k : ℕ := s.1.toFinset.card
  have hkLeN : k ≤ N := by
    simpa [k, N] using Finset.card_le_univ s.1.toFinset
  by_cases h0 : (0 : F) ∈ s.1
  · have h0Fin : (0 : F) ∈ s.1.toFinset := Set.mem_toFinset.mpr h0
    have hErase : (s.1.toFinset.erase (0 : F)).card = k - 1 :=
      Finset.card_erase_of_mem h0Fin
    have hkPos : 1 ≤ k := Finset.one_le_card.mpr ⟨0, h0Fin⟩
    rw [hErase]
    have hNatLe : (k - 1) * N ≤ k * M := by
      have hM : (M : ℤ) = (N : ℤ) - 1 := by simp [M]; omega
      zify [hkPos]
      rw [hM]; nlinarith
    have hLe : ((k - 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ ≤ (k : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
      have hMul : ((k - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞) ≤ (k : ℝ≥0∞) * (M : ℝ≥0∞) := by
        exact_mod_cast hNatLe
      calc ((k - 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹
          = (((k - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := by
            rw [mul_comm (M : ℝ≥0∞)⁻¹ (N : ℝ≥0∞)⁻¹, ← mul_assoc,
              mul_assoc _ (N : ℝ≥0∞) (N : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel hN0 hNT, mul_one]
        _ ≤ ((k : ℝ≥0∞) * (M : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) :=
            mul_le_mul_of_nonneg_right hMul zero_le
        _ = (k : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc (k : ℝ≥0∞), ← mul_assoc (M : ℝ≥0∞),
              ENNReal.mul_inv_cancel hM0 hMT, one_mul]
    rw [ENNReal.absDiff, tsub_eq_zero_of_le hLe, add_zero]
    refine tsub_le_iff_left.mpr ?_
    have hNatAdd : k * M ≤ (k - 1) * N + M := by
      have hM : (M : ℤ) = (N : ℤ) - 1 := by simp [M]; omega
      zify [hkPos]
      rw [hM]; nlinarith
    have hMul : (k : ℝ≥0∞) * (M : ℝ≥0∞) ≤
        ((k - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞) + (M : ℝ≥0∞) := by exact_mod_cast hNatAdd
    calc (k : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹
        = ((k : ℝ≥0∞) * (M : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := by
          rw [mul_assoc (k : ℝ≥0∞), ← mul_assoc (M : ℝ≥0∞),
            ENNReal.mul_inv_cancel hM0 hMT, one_mul]
      _ ≤ (((k - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞) + (M : ℝ≥0∞)) *
            ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := mul_le_mul_of_nonneg_right hMul zero_le
      _ = ((k - 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ + (N : ℝ≥0∞)⁻¹ := by
          rw [add_mul]
          congr 1
          · rw [mul_comm (M : ℝ≥0∞)⁻¹ (N : ℝ≥0∞)⁻¹, ← mul_assoc,
              mul_assoc _ (N : ℝ≥0∞) (N : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel hN0 hNT, mul_one]
          · rw [← mul_assoc, ENNReal.mul_inv_cancel hM0 hMT, one_mul]
      _ = ((k - 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ + (Fintype.card F : ℝ≥0∞)⁻¹ := rfl
  · have h0Fin : (0 : F) ∉ s.1.toFinset := fun h => h0 (Set.mem_toFinset.mp h)
    have hErase : s.1.toFinset.erase (0 : F) = s.1.toFinset := Finset.erase_eq_of_notMem h0Fin
    have hkLeM : k ≤ M := by
      have hSub : s.1.toFinset ⊆ Finset.univ.erase (0 : F) := by
        intro x hx; exact Finset.mem_erase.mpr ⟨fun h => h0Fin (h ▸ hx), Finset.mem_univ x⟩
      have := Finset.card_le_card hSub
      simpa [k, M, N, Finset.card_erase_of_mem (Finset.mem_univ (0 : F))] using this
    rw [hErase]
    have hLe : (k : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ ≤ (k : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
      refine mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr ?_) zero_le
      exact_mod_cast Nat.sub_le N 1
    rw [ENNReal.absDiff, tsub_eq_zero_of_le hLe, zero_add]
    refine tsub_le_iff_left.mpr ?_
    have hNatAdd : k * N ≤ k * M + M := by
      have hM : (M : ℤ) = (N : ℤ) - 1 := by simp [M]; omega
      zify
      rw [hM]; nlinarith
    have hMul : (k : ℝ≥0∞) * (N : ℝ≥0∞) ≤ (k : ℝ≥0∞) * (M : ℝ≥0∞) + (M : ℝ≥0∞) := by
      exact_mod_cast hNatAdd
    calc (k : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹
        = ((k : ℝ≥0∞) * (N : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := by
          rw [mul_comm (M : ℝ≥0∞)⁻¹ (N : ℝ≥0∞)⁻¹, ← mul_assoc,
            mul_assoc _ (N : ℝ≥0∞) (N : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel hN0 hNT, mul_one]
      _ ≤ ((k : ℝ≥0∞) * (M : ℝ≥0∞) + (M : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) :=
          mul_le_mul_of_nonneg_right hMul zero_le
      _ = (k : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ + (N : ℝ≥0∞)⁻¹ := by
          rw [add_mul]
          congr 1
          · rw [mul_assoc (k : ℝ≥0∞), ← mul_assoc (M : ℝ≥0∞),
              ENNReal.mul_inv_cancel hM0 hMT, one_mul]
          · rw [← mul_assoc, ENNReal.mul_inv_cancel hM0 hMT, one_mul]
      _ = (k : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ + (Fintype.card F : ℝ≥0∞)⁻¹ := rfl

/-- **Single-Sample Rejection-Sampling Distinguishing Gap (`≤ 1 / |F|`):** -/
theorem stealth_nonzero_sample_adv_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (D : F → ProbComp Bool) :
    ENNReal.absDiff
      (Pr{let b ← ($ᵗ F) >>= D}[b = true])
      (Pr{let b ← nonzeroUniform F >>= D}[b = true]) ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace F := ⊤
  have hEq1 : Pr{let b ← ($ᵗ F) >>= D}[b = true] = 𝒟[($ᵗ F) >>= D] {true} :=
    prEvent_eq_evalDist_singleton _ true
  have hEq2 : Pr{let b ← nonzeroUniform F >>= D}[b = true] = 𝒟[nonzeroUniform F >>= D] {true} :=
    prEvent_eq_evalDist_singleton _ true
  rw [hEq1, hEq2]
  exact (measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton true)).trans
    ((measureETVDist_bind_le ($ᵗ F) (nonzeroUniform F) D Measurable.of_discrete).trans
      measureETVDist_unif_vs_nonzero_le)

/-- Draw `k` independent samples from `m : ProbComp F` as a vector `Fin k → F`. -/
def iidVec {F : Type} (m : ProbComp F) : (k : ℕ) → ProbComp (Fin k → F)
  | 0 => pure Fin.elim0
  | k + 1 => do
    let x ← m
    let xs ← iidVec m k
    return Fin.cons x xs

/-- **`k`-Sample Rejection-Sampling TVD (`≤ k / |F|`):** -/
theorem stealth_nonzero_k_samples_tvd_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (k : ℕ) :
    letI : MeasurableSpace (Fin k → F) := ⊤
    measureETVDist (iidVec ($ᵗ F) k) (iidVec (nonzeroUniform F) k) ≤
      (k : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  induction k with
  | zero =>
    let : MeasurableSpace (Fin 0 → F) := ⊤
    simp [iidVec]
  | succ k ih =>
    let : MeasurableSpace F := ⊤
    let : MeasurableSpace (Fin k → F) := ⊤
    let : MeasurableSpace (Fin (k + 1) → F) := ⊤
    let step1 : ProbComp (Fin (k + 1) → F) := do
      let x ← $ᵗ F; let xs ← iidVec (nonzeroUniform F) k; pure (Fin.cons x xs)
    calc measureETVDist (iidVec ($ᵗ F) (k + 1)) (iidVec (nonzeroUniform F) (k + 1))
        ≤ measureETVDist (iidVec ($ᵗ F) (k + 1)) step1 +
          measureETVDist step1 (iidVec (nonzeroUniform F) (k + 1)) :=
          measureETVDist_triangle _ _ _
      _ ≤ ∫⁻ _x, (k : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ∂𝒟[$ᵗ F] +
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
          refine add_le_add ?_ ?_
          · refine measureETVDist_bind_bind_le_lintegral ($ᵗ F) _ _
              Measurable.of_discrete Measurable.of_discrete
              (fun _ => (k : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹)
              (Filter.Eventually.of_forall fun x => ?_)
            exact (measureETVDist_bind_le _ _
              (fun (xs : Fin k → F) => (pure (Fin.cons x xs) : ProbComp (Fin (k + 1) → F)))
              Measurable.of_discrete).trans ih
          · exact (measureETVDist_bind_le ($ᵗ F) (nonzeroUniform F) _
              Measurable.of_discrete).trans measureETVDist_unif_vs_nonzero_le
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
          rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one,
            Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-! ### 2. Real vs. Ideal Two-Address ROM Stealth Games (`List (G × F)` Lazy RO) -/

/-- Association-list lookup for the lazy random oracle log. -/
def listLookup {F G : Type} [DecidableEq G] (q : G) : List (G × F) → Option F
  | [] => none
  | (q', y) :: tl => if q = q' then some y else listLookup q tl

/-- Predicate identifying random-oracle queries inside `unifSpec + (G →ₒ F)`. -/
def isROQuery {F G : Type} : (unifSpec + (G →ₒ F)).Domain → Bool
  | .inr _ => true
  | .inl _ => false

/-- Standard lazy random oracle storing all queried `(input, output)` pairs in a list log. -/
noncomputable def listROImpl {F G : Type} [DecidableEq G] [SampleableType F] :
    QueryImpl (unifSpec + (G →ₒ F)) (StateT (List (G × F)) ProbComp)
  | .inl n => fun log => (fun x => (x, log)) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _)
  | .inr q => fun log =>
      match listLookup q log with
      | some y => pure (y, log)
      | none => (fun y => (y, (q, y) :: log)) <$> ($ᵗ F)

/-- Ideal stealth lazy RO: tracks a monotone bad flag `bad := bad || decide (q = target)`,
    while answering every query purely uniformly from `log` (independent of `t`). -/
noncomputable def idealStealthRO {F G : Type} [DecidableEq G] [SampleableType F] (target : G) :
    QueryImpl (unifSpec + (G →ₒ F)) (StateT (List (G × F) × Bool) ProbComp)
  | .inl n => fun s => (fun x => (x, s)) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _)
  | .inr q => fun s =>
      let bad' := s.2 || decide (q = target)
      match listLookup q s.1 with
      | some y => pure (y, (s.1, bad'))
      | none => (fun y => (y, ((q, y) :: s.1, bad'))) <$> ($ᵗ F)

/-- Real stealth lazy RO: identical to `idealStealthRO target` on all `q ≠ target`,
    and on `q = target` sets `bad := true` and returns the programmed scalar `t`. -/
noncomputable def realStealthRO {F G : Type} [DecidableEq G] [SampleableType F]
    (target : G) (t : F) :
    QueryImpl (unifSpec + (G →ₒ F)) (StateT (List (G × F) × Bool) ProbComp)
  | .inl n => fun s => (fun x => (x, s)) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _)
  | .inr q => fun s =>
      if q = target then
        match listLookup q s.1 with
        | some y => pure (y, (s.1, true))
        | none => pure (t, ((q, t) :: s.1, true))
      else
        match listLookup q s.1 with
        | some y => pure (y, s)
        | none => (fun y => (y, ((q, y) :: s.1, s.2))) <$> ($ᵗ F)

/-- Membership implication for `listLookup`. -/
theorem listLookup_some_mem_map_fst {F G : Type} [DecidableEq G]
    {q : G} {y : F} {log : List (G × F)} (h : listLookup q log = some y) :
    q ∈ log.map Prod.fst := by
  induction log with
  | nil => simp [listLookup] at h
  | cons hd tl ih =>
    by_cases heq : q = hd.1
    · subst heq; exact List.mem_cons_self
    · simp only [listLookup, heq, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Helper: `listROImpl` log only grows monotonically during execution. -/
theorem listROImpl_log_subset {F G α : Type} [DecidableEq G] [SampleableType F]
    (oa : OracleComp (unifSpec + (G →ₒ F)) α) (log : List (G × F))
    (z : α × List (G × F)) (hz : z ∈ support ((simulateQ listROImpl oa).run log)) :
    ∀ q ∈ log.map Prod.fst, q ∈ z.2.map Prod.fst := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    rw [hz]; exact fun _ h => h
  | query_bind op k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    intro q hq
    apply ih w.1 w.2 hz q
    cases op with
    | inl n =>
      simp only [listROImpl, StateT.run, support_map, Set.mem_image] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact hq
    | inr q' =>
      cases hL : listLookup q' log with
      | some y =>
        simp only [listROImpl, StateT.run, hL, mem_support_pure_iff] at hw
        rw [hw]; exact hq
      | none =>
        simp only [listROImpl, StateT.run, hL, support_map, Set.mem_image] at hw
        obtain ⟨y, _, rfl⟩ := hw
        exact List.mem_cons_of_mem _ hq

/-- Exact distributional equivalence: `idealStealthRO target` is `listROImpl` instrumented with
    the monotone predicate `target ∈ log.map Prod.fst`, under the invariant
    `target ∈ log.map Prod.fst → bad = true` (vacuously true at `([], false)`). -/
theorem evalDist_simulateQ_idealStealthRO_eq {F G α : Type} [DecidableEq G] [SampleableType F]
    [MeasurableSpace (α × List (G × F) × Bool)]
    (target : G) (oa : OracleComp (unifSpec + (G →ₒ F)) α)
    (log : List (G × F)) (bad : Bool)
    (hInv : target ∈ log.map Prod.fst → bad = true) :
    𝒟[(simulateQ (idealStealthRO target) oa).run (log, bad)] =
      𝒟[(fun z : α × List (G × F) =>
          (z.1, (z.2, bad || decide (target ∈ z.2.map Prod.fst)))) <$>
        (simulateQ listROImpl oa).run log] := by
  induction oa using OracleComp.inductionOn generalizing log bad with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    congr 3
    by_cases ht : target ∈ log.map Prod.fst
    · simp [ht, hInv ht]
    · simp [ht]
  | query_bind op k ih =>
    cases op with
    | inl n =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      simp only [idealStealthRO, listROImpl, StateT.run,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      refine evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
      simpa only [StateT.run, map_eq_bind_pure_comp] using ih r log bad hInv
    | inr q =>
      cases hL : listLookup q log with
      | some y =>
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
          simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        simp only [idealStealthRO, listROImpl, StateT.run, hL,
          pure_bind, map_eq_bind_pure_comp]
        have hInv' : target ∈ log.map Prod.fst → (bad || decide (q = target)) = true :=
          fun ht => by simp [hInv ht]
        have hIH := ih y log (bad || decide (q = target)) hInv'
        simp only [StateT.run, map_eq_bind_pure_comp] at hIH
        rw [hIH]
        refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
        by_cases hqt : q = target
        · subst hqt
          have hIn := listROImpl_log_subset (k y) log z hz q (listLookup_some_mem_map_fst hL)
          simp only [Function.comp_apply, decide_true, Bool.or_true, hIn]
        · simp only [Function.comp_apply, hqt, decide_false, Bool.or_false]
      | none =>
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
          simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        simp only [idealStealthRO, listROImpl, StateT.run, hL,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine evalDist_bind_congr_of_support ($ᵗ F) _ _ fun y _ => ?_
        have hInv' : target ∈ ((q, y) :: log).map Prod.fst →
            (bad || decide (q = target)) = true := by
          intro ht
          simp only [List.map_cons, List.mem_cons] at ht
          rcases ht with hEq | hTail
          · simp [hEq.symm]
          · simp [hInv hTail]
        have hIH := ih y ((q, y) :: log) (bad || decide (q = target)) hInv'
        simp only [StateT.run, map_eq_bind_pure_comp] at hIH
        rw [hIH]
        refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
        by_cases hqt : q = target
        · subst hqt
          have hIn := listROImpl_log_subset (k y) ((q, y) :: log) z hz q List.mem_cons_self
          simp only [Function.comp_apply, decide_true, Bool.or_true, hIn]
        · simp only [Function.comp_apply, hqt, decide_false, Bool.or_false]

/-- Two-address stealth unlinkability adversary: receives `(g, S₀, B₀, S₁, B₁, R_eph, P_out)`
    with access to random oracle `H : G →ₒ F`, and outputs a bit guess `b' : Bool`. -/
abbrev TwoAddrStealthAdv (F G : Type) :=
  G → G → G → G → G → G → G → OracleComp (unifSpec + (G →ₒ F)) Bool

/-- Real two-address ROM stealth game (`r ← $ᵗ F`, `H(r • S_bit) = t`, `P = B_bit + t • g`). -/
noncomputable def twoAddrStealthRealGame {F G : Type} [Field F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (adv : TwoAddrStealthAdv F G) : ProbComp Bool := do
  let s₀ ← $ᵗ F; let b₀ ← $ᵗ F
  let s₁ ← $ᵗ F; let b₁ ← $ᵗ F
  let bit ← $ᵗ Bool
  let r ← $ᵗ F; let t ← $ᵗ F
  let sBit := if bit then s₁ else s₀
  let P := (if bit then b₁ else b₀) • g + t • g
  let b' ← (simulateQ (realStealthRO ((r * sBit) • g) t)
    (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' ([], false)
  return (bit == b')

/-- Real two-address ROM stealth game with all 6 scalars `(s₀, b₀, s₁, b₁, r, t)` drawn from
    `nonzeroUniform F` (matching Rust `PrimeScalar::random` + `is_zero()` checks in
    `wallet_policy.rs`; rejecting `P = O` adds at most `1 / |F|`). -/
noncomputable def twoAddrStealthNonzeroRealGame {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (adv : TwoAddrStealthAdv F G) : ProbComp Bool := do
  let s₀ ← nonzeroUniform F; let b₀ ← nonzeroUniform F
  let s₁ ← nonzeroUniform F; let b₁ ← nonzeroUniform F
  let bit ← $ᵗ Bool
  let r ← nonzeroUniform F; let t ← nonzeroUniform F
  let sBit := if bit then s₁ else s₀
  let P := (if bit then b₁ else b₀) • g + t • g
  let b' ← (simulateQ (realStealthRO ((r * sBit) • g) t)
    (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' ([], false)
  return (bit == b')

/-- Ideal two-address ROM stealth game: `P = B_bit + t • g` uses an independent uniform `t`,
    and the lazy RO `listROImpl` answers all queries independently of `t`. -/
noncomputable def twoAddrStealthIdealGame {F G : Type} [Field F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (adv : TwoAddrStealthAdv F G) : ProbComp Bool := do
  let s₀ ← $ᵗ F; let b₀ ← $ᵗ F
  let s₁ ← $ᵗ F; let b₁ ← $ᵗ F
  let bit ← $ᵗ Bool
  let r ← $ᵗ F; let t ← $ᵗ F
  let P := (if bit then b₁ else b₀) • g + t • g
  let b' ← (simulateQ listROImpl
    (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' []
  return (bit == b')

/-- Bad event in the ideal two-address ROM game: the adversary's query log contains
    `(r * s_bit) • g`. -/
noncomputable def twoAddrStealthIdealBadEvent {F G : Type} [Field F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (adv : TwoAddrStealthAdv F G) : ProbComp Bool := do
  let s₀ ← $ᵗ F; let b₀ ← $ᵗ F
  let s₁ ← $ᵗ F; let b₁ ← $ᵗ F
  let bit ← $ᵗ Bool
  let r ← $ᵗ F; let t ← $ᵗ F
  let sBit := if bit then s₁ else s₀
  let P := (if bit then b₁ else b₀) • g + t • g
  let z ← (simulateQ listROImpl
    (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run []
  return decide ((r * sBit) • g ∈ z.2.map Prod.fst)

/-! ### 3. Information-Theoretic Ideal Hiding & Identical-Until-Bad -/

/-- **Theorem 1 (`stealthTwoAddr_ideal_zero_adv`):**
    In the ideal game, `P = B_bit + t • g` is uniform and independent of `bit`,
    so ANY adversary guesses `bit` with exact probability `1 / 2`. -/
theorem stealthTwoAddr_ideal_zero_adv {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (adv : TwoAddrStealthAdv F G) :
    Pr{let ok ← twoAddrStealthIdealGame g adv}[ok = true] = (2 : ℝ≥0∞)⁻¹ := by
  let idealFix (s₀ b₀ s₁ b₁ r : F) : ProbComp Bool := do
    let bit ← $ᵗ Bool
    let t ← $ᵗ F
    let P := (if bit then b₁ else b₀) • g + t • g
    let b' ← (simulateQ listROImpl
      (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' []
    return (bit == b')
  have hFix : ∀ (s₀ b₀ s₁ b₁ r : F),
      Pr{let ok ← idealFix s₀ b₀ s₁ b₁ r}[ok = true] = (2 : ℝ≥0∞)⁻¹ := by
    intro s₀ b₀ s₁ b₁ r
    let runAdv : G → ProbComp Bool := fun P =>
      (simulateQ listROImpl
        (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' []
    have hSame : ∀ bit : Bool,
        𝒟[do let t ← $ᵗ F; runAdv ((if bit then b₁ else b₀) • g + t • g)] =
        𝒟[do let t ← $ᵗ F; runAdv (t • g)] := by
      intro bit
      let : MeasurableSpace F := ⊤
      let shift := if bit then b₁ else b₀
      have hBij : Function.Bijective (fun t : F => shift + t) := (Equiv.addLeft shift).bijective
      have hLaw : 𝒟[((shift + ·) <$> ($ᵗ F) : ProbComp F)] = 𝒟[$ᵗ F] := by
        refine (EvalDistEq.of_forall_prEvent_eq fun q => ?_).evalDist_eq
        rw [prEvent_map]
        exact SampleableType.prEvent_uniformSample_comp_of_bijective hBij q
      have hEq1 : (do let t ← $ᵗ F; runAdv (shift • g + t • g)) =
          ((shift + ·) <$> ($ᵗ F)) >>= (fun u => runAdv (u • g)) := by
        simp only [bind_map_left, add_smul]
      rw [hEq1, evalDist_bind _ _ Measurable.of_discrete, evalDist_bind _ _ Measurable.of_discrete,
        hLaw]
    have hBit :
        𝒟[do let bit ← $ᵗ Bool
             let t ← $ᵗ F
             let b' ← runAdv ((if bit then b₁ else b₀) • g + t • g)
             return (bit == b')] =
        𝒟[do let t ← $ᵗ F
             let b' ← runAdv (t • g)
             let bit ← $ᵗ Bool
             return (bit == b')] := by
      let : MeasurableSpace Bool := ⊤
      let : MeasurableSpace F := ⊤
      have h1 :
          𝒟[do let bit ← $ᵗ Bool
               let t ← $ᵗ F
               let b' ← runAdv ((if bit then b₁ else b₀) • g + t • g)
               return (bit == b')] =
          𝒟[do let bit ← $ᵗ Bool
               let t ← $ᵗ F
               let b' ← runAdv (t • g)
               return (bit == b')] := by
        refine evalDist_bind_congr_of_support _ _ _ fun bit _ => ?_
        have hL :
            (($ᵗ F) >>= fun t => runAdv ((if bit then b₁ else b₀) • g + t • g) >>=
              fun b' => pure (bit == b')) =
            (($ᵗ F) >>= fun t => runAdv ((if bit then b₁ else b₀) • g + t • g)) >>=
              fun b' => pure (bit == b') := by simp
        have hR :
            (($ᵗ F) >>= fun t => runAdv (t • g) >>= fun b' => pure (bit == b')) =
            (($ᵗ F) >>= fun t => runAdv (t • g)) >>= fun b' => pure (bit == b') := by simp
        have hPost : ∀ (m₁ m₂ : ProbComp Bool), 𝒟[m₁] = 𝒟[m₂] →
            𝒟[m₁ >>= fun b' => pure (bit == b')] = 𝒟[m₂ >>= fun b' => pure (bit == b')] := by
          intro m₁ m₂ hm
          rw [evalDist_bind m₁ _ Measurable.of_discrete,
            evalDist_bind m₂ _ Measurable.of_discrete, hm]
        rw [hL, hR]
        exact hPost _ _ (hSame bit)
      rw [h1]
      refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine evalDist_bind_congr_of_support _ _ _ fun t _ => ?_
      exact OracleComp.evalDist_bind_bind_swap _ _ _
    rw [prEvent_eq_evalDist_singleton, hBit, ← prEvent_eq_evalDist_singleton]
    refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun t => ?_
    refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun b' => ?_
    have hBij : Function.Bijective (fun bit : Bool => bit == b') := by
      cases b' <;> exact ⟨by decide, by decide⟩
    simpa [prEvent_norm] using
      (SampleableType.prEvent_uniformSample_comp_of_bijective hBij (fun x => x = true)).trans
        (SampleableType.prEvent_uniformSample_eq_singleton true)
  unfold twoAddrStealthIdealGame
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun s₀ =>
    prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun b₀ =>
      prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun s₁ =>
        prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun b₁ => ?_
  have hSwapR :
      𝒟[do let bit ← $ᵗ Bool; let r ← $ᵗ F; let t ← $ᵗ F
           let P := (if bit then b₁ else b₀) • g + t • g
           let b' ← (simulateQ listROImpl
             (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' []
           return (bit == b')] =
      𝒟[do let r ← $ᵗ F; let bit ← $ᵗ Bool; let t ← $ᵗ F
           let P := (if bit then b₁ else b₀) • g + t • g
           let b' ← (simulateQ listROImpl
             (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' []
           return (bit == b')] :=
    OracleComp.evalDist_bind_bind_swap _ _ _
  rw [prEvent_eq_evalDist_singleton, hSwapR, ← prEvent_eq_evalDist_singleton]
  exact prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun r => hFix s₀ b₀ s₁ b₁ r

/-- **Theorem 2 (`stealthTwoAddr_real_sub_ideal_le_bad` — Genuine Identical-Until-Bad):**
    Applies VCV-io's `measureETVDist_simulateQ_run'_le_prEvent_bad` between `idealStealthRO`
    and `realStealthRO` to prove unconditionally:
    `|Pr[Real = true] - 1/2| ≤ Pr[twoAddrStealthIdealBadEvent = true]`. -/
theorem stealthTwoAddr_real_sub_ideal_le_bad {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (adv : TwoAddrStealthAdv F G) :
    ENNReal.absDiff (Pr{let ok ← twoAddrStealthRealGame g adv}[ok = true]) (2 : ℝ≥0∞)⁻¹ ≤
      Pr{let bad ← twoAddrStealthIdealBadEvent g adv}[bad = true] := by
  let : MeasurableSpace Bool := ⊤
  have hStep : ∀ (target : G) (t : F) (oa : OracleComp (unifSpec + (G →ₒ F)) Bool),
      measureETVDist
        ((simulateQ (idealStealthRO target) oa).run' ([], false))
        ((simulateQ (realStealthRO target t) oa).run' ([], false)) ≤
      Pr{let z ← (simulateQ listROImpl oa).run []}[target ∈ z.2.map Prod.fst] := by
    intro target t oa
    have hIub := OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run'_le_prEvent_bad
      (idealStealthRO target) (realStealthRO target t) (fun s => s.2 = true)
      (by
        intro op s hs p
        cases op with
        | inl n =>
          simp only [idealStealthRO, realStealthRO, StateT.run]
        | inr q =>
          by_cases hq : q = target
          · subst hq
            have h1 : Pr{let z ← (idealStealthRO q (.inr q)).run s}[p z ∧ ¬z.2.2 = true] = 0 := by
              refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 ?_
              cases hL : listLookup q s.1 with
              | some y =>
                simp only [idealStealthRO, StateT.run, hL, decide_true, Bool.or_true,
                  mem_support_pure_iff] at hz
                rw [hz]
              | none =>
                simp only [idealStealthRO, StateT.run, hL, decide_true, Bool.or_true,
                  support_map, Set.mem_image] at hz
                obtain ⟨y, _, rfl⟩ := hz; rfl
            have h2 : Pr{let z ← (realStealthRO q t (.inr q)).run s}[p z ∧ ¬z.2.2 = true] = 0 := by
              refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 ?_
              cases hL : listLookup q s.1 with
              | some y =>
                simp only [realStealthRO, StateT.run, ↓reduceIte, hL,
                  mem_support_pure_iff] at hz
                rw [hz]
              | none =>
                simp only [realStealthRO, StateT.run, ↓reduceIte, hL,
                  mem_support_pure_iff] at hz
                rw [hz]
            rw [h1, h2]
          · have hEq : (idealStealthRO target (.inr q)).run s =
                (realStealthRO target t (.inr q)).run s := by
              cases hL : listLookup q s.1 <;>
                simp [idealStealthRO, realStealthRO, StateT.run, hq, hL]
            rw [hEq])
      (by
        intro op s hs z hz
        cases op with
        | inl n =>
          simp only [idealStealthRO, StateT.run, support_map, Set.mem_image] at hz
          obtain ⟨_, _, rfl⟩ := hz; exact hs
        | inr q =>
          cases hL : listLookup q s.1 with
          | some y =>
            simp only [idealStealthRO, StateT.run, hL, hs, Bool.true_or,
              mem_support_pure_iff] at hz
            rw [hz]
          | none =>
            simp only [idealStealthRO, StateT.run, hL, hs, Bool.true_or,
              support_map, Set.mem_image] at hz
            obtain ⟨y, _, rfl⟩ := hz; rfl)
      (by
        intro op s hs z hz
        cases op with
        | inl n =>
          simp only [realStealthRO, StateT.run, support_map, Set.mem_image] at hz
          obtain ⟨_, _, rfl⟩ := hz; exact hs
        | inr q =>
          by_cases hq : q = target
          · subst hq
            cases hL : listLookup q s.1 with
            | some y =>
              simp only [realStealthRO, StateT.run, ↓reduceIte, hL,
                mem_support_pure_iff] at hz
              rw [hz]
            | none =>
              simp only [realStealthRO, StateT.run, ↓reduceIte, hL,
                mem_support_pure_iff] at hz
              rw [hz]
          · cases hL : listLookup q s.1 with
            | some y =>
              simp only [realStealthRO, StateT.run, hq, ↓reduceIte, hL,
                mem_support_pure_iff] at hz
              rw [hz]; exact hs
            | none =>
              simp only [realStealthRO, StateT.run, hq, ↓reduceIte, hL,
                support_map, Set.mem_image] at hz
              obtain ⟨y, _, rfl⟩ := hz; exact hs)
      oa ([], false)
    refine hIub.trans_eq ?_
    let : MeasurableSpace (Bool × List (G × F) × Bool) := ⊤
    let : MeasurableSpace (Bool × List (G × F)) := ⊤
    have hEq := evalDist_simulateQ_idealStealthRO_eq target oa [] false (by simp)
    rw [prEvent_eq_evalDist_of_discrete, hEq, ← prEvent_eq_evalDist_of_discrete, prEvent_map]
    simp
  have hDist :
      measureETVDist (twoAddrStealthIdealGame g adv) (twoAddrStealthRealGame g adv) ≤
      Pr{let bad ← twoAddrStealthIdealBadEvent g adv}[bad = true] := by
    let prefixSamp : ProbComp (F × F × F × F × Bool × F × F) := do
      let s₀ ← $ᵗ F; let b₀ ← $ᵗ F; let s₁ ← $ᵗ F; let b₁ ← $ᵗ F
      let bit ← $ᵗ Bool; let r ← $ᵗ F; let t ← $ᵗ F
      return (s₀, b₀, s₁, b₁, bit, r, t)
    let : MeasurableSpace (F × F × F × F × Bool × F × F) := ⊤
    let fIdeal : F × F × F × F × Bool × F × F → ProbComp Bool :=
      fun ⟨s₀, b₀, s₁, b₁, bit, r, t⟩ => do
        let sBit := if bit then s₁ else s₀
        let P := (if bit then b₁ else b₀) • g + t • g
        let b' ← (simulateQ (idealStealthRO ((r * sBit) • g))
          (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' ([], false)
        return (bit == b')
    let fReal : F × F × F × F × Bool × F × F → ProbComp Bool :=
      fun ⟨s₀, b₀, s₁, b₁, bit, r, t⟩ => do
        let sBit := if bit then s₁ else s₀
        let P := (if bit then b₁ else b₀) • g + t • g
        let b' ← (simulateQ (realStealthRO ((r * sBit) • g) t)
          (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' ([], false)
        return (bit == b')
    have hIdealEq : 𝒟[twoAddrStealthIdealGame g adv] = 𝒟[prefixSamp >>= fIdeal] := by
      simp only [twoAddrStealthIdealGame, prefixSamp, fIdeal, bind_assoc, pure_bind]
      refine evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
        evalDist_bind_congr_of_support _ _ _ fun b₀ _ =>
          evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
            evalDist_bind_congr_of_support _ _ _ fun b₁ _ =>
              evalDist_bind_congr_of_support _ _ _ fun bit _ =>
                evalDist_bind_congr_of_support _ _ _ fun r _ =>
                  evalDist_bind_congr_of_support _ _ _ fun t _ => ?_
      let : MeasurableSpace (Bool × List (G × F) × Bool) := ⊤
      let : MeasurableSpace (Bool × List (G × F)) := ⊤
      have hRunEq :
          𝒟[(simulateQ (idealStealthRO ((r * (if bit then s₁ else s₀)) • g))
              (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g)
                ((if bit then b₁ else b₀) • g + t • g))).run' ([], false)] =
          𝒟[(simulateQ listROImpl
              (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g)
                ((if bit then b₁ else b₀) • g + t • g))).run' []] := by
        simp only [StateT.run'_eq]
        have h := evalDist_simulateQ_idealStealthRO_eq
          ((r * (if bit then s₁ else s₀)) • g)
          (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g)
            ((if bit then b₁ else b₀) • g + t • g)) [] false (by simp)
        rw [evalDist_map _ Measurable.of_discrete, evalDist_map _ Measurable.of_discrete,
          h, evalDist_map _ Measurable.of_discrete,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        simp [Function.comp_def]
      rw [evalDist_bind _ _ Measurable.of_discrete, evalDist_bind _ _ Measurable.of_discrete,
        hRunEq]
    have hRealEq : twoAddrStealthRealGame g adv = prefixSamp >>= fReal := by
      simp [twoAddrStealthRealGame, prefixSamp, fReal, bind_assoc]
    have hBadEq :
        Pr{let bad ← twoAddrStealthIdealBadEvent g adv}[bad = true] =
        ∫⁻ w, Pr{let z ← (simulateQ listROImpl
          (adv g (w.1 • g) (w.2.1 • g) (w.2.2.1 • g) (w.2.2.2.1 • g) (w.2.2.2.2.2.1 • g)
            ((if w.2.2.2.2.1 then w.2.2.2.1 else w.2.1) • g + w.2.2.2.2.2.2 • g))).run []}[
          (w.2.2.2.2.2.1 * (if w.2.2.2.2.1 then w.2.2.1 else w.1)) • g ∈ z.2.map Prod.fst]
          ∂𝒟[prefixSamp] := by
      have hL :
          twoAddrStealthIdealBadEvent g adv = prefixSamp >>= fun w => do
            let z ← (simulateQ listROImpl
              (adv g (w.1 • g) (w.2.1 • g) (w.2.2.1 • g) (w.2.2.2.1 • g) (w.2.2.2.2.2.1 • g)
                ((if w.2.2.2.2.1 then w.2.2.2.1 else w.2.1) • g + w.2.2.2.2.2.2 • g))).run []
            return decide ((w.2.2.2.2.2.1 * (if w.2.2.2.2.1 then w.2.2.1 else w.1)) • g ∈
              z.2.map Prod.fst) := by
        simp [twoAddrStealthIdealBadEvent, prefixSamp, bind_assoc]
      rw [hL, prEvent_bind_eq_lintegral_of_discrete]
      refine lintegral_congr fun w => by simp [prEvent_norm]
    rw [measureETVDist, hIdealEq, ← measureETVDist, hRealEq, hBadEq]
    refine measureETVDist_bind_bind_le_lintegral prefixSamp fIdeal fReal
      Measurable.of_discrete Measurable.of_discrete _
      (Filter.Eventually.of_forall ?_)
    rintro ⟨s₀, b₀, s₁, b₁, bit, r, t⟩
    exact (measureETVDist_bind_le _ _ (fun b' => pure (bit == b'))
      Measurable.of_discrete).trans (hStep _ t _)
  have hIdealHalf := stealthTwoAddr_ideal_zero_adv g adv
  rw [ENNReal.absDiff_comm, ← hIdealHalf,
    prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
  exact (measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton true)).trans hDist

/-! ### 4. Explicit Gap-DH & Pure-CDH Reductions (Zero Tautological Wrappers) -/

/-- DDH oracle specification for the Gap-DH assumption. -/
abbrev ddhOracleSpec (G : Type) : OracleSpec (G × G × G) := (G × G × G) →ₒ Bool

/-- Gap-DH adversary: receives `(g, a•g, b•g)` plus a DDH oracle, outputs candidate `ab•g`. -/
abbrev GapDhAdversary (G : Type) :=
  G → G → G → OracleComp (unifSpec + ddhOracleSpec G) G

/-- Idealized DDH oracle backed by the discrete-log bijection. -/
noncomputable def ddhOracleImpl {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (g : G) (hg : Function.Bijective (· • g : F → G)) :
    QueryImpl (unifSpec + ddhOracleSpec G) ProbComp
  | .inl n => liftM (OracleSpec.query (spec := unifSpec) n)
  | .inr p =>
      pure (decide ((Function.surjInv hg.2 p.1 * Function.surjInv hg.2 p.2.1) • g = p.2.2))

/-- VCV-io Gap-DH experiment. -/
noncomputable def gapDhExperiment {F G : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : Function.Bijective (· • g : F → G))
    (adv : GapDhAdversary G) : ProbComp Bool := do
  let a ← $ᵗ F
  let b ← $ᵗ F
  let Q ← simulateQ (ddhOracleImpl g hg) (adv g (a • g) (b • g))
  return decide (Q = (a * b) • g)

/-- Self-contained lift from `ProbComp` into `OracleComp (unifSpec + ddhOracleSpec G)`. -/
def liftToDDH {G α : Type} (m : ProbComp α) : OracleComp (unifSpec + ddhOracleSpec G) α :=
  simulateQ (fun n => liftM ((unifSpec + ddhOracleSpec G).query (.inl n))) m

theorem simulateQ_ddhOracleImpl_liftToDDH {F G α : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (g : G) (hg : Function.Bijective (· • g : F → G)) (m : ProbComp α) :
    simulateQ (ddhOracleImpl g hg) (liftToDDH m) = m := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [liftToDDH]
  | query_bind n k ih =>
    rw [liftToDDH, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    simp only [ddhOracleImpl]
    congr 1; funext x; exact ih x

/-- Scan a list of candidate group elements using the DDH oracle, returning the first DH match. -/
def scanLogDDH {G : Type} [Zero G] (A B : G) : List G → OracleComp (unifSpec + ddhOracleSpec G) G
  | [] => pure 0
  | q :: qs => do
    let ok : Bool ← liftM ((unifSpec + ddhOracleSpec G).query (.inr (A, B, q)))
    if ok then pure q else scanLogDDH A B qs

theorem simulateQ_scanLogDDH {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (g : G) (hg : Function.Bijective (· • g : F → G))
    (a b : F) (qs : List G) :
    simulateQ (ddhOracleImpl g hg) (scanLogDDH (a • g) (b • g) qs) =
      pure (if (a * b) • g ∈ qs then (a * b) • g else 0) := by
  have hdA : Function.surjInv hg.2 (a • g) = a := hg.1 (Function.surjInv_eq hg.2 (a • g))
  have hdB : Function.surjInv hg.2 (b • g) = b := hg.1 (Function.surjInv_eq hg.2 (b • g))
  induction qs with
  | nil => simp [scanLogDDH]
  | cons q qs ih =>
    rw [scanLogDDH, simulateQ_bind, simulateQ_spec_query]
    simp only [ddhOracleImpl, hdA, hdB, pure_bind]
    by_cases hq : (a * b) • g = q
    · subst hq; simp
    · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, false_or]

/-- **Explicit Gap-DH Reduction (`stealthToGapDhRed`):**
    Embeds the Gap-DH challenge `(A, B)` as `(S_bit, R_eph)`, runs `adv` against `listROImpl`,
    and scans the logged RO queries using the DDH oracle. -/
noncomputable def stealthToGapDhRed {F G : Type} [Field F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (adv : TwoAddrStealthAdv F G) : GapDhAdversary G := fun g A B => do
  let z ← liftToDDH (do
    let sOther ← $ᵗ F; let b₀ ← $ᵗ F; let b₁ ← $ᵗ F
    let bit ← $ᵗ Bool; let t ← $ᵗ F
    let S₀ := if bit then sOther • g else A
    let S₁ := if bit then A else sOther • g
    let P := (if bit then b₁ else b₀) • g + t • g
    (simulateQ listROImpl (adv g S₀ (b₀ • g) S₁ (b₁ • g) B P)).run [])
  scanLogDDH A B (z.2.map Prod.fst)

/-- Reusable distributional symmetry lemma swapping `(sBit, sOther)` with `(s₀, s₁)`
    conditioned on `bit : Bool`. -/
theorem evalDist_twoAddr_symm {F G α : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] [MeasurableSpace α]
    (g : G) (f : G → G → G → G → G → G → G → F → ProbComp α) :
    𝒟[do let sBit ← $ᵗ F; let r ← $ᵗ F; let sOther ← $ᵗ F
         let b₀ ← $ᵗ F; let b₁ ← $ᵗ F; let bit ← $ᵗ Bool; let t ← $ᵗ F
         let S₀ := if bit then sOther • g else sBit • g
         let S₁ := if bit then sBit • g else sOther • g
         let P := (if bit then b₁ else b₀) • g + t • g
         f g S₀ (b₀ • g) S₁ (b₁ • g) (r • g) P (r * sBit)] =
    𝒟[do let s₀ ← $ᵗ F; let b₀ ← $ᵗ F; let s₁ ← $ᵗ F; let b₁ ← $ᵗ F
         let bit ← $ᵗ Bool; let r ← $ᵗ F; let t ← $ᵗ F
         let sBit := if bit then s₁ else s₀
         let P := (if bit then b₁ else b₀) • g + t • g
         f g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P (r * sBit)] := by
  have moveBitL :
      𝒟[do let sBit ← $ᵗ F; let r ← $ᵗ F; let sOther ← $ᵗ F
           let b₀ ← $ᵗ F; let b₁ ← $ᵗ F; let bit ← $ᵗ Bool; let t ← $ᵗ F
           let S₀ := if bit then sOther • g else sBit • g
           let S₁ := if bit then sBit • g else sOther • g
           let P := (if bit then b₁ else b₀) • g + t • g
           f g S₀ (b₀ • g) S₁ (b₁ • g) (r • g) P (r * sBit)] =
      𝒟[do let bit ← $ᵗ Bool; let sBit ← $ᵗ F; let r ← $ᵗ F; let sOther ← $ᵗ F
           let b₀ ← $ᵗ F; let b₁ ← $ᵗ F; let t ← $ᵗ F
           let S₀ := if bit then sOther • g else sBit • g
           let S₁ := if bit then sBit • g else sOther • g
           let P := (if bit then b₁ else b₀) • g + t • g
           f g S₀ (b₀ • g) S₁ (b₁ • g) (r • g) P (r * sBit)] := by
    refine (evalDist_bind_congr_of_support _ _ _ fun sBit _ =>
      evalDist_bind_congr_of_support _ _ _ fun r _ =>
        evalDist_bind_congr_of_support _ _ _ fun sOther _ =>
          evalDist_bind_congr_of_support _ _ _ fun b₀ _ =>
            OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun sBit _ =>
      evalDist_bind_congr_of_support _ _ _ fun r _ =>
        evalDist_bind_congr_of_support _ _ _ fun sOther _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun sBit _ =>
      evalDist_bind_congr_of_support _ _ _ fun r _ =>
        OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun sBit _ =>
      OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  have moveBitR :
      𝒟[do let s₀ ← $ᵗ F; let b₀ ← $ᵗ F; let s₁ ← $ᵗ F; let b₁ ← $ᵗ F
           let bit ← $ᵗ Bool; let r ← $ᵗ F; let t ← $ᵗ F
           let sBit := if bit then s₁ else s₀
           let P := (if bit then b₁ else b₀) • g + t • g
           f g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P (r * sBit)] =
      𝒟[do let bit ← $ᵗ Bool; let s₀ ← $ᵗ F; let b₀ ← $ᵗ F; let s₁ ← $ᵗ F; let b₁ ← $ᵗ F
           let r ← $ᵗ F; let t ← $ᵗ F
           let sBit := if bit then s₁ else s₀
           let P := (if bit then b₁ else b₀) • g + t • g
           f g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P (r * sBit)] := by
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      evalDist_bind_congr_of_support _ _ _ fun b₀ _ =>
        evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      evalDist_bind_congr_of_support _ _ _ fun b₀ _ =>
        OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  rw [moveBitL, moveBitR]
  refine evalDist_bind_congr_of_support _ _ _ fun bit _ => ?_
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
        OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      evalDist_bind_congr_of_support _ _ _ fun b₀ _ =>
        evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _).trans rfl
  · simp only [↓reduceIte]
    refine (evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
      OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
        OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine (evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      evalDist_bind_congr_of_support _ _ _ fun b₀ _ =>
        evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _).trans rfl

/-- **Theorem 3 (`stealthTwoAddr_rom_le_gapdh` — Genuine Zero-Loss Gap-DH Bound):** -/
theorem stealthTwoAddr_rom_le_gapdh {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : Function.Bijective (· • g : F → G))
    (adv : TwoAddrStealthAdv F G) :
    ENNReal.absDiff (Pr{let ok ← twoAddrStealthRealGame g adv}[ok = true]) (2 : ℝ≥0∞)⁻¹ ≤
      Pr{let ok ← gapDhExperiment g hg (stealthToGapDhRed adv)}[ok = true] := by
  refine (stealthTwoAddr_real_sub_ideal_le_bad g adv).trans ?_
  have hSymm := evalDist_twoAddr_symm (F := F) (G := G) (α := Bool) g
    (fun g' S₀ B₀ S₁ B₁ R P target => do
      let z ← (simulateQ listROImpl (adv g' S₀ B₀ S₁ B₁ R P)).run []
      return decide (target • g ∈ z.2.map Prod.fst))
  let badSym : ProbComp Bool := do
    let sBit ← $ᵗ F; let r ← $ᵗ F; let sOther ← $ᵗ F
    let b₀ ← $ᵗ F; let b₁ ← $ᵗ F; let bit ← $ᵗ Bool; let t ← $ᵗ F
    let S₀ := if bit then sOther • g else sBit • g
    let S₁ := if bit then sBit • g else sOther • g
    let P := (if bit then b₁ else b₀) • g + t • g
    let z ← (simulateQ listROImpl (adv g S₀ (b₀ • g) S₁ (b₁ • g) (r • g) P)).run []
    return decide ((r * sBit) • g ∈ z.2.map Prod.fst)
  have hBadEq :
      Pr{let bad ← twoAddrStealthIdealBadEvent g adv}[bad = true] =
      Pr{let bad ← badSym}[bad = true] := by
    rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
    exact congrArg (fun μ : Measure Bool => μ {true}) hSymm.symm
  have hGapEq :
      gapDhExperiment g hg (stealthToGapDhRed adv) = do
        let sBit ← $ᵗ F; let r ← $ᵗ F; let sOther ← $ᵗ F
        let b₀ ← $ᵗ F; let b₁ ← $ᵗ F; let bit ← $ᵗ Bool; let t ← $ᵗ F
        let S₀ := if bit then sOther • g else sBit • g
        let S₁ := if bit then sBit • g else sOther • g
        let P := (if bit then b₁ else b₀) • g + t • g
        let z ← (simulateQ listROImpl (adv g S₀ (b₀ • g) S₁ (b₁ • g) (r • g) P)).run []
        let Q := if (r * sBit) • g ∈ z.2.map Prod.fst then (r * sBit) • g else 0
        return decide (Q = (r * sBit) • g) := by
    simp only [gapDhExperiment, stealthToGapDhRed, simulateQ_bind,
      simulateQ_ddhOracleImpl_liftToDDH, bind_assoc]
    refine congrArg (fun f => ($ᵗ F) >>= f) (funext fun sBit =>
      congrArg (fun f => ($ᵗ F) >>= f) (funext fun r => ?_))
    simp only [simulateQ_scanLogDDH, pure_bind, mul_comm sBit r]
  rw [hBadEq, hGapEq]
  dsimp only [badSym]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun sBit =>
    prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r =>
      prEvent_bind_mono_of_forall_le _ _ _ _ _ fun sOther =>
        prEvent_bind_mono_of_forall_le _ _ _ _ _ fun b₀ =>
          prEvent_bind_mono_of_forall_le _ _ _ _ _ fun b₁ =>
            prEvent_bind_mono_of_forall_le _ _ _ _ _ fun bit =>
              prEvent_bind_mono_of_forall_le _ _ _ _ _ fun t =>
                prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z => ?_
  simp only [prEvent_norm, decide_eq_true_eq]
  by_cases hm : (r * sBit) • g ∈ z.2.map Prod.fst
  · simp [hm]
  · simp [hm]

/-- `listROImpl` appends at most one entry per RO query. -/
theorem listROImpl_log_length_le {F G α : Type} [DecidableEq G] [SampleableType F]
    (oa : OracleComp (unifSpec + (G →ₒ F)) α) {qH : ℕ}
    (hq : oa.IsQueryBoundP (fun op => isROQuery (F := F) (G := G) op = true) qH)
    (log : List (G × F)) (z : α × List (G × F))
    (hz : z ∈ support ((simulateQ listROImpl oa).run log)) :
    z.2.length ≤ log.length + qH := by
  induction oa using OracleComp.inductionOn generalizing log qH with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    simp [hz]
  | query_bind op k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hCan, hCont⟩ := hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    cases op with
    | inl n =>
      have hLen : w.2.length = log.length := by
        simp only [listROImpl, StateT.run, support_map, Set.mem_image] at hw
        obtain ⟨_, _, rfl⟩ := hw; rfl
      have hq' := hCont w.1
      simp only [isROQuery, Bool.false_eq_true, ↓reduceIte] at hq'
      have hNext := ih w.1 hq' w.2 hz
      omega
    | inr q =>
      have hPos : 0 < qH := hCan.resolve_left (by simp [isROQuery])
      have hLen : w.2.length ≤ log.length + 1 := by
        cases hL : listLookup q log with
        | some y =>
          simp only [listROImpl, StateT.run, hL, mem_support_pure_iff] at hw
          rw [hw]; exact Nat.le_succ _
        | none =>
          simp only [listROImpl, StateT.run, hL, support_map, Set.mem_image] at hw
          obtain ⟨y, _, rfl⟩ := hw; simp
      have hq' := hCont w.1
      simp only [isROQuery, ↓reduceIte] at hq'
      have hNext := ih w.1 hq' w.2 hz
      omega

/-- **Explicit Pure-CDH Reduction (`stealthToCdhRed`):**
    Embeds the CDH challenge `(A, B)` as `(S_bit, R_eph)`, runs `adv` against `listROImpl`,
    and guesses a uniform query index `i ← Fin qH` from the logged RO queries. -/
noncomputable def stealthToCdhRed {F G : Type} [Field F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (qH : ℕ) (hqH : 0 < qH) (adv : TwoAddrStealthAdv F G) : CDHAdversary F G :=
  letI : NeZero qH := ⟨hqH.ne'⟩
  fun g A B => do
    let sOther ← $ᵗ F; let b₀ ← $ᵗ F; let b₁ ← $ᵗ F
    let bit ← $ᵗ Bool; let t ← $ᵗ F
    let S₀ := if bit then sOther • g else A
    let S₁ := if bit then A else sOther • g
    let P := (if bit then b₁ else b₀) • g + t • g
    let z ← (simulateQ listROImpl (adv g S₀ (b₀ • g) S₁ (b₁ • g) B P)).run []
    let idx ← $ᵗ (Fin qH)
    return (z.2.map Prod.fst).getD idx.val 0

/-- **Theorem 4 (`stealthTwoAddr_rom_le_cdh` — Genuine Pure-CDH Bound with `q_H` Loss):** -/
theorem stealthTwoAddr_rom_le_cdh {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (qH : ℕ) (hqH : 0 < qH) (adv : TwoAddrStealthAdv F G)
    (hQ : ∀ g' S₀ B₀ S₁ B₁ R P,
      (adv g' S₀ B₀ S₁ B₁ R P).IsQueryBoundP (fun op => isROQuery (F := F) (G := G) op = true) qH) :
    ENNReal.absDiff (Pr{let ok ← twoAddrStealthRealGame g adv}[ok = true]) (2 : ℝ≥0∞)⁻¹ ≤
      (qH : ℝ≥0∞) * Pr{let ok ← cdhExperiment g (stealthToCdhRed qH hqH adv)}[ok = true] := by
  have : NeZero qH := ⟨hqH.ne'⟩
  let : MeasurableSpace F := ⊤
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Fin qH) := ⊤
  let : MeasurableSpace (Bool × List (G × F)) := ⊤
  refine (stealthTwoAddr_real_sub_ideal_le_bad g adv).trans ?_
  have hQPos : (qH : ℝ≥0∞) ≠ 0 := by exact_mod_cast hqH.ne'
  have hQTop : (qH : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hGuess : ∀ (qs : List G) (target : G), qs.length ≤ qH →
      (if target ∈ qs then (1 : ℝ≥0∞) else 0) ≤
        (qH : ℝ≥0∞) * Pr{let idx ← $ᵗ (Fin qH)}[qs.getD idx.val 0 = target] := by
    intro qs target hLen
    by_cases hm : target ∈ qs
    · rw [ite_eq_left hm]
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hm
      have hLt : i < qH := lt_of_lt_of_le hi hLen
      have hLe : (qH : ℝ≥0∞)⁻¹ ≤ Pr{let idx ← $ᵗ (Fin qH)}[qs.getD idx.val 0 = target] := by
        have hSingle : Pr{let idx ← $ᵗ (Fin qH)}[idx = ⟨i, hLt⟩] = (qH : ℝ≥0∞)⁻¹ := by
          simpa [Fintype.card_fin] using
            SampleableType.prEvent_uniformSample_eq_singleton (⟨i, hLt⟩ : Fin qH)
        rw [← hSingle]
        refine prEvent_mono _ _ _ fun idx hIdx => ?_
        subst hIdx
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hEq]
      calc (1 : ℝ≥0∞) = (qH : ℝ≥0∞) * (qH : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel hQPos hQTop).symm
        _ ≤ (qH : ℝ≥0∞) * Pr{let idx ← $ᵗ (Fin qH)}[qs.getD idx.val 0 = target] :=
            mul_le_mul_of_nonneg_left hLe zero_le
    · rw [ite_eq_right hm]; exact zero_le
  have hSymm := evalDist_twoAddr_symm (F := F) (G := G) (α := Bool) g
    (fun g' S₀ B₀ S₁ B₁ R P target => do
      let z ← (simulateQ listROImpl (adv g' S₀ B₀ S₁ B₁ R P)).run []
      return decide (target • g ∈ z.2.map Prod.fst))
  let badSym : ProbComp Bool := do
    let sBit ← $ᵗ F; let r ← $ᵗ F; let sOther ← $ᵗ F
    let b₀ ← $ᵗ F; let b₁ ← $ᵗ F; let bit ← $ᵗ Bool; let t ← $ᵗ F
    let S₀ := if bit then sOther • g else sBit • g
    let S₁ := if bit then sBit • g else sOther • g
    let P := (if bit then b₁ else b₀) • g + t • g
    let z ← (simulateQ listROImpl (adv g S₀ (b₀ • g) S₁ (b₁ • g) (r • g) P)).run []
    return decide ((r * sBit) • g ∈ z.2.map Prod.fst)
  have hBadEq :
      Pr{let bad ← twoAddrStealthIdealBadEvent g adv}[bad = true] =
      Pr{let bad ← badSym}[bad = true] := by
    rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
    exact congrArg (fun μ : Measure Bool => μ {true}) hSymm.symm
  rw [hBadEq]
  dsimp only [badSym]
  simp only [cdhExperiment, stealthToCdhRed, bind_assoc, pure_bind]
  have hStep : ∀ (m : ProbComp (Bool × List (G × F))) (target : G)
      (hLen : ∀ z ∈ support m, z.2.length ≤ qH),
      (∫⁻ z, Pr{let ok ← (pure (decide (target ∈ z.2.map Prod.fst)) : ProbComp Bool)}[ok = true]
          ∂𝒟[m]) ≤
        (qH : ℝ≥0∞) * (∫⁻ z, ∫⁻ idx,
          Pr{let ok ← (pure (decide ((z.2.map Prod.fst).getD idx.val 0 = target)) : ProbComp Bool)}[
            ok = true] ∂𝒟[$ᵗ (Fin qH)] ∂𝒟[m]) := by
    intro m target hLen
    rw [← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
    refine MeasureTheory.lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support m _ MeasurableSet.of_discrete fun z hz => ?_)
    have hL : (z.2.map Prod.fst).length ≤ qH := by simpa using hLen z hz
    have hR : (∫⁻ idx,
          Pr{let ok ← (pure (decide ((z.2.map Prod.fst).getD idx.val 0 = target)) : ProbComp Bool)}[
            ok = true] ∂𝒟[$ᵗ (Fin qH)]) =
        Pr{let idx ← $ᵗ (Fin qH)}[(z.2.map Prod.fst).getD idx.val 0 = target] := by
      rw [← prEvent_bind_eq_lintegral_of_discrete]
      simp [prEvent_norm]
    rw [hR]
    simpa [prEvent_norm] using hGuess (z.2.map Prod.fst) target hL
  have hPush : ∀ (f g' : F → F → F → F → F → Bool → F → ℝ≥0∞),
      (∀ sBit r sOther b₀ b₁ bit t,
        f sBit r sOther b₀ b₁ bit t ≤ (qH : ℝ≥0∞) * g' sBit r sOther b₀ b₁ bit t) →
      (∫⁻ sBit, ∫⁻ r, ∫⁻ sOther, ∫⁻ b₀, ∫⁻ b₁, ∫⁻ bit, ∫⁻ t, f sBit r sOther b₀ b₁ bit t
        ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ Bool] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F]) ≤
      (qH : ℝ≥0∞) * (∫⁻ sBit, ∫⁻ r, ∫⁻ sOther, ∫⁻ b₀, ∫⁻ b₁, ∫⁻ bit, ∫⁻ t,
        g' sBit r sOther b₀ b₁ bit t
        ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ Bool] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F]) := by
    intro f g' hfg
    simp_rw [← lintegral_const_mul _ Measurable.of_discrete]
    exact lintegral_mono fun sBit => lintegral_mono fun r => lintegral_mono fun sOther =>
      lintegral_mono fun b₀ => lintegral_mono fun b₁ => lintegral_mono fun bit =>
        lintegral_mono fun t => hfg sBit r sOther b₀ b₁ bit t
  simp only [prEvent_bind_eq_lintegral_of_discrete]
  refine hPush _ _ fun sBit r sOther b₀ b₁ bit t => ?_
  rw [mul_comm sBit r]
  refine hStep _ ((r * sBit) • g) fun z hz => ?_
  simpa using listROImpl_log_length_le _ (hQ _ _ _ _ _ _ _) [] z hz

/-! ### 5. Rust `PrimeScalar::random` 6-Scalar Bridge, DDH Query Bound & Concrete Curves -/

/-- Predicate identifying DDH oracle queries inside `unifSpec + ddhOracleSpec G`. -/
def isDDHQuery {G : Type} : (unifSpec + ddhOracleSpec G).Domain → Bool
  | .inr _ => true
  | .inl _ => false

theorem scanLogDDH_queryBound {G : Type} [Zero G] (A B : G) (qs : List G) :
    (scanLogDDH A B qs).IsQueryBoundP (fun op => isDDHQuery (G := G) op = true) qs.length := by
  induction qs with
  | nil =>
    exact isQueryBoundP_pure (p := fun op => isDDHQuery (G := G) op = true) _ _
  | cons q qs ih =>
    rw [scanLogDDH, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr (Nat.succ_pos _), fun ok => ?_⟩
    simp only [isDDHQuery, ↓reduceIte]
    cases ok
    · exact ih
    · exact isQueryBoundP_pure (p := fun op => isDDHQuery (G := G) op = true) _ _

theorem isQueryBoundP_liftToDDH {G α : Type} (m : ProbComp α) :
    (liftToDDH (G := G) m).IsQueryBoundP (fun op => isDDHQuery (G := G) op = true) 0 := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    exact isQueryBoundP_pure (p := fun op => isDDHQuery (G := G) op = true) _ _
  | query_bind n k ih =>
    have hSim : liftToDDH (G := G) (liftM (unifSpec.query n) >>= k) =
        liftM ((unifSpec + ddhOracleSpec G).query (Sum.inl n)) >>= fun x => liftToDDH (G := G) (k x) := by
      simp [liftToDDH, simulateQ_bind]
    rw [hSim, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [isDDHQuery]), fun x => ?_⟩
    rw [if_neg (by simp [isDDHQuery])]
    exact ih x

theorem mem_support_of_mem_support_liftToDDH {G α : Type} (m : ProbComp α) (z : α)
    (hz : z ∈ support (liftToDDH (G := G) m)) : z ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a => simpa [liftToDDH] using hz
  | query_bind n k ih =>
    rw [liftToDDH, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hkx⟩ := hz
    exact (mem_support_bind_iff _ _ _).mpr ⟨x, hx, ih x hkx⟩

/-- **DDH Query Bound for `stealthToGapDhRed`:** If `adv` makes at most `qH` RO queries,
    `stealthToGapDhRed adv g A B` makes at most `qH` DDH oracle queries. -/
theorem stealthToGapDhRed_ddhQueryBound {F G : Type} [Field F] [DecidableEq F]
    [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (qH : ℕ) (adv : TwoAddrStealthAdv F G)
    (hQ : ∀ g' S₀ B₀ S₁ B₁ R P,
      (adv g' S₀ B₀ S₁ B₁ R P).IsQueryBoundP (fun op => isROQuery (F := F) (G := G) op = true) qH)
    (g A B : G) :
    (stealthToGapDhRed adv g A B).IsQueryBoundP (fun op => isDDHQuery (G := G) op = true) qH := by
  unfold stealthToGapDhRed
  rw [← Nat.zero_add qH]
  refine isQueryBoundP_bind (isQueryBoundP_liftToDDH _) fun z hz => ?_
  have hSupp := mem_support_of_mem_support_liftToDDH _ z hz
  simp only [mem_support_bind_iff] at hSupp
  obtain ⟨sOther, _, b₀, _, b₁, _, bit, _, t, _, hzRun⟩ := hSupp
  have hLen : (z.2.map Prod.fst).length ≤ qH := by
    simpa using listROImpl_log_length_le _ (hQ _ _ _ _ _ _ _) [] z hzRun
  exact (scanLogDDH_queryBound A B (z.2.map Prod.fst)).mono hLen

/-- **Theorem 5 (`stealthTwoAddr_nonzero_rust_bridge`):**
    Combines the adaptive ROM Gap-DH bound with the exact `6 / |F|` nonzero-scalar
    rejection-sampling gap across ALL 6 scalars `(s₀, b₀, s₁, b₁, r, t)` drawn via
    Rust's `PrimeScalar::random` + `is_zero()` checks in `wallet_policy.rs`.
    (Note: additionally rejecting `P = O` adds at most `1 / |F|`.) -/
theorem stealthTwoAddr_nonzero_rust_bridge {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : Function.Bijective (· • g : F → G))
    (adv : TwoAddrStealthAdv F G) :
    ENNReal.absDiff (Pr{let ok ← twoAddrStealthNonzeroRealGame g adv}[ok = true]) (2 : ℝ≥0∞)⁻¹ ≤
      Pr{let ok ← gapDhExperiment g hg (stealthToGapDhRed adv)}[ok = true] +
        (6 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let runReal (s₀ b₀ s₁ b₁ r t : F) : ProbComp Bool := do
    let bit ← $ᵗ Bool
    let sBit := if bit then s₁ else s₀
    let P := (if bit then b₁ else b₀) • g + t • g
    let b' ← (simulateQ (realStealthRO ((r * sBit) • g) t)
      (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' ([], false)
    return (bit == b')
  let H (m0 m1 m2 m3 m4 m5 : ProbComp F) : ProbComp Bool := do
    let s₀ ← m0; let b₀ ← m1; let s₁ ← m2; let b₁ ← m3; let r ← m4; let t ← m5
    runReal s₀ b₀ s₁ b₁ r t
  have hSwapBit : ∀ (m0 m1 m2 m3 m4 m5 : ProbComp F),
      𝒟[do let s₀ ← m0; let b₀ ← m1; let s₁ ← m2; let b₁ ← m3
           let bit ← $ᵗ Bool; let r ← m4; let t ← m5
           let sBit := if bit then s₁ else s₀
           let P := (if bit then b₁ else b₀) • g + t • g
           let b' ← (simulateQ (realStealthRO ((r * sBit) • g) t)
             (adv g (s₀ • g) (b₀ • g) (s₁ • g) (b₁ • g) (r • g) P)).run' ([], false)
           return (bit == b')] =
      𝒟[H m0 m1 m2 m3 m4 m5] := by
    intro m0 m1 m2 m3 m4 m5
    refine evalDist_bind_congr_of_support _ _ _ fun s₀ _ =>
      evalDist_bind_congr_of_support _ _ _ fun b₀ _ =>
        evalDist_bind_congr_of_support _ _ _ fun s₁ _ =>
          evalDist_bind_congr_of_support _ _ _ fun b₁ _ => ?_
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine evalDist_bind_congr_of_support _ _ _ fun r _ =>
      OracleComp.evalDist_bind_bind_swap _ _ _
  have hGapAt : ∀ (D : F → ProbComp Bool),
      ENNReal.absDiff (Pr{let b ← (nonzeroUniform F) >>= D}[b = true])
        (Pr{let b ← ($ᵗ F) >>= D}[b = true]) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
    intro D; rw [ENNReal.absDiff_comm]; exact stealth_nonzero_sample_adv_le D
  let nz := nonzeroUniform F
  let un := ($ᵗ F)
  let p (a0 a1 a2 a3 a4 a5 : ProbComp F) : ℝ≥0∞ := Pr{let b ← H a0 a1 a2 a3 a4 a5}[b = true]
  have hD0 : ENNReal.absDiff (p nz nz nz nz nz nz) (p un nz nz nz nz nz) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ :=
    hGapAt (fun x0 => do let x1 ← nz; let x2 ← nz; let x3 ← nz; let x4 ← nz; let x5 ← nz; runReal x0 x1 x2 x3 x4 x5)
  have hPrEq : ∀ m : ProbComp Bool, Pr{let b ← m}[b = true] = 𝒟[m] {true} := by
    intro m
    let : MeasurableSpace Bool := ⊤
    have h := prEvent_eq_evalDist_of_discrete m (fun b : Bool => b = true)
    simpa [Set.ofPred_eq_eq_singleton] using h
  have hD1 : ENNReal.absDiff (p un nz nz nz nz nz) (p un un nz nz nz nz) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
    have hS : ∀ m : ProbComp F,
        p un m nz nz nz nz = Pr{let b ← m >>= fun x1 => do let x0 ← un; let x2 ← nz; let x3 ← nz; let x4 ← nz; let x5 ← nz; runReal x0 x1 x2 x3 x4 x5}[b = true] := by
      intro m; dsimp only [p]; rw [hPrEq, hPrEq]
      exact congrArg (fun μ : Measure Bool => μ {true}) (OracleComp.evalDist_bind_bind_swap _ _ _)
    rw [hS nz, hS un]; exact hGapAt _
  have hD2 : ENNReal.absDiff (p un un nz nz nz nz) (p un un un nz nz nz) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
    have hS : ∀ m : ProbComp F,
        p un un m nz nz nz = Pr{let b ← m >>= fun x2 => do let x0 ← un; let x1 ← un; let x3 ← nz; let x4 ← nz; let x5 ← nz; runReal x0 x1 x2 x3 x4 x5}[b = true] := by
      intro m; dsimp only [p]; rw [hPrEq, hPrEq]
      refine congrArg (fun μ : Measure Bool => μ {true}) ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        OracleComp.evalDist_bind_bind_swap _ _ _).trans (OracleComp.evalDist_bind_bind_swap _ _ _)
    rw [hS nz, hS un]; exact hGapAt _
  have hD3 : ENNReal.absDiff (p un un un nz nz nz) (p un un un un nz nz) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
    have hS : ∀ m : ProbComp F,
        p un un un m nz nz = Pr{let b ← m >>= fun x3 => do let x0 ← un; let x1 ← un; let x2 ← un; let x4 ← nz; let x5 ← nz; runReal x0 x1 x2 x3 x4 x5}[b = true] := by
      intro m; dsimp only [p]; rw [hPrEq, hPrEq]
      refine congrArg (fun μ : Measure Bool => μ {true}) ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        evalDist_bind_congr_of_support _ _ _ fun _ _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        OracleComp.evalDist_bind_bind_swap _ _ _).trans (OracleComp.evalDist_bind_bind_swap _ _ _)
    rw [hS nz, hS un]; exact hGapAt _
  have hD4 : ENNReal.absDiff (p un un un un nz nz) (p un un un un un nz) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
    have hS : ∀ m : ProbComp F,
        p un un un un m nz = Pr{let b ← m >>= fun x4 => do let x0 ← un; let x1 ← un; let x2 ← un; let x3 ← un; let x5 ← nz; runReal x0 x1 x2 x3 x4 x5}[b = true] := by
      intro m; dsimp only [p]; rw [hPrEq, hPrEq]
      refine congrArg (fun μ : Measure Bool => μ {true}) ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        evalDist_bind_congr_of_support _ _ _ fun _ _ =>
          evalDist_bind_congr_of_support _ _ _ fun _ _ =>
            OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        evalDist_bind_congr_of_support _ _ _ fun _ _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        OracleComp.evalDist_bind_bind_swap _ _ _).trans (OracleComp.evalDist_bind_bind_swap _ _ _)
    rw [hS nz, hS un]; exact hGapAt _
  have hD5 : ENNReal.absDiff (p un un un un un nz) (p un un un un un un) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
    have hS : ∀ m : ProbComp F,
        p un un un un un m = Pr{let b ← m >>= fun x5 => do let x0 ← un; let x1 ← un; let x2 ← un; let x3 ← un; let x4 ← un; runReal x0 x1 x2 x3 x4 x5}[b = true] := by
      intro m; dsimp only [p]; rw [hPrEq, hPrEq]
      refine congrArg (fun μ : Measure Bool => μ {true}) ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        evalDist_bind_congr_of_support _ _ _ fun _ _ =>
          evalDist_bind_congr_of_support _ _ _ fun _ _ =>
            evalDist_bind_congr_of_support _ _ _ fun _ _ =>
              OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        evalDist_bind_congr_of_support _ _ _ fun _ _ =>
          evalDist_bind_congr_of_support _ _ _ fun _ _ =>
            OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        evalDist_bind_congr_of_support _ _ _ fun _ _ =>
          OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine (evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        OracleComp.evalDist_bind_bind_swap _ _ _).trans (OracleComp.evalDist_bind_bind_swap _ _ _)
    rw [hS nz, hS un]; exact hGapAt _
  have h6 : ENNReal.absDiff (p nz nz nz nz nz nz) (p un un un un un un) ≤
      (6 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    calc ENNReal.absDiff (p nz nz nz nz nz nz) (p un un un un un un)
        ≤ ENNReal.absDiff (p nz nz nz nz nz nz) (p un nz nz nz nz nz) +
          ENNReal.absDiff (p un nz nz nz nz nz) (p un un un un un un) :=
          ENNReal.absDiff_triangle _ _ _
      _ ≤ _ + (ENNReal.absDiff (p un nz nz nz nz nz) (p un un nz nz nz nz) +
          ENNReal.absDiff (p un un nz nz nz nz) (p un un un un un un)) :=
          add_le_add le_rfl (ENNReal.absDiff_triangle _ _ _)
      _ ≤ _ + (_ + (ENNReal.absDiff (p un un nz nz nz nz) (p un un un nz nz nz) +
          ENNReal.absDiff (p un un un nz nz nz) (p un un un un un un))) :=
          add_le_add le_rfl (add_le_add le_rfl (ENNReal.absDiff_triangle _ _ _))
      _ ≤ _ + (_ + (_ + (ENNReal.absDiff (p un un un nz nz nz) (p un un un un nz nz) +
          ENNReal.absDiff (p un un un un nz nz) (p un un un un un un)))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (ENNReal.absDiff_triangle _ _ _)))
      _ ≤ _ + (_ + (_ + (_ + (ENNReal.absDiff (p un un un un nz nz) (p un un un un un nz) +
          ENNReal.absDiff (p un un un un un nz) (p un un un un un un))))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
            (add_le_add le_rfl (ENNReal.absDiff_triangle _ _ _))))
      _ ≤ (Fintype.card F : ℝ≥0∞)⁻¹ + ((Fintype.card F : ℝ≥0∞)⁻¹ + ((Fintype.card F : ℝ≥0∞)⁻¹ +
          ((Fintype.card F : ℝ≥0∞)⁻¹ + ((Fintype.card F : ℝ≥0∞)⁻¹ + (Fintype.card F : ℝ≥0∞)⁻¹)))) :=
          add_le_add hD0 (add_le_add hD1 (add_le_add hD2 (add_le_add hD3 (add_le_add hD4 hD5))))
      _ = (6 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by ring
  have hNzEq : Pr{let ok ← twoAddrStealthNonzeroRealGame g adv}[ok = true] = p nz nz nz nz nz nz := by
    dsimp only [p]; rw [hPrEq, hPrEq]
    exact congrArg (fun μ : Measure Bool => μ {true}) (hSwapBit _ _ _ _ _ _)
  have hUnEq : Pr{let ok ← twoAddrStealthRealGame g adv}[ok = true] = p un un un un un un := by
    dsimp only [p]; rw [hPrEq, hPrEq]
    exact congrArg (fun μ : Measure Bool => μ {true}) (hSwapBit _ _ _ _ _ _)
  calc ENNReal.absDiff (Pr{let ok ← twoAddrStealthNonzeroRealGame g adv}[ok = true]) (2 : ℝ≥0∞)⁻¹
      ≤ ENNReal.absDiff (Pr{let ok ← twoAddrStealthNonzeroRealGame g adv}[ok = true])
          (Pr{let ok ← twoAddrStealthRealGame g adv}[ok = true]) +
        ENNReal.absDiff (Pr{let ok ← twoAddrStealthRealGame g adv}[ok = true]) (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.absDiff_triangle _ _ _
    _ ≤ (6 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ +
        Pr{let ok ← gapDhExperiment g hg (stealthToGapDhRed adv)}[ok = true] := by
        refine add_le_add ?_ (stealthTwoAddr_rom_le_gapdh g hg adv)
        rw [hNzEq, hUnEq]; exact h6
    _ = Pr{let ok ← gapDhExperiment g hg (stealthToGapDhRed adv)}[ok = true] +
        (6 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := add_comm _ _

/-- Concrete `secp256k1` (`ZMod SECP_N`) two-address stealth ROM unlinkability ≤ Gap-DH + `6 / SECP_N`. -/
theorem secp256k1_stealthTwoAddr_nonzero_le_gapdh
    {G : Type} [AddCommGroup G] [Module (ZMod ArkPrivacy.SECP_N) G] [DecidableEq G]
    (g : G) (hg : Function.Bijective (· • g : ZMod ArkPrivacy.SECP_N → G))
    (adv : TwoAddrStealthAdv (ZMod ArkPrivacy.SECP_N) G) :
    ENNReal.absDiff (Pr{let ok ← twoAddrStealthNonzeroRealGame g adv}[ok = true]) (2 : ℝ≥0∞)⁻¹ ≤
      Pr{let ok ← gapDhExperiment g hg (stealthToGapDhRed adv)}[ok = true] +
        (6 : ℝ≥0∞) * (ArkPrivacy.SECP_N : ℝ≥0∞)⁻¹ := by
  simpa [ZMod.card] using stealthTwoAddr_nonzero_rust_bridge g hg adv

/-- Concrete NIST `P-521` (`ZMod P521_N`) two-address stealth ROM unlinkability ≤ Gap-DH + `6 / P521_N`. -/
theorem p521_stealthTwoAddr_nonzero_le_gapdh
    {G : Type} [AddCommGroup G] [Module (ZMod ArkPrivacy.P521_N) G] [DecidableEq G]
    (g : G) (hg : Function.Bijective (· • g : ZMod ArkPrivacy.P521_N → G))
    (adv : TwoAddrStealthAdv (ZMod ArkPrivacy.P521_N) G) :
    ENNReal.absDiff (Pr{let ok ← twoAddrStealthNonzeroRealGame g adv}[ok = true]) (2 : ℝ≥0∞)⁻¹ ≤
      Pr{let ok ← gapDhExperiment g hg (stealthToGapDhRed adv)}[ok = true] +
        (6 : ℝ≥0∞) * (ArkPrivacy.P521_N : ℝ≥0∞)⁻¹ := by
  simpa [ZMod.card] using stealthTwoAddr_nonzero_rust_bridge g hg adv

end BarkShieldVcv.AdaptiveStealthGapDh
