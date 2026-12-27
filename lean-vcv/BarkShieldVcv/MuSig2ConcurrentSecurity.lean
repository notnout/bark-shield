import Mathlib.Data.Fintype.BigOperators
import VCVio.Foundations
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman
import VCVio.Schemes.Schnorr.SigmaProtocol
import VCVio.CryptoFoundations.FiatShamir.Sigma.KnowledgeExtraction
import BarkShieldVcv.AdaptiveSchnorrAndAdaptor

/-!
  BarkShieldVcv.MuSig2ConcurrentSecurity
  ======================================
  Partial VCV-io formalization of BIP-327 tweaked 2-nonce MuSig2 algebra, rogue-key
  weight non-cancellation, single-session adaptor completion ≤ DLog, and fixed-key
  aggregated Schnorr Fiat–Shamir extraction.

  **Honest scope boundary (`O_MUSIG` remains OPEN):**
  - Interactive concurrent multi-session 2-nonce MuSig2 EUF-CMA reduction to OMDL
    (Nick–Ruffing–Seurin CRYPTO 2021) is **NOT** proved here.
  - `musig2_forked_linear_dlog_algebra` proves deterministic field extraction from a
    *pre-given* forked transcript and linear session responses (it does not bound
    oracle queries in an interactive game).
  - Full-point `secp256k1` theorems abstract BIP-340 x-only parity signs on Bitcoin L1
    (exact for parity-free P-521 packed66).

  Key theorems:
  1. `musig2_tweaked_adaptor_complete` & `musig2_tweaked_adaptor_extract`
  2. `musig2_tweaked_adaptor_complete_le_dlog` (single-shot static-`b` non-ROM full-point model)
  3. `musig2_rogue_key_collapse_prob`, `musig2_bip327_second_distinct_collapse_prob`,
     & `musig2_rogue_key_sum_bound`
  4. `musig2_forked_linear_dlog_algebra` (deterministic linear algebra from a given fork)
  5. `musig2_aggregated_fs_extraction_bound` (fixed-key Schnorr FS extraction at aggregate `Q`)
     plus concrete `ZMod SECP_N` and `ZMod P521_N` corollaries.
-/

namespace BarkShieldVcv.MuSig2ConcurrentSecurity

open OracleComp OracleSpec DiffieHellman
open scoped ENNReal BigOperators

/-! ### 1. BIP-327 KeyAgg + Taproot Tweak + 2-Nonce MuSig2 Adaptor -/

section MuSig2Algebra

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- BIP-327 tweaked aggregate key `Q = ∑ j, a j • pk j + tTap • g`. -/
def tweakedKeyAgg {m : ℕ} (g : G) (a : Fin m → F) (pk : Fin m → G) (tTap : F) : G :=
  (∑ j : Fin m, a j • pk j) + tTap • g

/-- Combined 2-nonce commitment `R = R₁ + b • R₂`. -/
def nonceComb (b : F) (R₁ R₂ : G) : G := R₁ + b • R₂

/-- **1. Tweaked 2-Nonce MuSig2 Adaptor Completeness:**
    Each signer `j` contributes `s_j = r_{1,j} + b * r_{2,j} + c * a_j * sk_j`, and the
    coordinator adds `c * tTap`; the summed pre-signature verifies against `(R, Q)`. -/
theorem musig2_tweaked_adaptor_complete {m : ℕ}
    (g : G) (a sk r₁ r₂ : Fin m → F) (b c tTap : F) :
    let pk := fun j => sk j • g
    let Q := tweakedKeyAgg g a pk tTap
    let R₁ := ∑ j : Fin m, r₁ j • g
    let R₂ := ∑ j : Fin m, r₂ j • g
    let R := nonceComb b R₁ R₂
    let sTilde := (∑ j : Fin m, (r₁ j + b * r₂ j + c * a j * sk j)) + c * tTap
    sTilde • g = R + c • Q := by
  intro pk Q R₁ R₂ R sTilde
  simp only [sTilde, R, nonceComb, R₁, R₂, Q, tweakedKeyAgg, pk,
    add_smul, mul_smul, Finset.sum_smul, Finset.smul_sum, Finset.sum_add_distrib, smul_add]
  abel

/-- **2. Tweaked 2-Nonce MuSig2 Adaptor Witness Extraction:**
    From a valid pre-signature `sTilde • g = R + c • Q` and completed signature
    `s • g = (R + T) + c • Q`, `(s - sTilde) • g = T`. -/
theorem musig2_tweaked_adaptor_extract
    (g Q R T : G) (c sTilde s : F)
    (hPre : sTilde • g = R + c • Q)
    (hComp : s • g = (R + T) + c • Q) :
    (s - sTilde) • g = T :=
  BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_extract_exact g Q R T c sTilde s hPre hComp

end MuSig2Algebra

/-- **3. Single-Shot, Static-`b`, Non-ROM Adaptor Completion ≤ DLog (Full-Point Model):**
    Any adversary completing a single tweaked 2-nonce adaptor pre-signature with fixed
    binding coefficient `b` and deterministic challenge `chal` (no signing oracle, abstracting
    BIP-340 x-only parity on L1) solves `DiffieHellman.dlogExperiment g` with at least the
    same probability. -/
theorem musig2_tweaked_adaptor_complete_le_dlog
    {F G : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : Function.Injective (· • g : F → G))
    (tTap b : F) (chal : G → G → F)
    (adv : G → G → G → G → F → F → ProbComp F) :
    let exp := do
      let t ← $ᵗ F
      let d ← $ᵗ F
      let k₁ ← $ᵗ F
      let k₂ ← $ᵗ F
      let T := t • g
      let Q := d • g + tTap • g
      let R := k₁ • g + b • (k₂ • g)
      let c := chal (R + T) Q
      let sTilde := k₁ + b * k₂ + c * (d + tTap)
      let s ← adv g T Q R c sTilde
      return decide (s • g = (R + T) + c • Q)
    let red : DLogAdversary F G := fun g T => do
      let d ← $ᵗ F
      let k₁ ← $ᵗ F
      let k₂ ← $ᵗ F
      let Q := d • g + tTap • g
      let R := k₁ • g + b • (k₂ • g)
      let c := chal (R + T) Q
      let sTilde := k₁ + b * k₂ + c * (d + tTap)
      let s ← adv g T Q R c sTilde
      return (s - sTilde)
    Pr{let ok ← exp}[ok = true] ≤ Pr{let ok ← dlogExperiment g red}[ok = true] := by
  intro exp red
  let base : ProbComp (F × F × F × F × F) := do
    let t ← $ᵗ F
    let d ← $ᵗ F
    let k₁ ← $ᵗ F
    let k₂ ← $ᵗ F
    let Q := d • g + tTap • g
    let R := k₁ • g + b • (k₂ • g)
    let c := chal (R + t • g) Q
    let sTilde := k₁ + b * k₂ + c * (d + tTap)
    let s ← adv g (t • g) Q R c sTilde
    return (t, d, k₁, k₂, s)
  have hExp : exp = (fun z : F × F × F × F × F =>
      let Q := z.2.1 • g + tTap • g
      let R := z.2.2.1 • g + b • (z.2.2.2.1 • g)
      let c := chal (R + z.1 • g) Q
      decide (z.2.2.2.2 • g = (R + z.1 • g) + c • Q)) <$> base := by
    simp [exp, base, map_eq_bind_pure_comp]
  have hRed : dlogExperiment g red = (fun z : F × F × F × F × F =>
      let Q := z.2.1 • g + tTap • g
      let R := z.2.2.1 • g + b • (z.2.2.2.1 • g)
      let c := chal (R + z.1 • g) Q
      let sTilde := z.2.2.1 + b * z.2.2.2.1 + c * (z.2.1 + tTap)
      decide (z.2.2.2.2 - sTilde = z.1)) <$> base := by
    simp [dlogExperiment, red, base, map_eq_bind_pure_comp]
  rw [hExp, hRed, prEvent_map, prEvent_map]
  refine prEvent_mono base _ _ ?_
  rintro ⟨t, d, k₁, k₂, s⟩ hWin
  simp only [decide_eq_true_eq] at hWin ⊢
  apply hg
  have hPre : (k₁ + b * k₂ + chal ((k₁ • g + b • (k₂ • g)) + t • g) (d • g + tTap • g) *
      (d + tTap)) • g =
      (k₁ • g + b • (k₂ • g)) +
        chal ((k₁ • g + b • (k₂ • g)) + t • g) (d • g + tTap • g) • (d • g + tTap • g) := by
    rw [add_smul, add_smul, mul_smul, mul_smul, add_smul]
  exact musig2_tweaked_adaptor_extract g _ _ _ _ _ s hPre hWin

/-! ### 3. Rogue-Key Weight Non-Cancellation (`1 / |F|` Exact) -/

/-- **4. Exact KeyAgg Rogue-Key Non-Cancellation Probability:**
    Given algebraic rogue co-signer coefficients `α : Fin (m + 1) → F` with `α 0 = 1`,
    uniformly sampling KeyAgg weights `a : Fin (m + 1) → F` yields cancellation
    `∑ j, a j * α j = 0` with exact probability `1 / |F|`. -/
theorem musig2_rogue_key_collapse_prob
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    {m : ℕ} (α : Fin (m + 1) → F) (hα0 : α 0 = 1) :
    let : SampleableType (Fin (m + 1) → F) := SampleableType.ofFintype (Fin (m + 1) → F)
    Pr{let a ← $ᵗ (Fin (m + 1) → F)}[(∑ j : Fin (m + 1), a j * α j) = 0] =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let : SampleableType (Fin (m + 1) → F) := SampleableType.ofFintype (Fin (m + 1) → F)
  let e : (Fin m → F) × F ≃ (Fin (m + 1) → F) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (m + 1) => F))
  have hCard : (Fintype.card (Fin (m + 1) → F) : ℝ≥0∞) =
      (Fintype.card F : ℝ≥0∞) * (Fintype.card (Fin m → F) : ℝ≥0∞) := by
    have h := Fintype.card_congr e
    rw [Fintype.card_prod, mul_comm] at h
    exact_mod_cast h.symm
  have hCardRestNe0 : (Fintype.card (Fin m → F) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Fin m → F)
  have hCardRestNeTop : (Fintype.card (Fin m → F) : ℝ≥0∞) ≠ ⊤ := by finiteness
  dsimp only
  calc Pr{let a ← $ᵗ (Fin (m + 1) → F)}[(∑ j : Fin (m + 1), a j * α j) = 0]
      = ∑ a : Fin (m + 1) → F,
          if (∑ j : Fin (m + 1), a j * α j) = 0
          then (Fintype.card (Fin (m + 1) → F) : ℝ≥0∞)⁻¹ else 0 := by
        rw [OracleComp.prEvent_eq_tsum_ite, tsum_fintype]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hS : Pr{let a' ← $ᵗ (Fin (m + 1) → F)}[a' = a] =
            (Fintype.card (Fin (m + 1) → F) : ℝ≥0∞)⁻¹ :=
          SampleableType.prEvent_uniformSample_eq_singleton a
        by_cases hp : (∑ j : Fin (m + 1), a j * α j) = 0
        · rw [ite_eq_left hp, ite_eq_left hp, hS]
        · rw [ite_eq_right hp, ite_eq_right hp]
    _ = ∑ rest : Fin m → F, ∑ a₀ : F,
          if (∑ j : Fin (m + 1), e (rest, a₀) j * α j) = 0
          then (Fintype.card (Fin (m + 1) → F) : ℝ≥0∞)⁻¹ else 0 := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    _ = ∑ _rest : Fin m → F, (Fintype.card (Fin (m + 1) → F) : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl fun rest _ => ?_
        let s : F := ∑ i : Fin m, rest i * α i.succ
        have hUnique : ∀ a₀ : F,
            ((∑ j : Fin (m + 1), e (rest, a₀) j * α j) = 0) ↔ a₀ = -s := by
          intro a₀
          rw [Fin.sum_univ_succ]
          simp [e, hα0, s, eq_neg_iff_add_eq_zero]
        simp [hUnique]
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard,
          ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero (α := F)))
            (Or.inl (by finiteness)),
          mul_comm (Fintype.card F : ℝ≥0∞)⁻¹,
          ← mul_assoc, ENNReal.mul_inv_cancel hCardRestNe0 hCardRestNeTop, one_mul]

/-- **4b. BIP-327 `second_distinct = 1` Rogue-Key Weight Non-Cancellation (`1 / |F|` Exact):**
    Matches BIP-327 KeyAgg where one distinguished key index `j₁` receives constant weight `1`
    and all remaining keys receive uniform weights `a j ← $ᵗ F`. For any algebraic rogue
    coefficients `α` where some `j₀ ≠ j₁` has `α j₀ ≠ 0`, cancellation happens with exact
    probability `1 / |F|`. -/
theorem musig2_bip327_second_distinct_collapse_prob
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    {m : ℕ} (j₀ j₁ : Fin m) (hNe : j₀ ≠ j₁) (α : Fin m → F) (hα₀ : α j₀ ≠ 0) :
    let : SampleableType (Fin m → F) := SampleableType.ofFintype (Fin m → F)
    Pr{let a ← $ᵗ (Fin m → F)}[
      (∑ j : Fin m, (if j = j₁ then (1 : F) else a j) * α j) = 0] =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let : SampleableType (Fin m → F) := SampleableType.ofFintype (Fin m → F)
  let e : (Fin m → F) ≃ F × ({j : Fin m // j ≠ j₀} → F) := Equiv.piSplitAt j₀ (fun _ => F)
  have hCard : (Fintype.card (Fin m → F) : ℝ≥0∞) =
      (Fintype.card F : ℝ≥0∞) * (Fintype.card ({j : Fin m // j ≠ j₀} → F) : ℝ≥0∞) := by
    have h := Fintype.card_congr e
    rw [Fintype.card_prod] at h
    exact_mod_cast h
  have hCardRestNe0 : (Fintype.card ({j : Fin m // j ≠ j₀} → F) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := {j : Fin m // j ≠ j₀} → F)
  have hCardRestNeTop : (Fintype.card ({j : Fin m // j ≠ j₀} → F) : ℝ≥0∞) ≠ ⊤ := by finiteness
  dsimp only
  calc Pr{let a ← $ᵗ (Fin m → F)}[
        (∑ j : Fin m, (if j = j₁ then (1 : F) else a j) * α j) = 0]
      = ∑ a : Fin m → F,
          if (∑ j : Fin m, (if j = j₁ then (1 : F) else a j) * α j) = 0
          then (Fintype.card (Fin m → F) : ℝ≥0∞)⁻¹ else 0 := by
        rw [OracleComp.prEvent_eq_tsum_ite, tsum_fintype]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hS : Pr{let a' ← $ᵗ (Fin m → F)}[a' = a] =
            (Fintype.card (Fin m → F) : ℝ≥0∞)⁻¹ :=
          SampleableType.prEvent_uniformSample_eq_singleton a
        by_cases hp : (∑ j : Fin m, (if j = j₁ then (1 : F) else a j) * α j) = 0
        · rw [ite_eq_left hp, ite_eq_left hp, hS]
        · rw [ite_eq_right hp, ite_eq_right hp]
    _ = ∑ rest : {j : Fin m // j ≠ j₀} → F, ∑ a₀ : F,
          if (∑ j : Fin m, (if j = j₁ then (1 : F) else e.symm (a₀, rest) j) * α j) = 0
          then (Fintype.card (Fin m → F) : ℝ≥0∞)⁻¹ else 0 := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ _rest : {j : Fin m // j ≠ j₀} → F, (Fintype.card (Fin m → F) : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl fun rest _ => ?_
        let restExt : Fin m → F := fun j => if h : j ≠ j₀ then rest ⟨j, h⟩ else 0
        let s : F := ∑ j ∈ Finset.univ.erase j₀,
          (if j = j₁ then (1 : F) else restExt j) * α j
        have hSplit : ∀ a₀ : F,
            (∑ j : Fin m, (if j = j₁ then (1 : F) else e.symm (a₀, rest) j) * α j) =
              a₀ * α j₀ + s := by
          intro a₀
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have h0 : (if j₀ = j₁ then (1 : F) else e.symm (a₀, rest) j₀) * α j₀ = a₀ * α j₀ := by
            simp [hNe, e]
          have hRest : (∑ j ∈ Finset.univ.erase j₀,
              (if j = j₁ then (1 : F) else e.symm (a₀, rest) j) * α j) = s := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjNe : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simp [e, restExt, hjNe]
          rw [h0, hRest]
        have hUnique : ∀ a₀ : F,
            ((∑ j : Fin m, (if j = j₁ then (1 : F) else e.symm (a₀, rest) j) * α j) = 0) ↔
              a₀ = -s * (α j₀)⁻¹ := by
          intro a₀
          rw [hSplit a₀]
          constructor
          · intro h0
            have h1 : a₀ * α j₀ = -s := eq_neg_of_add_eq_zero_left h0
            calc a₀ = a₀ * α j₀ * (α j₀)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hα₀, mul_one]
              _ = -s * (α j₀)⁻¹ := by rw [h1]
          · intro ha; rw [ha, mul_assoc, inv_mul_cancel₀ hα₀, mul_one, neg_add_cancel]
        have hSet : Finset.univ.filter (fun a₀ : F =>
            (∑ j : Fin m, (if j = j₁ then (1 : F) else e.symm (a₀, rest) j) * α j) = 0) =
            {-s * (α j₀)⁻¹} := by
          ext a₀
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact hUnique a₀
        rw [← Finset.sum_filter, hSet, Finset.sum_singleton]
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard,
          ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero (α := F)))
            (Or.inl (by finiteness)),
          mul_comm (Fintype.card F : ℝ≥0∞)⁻¹,
          ← mul_assoc, ENNReal.mul_inv_cancel hCardRestNe0 hCardRestNeTop, one_mul]

/-- Arithmetic sum over `qAgg` independent `H_agg` collapse events (`= qAgg / |F|`). -/
theorem musig2_rogue_key_sum_bound
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    (qAgg : ℕ) (p : Fin qAgg → ProbComp Bool)
    (hp : ∀ i : Fin qAgg, Pr{let b ← p i}[b = true] = (Fintype.card F : ℝ≥0∞)⁻¹) :
    (∑ i : Fin qAgg, Pr{let b ← p i}[b = true]) = (qAgg : ℝ≥0∞) / Fintype.card F := by
  simp [hp, div_eq_mul_inv]

/-! ### 4. Algebraic Extraction from a Pre-Given Fork & Fixed-Key Aggregated FS Bound -/

/-- **5. Deterministic Linear Algebra from a Pre-Given Fork (`musig2_forked_linear_dlog_algebra`):**
    Pure field-algebra identity: given a *pre-existing* forked transcript `(R, c₁, s₁), (R, c₂, s₂)`
    with `c₁ ≠ c₂`, non-canceling weight `a* ≠ 0`, and linear session equations
    `s_k = (u_k + c_k * a_0 * x*) + b_k * r_{2,k}`, the formulas recover `(x*, u_1, ..., u_{qS})`.
    **Honest scope:** This does NOT prove concurrent multi-session 2-nonce MuSig2 security
    (note `bS = 0` satisfies the exact same equations); interactive OMDL reduction remains `O_MUSIG`. -/
theorem musig2_forked_linear_dlog_algebra
    {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (g X R : G) (hg : Function.Injective (· • g : F → G))
    {qS : ℕ} (a0 aStar tBeta c₁ c₂ s₁ s₂ : F)
    (cS bS r2S sS uS : Fin qS → F) (xTrue : F)
    (hX : X = xTrue • g)
    (hNe : c₁ ≠ c₂)
    (haStar : aStar ≠ 0)
    (hF1 : s₁ • g = R + c₁ • (aStar • X + tBeta • g))
    (hF2 : s₂ • g = R + c₂ • (aStar • X + tBeta • g))
    (hSess : ∀ k : Fin qS, sS k = (uS k + cS k * a0 * xTrue) + bS k * r2S k) :
    let xExt := ((s₁ - s₂) * (c₁ - c₂)⁻¹ - tBeta) * aStar⁻¹
    let uExt : Fin qS → F := fun k => (sS k - bS k * r2S k) - cS k * a0 * xExt
    xExt = xTrue ∧ (∀ k : Fin qS, uExt k = uS k) := by
  intro xExt uExt
  have hSubG : (s₁ - s₂) • g = (c₁ - c₂) • (aStar • X + tBeta • g) := by
    rw [sub_smul, hF1, hF2, sub_smul]
    abel_nf
  have hNe' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hNe
  have hQ : ((s₁ - s₂) * (c₁ - c₂)⁻¹) • g = aStar • X + tBeta • g := by
    calc ((s₁ - s₂) * (c₁ - c₂)⁻¹) • g
        = (c₁ - c₂)⁻¹ • ((s₁ - s₂) • g) := by rw [mul_comm, mul_smul]
      _ = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • (aStar • X + tBeta • g)) := by rw [hSubG]
      _ = aStar • X + tBeta • g := by rw [← mul_smul, inv_mul_cancel₀ hNe', one_smul]
  have hXEq : xExt • g = X := by
    have hLin : ((s₁ - s₂) * (c₁ - c₂)⁻¹ - tBeta) • g = (aStar * xTrue) • g := by
      rw [sub_smul, hQ, hX, mul_smul]
      abel_nf
    have hEqSc : (s₁ - s₂) * (c₁ - c₂)⁻¹ - tBeta = aStar * xTrue := hg hLin
    have hxEq : xExt = xTrue := by
      dsimp [xExt]
      rw [hEqSc, mul_comm aStar xTrue, mul_assoc, mul_inv_cancel₀ haStar, mul_one]
    rw [hxEq, hX]
  have hxTrue : xExt = xTrue := hg (hXEq.trans hX)
  refine ⟨hxTrue, fun k => ?_⟩
  dsimp [uExt]
  rw [hSess k, hxTrue]
  ring

/-- **6. Concrete `secp256k1` (`ZMod SECP_N`) & `P-521` (`ZMod P521_N`) Tweaked MuSig2 Adaptor
    & Adaptive ROM EUF-CMA Corollary:** directly reuses `AdaptiveSchnorrAndAdaptor`. -/
theorem secp256k1_musig2_tweaked_adaptor_complete_le_dlog
    {G : Type} [AddCommGroup G] [Module (ZMod ArkPrivacy.SECP_N) G] [DecidableEq G]
    (g : G) (hg : Function.Injective (· • g : ZMod ArkPrivacy.SECP_N → G))
    (tTap b : ZMod ArkPrivacy.SECP_N) (chal : G → G → ZMod ArkPrivacy.SECP_N)
    (adv : G → G → G → G → ZMod ArkPrivacy.SECP_N → ZMod ArkPrivacy.SECP_N →
      ProbComp (ZMod ArkPrivacy.SECP_N)) :
    let exp := do
      let t ← $ᵗ (ZMod ArkPrivacy.SECP_N)
      let d ← $ᵗ (ZMod ArkPrivacy.SECP_N)
      let k₁ ← $ᵗ (ZMod ArkPrivacy.SECP_N)
      let k₂ ← $ᵗ (ZMod ArkPrivacy.SECP_N)
      let T := t • g
      let Q := d • g + tTap • g
      let R := k₁ • g + b • (k₂ • g)
      let c := chal (R + T) Q
      let sTilde := k₁ + b * k₂ + c * (d + tTap)
      let s ← adv g T Q R c sTilde
      return decide (s • g = (R + T) + c • Q)
    let red : DLogAdversary (ZMod ArkPrivacy.SECP_N) G := fun g T => do
      let d ← $ᵗ (ZMod ArkPrivacy.SECP_N)
      let k₁ ← $ᵗ (ZMod ArkPrivacy.SECP_N)
      let k₂ ← $ᵗ (ZMod ArkPrivacy.SECP_N)
      let Q := d • g + tTap • g
      let R := k₁ • g + b • (k₂ • g)
      let c := chal (R + T) Q
      let sTilde := k₁ + b * k₂ + c * (d + tTap)
      let s ← adv g T Q R c sTilde
      return (s - sTilde)
    Pr{let ok ← exp}[ok = true] ≤ Pr{let ok ← dlogExperiment g red}[ok = true] :=
  musig2_tweaked_adaptor_complete_le_dlog g hg tTap b chal adv

/-- Concrete NIST `P-521` (`ZMod P521_N`) tweaked MuSig2 adaptor completion ≤ DLog. -/
theorem p521_musig2_tweaked_adaptor_complete_le_dlog
    {G : Type} [AddCommGroup G] [Module (ZMod ArkPrivacy.P521_N) G] [DecidableEq G]
    (g : G) (hg : Function.Injective (· • g : ZMod ArkPrivacy.P521_N → G))
    (tTap b : ZMod ArkPrivacy.P521_N) (chal : G → G → ZMod ArkPrivacy.P521_N)
    (adv : G → G → G → G → ZMod ArkPrivacy.P521_N → ZMod ArkPrivacy.P521_N →
      ProbComp (ZMod ArkPrivacy.P521_N)) :
    let exp := do
      let t ← $ᵗ (ZMod ArkPrivacy.P521_N)
      let d ← $ᵗ (ZMod ArkPrivacy.P521_N)
      let k₁ ← $ᵗ (ZMod ArkPrivacy.P521_N)
      let k₂ ← $ᵗ (ZMod ArkPrivacy.P521_N)
      let T := t • g
      let Q := d • g + tTap • g
      let R := k₁ • g + b • (k₂ • g)
      let c := chal (R + T) Q
      let sTilde := k₁ + b * k₂ + c * (d + tTap)
      let s ← adv g T Q R c sTilde
      return decide (s • g = (R + T) + c • Q)
    let red : DLogAdversary (ZMod ArkPrivacy.P521_N) G := fun g T => do
      let d ← $ᵗ (ZMod ArkPrivacy.P521_N)
      let k₁ ← $ᵗ (ZMod ArkPrivacy.P521_N)
      let k₂ ← $ᵗ (ZMod ArkPrivacy.P521_N)
      let Q := d • g + tTap • g
      let R := k₁ • g + b • (k₂ • g)
      let c := chal (R + T) Q
      let sTilde := k₁ + b * k₂ + c * (d + tTap)
      let s ← adv g T Q R c sTilde
      return (s - sTilde)
    Pr{let ok ← exp}[ok = true] ≤ Pr{let ok ← dlogExperiment g red}[ok = true] :=
  musig2_tweaked_adaptor_complete_le_dlog g hg tTap b chal adv

/-- **7. Fixed-Key Tweaked Aggregated Schnorr Fiat–Shamir ROM Knowledge Extraction:**
    For a fixed tweaked aggregate key `Q = tweakedKeyAgg g a pk tTap`, any `Q_H`-query ROM
    prover outputting a valid full-point Schnorr signature extracts `d_Q` (`d_Q • g = Q`)
    with probability `≥ acc * (acc / (Q_H + 1) - 1/|F|)` (no multi-party signing oracle;
    abstracts BIP-340 x-only parity on L1). -/
theorem musig2_aggregated_fs_extraction_bound
    {F G M : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [Inhabited F]
    [AddCommGroup G] [Module F G] [DecidableEq G] [SampleableType G] [DecidableEq M]
    {m : ℕ} (g : G) (a : Fin m → F) (pk : Fin m → G) (tTap : F)
    (hr : GenerableRelation G F (fun Q d => decide (d • g = Q)))
    (prover : FiatShamir.KnowledgeProver G G F F M)
    (msg : M) (qH : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover (tweakedKeyAgg g a pk tTap) msg) qH) :
    let Q := tweakedKeyAgg g a pk tTap
    let σ := Schnorr.sigma F G g
    let acc := FiatShamir.knowledgeAcceptance σ hr M prover Q msg
    acc * (acc / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let d ← FiatShamir.knowledgeExtractor σ hr M prover msg qH Q}[decide (d • g = Q) = true] :=
  FiatShamir.knowledgeExtractor_success (Schnorr.sigma F G g) hr M
    (Schnorr.sigma_speciallySound F G g) prover (tweakedKeyAgg g a pk tTap) msg qH hQ

/-- Concrete `secp256k1` (`ZMod SECP_N`) tweaked aggregated MuSig2 FS extraction bound. -/
theorem secp256k1_musig2_aggregated_fs_extraction_bound
    {G M : Type} [AddCommGroup G] [Module (ZMod ArkPrivacy.SECP_N) G]
    [DecidableEq G] [SampleableType G] [DecidableEq M]
    {m : ℕ} (g : G) (a : Fin m → ZMod ArkPrivacy.SECP_N) (pk : Fin m → G)
    (tTap : ZMod ArkPrivacy.SECP_N)
    (hr : GenerableRelation G (ZMod ArkPrivacy.SECP_N) (fun Q d => decide (d • g = Q)))
    (prover : FiatShamir.KnowledgeProver G G (ZMod ArkPrivacy.SECP_N) (ZMod ArkPrivacy.SECP_N) M)
    (msg : M) (qH : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover (tweakedKeyAgg g a pk tTap) msg) qH) :
    let Q := tweakedKeyAgg g a pk tTap
    let σ := Schnorr.sigma (ZMod ArkPrivacy.SECP_N) G g
    let acc := FiatShamir.knowledgeAcceptance σ hr M prover Q msg
    acc * (acc / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod ArkPrivacy.SECP_N)) ≤
      Pr{let d ← FiatShamir.knowledgeExtractor σ hr M prover msg qH Q}[decide (d • g = Q) = true] :=
  musig2_aggregated_fs_extraction_bound g a pk tTap hr prover msg qH hQ

/-- Concrete NIST `P-521` (`ZMod P521_N`) tweaked aggregated MuSig2 FS extraction bound. -/
theorem p521_musig2_aggregated_fs_extraction_bound
    {G M : Type} [AddCommGroup G] [Module (ZMod ArkPrivacy.P521_N) G]
    [DecidableEq G] [SampleableType G] [DecidableEq M]
    {m : ℕ} (g : G) (a : Fin m → ZMod ArkPrivacy.P521_N) (pk : Fin m → G)
    (tTap : ZMod ArkPrivacy.P521_N)
    (hr : GenerableRelation G (ZMod ArkPrivacy.P521_N) (fun Q d => decide (d • g = Q)))
    (prover : FiatShamir.KnowledgeProver G G (ZMod ArkPrivacy.P521_N) (ZMod ArkPrivacy.P521_N) M)
    (msg : M) (qH : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover (tweakedKeyAgg g a pk tTap) msg) qH) :
    let Q := tweakedKeyAgg g a pk tTap
    let σ := Schnorr.sigma (ZMod ArkPrivacy.P521_N) G g
    let acc := FiatShamir.knowledgeAcceptance σ hr M prover Q msg
    acc * (acc / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod ArkPrivacy.P521_N)) ≤
      Pr{let d ← FiatShamir.knowledgeExtractor σ hr M prover msg qH Q}[decide (d • g = Q) = true] :=
  musig2_aggregated_fs_extraction_bound g a pk tTap hr prover msg qH hQ

end BarkShieldVcv.MuSig2ConcurrentSecurity
