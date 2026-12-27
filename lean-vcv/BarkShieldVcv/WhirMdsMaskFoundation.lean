import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import VCVio.Foundations
import VCVio.OracleComp.Constructions.SampleableType.Measure
import ArkPrivacyLean.Group
import ArkPrivacyLean.P521OrderPrimeCert
import BarkShieldVcv.AdaptiveSchnorrAndAdaptor

/-!
  BarkShieldVcv.WhirMdsMaskFoundation
  ===================================
  Standalone algebraic foundation for a **future** single-field Vandermonde MDS
  mask-oracle upgrade (`O_MDS` remains OPEN for live Rust code):

  - For ANY field `F` and ANY `d` distinct evaluation points `pts : Fin d → F`,
    `(Matrix.vandermonde pts).det ≠ 0`, so adding a uniformly random degree `< d`
    polynomial evaluated at `pts` yields exact zero-statistical-distance (`EvalDistEq`)
    HVZK against arbitrary distinct query sets.
  - **Honest scope boundary:**
    * Live `rust/ark-shield-core/src/whir_stark/spartan_whir.rs` currently uses
      3.125% structured subcube blinding (`ZkPolyLayout::subcube_blind_start`,
      checked empirically over 16 trials), NOT Vandermonde MDS masking.
    * Real WHIR evaluates OOD/folding queries over extension field `F_{p^5}`, not
      base field `F_p = ZMod 2130706433` alone.
    * This module contains no QROM definitions or adversary reductions.
-/

namespace BarkShieldVcv.WhirMdsMaskFoundation

open OracleComp OracleSpec Matrix
open scoped ENNReal

/-- **1. Worst-Case Vandermonde MDS Nonsingularity:**
    For any field `F` and any `d` distinct evaluation points `pts : Fin d → F`,
    `(Matrix.vandermonde pts).det ≠ 0`. -/
theorem vandermonde_mds_det_ne_zero {F : Type} [Field F] {d : ℕ}
    (pts : Fin d → F) (hInj : Function.Injective pts) :
    (Matrix.vandermonde pts).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hLt : i < j := Finset.mem_Ioi.mp hj
  exact sub_ne_zero.mpr fun hEq => (ne_of_lt hLt).symm (hInj hEq)

/-- **2. Worst-Case Full-Rank Bijectivity:**
    Evaluation of a degree `< d` mask polynomial at any `d` distinct points is a
    bijection `(Fin d → F) → (Fin d → F)`. -/
theorem vandermonde_mds_mulVec_bijective {F : Type} [Field F] {d : ℕ}
    (pts : Fin d → F) (hInj : Function.Injective pts) :
    Function.Bijective (Matrix.vandermonde pts).mulVec := by
  have hDet : IsUnit (Matrix.vandermonde pts).det :=
    isUnit_iff_ne_zero.mpr (vandermonde_mds_det_ne_zero pts hInj)
  have hInv : IsUnit (Matrix.vandermonde pts) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hDet
  obtain ⟨u, hu⟩ := hInv
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have := congrArg (u⁻¹.val).mulVec hxy
    simpa [Matrix.mulVec_mulVec, ← hu] using this
  · intro y
    refine ⟨(u⁻¹.val).mulVec y, ?_⟩
    simp [Matrix.mulVec_mulVec, ← hu]

/-- **3. Single-Field Vandermonde MDS Mask-Oracle HVZK (`TVD = 0`):**
    For ANY witness evaluation vector `w : Fin d → F` and ANY `d` distinct query points
    `pts : Fin d → F`, masking `w` with a uniformly random degree `< d` polynomial
    evaluated at `pts` is distributionally identical (`EvalDistEq`) to `$ᵗ (Fin d → F)`. -/
theorem whir_mds_mask_unconditional_hvzk {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ}
    (w : Fin d → F) (pts : Fin d → F) (hInj : Function.Injective pts) :
    letI : SampleableType (Fin d → F) := SampleableType.ofFintype (Fin d → F)
    ((fun m : Fin d → F => w + (Matrix.vandermonde pts).mulVec m) <$> ($ᵗ (Fin d → F))) =ᵈ
      ($ᵗ (Fin d → F)) := by
  let : SampleableType (Fin d → F) := SampleableType.ofFintype (Fin d → F)
  have hBij : Function.Bijective (fun m : Fin d → F => w + (Matrix.vandermonde pts).mulVec m) :=
    (Equiv.addLeft w).bijective.comp (vandermonde_mds_mulVec_bijective pts hInj)
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  rw [prEvent_map]
  exact SampleableType.prEvent_uniformSample_comp_of_bijective hBij p

/-- KoalaBear base field prime `p = 2^31 - 2^24 + 1 = 2,130,706,433`. -/
def KOALA_P_VAL : ℕ := 2130706433

private theorem koala_p_cert : ArkPrivacy.P521Cert.IsPrime KOALA_P_VAL := by
  have hp2 : ArkPrivacy.P521Cert.IsPrime 2 :=
    ArkPrivacy.P521Cert.isPrime_of_smallPrimeOk (bound := 15) (by decide +kernel)
  have hp127 : ArkPrivacy.P521Cert.IsPrime 127 :=
    ArkPrivacy.P521Cert.isPrime_of_smallPrimeOk (bound := 15) (by decide +kernel)
  refine ArkPrivacy.P521Cert.prime_of_lucasPowOk (fuel := 32) (a := 3)
    (qs := [(2, 24), (127, 1)]) ?_ (by decide +kernel)
  intro qk hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hp2
  · exact hp127

instance instFactPrimeKoalaP : Fact (Nat.Prime KOALA_P_VAL) :=
  ⟨BarkShieldVcv.AdaptiveSchnorrAndAdaptor.natPrime_of_cert koala_p_cert⟩

/-- **4. Concrete KoalaBear Base-Field (`ZMod 2130706433`) MDS Mask-Oracle HVZK:**
    Applies to `d` distinct univariate queries over `F_p` (extension-field `F_{p^5}`
    WHIR openings and replacing Rust's subcube layout remain open as `O_MDS`). -/
theorem koala_whir_mds_mask_unconditional_hvzk {d : ℕ}
    (w : Fin d → ZMod KOALA_P_VAL) (pts : Fin d → ZMod KOALA_P_VAL)
    (hInj : Function.Injective pts) :
    let : SampleableType (Fin d → ZMod KOALA_P_VAL) :=
      SampleableType.ofFintype (Fin d → ZMod KOALA_P_VAL)
    ((fun m : Fin d → ZMod KOALA_P_VAL => w + (Matrix.vandermonde pts).mulVec m) <$>
      ($ᵗ (Fin d → ZMod KOALA_P_VAL))) =ᵈ
      ($ᵗ (Fin d → ZMod KOALA_P_VAL)) :=
  whir_mds_mask_unconditional_hvzk w pts hInj

end BarkShieldVcv.WhirMdsMaskFoundation
