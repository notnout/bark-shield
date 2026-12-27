import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import VCVio.Foundations
import VCVio.CryptoFoundations.FiatShamir.Sigma.Security
import VCVio.CryptoFoundations.FiatShamir.Sigma.KnowledgeExtraction
import VCVio.ProgramLogic.Tactics.Unary
import VCVio.ProgramLogic.Tactics.Relational
import BarkShieldVcv.AdaptiveSchnorrAndAdaptor

/-!
  BarkShieldVcv.AdaptiveSigmaProtocols
  ====================================
  Closes the `ForkingLemma.lean` amber boundary in `lean-vcv/` by defining the general
  linear-homomorphism Σ-protocol `linearEqSigma A` over any prime-order group `(F, G)` and
  instantiating VCV-io's adaptive Fiat–Shamir ROM reductions
  (`FiatShamir.knowledgeExtractor_success` and `FiatShamir.euf_cma_bound`) on ALL concrete
  Bark-Shield Σ-protocols matching `rust/ark-shield-core/src/kvac.rs`:

  1. `blindReqMatrix` (`5 × 5`: `a_pk, a_11, a_12, a_21, a_22` over `(k, r_1, m_1, r_2, ν)`)
  2. `honestIssueMatrix` (`11 × 8`: `OafeHaKvac.HonestIssueEqsHold`)
  3. `showDirectLockedMatrix` (`3 × 4`: `z_asp, c_m2, nf` over `(m_2, z_2, r_v, δ)`)
  4. `showDirectUnlockedMatrix` (`3 × 3`: `z_asp, c_m2, nf` over `(m_2, z_2, r_v)`)
  5. `showHiddenMatrix` (`5 × 7`: `z_asp, c_m1, c_m2, nf, ped_val` over `(m_1, m_2, z_1, z_2, r_v, δ, ρ)`)
  6. `ct1PedBindMatrix` (`OutEq`, `3 × 3`: `ct1.c1, ct1.c2, ped_out` over `(m, r_e, r_p)`)
  7. `reissueBalanceMatrix` (`Balance`, `1 × 1`: `∑ V_in - ∑ V_out = r_bal • H`)

  Plus concrete `ZMod ArkPrivacy.SECP_N` and `ZMod ArkPrivacy.P521_N` corollaries for
  `ShowHidden` and `HonestIssue`.
-/

namespace BarkShieldVcv.AdaptiveSigmaProtocols

open OracleComp OracleSpec SigmaProtocol
open scoped ENNReal BigOperators

/-! ### 1. General Linear-Homomorphism Σ-Protocol (`linearEqSigma A`) -/

/-- Linear map `x ↦ (i ↦ ∑ j, x j • A i j)` from witness vectors `Fin w → F` to statements `Fin m → G`. -/
def linearMapG {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {m w : ℕ} (A : Fin m → Fin w → G) (x : Fin w → F) : Fin m → G :=
  fun i => ∑ j : Fin w, x j • A i j

@[simp]
theorem linearMapG_add {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {m w : ℕ} (A : Fin m → Fin w → G) (x y : Fin w → F) :
    linearMapG A (fun j => x j + y j) = fun i => linearMapG A x i + linearMapG A y i := by
  funext i
  simp [linearMapG, add_smul, Finset.sum_add_distrib]

@[simp]
theorem linearMapG_sub {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {m w : ℕ} (A : Fin m → Fin w → G) (x y : Fin w → F) :
    linearMapG A (fun j => x j - y j) = fun i => linearMapG A x i - linearMapG A y i := by
  funext i
  simp [linearMapG, sub_smul, Finset.sum_sub_distrib]

@[simp]
theorem linearMapG_smul {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {m w : ℕ} (A : Fin m → Fin w → G) (c : F) (x : Fin w → F) :
    linearMapG A (fun j => c * x j) = fun i => c • linearMapG A x i := by
  funext i
  simp [linearMapG, mul_smul, Finset.smul_sum]

/-- Noncomputable uniform sampler for small finite product vectors `Fin w → F`. -/
noncomputable def vecSample (F : Type) [Fintype F] [SampleableType F] (w : ℕ) :
    ProbComp (Fin w → F) :=
  letI : SampleableType (Fin w → F) := SampleableType.ofFintype (Fin w → F)
  $ᵗ (Fin w → F)

section LinearSigma

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable [AddCommGroup G] [Module F G] [DecidableEq G]

/-- General linear-homomorphism Σ-protocol proving knowledge of `x : Fin w → F` with
    `linearMapG A x = y`. -/
noncomputable def linearEqSigma {m w : ℕ} (A : Fin m → Fin w → G) :
    SigmaProtocol (Fin m → G) (Fin w → F) (Fin m → G) (Fin w → F) F (Fin w → F)
      (fun y x => decide (linearMapG A x = y)) where
  commit _ _ := do
    let r ← vecSample F w
    return (linearMapG A r, r)
  respond _ x r c := pure (fun j => r j + c * x j)
  verify y R c z := decide (linearMapG A z = fun i => R i + c • y i)
  sim _ := do
    let r ← vecSample F w
    return linearMapG A r
  extract c₁ z₁ c₂ z₂ := pure (fun j => (z₁ j - z₂ j) * (c₁ - c₂)⁻¹)

/-- Full transcript simulator for `linearEqSigma A`. -/
noncomputable def linearEqSimTranscript {m w : ℕ} (A : Fin m → Fin w → G) (y : Fin m → G) :
    ProbComp ((Fin m → G) × F × (Fin w → F)) := do
  let c ← $ᵗ F
  let z ← vecSample F w
  return (fun i => linearMapG A z i - c • y i, c, z)

omit [DecidableEq F] in
/-- **1. Perfect Completeness** for every linear-homomorphism Σ-protocol `linearEqSigma A`. -/
theorem linearEqSigma_complete {m w : ℕ} (A : Fin m → Fin w → G) :
    (linearEqSigma A (F := F)).PerfectlyComplete := by
  intro y x hx
  rw [← prEvent_eq_evalDist_singleton]
  have hEq : linearMapG A x = y := of_decide_eq_true hx
  have hVer : ∀ (r : Fin w → F) (c : F),
      linearMapG A (fun j => r j + c * x j) = fun i => linearMapG A r i + c • y i := by
    intro r c
    rw [linearMapG_add, linearMapG_smul, hEq]
  simp only [linearEqSigma, monad_norm, hVer, decide_true]
  simp

omit [DecidableEq F] in
/-- **2. Special Soundness** for every linear-homomorphism Σ-protocol `linearEqSigma A`. -/
theorem linearEqSigma_speciallySound {m w : ℕ} (A : Fin m → Fin w → G) :
    SpeciallySound (linearEqSigma A (F := F)) := by
  intro y R c₁ c₂ z₁ z₂ hNe hv₁ hv₂ x hx
  dsimp [linearEqSigma] at *
  simp only [Set.mem_singleton_iff] at hx
  subst hx
  simp only [decide_eq_true_eq] at hv₁ hv₂ ⊢
  have hSub : linearMapG A (fun j => z₁ j - z₂ j) = fun i => (c₁ - c₂) • y i := by
    rw [linearMapG_sub, hv₁, hv₂]
    funext i
    rw [sub_smul, add_sub_add_left_eq_sub]
  have hNe' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hNe
  have hComm : (fun j => (z₁ j - z₂ j) * (c₁ - c₂)⁻¹) = fun j => (c₁ - c₂)⁻¹ * (z₁ j - z₂ j) := by
    funext j; ring
  rw [hComm, linearMapG_smul, hSub]
  funext i
  rw [← mul_smul, inv_mul_cancel₀ hNe', one_smul]

omit [DecidableEq F] in
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational in
/-- **3. Perfect Honest-Verifier Zero-Knowledge (`ζ_zk = 0`)** for every `linearEqSigma A`. -/
theorem linearEqSigma_hvzk {m w : ℕ} (A : Fin m → Fin w → G) :
    (linearEqSigma A (F := F)).PerfectHVZK (linearEqSimTranscript A) := by
  intro y x hx
  have hEq : linearMapG A x = y := of_decide_eq_true hx
  let : SampleableType (Fin w → F) := SampleableType.ofFintype (Fin w → F)
  let : MeasurableSpace ((Fin m → G) × F × (Fin w → F)) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  have hReal :
      (linearEqSigma A (F := F)).realTranscript y x =
        (do
          let r ← $ᵗ (Fin w → F)
          let c ← $ᵗ F
          pure ((linearMapG A r, c, fun j => r j + c * x j) :
            (Fin m → G) × F × (Fin w → F))) := by
    simp only [ChallengeVerifyProtocol.realTranscript, linearEqSigma, vecSample, monad_norm]
  calc 𝒟[(linearEqSigma A (F := F)).realTranscript y x]
      = 𝒟[do
          let c ← $ᵗ F
          let r ← $ᵗ (Fin w → F)
          pure ((fun i => linearMapG A (fun j => r j + c * x j) i - c • y i,
                 c, fun j => r j + c * x j) : (Fin m → G) × F × (Fin w → F))] := by
        rw [hReal, OracleComp.evalDist_bind_bind_swap]
        simp [linearMapG_add, linearMapG_smul, hEq]
    _ = 𝒟[linearEqSimTranscript A y] := by
        unfold linearEqSimTranscript vecSample
        refine evalDist_eq_of_relTriple_eqRel (spec₁ := unifSpec) (spec₂ := unifSpec) ?_
        rvcstep
        intro c _ hc; subst hc
        rvcstep using (fun r j => r j + c * x j)
        exact ⟨fun r₁ r₂ h => funext fun j => add_right_cancel (congrFun h j),
               fun z => ⟨fun j => z j - c * x j, funext fun j => sub_add_cancel (z j) _⟩⟩

/-- **4. Tight Simulator Commit-Predictability (`β = 1 / |F|`)** whenever a single matrix
    entry `A i₀ j₀` generates `G` (`Function.Bijective (· • A i₀ j₀ : F → G)`). -/
theorem linearEqSigma_simCommitPredictability {m w : ℕ} (A : Fin m → Fin w → G)
    (i₀ : Fin m) (j₀ : Fin w) (hb : Function.Bijective (· • A i₀ j₀ : F → G)) :
    (linearEqSigma A (F := F)).simCommitPredictability (linearEqSimTranscript A)
      ((Fintype.card F : ℝ≥0∞)⁻¹) := by
  classical
  let : SampleableType (Fin w → F) := SampleableType.ofFintype (Fin w → F)
  intro y R₀
  let e := Equiv.piSplitAt j₀ (fun _ => F)
  have hCard : (Fintype.card (Fin w → F) : ℝ≥0∞) =
      (Fintype.card F : ℝ≥0∞) * (Fintype.card ({j : Fin w // j ≠ j₀} → F) : ℝ≥0∞) := by
    have h := Fintype.card_congr e
    rw [Fintype.card_prod] at h
    exact_mod_cast h
  have hCardRestNe0 : (Fintype.card ({j : Fin w // j ≠ j₀} → F) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := {j : Fin w // j ≠ j₀} → F)
  have hCardRestNeTop : (Fintype.card ({j : Fin w // j ≠ j₀} → F) : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hInner : ∀ c : F,
      Pr{let z ← $ᵗ (Fin w → F)}[(fun i => linearMapG A z i - c • y i) = R₀] ≤
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
    intro c
    calc Pr{let z ← $ᵗ (Fin w → F)}[(fun i => linearMapG A z i - c • y i) = R₀]
        ≤ Pr{let z ← $ᵗ (Fin w → F)}[linearMapG A z i₀ - c • y i₀ = R₀ i₀] :=
          prEvent_mono _ _ _ fun z hz => congrFun hz i₀
      _ = ∑ z : Fin w → F,
            if linearMapG A z i₀ - c • y i₀ = R₀ i₀
            then (Fintype.card (Fin w → F) : ℝ≥0∞)⁻¹ else 0 := by
          rw [OracleComp.prEvent_eq_tsum_ite, tsum_fintype]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hS : Pr{let z' ← $ᵗ (Fin w → F)}[z' = z] =
              (Fintype.card (Fin w → F) : ℝ≥0∞)⁻¹ :=
            SampleableType.prEvent_uniformSample_eq_singleton z
          by_cases hp : linearMapG A z i₀ - c • y i₀ = R₀ i₀
          · rw [ite_eq_left hp, ite_eq_left hp, hS]
          · rw [ite_eq_right hp, ite_eq_right hp]
      _ = ∑ rest : {j : Fin w // j ≠ j₀} → F, ∑ z₀ : F,
            if linearMapG A (e.symm (z₀, rest)) i₀ - c • y i₀ = R₀ i₀
            then (Fintype.card (Fin w → F) : ℝ≥0∞)⁻¹ else 0 := by
          rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      _ = ∑ _rest : {j : Fin w // j ≠ j₀} → F, (Fintype.card (Fin w → F) : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun rest _ => ?_
          let off : G :=
            (∑ j : {j : Fin w // j ≠ j₀}, rest j • A i₀ j.1) - c • y i₀
          have hSplit : ∀ z₀ : F,
              linearMapG A (e.symm (z₀, rest)) i₀ - c • y i₀ = z₀ • A i₀ j₀ + off := by
            intro z₀
            simp only [linearMapG, off]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
            have hSelf : e.symm (z₀, rest) j₀ = z₀ := by simp [e, Equiv.piSplitAt]
            have hRest : ∑ j ∈ Finset.univ.erase j₀,
                e.symm (z₀, rest) j • A i₀ j =
                ∑ j : {j : Fin w // j ≠ j₀}, rest j • A i₀ j.1 := by
              symm
              refine Finset.sum_bij (fun (j : {j : Fin w // j ≠ j₀}) _ => j.1) ?_ ?_ ?_ ?_
              · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro b hb'
                exact ⟨⟨b, (Finset.mem_erase.mp hb').1⟩, Finset.mem_univ _, rfl⟩
              · intro j _
                simp [e, Equiv.piSplitAt, j.2]
            rw [hSelf, hRest]
            abel
          obtain ⟨z₀Star, hz₀Star⟩ := hb.2 (R₀ i₀ - off)
          have hUnique : ∀ z₀ : F,
              (linearMapG A (e.symm (z₀, rest)) i₀ - c • y i₀ = R₀ i₀) ↔ z₀ = z₀Star := by
            intro z₀
            rw [hSplit z₀]
            constructor
            · intro h
              apply hb.1
              have : z₀ • A i₀ j₀ = R₀ i₀ - off := eq_sub_of_add_eq h
              exact this.trans hz₀Star.symm
            · rintro rfl
              dsimp only at hz₀Star
              rw [hz₀Star, sub_add_cancel]
          simp [hUnique]
      _ = (Fintype.card F : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard,
            ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero (α := F)))
              (Or.inl (by finiteness)),
            mul_comm (Fintype.card F : ℝ≥0∞)⁻¹,
            ← mul_assoc, ENNReal.mul_inv_cancel hCardRestNe0 hCardRestNeTop, one_mul]
  refine prEvent_bind_le_of_forall_le ($ᵗ F) _ (fun t : (Fin m → G) × F × (Fin w → F) => t.1 = R₀)
    fun c => ?_
  simpa only [vecSample, prEvent_norm] using hInner c

/-- **5. Adaptive ROM Knowledge Extraction** for any `linearEqSigma A` (`FiatShamir.knowledgeExtractor_success`). -/
theorem linearEqSigma_knowledge_extraction {m w : ℕ} (A : Fin m → Fin w → G)
    {M : Type} [DecidableEq M] [Inhabited F]
    (hr : GenerableRelation (Fin m → G) (Fin w → F) (fun y x => decide (linearMapG A x = y)))
    (prover : FiatShamir.KnowledgeProver (Fin m → G) (Fin m → G) F (Fin w → F) M)
    (y : Fin m → G) (msg : M) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover y msg) Q) :
    letI : SampleableType (Fin w → F) := SampleableType.ofFintype (Fin w → F)
    let acc := FiatShamir.knowledgeAcceptance (linearEqSigma A (F := F)) hr M prover y msg
    acc * (acc / (Q + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← FiatShamir.knowledgeExtractor (linearEqSigma A (F := F)) hr M prover msg Q y}[
        decide (linearMapG A x = y) = true] := by
  let : SampleableType (Fin w → F) := SampleableType.ofFintype (Fin w → F)
  exact FiatShamir.knowledgeExtractor_success (linearEqSigma A (F := F)) hr M
    (linearEqSigma_speciallySound A) prover y msg Q hQ

/-- **6. Adaptive ROM EUF-CMA Security** for any `linearEqSigma A` (`ζ_zk = 0`, `β = 1 / |F|`). -/
theorem linearEqSigma_adaptive_euf_cma {m w : ℕ} (A : Fin m → Fin w → G)
    (i₀ : Fin m) (j₀ : Fin w) (hb : Function.Bijective (· • A i₀ j₀ : F → G))
    {M : Type} [DecidableEq M] [Inhabited F]
    (hr : GenerableRelation (Fin m → G) (Fin w → F) (fun y x => decide (linearMapG A x = y)))
    (adv : SignatureAlg.UnforgeableAdversary (FiatShamir.inROM (linearEqSigma A (F := F)) hr M))
    (qS qH : ℕ)
    (hQ : ∀ y, FiatShamir.signHashQueryBound (M := M) (Commit := Fin m → G) (Chal := F)
      (S' := (Fin m → G) × (Fin w → F)) (oa := adv.main y) qS qH) :
    letI : SampleableType (Fin w → F) := SampleableType.ofFintype (Fin w → F)
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    let red := FiatShamir.cmaReduction (linearEqSigma A (F := F)) hr M (linearEqSimTranscript A) adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] := by
  let : SampleableType (Fin w → F) := SampleableType.ofFintype (Fin w → F)
  have hBound := FiatShamir.euf_cma_bound (linearEqSigma A (F := F)) hr M
    (linearEqSigma_speciallySound A) (linearEqSimTranscript A) 0
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp (linearEqSigma_hvzk A))
    ((Fintype.card F : ℝ≥0∞)⁻¹)
    (linearEqSigma_simCommitPredictability A i₀ j₀ hb)
    adv qS qH hQ
  simpa using hBound

end LinearSigma

/-! ### 2. Exact Concrete Generator Matrices Matching `rust/ark-shield-core/src/kvac.rs` -/

section ConcreteMatrices

variable {G : Type} [Zero G] [Neg G] [Sub G]

/-- `BlindReq` (`5 × 5`): witnesses `(k, r_1, m_1, r_2, ν)` against `(user_pk, ct1.c1, ct1.c2, ct2.c1, ct2.c2)`. -/
def blindReqMatrix (g userPk : G) : Fin 5 → Fin 5 → G :=
  ![ ![g, 0, 0, 0, 0],
     ![0, g, 0, 0, 0],
     ![0, userPk, g, 0, 0],
     ![0, 0, 0, g, 0],
     ![0, 0, 0, userPk, g] ]

/-- `HonestIssue` (`12 × 8`): matches `kvac.rs` `HonestIssueProof` (`prove_y_dlog = true`,
    incl. row 8 `t_x3_g = w_x3 • G`) over `(b, bx0, bx1, bx2, bx0_blind, x3, r_iss, y)`. -/
def honestIssueMatrix (g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt : G) :
    Fin 12 → Fin 8 → G :=
  ![ ![g, 0, 0, 0, 0, 0, 0, 0],
     ![cX0, 0, 0, 0, 0, 0, 0, 0],
     ![x1Pub, 0, 0, 0, 0, 0, 0, 0],
     ![x2Pub, 0, 0, 0, 0, 0, 0, 0],
     ![0, g, 0, 0, h, 0, 0, 0],
     ![0, 0, h, 0, 0, 0, 0, 0],
     ![0, 0, 0, h, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, g, 0, 0],
     ![0, 0, 0, 0, 0, h, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, g],
     ![0, 0, ct1C1, ct2C1, 0, 0, g, 0],
     ![0, g, ct1C2, ct2C2PlusS, 0, yPt, kU, 0] ]

/-- `ShowDirect` locked (`3 × 4`): witnesses `(m_2, z_2, r_v, δ)` against `(z_asp, c_m2, nf)`. -/
def showDirectLockedMatrix (g h hNf x2Pub x3G uP : G) : Fin 3 → Fin 4 → G :=
  ![ ![0, x2Pub, -g, x3G],
     ![uP, h, 0, 0],
     ![hNf, 0, 0, 0] ]

/-- `ShowDirect` unlocked (`3 × 3`): witnesses `(m_2, z_2, r_v)` against `(z_asp, c_m2, nf)`. -/
def showDirectUnlockedMatrix (g h hNf x2Pub uP : G) : Fin 3 → Fin 3 → G :=
  ![ ![0, x2Pub, -g],
     ![uP, h, 0],
     ![hNf, 0, 0] ]

/-- `ShowHidden` (`5 × 7`): witnesses `(m_1, m_2, z_1, z_2, r_v, δ, ρ)` against
    `(z_asp, c_m1, c_m2, nf, ped_val)`. -/
def showHiddenMatrix (g h hNf x1Pub x2Pub x3G uP : G) : Fin 5 → Fin 7 → G :=
  ![ ![0, 0, x1Pub, x2Pub, -g, x3G, 0],
     ![uP, 0, h, 0, 0, 0, 0],
     ![0, uP, 0, h, 0, 0, 0],
     ![0, hNf, 0, 0, 0, 0, 0],
     ![g, 0, 0, 0, 0, 0, h] ]

/-- `OutEq` / `ct1PedBind` (`2 × 1` DLEQ matching `kvac.rs`): single witness `r_1` against
    `(ped_out - ct1.c2, ct1.c1)` with generators `(H - user_pk, G)`. -/
def ct1PedBindMatrix (g h userPk : G) : Fin 2 → Fin 1 → G :=
  ![ ![h - userPk],
     ![g] ]

/-- `Balance` (`1 × 1`): witness `r_bal` against `∑ V_in - ∑ V_out`
    (minus `public_out_sats • G` in unlocked mode). -/
def reissueBalanceMatrix (h : G) : Fin 1 → Fin 1 → G :=
  ![ ![h] ]

end ConcreteMatrices

/-! ### 3. Concrete Adaptive-RO-Query, Fixed-Statement / Fixed-Matrix Instantiations

  Note: VCV-io's `FiatShamir.KnowledgeProver` and `linearEqSigma A` fix both the matrix `A`
  and statement `y` before the prover runs. The `*_adaptive_euf_cma` theorems below reduce
  forgery to an abstract `GenerableRelation hr` (not directly to DLog). -/

section ConcreteSecurity

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [Inhabited F]
variable [AddCommGroup G] [Module F G] [DecidableEq G]
variable {M : Type} [DecidableEq M]

theorem blindReq_adaptive_euf_cma (g userPk : G) (hg : Function.Bijective (· • g : F → G))
    (hr : GenerableRelation (Fin 5 → G) (Fin 5 → F)
      (fun y x => decide (linearMapG (blindReqMatrix g userPk) x = y)))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (linearEqSigma (blindReqMatrix g userPk) (F := F)) hr M))
    (qS qH : ℕ)
    (hQ : ∀ y, FiatShamir.signHashQueryBound (M := M) (Commit := Fin 5 → G) (Chal := F)
      (S' := (Fin 5 → G) × (Fin 5 → F)) (oa := adv.main y) qS qH) :
    let : SampleableType (Fin 5 → F) := SampleableType.ofFintype (Fin 5 → F)
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    let red := FiatShamir.cmaReduction (linearEqSigma (blindReqMatrix g userPk) (F := F)) hr M
      (linearEqSimTranscript (blindReqMatrix g userPk)) adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] :=
  linearEqSigma_adaptive_euf_cma (blindReqMatrix g userPk) 0 0 hg hr adv qS qH hQ

theorem honestIssue_adaptive_euf_cma
    (g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt : G)
    (hg : Function.Bijective (· • g : F → G))
    (hr : GenerableRelation (Fin 12 → G) (Fin 8 → F)
      (fun y x => decide (linearMapG (honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt) x = y)))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (linearEqSigma (honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt) (F := F)) hr M))
    (qS qH : ℕ)
    (hQ : ∀ y, FiatShamir.signHashQueryBound (M := M) (Commit := Fin 12 → G) (Chal := F)
      (S' := (Fin 12 → G) × (Fin 8 → F)) (oa := adv.main y) qS qH) :
    let : SampleableType (Fin 8 → F) := SampleableType.ofFintype (Fin 8 → F)
    let A := honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    let red := FiatShamir.cmaReduction (linearEqSigma A (F := F)) hr M (linearEqSimTranscript A) adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] :=
  linearEqSigma_adaptive_euf_cma
    (honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt)
    0 0 hg hr adv qS qH hQ

theorem showDirectLocked_adaptive_euf_cma (g h hNf x2Pub x3G uP : G)
    (hg : Function.Bijective (· • hNf : F → G))
    (hr : GenerableRelation (Fin 3 → G) (Fin 4 → F)
      (fun y x => decide (linearMapG (showDirectLockedMatrix g h hNf x2Pub x3G uP) x = y)))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (linearEqSigma (showDirectLockedMatrix g h hNf x2Pub x3G uP) (F := F)) hr M))
    (qS qH : ℕ)
    (hQ : ∀ y, FiatShamir.signHashQueryBound (M := M) (Commit := Fin 3 → G) (Chal := F)
      (S' := (Fin 3 → G) × (Fin 4 → F)) (oa := adv.main y) qS qH) :
    let : SampleableType (Fin 4 → F) := SampleableType.ofFintype (Fin 4 → F)
    let A := showDirectLockedMatrix g h hNf x2Pub x3G uP
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    let red := FiatShamir.cmaReduction (linearEqSigma A (F := F)) hr M (linearEqSimTranscript A) adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] :=
  linearEqSigma_adaptive_euf_cma (showDirectLockedMatrix g h hNf x2Pub x3G uP) 2 0 hg hr adv qS qH hQ

theorem showDirectUnlocked_adaptive_euf_cma (g h hNf x2Pub uP : G)
    (hg : Function.Bijective (· • hNf : F → G))
    (hr : GenerableRelation (Fin 3 → G) (Fin 3 → F)
      (fun y x => decide (linearMapG (showDirectUnlockedMatrix g h hNf x2Pub uP) x = y)))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (linearEqSigma (showDirectUnlockedMatrix g h hNf x2Pub uP) (F := F)) hr M))
    (qS qH : ℕ)
    (hQ : ∀ y, FiatShamir.signHashQueryBound (M := M) (Commit := Fin 3 → G) (Chal := F)
      (S' := (Fin 3 → G) × (Fin 3 → F)) (oa := adv.main y) qS qH) :
    let : SampleableType (Fin 3 → F) := SampleableType.ofFintype (Fin 3 → F)
    let A := showDirectUnlockedMatrix g h hNf x2Pub uP
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    let red := FiatShamir.cmaReduction (linearEqSigma A (F := F)) hr M (linearEqSimTranscript A) adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] :=
  linearEqSigma_adaptive_euf_cma (showDirectUnlockedMatrix g h hNf x2Pub uP) 2 0 hg hr adv qS qH hQ

theorem showHidden_adaptive_euf_cma (g h hNf x1Pub x2Pub x3G uP : G)
    (hg : Function.Bijective (· • g : F → G))
    (hr : GenerableRelation (Fin 5 → G) (Fin 7 → F)
      (fun y x => decide (linearMapG (showHiddenMatrix g h hNf x1Pub x2Pub x3G uP) x = y)))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (linearEqSigma (showHiddenMatrix g h hNf x1Pub x2Pub x3G uP) (F := F)) hr M))
    (qS qH : ℕ)
    (hQ : ∀ y, FiatShamir.signHashQueryBound (M := M) (Commit := Fin 5 → G) (Chal := F)
      (S' := (Fin 5 → G) × (Fin 7 → F)) (oa := adv.main y) qS qH) :
    let : SampleableType (Fin 7 → F) := SampleableType.ofFintype (Fin 7 → F)
    let A := showHiddenMatrix g h hNf x1Pub x2Pub x3G uP
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    let red := FiatShamir.cmaReduction (linearEqSigma A (F := F)) hr M (linearEqSimTranscript A) adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] :=
  linearEqSigma_adaptive_euf_cma (showHiddenMatrix g h hNf x1Pub x2Pub x3G uP) 4 0 hg hr adv qS qH hQ

theorem ct1PedBind_adaptive_euf_cma (g h userPk : G) (hg : Function.Bijective (· • g : F → G))
    (hr : GenerableRelation (Fin 2 → G) (Fin 1 → F)
      (fun y x => decide (linearMapG (ct1PedBindMatrix g h userPk) x = y)))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (linearEqSigma (ct1PedBindMatrix g h userPk) (F := F)) hr M))
    (qS qH : ℕ)
    (hQ : ∀ y, FiatShamir.signHashQueryBound (M := M) (Commit := Fin 2 → G) (Chal := F)
      (S' := (Fin 2 → G) × (Fin 1 → F)) (oa := adv.main y) qS qH) :
    let : SampleableType (Fin 1 → F) := SampleableType.ofFintype (Fin 1 → F)
    let A := ct1PedBindMatrix g h userPk
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    let red := FiatShamir.cmaReduction (linearEqSigma A (F := F)) hr M (linearEqSimTranscript A) adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] :=
  linearEqSigma_adaptive_euf_cma (ct1PedBindMatrix g h userPk) 1 0 hg hr adv qS qH hQ

theorem reissueBalance_adaptive_euf_cma (h : G) (hh : Function.Bijective (· • h : F → G))
    (hr : GenerableRelation (Fin 1 → G) (Fin 1 → F)
      (fun y x => decide (linearMapG (reissueBalanceMatrix h) x = y)))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (linearEqSigma (reissueBalanceMatrix h) (F := F)) hr M))
    (qS qH : ℕ)
    (hQ : ∀ y, FiatShamir.signHashQueryBound (M := M) (Commit := Fin 1 → G) (Chal := F)
      (S' := (Fin 1 → G) × (Fin 1 → F)) (oa := adv.main y) qS qH) :
    let : SampleableType (Fin 1 → F) := SampleableType.ofFintype (Fin 1 → F)
    let A := reissueBalanceMatrix h
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    let red := FiatShamir.cmaReduction (linearEqSigma A (F := F)) hr M (linearEqSimTranscript A) adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] :=
  linearEqSigma_adaptive_euf_cma (reissueBalanceMatrix h) 0 0 hh hr adv qS qH hQ

/-- Concrete `secp256k1` (`ZMod SECP_N`) adaptive ROM knowledge extraction for `ShowHidden`. -/
theorem secp256k1_showHidden_knowledge_extraction
    {Gs : Type} [AddCommGroup Gs] [Module (ZMod ArkPrivacy.SECP_N) Gs] [DecidableEq Gs]
    (g h hNf x1Pub x2Pub x3G uP : Gs)
    (hr : GenerableRelation (Fin 5 → Gs) (Fin 7 → ZMod ArkPrivacy.SECP_N)
      (fun y x => decide (linearMapG (showHiddenMatrix g h hNf x1Pub x2Pub x3G uP) x = y)))
    (prover : FiatShamir.KnowledgeProver (Fin 5 → Gs) (Fin 5 → Gs)
      (ZMod ArkPrivacy.SECP_N) (Fin 7 → ZMod ArkPrivacy.SECP_N) M)
    (y : Fin 5 → Gs) (msg : M) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover y msg) Q) :
    let : SampleableType (Fin 7 → ZMod ArkPrivacy.SECP_N) :=
      SampleableType.ofFintype (Fin 7 → ZMod ArkPrivacy.SECP_N)
    let A := showHiddenMatrix g h hNf x1Pub x2Pub x3G uP
    let acc := FiatShamir.knowledgeAcceptance
      (linearEqSigma A (F := ZMod ArkPrivacy.SECP_N)) hr M prover y msg
    let ext := FiatShamir.knowledgeExtractor
      (linearEqSigma A (F := ZMod ArkPrivacy.SECP_N)) hr M prover msg Q y
    acc * (acc / (Q + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod ArkPrivacy.SECP_N)) ≤
      Pr{let x ← ext}[decide (linearMapG A x = y) = true] :=
  linearEqSigma_knowledge_extraction (showHiddenMatrix g h hNf x1Pub x2Pub x3G uP)
    hr prover y msg Q hQ

/-- Concrete NIST `P-521` (`ZMod P521_N`) adaptive ROM knowledge extraction for `ShowHidden`. -/
theorem p521_showHidden_knowledge_extraction
    {Gp : Type} [AddCommGroup Gp] [Module (ZMod ArkPrivacy.P521_N) Gp] [DecidableEq Gp]
    (g h hNf x1Pub x2Pub x3G uP : Gp)
    (hr : GenerableRelation (Fin 5 → Gp) (Fin 7 → ZMod ArkPrivacy.P521_N)
      (fun y x => decide (linearMapG (showHiddenMatrix g h hNf x1Pub x2Pub x3G uP) x = y)))
    (prover : FiatShamir.KnowledgeProver (Fin 5 → Gp) (Fin 5 → Gp)
      (ZMod ArkPrivacy.P521_N) (Fin 7 → ZMod ArkPrivacy.P521_N) M)
    (y : Fin 5 → Gp) (msg : M) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover y msg) Q) :
    let : SampleableType (Fin 7 → ZMod ArkPrivacy.P521_N) :=
      SampleableType.ofFintype (Fin 7 → ZMod ArkPrivacy.P521_N)
    let A := showHiddenMatrix g h hNf x1Pub x2Pub x3G uP
    let acc := FiatShamir.knowledgeAcceptance
      (linearEqSigma A (F := ZMod ArkPrivacy.P521_N)) hr M prover y msg
    let ext := FiatShamir.knowledgeExtractor
      (linearEqSigma A (F := ZMod ArkPrivacy.P521_N)) hr M prover msg Q y
    acc * (acc / (Q + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod ArkPrivacy.P521_N)) ≤
      Pr{let x ← ext}[decide (linearMapG A x = y) = true] :=
  linearEqSigma_knowledge_extraction (showHiddenMatrix g h hNf x1Pub x2Pub x3G uP)
    hr prover y msg Q hQ

/-- Concrete `secp256k1` (`ZMod SECP_N`) fixed-statement adaptive-RO knowledge extraction for `HonestIssue` (`12 × 8`). -/
theorem secp256k1_honestIssue_knowledge_extraction
    {Gs : Type} [AddCommGroup Gs] [Module (ZMod ArkPrivacy.SECP_N) Gs] [DecidableEq Gs]
    (g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt : Gs)
    (hr : GenerableRelation (Fin 12 → Gs) (Fin 8 → ZMod ArkPrivacy.SECP_N)
      (fun y x => decide (linearMapG
        (honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt) x = y)))
    (prover : FiatShamir.KnowledgeProver (Fin 12 → Gs) (Fin 12 → Gs)
      (ZMod ArkPrivacy.SECP_N) (Fin 8 → ZMod ArkPrivacy.SECP_N) M)
    (y : Fin 12 → Gs) (msg : M) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover y msg) Q) :
    let : SampleableType (Fin 8 → ZMod ArkPrivacy.SECP_N) :=
      SampleableType.ofFintype (Fin 8 → ZMod ArkPrivacy.SECP_N)
    let A := honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt
    let acc := FiatShamir.knowledgeAcceptance
      (linearEqSigma A (F := ZMod ArkPrivacy.SECP_N)) hr M prover y msg
    let ext := FiatShamir.knowledgeExtractor
      (linearEqSigma A (F := ZMod ArkPrivacy.SECP_N)) hr M prover msg Q y
    acc * (acc / (Q + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod ArkPrivacy.SECP_N)) ≤
      Pr{let x ← ext}[decide (linearMapG A x = y) = true] :=
  linearEqSigma_knowledge_extraction
    (honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt)
    hr prover y msg Q hQ

/-- Concrete NIST `P-521` (`ZMod P521_N`) fixed-statement adaptive-RO knowledge extraction for `HonestIssue` (`12 × 8`). -/
theorem p521_honestIssue_knowledge_extraction
    {Gp : Type} [AddCommGroup Gp] [Module (ZMod ArkPrivacy.P521_N) Gp] [DecidableEq Gp]
    (g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt : Gp)
    (hr : GenerableRelation (Fin 12 → Gp) (Fin 8 → ZMod ArkPrivacy.P521_N)
      (fun y x => decide (linearMapG
        (honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt) x = y)))
    (prover : FiatShamir.KnowledgeProver (Fin 12 → Gp) (Fin 12 → Gp)
      (ZMod ArkPrivacy.P521_N) (Fin 8 → ZMod ArkPrivacy.P521_N) M)
    (y : Fin 12 → Gp) (msg : M) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover y msg) Q) :
    let : SampleableType (Fin 8 → ZMod ArkPrivacy.P521_N) :=
      SampleableType.ofFintype (Fin 8 → ZMod ArkPrivacy.P521_N)
    let A := honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt
    let acc := FiatShamir.knowledgeAcceptance
      (linearEqSigma A (F := ZMod ArkPrivacy.P521_N)) hr M prover y msg
    let ext := FiatShamir.knowledgeExtractor
      (linearEqSigma A (F := ZMod ArkPrivacy.P521_N)) hr M prover msg Q y
    acc * (acc / (Q + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod ArkPrivacy.P521_N)) ≤
      Pr{let x ← ext}[decide (linearMapG A x = y) = true] :=
  linearEqSigma_knowledge_extraction
    (honestIssueMatrix g h cX0 x1Pub x2Pub kU ct1C1 ct1C2 ct2C1 ct2C2PlusS yPt)
    hr prover y msg Q hQ

end ConcreteSecurity

end BarkShieldVcv.AdaptiveSigmaProtocols
