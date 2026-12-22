/-
  ArkPrivacyLean.ZeroKnowledgeSimulation
  ======================================
  Formal Special Honest-Verifier Zero-Knowledge (SHVZK) and WHIR-STARK Linear
  Mask-Oracle HVZK proofs over arbitrary prime-order cyclic groups `[PrimeOrder q]`
  and `[PrimeGroup G q]` (plus arbitrary prime fields `IsPrime p` such as KoalaBear
  `KOALA_P = 2^31 - 2^24 + 1`).

  Pure Lean 4 (`v4.33.1`, `autoImplicit := false`, ZERO Mathlib, ZERO `VCVio`,
  ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).

  What IS formally proved here:
    1. Exact Statistical Indistinguishability & Perfect Simulation Framework
       (`exactDistEq` / `PerfectIdentical`):
       - Equivalence relation (`exactDistEq_refl`, `exactDistEq_symm`, `exactDistEq_trans`),
         equal support size (`exactDistEq_length`), post-processing invariance (`exactDistEq_map`),
         zero game-hopping advantage (`exactDistEq_advNum_zero`), and exact `Nat`-observable
         expectation equality (`exactDistEq_sum_nat`).
       - Exact Fubini swap (`countTrue_prodSpace_swap`) and both independent & adaptive
         Sequential Composition of Perfect Simulators (`exactDistEq_prod`, `exactDistEq_bind`).
       - Bijection transport (`exactDistEq_of_transport`, `exactDistEq_of_bijection`) lifted to
         product spaces `(Fin q)^2`, `(Fin q)^3`, `(Fin q)^4`, `(Fin q)^5`, `(Fin q)^6`.
    2. Exact SHVZK Simulator for Schnorr / DLog Proof of Knowledge (and Taproot PTLC
       Adaptor Pre-Signatures from `PtlcBridge`):
       - `schnorrSim_verifies`, `schnorr_shvzk_perfect`, `schnorr_shvzk_perfect_count`,
         `ptlcPreSignSim_verifies`, `ptlc_presig_shvzk_perfect`.
    3. Exact SHVZK Simulator & Full Issuer-Unlinkability for Blinded CMZ14 `ShowPresentation`
       (`kvac.rs:777-963`) & Pedersen/Okamoto Balance Opening:
       - `pedersenOpenSim_verifies`, `kvacShow_pedersen_shvzk_perfect`,
         `kvacShow5EqSim_verifies`, `kvacShow5EqSim_verifies_5eq`,
         `kvacShow_5eq_shvzk_perfect` (hidden-`m1` 5-equation Sigma SHVZK over `(Fin q)^6`).
       - `kvacShow_presentation_blindness_perfect`, `kvacShow_full_issuer_unlinkability_perfect`,
         `kvacShow_full_issuer_unlinkability_two_creds`: full CMZ14 presentation blindness over
         `t ∈ Z_q*` (`uBar ≠ O`) and `(z1, z2, r, rho) ∈ Z_q^4` composed via `exactDistEq_bind`
         with `kvacShow_5eq_shvzk_perfect`, proving the ENTIRE `(pres, ann, chal, resp)` view
         has exact zero statistical distance from a simulator given ONLY `(sk, nf)`!
       - `kvacShowRevealM1Sim_verifies`, `kvacShowRevealM1Sim_verifies_eqs`,
         `kvacShow_revealM1_shvzk_perfect`: `reveal_m1 = true` (Anti-DoS mode, `s_m1 = 0`)
         SHVZK over `(Fin q)^5` matching `kvac.rs:823-834, 924-931` verbatim!
    4. Exact SHVZK Simulator for the 9-Equation `HonestIssue` Sigma Protocol
       (directly connected to `KvacSoundness.lean`'s `verifyHonestIssueAnnouncements` and
       `honest_issue_sigma_9eq_complete`):
       - `honestIssueSim_verifies`, `honestIssueSim_verifies_9eq`, `honestIssue_shvzk_perfect`.
    5. Exact HVZK for Bulletproofs Polynomial Blinding & Conditional WHIR-STARK / CFS17 Linear Mask-Oracle:
       - `bulletproof_poly_blinding_shvzk`, `bulletproof_poly_sim_verifies`,
         `bulletproof_poly_transcript_shvzk_perfect` (using computable `Forking.scalarInv`).
       - `whir_cfs17_mask_perfect_hiding`, `whir_cfs17_witness_indistinguishable`,
         `whir_hvzk_mask_perfect_hiding`, `whir_full_rank_mask_perfect_hiding`,
         `whir_koala_hvzk_mask_perfect_hiding`, `whir_koala_ext5_hvzk_mask_perfect_hiding`
         (scope: conditional HVZK assuming an independent uniform mask vector / full-rank linear
         blinding map `M`; does NOT formally prove full-rankness of `spartan_whir.rs`'s 3.125%
         `subcube_blind_start` layout).
    6. Unconditional `secp256k1` Concrete Instantiations (auto-discharging `[PrimeOrder SECP_N]`
       via `Primality.instPrimeSecpN`) & Explicit-Hypothesis `NIST P-521` Instantiations:
       - `secp256k1_kvacShow_5eq_shvzk_perfect`, `secp256k1_kvacShow_full_issuer_unlinkability_perfect`,
         `secp256k1_kvacShow_revealM1_shvzk_perfect`, `secp256k1_honest_issue_shvzk_perfect`,
         `secp256k1_schnorr_shvzk_perfect`, `secp256k1_kvacShow_pedersen_shvzk_perfect`,
         `secp256k1_bulletproof_poly_blinding_shvzk`, `secp256k1_bulletproof_poly_transcript_shvzk_perfect`,
         `secp256k1_whir_cfs17_mask_perfect_hiding`,
         `p521_kvacShow_5eq_shvzk_perfect`, `p521_honest_issue_shvzk_perfect`,
         `p521_bulletproof_poly_blinding_shvzk`.
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.KvacSoundness
import ArkPrivacyLean.GameHopping
import ArkPrivacyLean.PtlcBridge
import ArkPrivacyLean.ForkingLemma
import ArkPrivacyLean.LucasPrimality
import ArkPrivacyLean.WhirSoundnessComposition

namespace ArkPrivacy.ZK

open PrimeGroup
open Games

/-! ### 1. Exact Statistical Indistinguishability & Perfect Simulation Framework -/

/--
  **Exact Statistical Indistinguishability (`exactDistEq`):**
  Two finite sample distributions `realList` and `simList` over `α` are perfectly
  identically distributed iff EVERY (unbounded, possibly quantum or non-uniform)
  Boolean distinguisher `D : α → Bool` accepts with the exact same count.
  (Implies exact zero statistical / total-variation distance.)
-/
def exactDistEq {α : Type} (realList simList : List α) : Prop :=
  ∀ (D : α → Bool), countTrue realList D = countTrue simList D

/-- Readable alias emphasizing exact zero statistical distance against all distinguishers. -/
abbrev PerfectIdentical {α : Type} (realList simList : List α) : Prop :=
  exactDistEq realList simList

theorem exactDistEq_refl {α : Type} (xs : List α) : exactDistEq xs xs :=
  fun _ => rfl

theorem exactDistEq_symm {α : Type} {xs ys : List α} (h : exactDistEq xs ys) :
    exactDistEq ys xs :=
  fun D => (h D).symm

theorem exactDistEq_trans {α : Type} {xs ys zs : List α}
    (h1 : exactDistEq xs ys) (h2 : exactDistEq ys zs) :
    exactDistEq xs zs :=
  fun D => (h1 D).trans (h2 D)

/-- Identically distributed sample spaces necessarily have identical cardinalities. -/
theorem exactDistEq_length {α : Type} {xs ys : List α} (h : exactDistEq xs ys) :
    xs.length = ys.length := by
  have hT := h (fun _ => true)
  rw [countTrue_const_true, countTrue_const_true] at hT
  exact hT

/-- Exact post-processing / data-processing invariance for any deterministic function `f`. -/
theorem exactDistEq_map {α β : Type} {xs ys : List α} (f : α → β)
    (h : exactDistEq xs ys) :
    exactDistEq (xs.map f) (ys.map f) := by
  intro D
  rw [countTrue_map, countTrue_map]
  exact h (D ∘ f)

/-- Zero game-hopping distinguishing advantage numerator (`advNum = 0`) under `exactDistEq`. -/
theorem exactDistEq_advNum_zero {α β : Type} {space : List α} {f g : α → β}
    (h : exactDistEq (space.map f) (space.map g)) (D : β → Bool) :
    advNum space (D ∘ f) (D ∘ g) = 0 := by
  unfold advNum
  have hEq : countTrue space (D ∘ f) = countTrue space (D ∘ g) := by
    rw [← countTrue_map, ← countTrue_map]
    exact h D
  rw [hEq]
  omega

/-- Exact Fubini theorem for finite Cartesian product counting `prodSpace`. -/
theorem countTrue_prodSpace_swap {α β : Type} (xs : List α) (ys : List β) (ev : α × β → Bool) :
    countTrue (prodSpace xs ys) ev = countTrue (prodSpace ys xs) (fun p => ev (p.2, p.1)) := by
  induction xs with
  | nil =>
    rw [countTrue_prodSpace, countTrue_prodSpace]
    simp only [List.map_nil, List.sum_nil]
    have hZero : (ys.map (fun b => countTrue ([] : List α) (fun a => ev (a, b)))).sum = 0 := by
      have hCongr :
          (ys.map (fun b => countTrue ([] : List α) (fun a => ev (a, b)))).sum =
          (ys.map (fun _ => 0)).sum := by
        apply sum_map_congr
        intro _ _
        rfl
      rw [hCongr, sum_map_const, Nat.mul_zero]
    exact hZero.symm
  | cons a t ih =>
    rw [countTrue_prodSpace]
    simp only [List.map_cons, List.sum_cons]
    rw [← countTrue_prodSpace, ih, countTrue_prodSpace, countTrue_eq_sum_ite, ← sum_map_add]
    rw [countTrue_prodSpace]
    apply sum_map_congr
    intro b _
    rw [countTrue_cons]

theorem prodSpace_map {α β γ δ : Type}
    (xs : List α) (ys : List β) (f : α → γ) (g : β → δ) :
    prodSpace (xs.map f) (ys.map g) = (prodSpace xs ys).map (fun p => (f p.1, g p.2)) := by
  unfold prodSpace
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih,
        List.map_map, List.map_map]
    rfl

private def listMax : List Nat → Nat
  | [] => 0
  | n :: ns => max n (listMax ns)

private theorem le_listMax {n : Nat} {ns : List Nat} (h : n ∈ ns) : n ≤ listMax ns := by
  induction ns with
  | nil => cases h
  | cons a t ih =>
    simp only [listMax]
    rcases List.mem_cons.mp h with rfl | hMem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hMem) (Nat.le_max_right _ _)

private theorem countTrue_range_lt :
    ∀ (M n : Nat), n ≤ M → countTrue (List.range M) (fun k => decide (k < n)) = n
  | 0, n, h => by
    have hn : n = 0 := by omega
    subst hn
    rfl
  | M + 1, n, h => by
    rw [List.range_succ, countTrue_append]
    by_cases hLe : n ≤ M
    · have hLast : countTrue [M] (fun k => decide (k < n)) = 0 := by
        rw [countTrue_cons, countTrue_nil]
        have hNot : ¬ (M < n) := by omega
        simp [hNot]
      rw [hLast, Nat.add_zero]
      exact countTrue_range_lt M n hLe
    · have hn : n = M + 1 := by omega
      subst hn
      have hAll : countTrue (List.range M) (fun k => decide (k < M + 1)) = M := by
        have hEq :
            countTrue (List.range M) (fun k => decide (k < M + 1)) =
            countTrue (List.range M) (fun _ => true) := by
          apply countTrue_congr
          intro k hk
          have hkLt : k < M := List.mem_range.mp hk
          simp [Nat.lt_succ_of_lt hkLt]
        rw [hEq, countTrue_const_true, List.length_range]
      have hLast : countTrue [M] (fun k => decide (k < M + 1)) = 1 := by
        rw [countTrue_cons, countTrue_nil]
        simp
      rw [hAll, hLast]

/--
  **Exact Expectation Equality for Arbitrary `Nat`-Valued Observables:**
  If `exactDistEq xs ys`, then EVERY `f : α → Nat` has the exact same sum over `xs` and `ys`.
-/
theorem exactDistEq_sum_nat {α : Type} {xs ys : List α} (h : exactDistEq xs ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  let M : Nat := max (listMax (xs.map f)) (listMax (ys.map f))
  have hXs : (xs.map f).sum =
      countTrue (prodSpace xs (List.range M)) (fun p => decide (p.2 < f p.1)) := by
    rw [countTrue_prodSpace]
    apply sum_map_congr
    intro a ha
    have haLe : f a ≤ M :=
      Nat.le_trans (le_listMax (List.mem_map_of_mem ha)) (Nat.le_max_left _ _)
    exact (countTrue_range_lt M (f a) haLe).symm
  have hYs : (ys.map f).sum =
      countTrue (prodSpace ys (List.range M)) (fun p => decide (p.2 < f p.1)) := by
    rw [countTrue_prodSpace]
    apply sum_map_congr
    intro a ha
    have haLe : f a ≤ M :=
      Nat.le_trans (le_listMax (List.mem_map_of_mem ha)) (Nat.le_max_right _ _)
    exact (countTrue_range_lt M (f a) haLe).symm
  rw [hXs, hYs, countTrue_prodSpace_swap xs (List.range M),
      countTrue_prodSpace_swap ys (List.range M),
      countTrue_prodSpace, countTrue_prodSpace]
  apply sum_map_congr
  intro k _
  exact h (fun a => decide (k < f a))

/--
  **Theorem 1a (Sequential Composition of Independent Perfect Simulators):**
  If `real1 ≈ sim1` and `real2 ≈ sim2` with exact zero statistical distance, then their
  independent joint distributions `prodSpace real1 real2` and `prodSpace sim1 sim2` have
  exact zero statistical distance for every unbounded distinguisher `D : α × β → Bool`.
-/
theorem exactDistEq_prod {α β : Type}
    {real1 sim1 : List α} {real2 sim2 : List β}
    (h1 : exactDistEq real1 sim1)
    (h2 : exactDistEq real2 sim2) :
    exactDistEq (prodSpace real1 real2) (prodSpace sim1 sim2) := by
  intro D
  have hStep1 :
      countTrue (prodSpace real1 real2) D =
      countTrue (prodSpace real1 sim2) D := by
    rw [countTrue_prodSpace, countTrue_prodSpace]
    apply sum_map_congr
    intro a _
    exact h2 (fun b => D (a, b))
  have hStep2 :
      countTrue (prodSpace real1 sim2) D =
      countTrue (prodSpace sim1 sim2) D := by
    rw [countTrue_prodSpace_swap real1 sim2, countTrue_prodSpace_swap sim1 sim2,
        countTrue_prodSpace, countTrue_prodSpace]
    apply sum_map_congr
    intro b _
    exact h1 (fun a => D (a, b))
  exact hStep1.trans hStep2

/-- Adaptive sequential product space where Stage 2 samples from `k a` given Stage 1 output `a`. -/
def bindSpace {α β : Type} (xs : List α) (k : α → List β) : List (α × β) :=
  xs.flatMap (fun a => (k a).map (fun b => (a, b)))

theorem countTrue_bindSpace {α β : Type} (xs : List α) (k : α → List β) (ev : α × β → Bool) :
    countTrue (bindSpace xs k) ev =
    (xs.map (fun a => countTrue (k a) (fun b => ev (a, b)))).sum := by
  unfold bindSpace
  induction xs with
  | nil => simp [countTrue]
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [countTrue_append, countTrue_map, ih]
    rfl

/--
  **Theorem 1b (Adaptive Sequential Composition of Perfect Simulators):**
  Even when Stage 2's transcript distribution depends arbitrarily on Stage 1's transcript `a`,
  if Stage 1 is perfectly simulated (`exactDistEq real1 sim1`) and Stage 2 is perfectly
  simulated for every Stage 1 output (`∀ a, exactDistEq (real2 a) (sim2 a)`), then the
  composed joint transcript distribution has exact zero statistical distance.
-/
theorem exactDistEq_bind {α β : Type}
    {real1 sim1 : List α} {real2 sim2 : α → List β}
    (h1 : exactDistEq real1 sim1)
    (h2 : ∀ a : α, exactDistEq (real2 a) (sim2 a)) :
    exactDistEq (bindSpace real1 real2) (bindSpace sim1 sim2) := by
  intro D
  rw [countTrue_bindSpace, countTrue_bindSpace]
  have hStep1 :
      (real1.map (fun a => countTrue (real2 a) (fun b => D (a, b)))).sum =
      (real1.map (fun a => countTrue (sim2 a) (fun b => D (a, b)))).sum := by
    apply sum_map_congr
    intro a _
    exact h2 a (fun b => D (a, b))
  rw [hStep1]
  exact exactDistEq_sum_nat h1 (fun a => countTrue (sim2 a) (fun b => D (a, b)))

/-- General transport theorem: if `bij` pushes `space1` identically onto `space2` and
    `realFn x = simFn (bij x)` on `space1`, then `realFn` and `simFn` are identically distributed. -/
theorem exactDistEq_of_transport {α β γ : Type}
    (space1 : List α) (space2 : List β)
    (realFn : α → γ) (simFn : β → γ) (bij : α → β)
    (hBij : exactDistEq (space1.map bij) space2)
    (hEq : ∀ x ∈ space1, realFn x = simFn (bij x)) :
    exactDistEq (space1.map realFn) (space2.map simFn) := by
  intro D
  rw [countTrue_map, countTrue_map]
  have hCongr :
      countTrue space1 (D ∘ realFn) =
      countTrue space1 ((D ∘ simFn) ∘ bij) := by
    apply countTrue_congr
    intro x hx
    simp only [Function.comp_apply, hEq x hx]
  rw [hCongr, ← countTrue_map]
  exact hBij (D ∘ simFn)

/-- Any bijection on `Fin q` preserves the exact uniform distribution `List.finRange q`. -/
theorem exactDistEq_finRange_bijection {q : Nat} (f g : Fin q → Fin q)
    (hfg : ∀ x : Fin q, g (f x) = x)
    (hgf : ∀ y : Fin q, f (g y) = y) :
    exactDistEq ((List.finRange q).map f) (List.finRange q) := by
  intro D
  rw [countTrue_map]
  exact countTrue_bijection f g hfg hgf D

/-- Lifting `countTrue_bijection` over `List.finRange q` to arbitrary transcript maps. -/
theorem exactDistEq_of_bijection {q : Nat} {α : Type}
    (realFn simFn : Fin q → α) (f g : Fin q → Fin q)
    (hfg : ∀ x : Fin q, g (f x) = x)
    (hgf : ∀ y : Fin q, f (g y) = y)
    (hEq : ∀ x : Fin q, realFn x = simFn (f x)) :
    exactDistEq ((List.finRange q).map realFn) ((List.finRange q).map simFn) :=
  exactDistEq_of_transport (List.finRange q) (List.finRange q) realFn simFn f
    (exactDistEq_finRange_bijection f g hfg hgf)
    (fun x _ => hEq x)

/-! #### Product Spaces `(Fin q)^k` (`k = 2, 3, 4, 5, 6`) & Multi-Coordinate Bijections -/

/-- Uniform finite sample space `(Fin q)^2` (reuses `Games.abSpace`). -/
abbrev finSpace2 (q : Nat) : List (Fin q × Fin q) := abSpace q

/-- Uniform finite sample space `(Fin q)^3` (reuses `Games.ddhSpace`). -/
abbrev finSpace3 (q : Nat) : List (Fin q × Fin q × Fin q) := ddhSpace q

/-- Uniform finite sample space `(Fin q)^4`. -/
def finSpace4 (q : Nat) : List (Fin q × Fin q × Fin q × Fin q) :=
  prodSpace (List.finRange q) (finSpace3 q)

/-- Uniform finite sample space `(Fin q)^5` (used for the 5-response 9-equation `HonestIssue` Sigma protocol). -/
def finSpace5 (q : Nat) : List (Fin q × Fin q × Fin q × Fin q × Fin q) :=
  prodSpace (List.finRange q) (finSpace4 q)

/-- Uniform finite sample space `(Fin q)^6` (used for the 6-response 5-equation blinded CMZ14 `Show` Sigma protocol). -/
def finSpace6 (q : Nat) : List (Fin q × Fin q × Fin q × Fin q × Fin q × Fin q) :=
  prodSpace (List.finRange q) (finSpace5 q)

theorem finSpace4_length (q : Nat) : (finSpace4 q).length = q ^ 4 := by
  unfold finSpace4
  rw [prodSpace_length, List.length_finRange, ddhSpace_length, Nat.mul_comm, ← Nat.pow_succ]

theorem finSpace5_length (q : Nat) : (finSpace5 q).length = q ^ 5 := by
  unfold finSpace5
  rw [prodSpace_length, List.length_finRange, finSpace4_length, Nat.mul_comm, ← Nat.pow_succ]

theorem finSpace6_length (q : Nat) : (finSpace6 q).length = q ^ 6 := by
  unfold finSpace6
  rw [prodSpace_length, List.length_finRange, finSpace5_length, Nat.mul_comm, ← Nat.pow_succ]

theorem exactDistEq_of_bijection_prod2 {q : Nat} {α : Type}
    (realFn simFn : Fin q × Fin q → α)
    (f1 g1 f2 g2 : Fin q → Fin q)
    (hfg1 : ∀ x, g1 (f1 x) = x) (hgf1 : ∀ y, f1 (g1 y) = y)
    (hfg2 : ∀ x, g2 (f2 x) = x) (hgf2 : ∀ y, f2 (g2 y) = y)
    (hEq : ∀ p : Fin q × Fin q, realFn p = simFn (f1 p.1, f2 p.2)) :
    exactDistEq ((finSpace2 q).map realFn) ((finSpace2 q).map simFn) := by
  have hBij : exactDistEq ((finSpace2 q).map (fun p => (f1 p.1, f2 p.2))) (finSpace2 q) := by
    unfold finSpace2 abSpace
    rw [← prodSpace_map]
    exact exactDistEq_prod
      (exactDistEq_finRange_bijection f1 g1 hfg1 hgf1)
      (exactDistEq_finRange_bijection f2 g2 hfg2 hgf2)
  exact exactDistEq_of_transport (finSpace2 q) (finSpace2 q) realFn simFn
    (fun p => (f1 p.1, f2 p.2)) hBij (fun p _ => hEq p)

theorem exactDistEq_of_bijection_prod3 {q : Nat} {α : Type}
    (realFn simFn : Fin q × Fin q × Fin q → α)
    (f1 g1 f2 g2 f3 g3 : Fin q → Fin q)
    (hfg1 : ∀ x, g1 (f1 x) = x) (hgf1 : ∀ y, f1 (g1 y) = y)
    (hfg2 : ∀ x, g2 (f2 x) = x) (hgf2 : ∀ y, f2 (g2 y) = y)
    (hfg3 : ∀ x, g3 (f3 x) = x) (hgf3 : ∀ y, f3 (g3 y) = y)
    (hEq : ∀ p : Fin q × Fin q × Fin q, realFn p = simFn (f1 p.1, f2 p.2.1, f3 p.2.2)) :
    exactDistEq ((finSpace3 q).map realFn) ((finSpace3 q).map simFn) := by
  have h23 :
      exactDistEq
        ((prodSpace (List.finRange q) (List.finRange q)).map (fun p => (f2 p.1, f3 p.2)))
        (prodSpace (List.finRange q) (List.finRange q)) := by
    rw [← prodSpace_map]
    exact exactDistEq_prod
      (exactDistEq_finRange_bijection f2 g2 hfg2 hgf2)
      (exactDistEq_finRange_bijection f3 g3 hfg3 hgf3)
  have hBij : exactDistEq
      ((finSpace3 q).map (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2))) (finSpace3 q) := by
    unfold finSpace3 ddhSpace
    have hMap :
        (prodSpace (List.finRange q) (prodSpace (List.finRange q) (List.finRange q))).map
          (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2)) =
        prodSpace ((List.finRange q).map f1)
          ((prodSpace (List.finRange q) (List.finRange q)).map (fun p => (f2 p.1, f3 p.2))) := by
      rw [prodSpace_map]
    rw [hMap]
    exact exactDistEq_prod (exactDistEq_finRange_bijection f1 g1 hfg1 hgf1) h23
  exact exactDistEq_of_transport (finSpace3 q) (finSpace3 q) realFn simFn
    (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2)) hBij (fun p _ => hEq p)

theorem exactDistEq_of_bijection_prod4 {q : Nat} {α : Type}
    (realFn simFn : Fin q × Fin q × Fin q × Fin q → α)
    (f1 g1 f2 g2 f3 g3 f4 g4 : Fin q → Fin q)
    (hfg1 : ∀ x, g1 (f1 x) = x) (hgf1 : ∀ y, f1 (g1 y) = y)
    (hfg2 : ∀ x, g2 (f2 x) = x) (hgf2 : ∀ y, f2 (g2 y) = y)
    (hfg3 : ∀ x, g3 (f3 x) = x) (hgf3 : ∀ y, f3 (g3 y) = y)
    (hfg4 : ∀ x, g4 (f4 x) = x) (hgf4 : ∀ y, f4 (g4 y) = y)
    (hEq : ∀ p : Fin q × Fin q × Fin q × Fin q,
      realFn p = simFn (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2)) :
    exactDistEq ((finSpace4 q).map realFn) ((finSpace4 q).map simFn) := by
  have h234 :
      exactDistEq
        ((finSpace3 q).map (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2)))
        (finSpace3 q) := by
    have h := exactDistEq_of_bijection_prod3
      (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2)) id
      f2 g2 f3 g3 f4 g4 hfg2 hgf2 hfg3 hgf3 hfg4 hgf4 (fun _ => rfl)
    simpa only [List.map_id] using h
  have hBij :
      exactDistEq
        ((finSpace4 q).map (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2)))
        (finSpace4 q) := by
    unfold finSpace4
    have hMap :
        (prodSpace (List.finRange q) (finSpace3 q)).map
          (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2)) =
        prodSpace ((List.finRange q).map f1)
          ((finSpace3 q).map (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2))) := by
      rw [prodSpace_map]
    rw [hMap]
    exact exactDistEq_prod (exactDistEq_finRange_bijection f1 g1 hfg1 hgf1) h234
  exact exactDistEq_of_transport (finSpace4 q) (finSpace4 q) realFn simFn
    (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2)) hBij (fun p _ => hEq p)

theorem exactDistEq_of_bijection_prod5 {q : Nat} {α : Type}
    (realFn simFn : Fin q × Fin q × Fin q × Fin q × Fin q → α)
    (f1 g1 f2 g2 f3 g3 f4 g4 f5 g5 : Fin q → Fin q)
    (hfg1 : ∀ x, g1 (f1 x) = x) (hgf1 : ∀ y, f1 (g1 y) = y)
    (hfg2 : ∀ x, g2 (f2 x) = x) (hgf2 : ∀ y, f2 (g2 y) = y)
    (hfg3 : ∀ x, g3 (f3 x) = x) (hgf3 : ∀ y, f3 (g3 y) = y)
    (hfg4 : ∀ x, g4 (f4 x) = x) (hgf4 : ∀ y, f4 (g4 y) = y)
    (hfg5 : ∀ x, g5 (f5 x) = x) (hgf5 : ∀ y, f5 (g5 y) = y)
    (hEq : ∀ p : Fin q × Fin q × Fin q × Fin q × Fin q,
      realFn p = simFn (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2.1, f5 p.2.2.2.2)) :
    exactDistEq ((finSpace5 q).map realFn) ((finSpace5 q).map simFn) := by
  have h2345 :
      exactDistEq
        ((finSpace4 q).map (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2.1, f5 p.2.2.2)))
        (finSpace4 q) := by
    have h := exactDistEq_of_bijection_prod4
      (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2.1, f5 p.2.2.2)) id
      f2 g2 f3 g3 f4 g4 f5 g5 hfg2 hgf2 hfg3 hgf3 hfg4 hgf4 hfg5 hgf5 (fun _ => rfl)
    simpa only [List.map_id] using h
  have hBij :
      exactDistEq
        ((finSpace5 q).map
          (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2.1, f5 p.2.2.2.2)))
        (finSpace5 q) := by
    unfold finSpace5
    have hMap :
        (prodSpace (List.finRange q) (finSpace4 q)).map
          (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2.1, f5 p.2.2.2.2)) =
        prodSpace ((List.finRange q).map f1)
          ((finSpace4 q).map (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2.1, f5 p.2.2.2))) := by
      rw [prodSpace_map]
    rw [hMap]
    exact exactDistEq_prod (exactDistEq_finRange_bijection f1 g1 hfg1 hgf1) h2345
  exact exactDistEq_of_transport (finSpace5 q) (finSpace5 q) realFn simFn
    (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2.1, f5 p.2.2.2.2))
    hBij (fun p _ => hEq p)

theorem exactDistEq_of_bijection_prod6 {q : Nat} {α : Type}
    (realFn simFn : Fin q × Fin q × Fin q × Fin q × Fin q × Fin q → α)
    (f1 g1 f2 g2 f3 g3 f4 g4 f5 g5 f6 g6 : Fin q → Fin q)
    (hfg1 : ∀ x, g1 (f1 x) = x) (hgf1 : ∀ y, f1 (g1 y) = y)
    (hfg2 : ∀ x, g2 (f2 x) = x) (hgf2 : ∀ y, f2 (g2 y) = y)
    (hfg3 : ∀ x, g3 (f3 x) = x) (hgf3 : ∀ y, f3 (g3 y) = y)
    (hfg4 : ∀ x, g4 (f4 x) = x) (hgf4 : ∀ y, f4 (g4 y) = y)
    (hfg5 : ∀ x, g5 (f5 x) = x) (hgf5 : ∀ y, f5 (g5 y) = y)
    (hfg6 : ∀ x, g6 (f6 x) = x) (hgf6 : ∀ y, f6 (g6 y) = y)
    (hEq : ∀ p : Fin q × Fin q × Fin q × Fin q × Fin q × Fin q,
      realFn p = simFn (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2.1, f5 p.2.2.2.2.1, f6 p.2.2.2.2.2)) :
    exactDistEq ((finSpace6 q).map realFn) ((finSpace6 q).map simFn) := by
  have h23456 :
      exactDistEq
        ((finSpace5 q).map (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2.1, f5 p.2.2.2.1, f6 p.2.2.2.2)))
        (finSpace5 q) := by
    have h := exactDistEq_of_bijection_prod5
      (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2.1, f5 p.2.2.2.1, f6 p.2.2.2.2)) id
      f2 g2 f3 g3 f4 g4 f5 g5 f6 g6
      hfg2 hgf2 hfg3 hgf3 hfg4 hgf4 hfg5 hgf5 hfg6 hgf6 (fun _ => rfl)
    simpa only [List.map_id] using h
  have hBij :
      exactDistEq
        ((finSpace6 q).map
          (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2.1, f5 p.2.2.2.2.1, f6 p.2.2.2.2.2)))
        (finSpace6 q) := by
    unfold finSpace6
    have hMap :
        (prodSpace (List.finRange q) (finSpace5 q)).map
          (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2.1, f5 p.2.2.2.2.1, f6 p.2.2.2.2.2)) =
        prodSpace ((List.finRange q).map f1)
          ((finSpace5 q).map (fun p => (f2 p.1, f3 p.2.1, f4 p.2.2.1, f5 p.2.2.2.1, f6 p.2.2.2.2))) := by
      rw [prodSpace_map]
    rw [hMap]
    exact exactDistEq_prod (exactDistEq_finRange_bijection f1 g1 hfg1 hgf1) h23456
  exact exactDistEq_of_transport (finSpace6 q) (finSpace6 q) realFn simFn
    (fun p => (f1 p.1, f2 p.2.1, f3 p.2.2.1, f4 p.2.2.2.1, f5 p.2.2.2.2.1, f6 p.2.2.2.2.2))
    hBij (fun p _ => hEq p)

/-- Marginalized adaptive composition (`flatMap` projection of `exactDistEq_bind`). -/
theorem exactDistEq_flatMap {α β : Type}
    {xs ys : List α} {f g : α → List β}
    (h1 : exactDistEq xs ys)
    (h2 : ∀ a : α, exactDistEq (f a) (g a)) :
    exactDistEq (xs.flatMap f) (ys.flatMap g) := by
  have hBind := exactDistEq_bind h1 h2
  have hMap := exactDistEq_map Prod.snd hBind
  have hEq : ∀ {γ δ : Type} (ls : List γ) (k : γ → List δ),
      (bindSpace ls k).map Prod.snd = ls.flatMap k := by
    intro γ δ ls k
    unfold bindSpace
    induction ls with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, ih]
      simp
  rwa [hEq xs f, hEq ys g] at hMap

/-- Affine permutation `u ↦ u * a + c` on `Fin q` (invertible for any `a ≠ 0` under `[PrimeOrder q]`). -/
def affineFin {q : Nat} [PrimeOrder q] (a c : Scalar q) (u : Fin q) : Fin q :=
  scalarToFin (finToScalar u * a + c)

/-- Exact inverse `y ↦ (y - c) * scalarInv a` of `affineFin a c`. -/
def affineFinInv {q : Nat} [PrimeOrder q] (a c : Scalar q) (y : Fin q) : Fin q :=
  scalarToFin ((finToScalar y - c) * Forking.scalarInv a)

theorem affineFin_left_inv {q : Nat} [PrimeOrder q] {a : Scalar q} (ha : a ≠ 0) (c : Scalar q) (u : Fin q) :
    affineFinInv a c (affineFin a c u) = u := by
  unfold affineFinInv affineFin
  rw [finToScalar_scalarToFin, Scalar.add_sub_cancel, Scalar.mul_assoc,
      Forking.mul_scalarInv ha, Scalar.mul_one, scalarToFin_finToScalar]

theorem affineFin_right_inv {q : Nat} [PrimeOrder q] {a : Scalar q} (ha : a ≠ 0) (c : Scalar q) (y : Fin q) :
    affineFin a c (affineFinInv a c y) = y := by
  unfold affineFinInv affineFin
  rw [finToScalar_scalarToFin, Scalar.mul_assoc, Scalar.mul_comm (Forking.scalarInv a) a,
      Forking.mul_scalarInv ha, Scalar.mul_one, Scalar.sub_add_cancel, scalarToFin_finToScalar]

/-! ### 2. Exact SHVZK Simulator for Schnorr / DLog Proof of Knowledge & PTLC Pre-Signatures -/

section SchnorrSHVZK

variable {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]

/-- Real Schnorr prover transcript `(R, c, s) = (k • G, c, k + c * x)`. -/
def schnorrReal (x k c : Scalar q) : G × Scalar q × Scalar q :=
  (smul k gen, c, k + c * x)

/-- Witness-free Schnorr SHVZK simulator `(R, c, s) = (s • G - c • pk, c, s)`. -/
def schnorrSim (pk : G) (s c : Scalar q) : G × Scalar q × Scalar q :=
  (sub (smul s gen) (smul c pk), c, s)

/--
  **Theorem 2a (Schnorr Simulator Always Produces Accepting Transcripts):**
  For any public key `pk` (even without knowing a discrete log!), any response `s`,
  and any challenge `c`, `schnorrSim pk s c` satisfies both the additive verification
  equation `s • G = R + c • pk` and the subtractive check `s • G - c • pk = R`.
-/
theorem schnorrSim_verifies (pk : G) (s c : Scalar q) :
    let tr := schnorrSim pk s c
    smul tr.2.2 gen = add tr.1 (smul tr.2.1 pk) ∧
    sub (smul tr.2.2 gen) (smul tr.2.1 pk) = tr.1 := by
  dsimp only [schnorrSim]
  exact ⟨(sub_add_cancel (smul s gen) (smul c pk)).symm, rfl⟩

/-- Direct connection to `Forking.schnorrVerify` under `[PrimeOrder q]`. -/
theorem schnorrSim_verifies_forking [PrimeOrder q] (pk : G) (s c : Scalar q) :
    let tr := schnorrSim pk s c
    Forking.schnorrVerify pk tr.1 tr.2.1 tr.2.2 :=
  rfl

/-- Pointwise algebraic coupling between real and simulated Schnorr transcripts via `s = k + c * x`. -/
theorem schnorrReal_eq_schnorrSim (x k c : Scalar q) (pk : G) (hpk : pk = smul x gen) :
    schnorrReal x k c = schnorrSim pk (k + c * x) c := by
  subst hpk
  unfold schnorrReal schnorrSim
  congr 1
  rw [smul_add_scalar, ← smul_mul, add_sub_cancel]

/--
  **Theorem 2b (Exact Perfect SHVZK for Schnorr / DLog Proof of Knowledge):**
  For ANY fixed challenge `c : Scalar q` and ANY secret `x : Scalar q` with `pk = x • G`,
  the real prover distribution over uniform `k ∈ Fin q` and the witness-free simulator
  `schnorrSim pk` over uniform `s ∈ Fin q` have **exact zero statistical distance**
  for EVERY unbounded distinguisher `D` (via bijection `k ↦ k + c * x`, inverse `s ↦ s - c * x`).
-/
theorem schnorr_shvzk_perfect (x c : Scalar q) (pk : G) (hpk : pk = smul x gen) :
    exactDistEq
      ((List.finRange q).map (fun k => schnorrReal x (finToScalar k) c))
      ((List.finRange q).map (fun s => schnorrSim pk (finToScalar s) c)) := by
  refine exactDistEq_of_bijection
    (fun k => schnorrReal x (finToScalar k) c)
    (fun s => schnorrSim pk (finToScalar s) c)
    (shiftFin (c * x)) (shiftFin (-(c * x)))
    (shiftFin_left_inv (c * x)) (shiftFin_right_inv (c * x)) ?_
  intro k
  unfold shiftFin
  rw [finToScalar_scalarToFin]
  exact schnorrReal_eq_schnorrSim x (finToScalar k) c pk hpk

/-- Direct `countTrue` formulation of `schnorr_shvzk_perfect` over `List.finRange q`. -/
theorem schnorr_shvzk_perfect_count (x c : Scalar q) (pk : G) (hpk : pk = smul x gen)
    (D : G × Scalar q × Scalar q → Bool) :
    countTrue (List.finRange q) (fun k => D (schnorrReal x (finToScalar k) c)) =
    countTrue (List.finRange q) (fun s => D (schnorrSim pk (finToScalar s) c)) := by
  have h := schnorr_shvzk_perfect x c pk hpk D
  simpa only [countTrue_map, Function.comp_def] using h

/-! #### Bonus: Exact SHVZK for Taproot PTLC Adaptor Pre-Signatures (`PtlcBridge.lean`) -/

/-- Witness-free SHVZK simulator for a Taproot PTLC adaptor pre-signature (`Ptlc.AdaptorPreSig`). -/
def ptlcPreSignSim (Q : G) (sTilde e : Scalar q) (b : Ptlc.Parity) : Ptlc.AdaptorPreSig q G where
  rPrime := smul b.toScalar (sub (smul sTilde gen) (smul e Q))
  sTilde := sTilde
  parity := b

theorem ptlcPreSignSim_verifies (Q : G) (sTilde e : Scalar q) (b : Ptlc.Parity) :
    Ptlc.verifyPreSig Q e (ptlcPreSignSim Q sTilde e b) := by
  dsimp only [Ptlc.verifyPreSig, ptlcPreSignSim]
  rw [← smul_mul, Ptlc.Parity.sq_eq_one, smul_one, sub_add_cancel]

/--
  **Theorem 2c (Exact SHVZK for PTLC Adaptor Pre-Signatures):**
  For any Taproot signing secret `d` with `Q = d • G`, any challenge `e`, and any
  y-parity sign `b ∈ {even, odd}`, `Ptlc.preSign d k e b` (over uniform `k ∈ Fin q`)
  and witness-free `ptlcPreSignSim Q sTilde e b` (over uniform `sTilde ∈ Fin q`) are
  **perfectly identically distributed** (via involutive parity bijection `k ↦ b * k + e * d`).
-/
theorem ptlc_presig_shvzk_perfect (d e : Scalar q) (Q : G) (b : Ptlc.Parity)
    (hQ : Q = smul d gen) :
    exactDistEq
      ((List.finRange q).map (fun k => Ptlc.preSign d (finToScalar k) e b))
      ((List.finRange q).map (fun s => ptlcPreSignSim Q (finToScalar s) e b)) := by
  let f : Fin q → Fin q := fun k => scalarToFin (b.toScalar * finToScalar k + e * d)
  let g : Fin q → Fin q := fun s => scalarToFin (b.toScalar * (finToScalar s - e * d))
  have hfg : ∀ k : Fin q, g (f k) = k := by
    intro k
    dsimp only [f, g]
    rw [finToScalar_scalarToFin, Scalar.add_sub_cancel, ← Scalar.mul_assoc,
        Ptlc.Parity.sq_eq_one, Scalar.one_mul, scalarToFin_finToScalar]
  have hgf : ∀ s : Fin q, f (g s) = s := by
    intro s
    dsimp only [f, g]
    rw [finToScalar_scalarToFin, ← Scalar.mul_assoc, Ptlc.Parity.sq_eq_one,
        Scalar.one_mul, Scalar.sub_add_cancel, scalarToFin_finToScalar]
  refine exactDistEq_of_bijection
    (fun k => Ptlc.preSign d (finToScalar k) e b)
    (fun s => ptlcPreSignSim Q (finToScalar s) e b)
    f g hfg hgf ?_
  intro k
  subst hQ
  dsimp only [Ptlc.preSign, ptlcPreSignSim, f]
  rw [finToScalar_scalarToFin]
  congr 1
  rw [smul_add_scalar, ← smul_mul e d gen, add_sub_cancel, ← smul_mul,
      ← Scalar.mul_assoc, Ptlc.Parity.sq_eq_one, Scalar.one_mul]

end SchnorrSHVZK

/-! ### 3. Exact SHVZK Simulator for CMZ14 `Show` Blinding & Balance Opening (`kvacShow`) -/

section KvacShowSHVZK

variable {q : Nat} [ValidGroupOrder q] {G : Type} [PrimeGroup G q]

/-! #### 3a. Pedersen / Okamoto Balance-Commitment Opening Sigma Protocol -/

/-- Real Okamoto/Pedersen opening transcript `(A, s_v, s_r)` for `C = v • G + r • H`. -/
def pedersenOpenReal (hGen : G) (v r kV kR c : Scalar q) : G × Scalar q × Scalar q :=
  (add (smul kV gen) (smul kR hGen), kV + c * v, kR + c * r)

/-- Witness-free Okamoto/Pedersen SHVZK simulator `(s_v • G + s_r • H - c • C, s_v, s_r)`. -/
def pedersenOpenSim (hGen C : G) (sV sR c : Scalar q) : G × Scalar q × Scalar q :=
  (sub (add (smul sV gen) (smul sR hGen)) (smul c C), sV, sR)

/-- Verifier check equation for an Okamoto/Pedersen opening transcript: `s_v • G + s_r • H = A + c • C`. -/
def pedersenOpenVerify (hGen C : G) (c : Scalar q) (tr : G × Scalar q × Scalar q) : Prop :=
  add (smul tr.2.1 gen) (smul tr.2.2 hGen) = add tr.1 (smul c C)

theorem pedersenOpenSim_verifies (hGen C : G) (sV sR c : Scalar q) :
    pedersenOpenVerify hGen C c (pedersenOpenSim hGen C sV sR c) := by
  dsimp only [pedersenOpenVerify, pedersenOpenSim]
  exact (sub_add_cancel (add (smul sV gen) (smul sR hGen)) (smul c C)).symm

private theorem sigma2_point_cancel (k1 k2 c v1 v2 : Scalar q) (P1 P2 : G) :
    sub (add (smul (k1 + c * v1) P1) (smul (k2 + c * v2) P2))
        (smul c (add (smul v1 P1) (smul v2 P2))) =
    add (smul k1 P1) (smul k2 P2) := by
  rw [smul_add_scalar, smul_add_scalar, smul_add_point, ← smul_mul, ← smul_mul]
  have hSwap :
      add (add (smul k1 P1) (smul (c * v1) P1)) (add (smul k2 P2) (smul (c * v2) P2)) =
      add (add (smul k1 P1) (smul k2 P2)) (add (smul (c * v1) P1) (smul (c * v2) P2)) := by
    rw [add_assoc, ← add_assoc (smul (c * v1) P1) (smul k2 P2) (smul (c * v2) P2),
        add_comm (smul (c * v1) P1) (smul k2 P2),
        add_assoc (smul k2 P2) (smul (c * v1) P1) (smul (c * v2) P2), ← add_assoc]
  rw [hSwap, add_sub_cancel]

/--
  **Theorem 3a (Exact Perfect SHVZK for Okamoto / Pedersen Balance Opening in `kvacShow`):**
  For ANY fixed challenge `c` and ANY `(v, r)` with `C = v • G + r • H`, the real
  Okamoto/Pedersen opening transcript `(A, s_v, s_r)` and the witness-free simulated
  transcript `(s_v • G + s_r • H - c • C, s_v, s_r)` have **exact zero statistical distance**
  for EVERY unbounded distinguisher `D` over `Fin q × Fin q`.
-/
theorem kvacShow_pedersen_shvzk_perfect
    (hGen C : G) (v r c : Scalar q)
    (hC : C = add (smul v gen) (smul r hGen)) :
    exactDistEq
      ((abSpace q).map (fun p => pedersenOpenReal hGen v r (finToScalar p.1) (finToScalar p.2) c))
      ((abSpace q).map (fun p => pedersenOpenSim hGen C (finToScalar p.1) (finToScalar p.2) c)) := by
  refine exactDistEq_of_bijection_prod2
    (fun p => pedersenOpenReal hGen v r (finToScalar p.1) (finToScalar p.2) c)
    (fun p => pedersenOpenSim hGen C (finToScalar p.1) (finToScalar p.2) c)
    (shiftFin (c * v)) (shiftFin (-(c * v)))
    (shiftFin (c * r)) (shiftFin (-(c * r)))
    (shiftFin_left_inv (c * v)) (shiftFin_right_inv (c * v))
    (shiftFin_left_inv (c * r)) (shiftFin_right_inv (c * r)) ?_
  intro p
  subst hC
  dsimp only [pedersenOpenReal, pedersenOpenSim, shiftFin]
  rw [finToScalar_scalarToFin, finToScalar_scalarToFin]
  congr 1
  exact (sigma2_point_cancel (finToScalar p.1) (finToScalar p.2) c v r gen hGen).symm

/-! #### 3b. Real Blinded 5-Equation CMZ14 `ShowPresentation` Sigma Protocol (`kvac.rs:777-963`) -/

/-- The 5 Sigma protocol commitment announcements `(a_v, a_cm1, a_cm2, a_nf, a_ped)` of the
    real blinded CMZ14 `ShowPresentation` (`rust/ark-shield-core/src/kvac.rs:813-829`). -/
structure KvacShow5EqAnnouncements (G : Type) where
  aV   : G
  aCm1 : G
  aCm2 : G
  aNf  : G
  aPed : G

/-- The 6 Sigma protocol responses `(s_m1, s_m2, s_z1, s_z2, s_r, s_rho)` of the real blinded
    CMZ14 `ShowPresentation` (`rust/ark-shield-core/src/kvac.rs:858-867`). -/
structure KvacShow5EqResponses (q : Nat) where
  sM1  : Scalar q
  sM2  : Scalar q
  sZ1  : Scalar q
  sZ2  : Scalar q
  sR   : Scalar q
  sRho : Scalar q

/-- Complete 5-equation blinded CMZ14 `ShowPresentation` Sigma transcript (ZERO unblinded MAC!). -/
structure KvacShow5EqTranscript (q : Nat) (G : Type) where
  pres : Kvac.Presentation G
  ann  : KvacShow5EqAnnouncements G
  chal : Scalar q
  resp : KvacShow5EqResponses q

/--
  Exact 5-equation verifier announcement recomputation matching `verify_show_presentation`
  (`rust/ark-shield-core/src/kvac.rs:912-943`, hidden-`m1` mode) verbatim:
  given ONLY public `(gens, pp, pres)` and the issuer's computed check point
  `vCheck = (x0 • u_bar + x1 • c_m1 + x2 • c_m2) - c_u_prime = Kvac.verifierCheckPoint sk pres`
  (ZERO unblinded MAC, ZERO witness `(m1, m2, z1, z2, r, rho)`!):
    1. `a_v   = (s_z1 • X1 + s_z2 • X2 - s_r • G) - c • v_check`
    2. `a_cm1 = (s_m1 • u_bar + s_z1 • H) - c • c_m1`
    3. `a_cm2 = (s_m2 • u_bar + s_z2 • H) - c • c_m2`
    4. `a_nf  = s_m2 • H_nf - c • nullifier`
    5. `a_ped = (s_m1 • G + s_rho • H) - c • pedersen_val`.
-/
def verifyKvacShow5EqAnnouncements
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G) (vCheck : G)
    (chal : Scalar q) (resp : KvacShow5EqResponses q) : KvacShow5EqAnnouncements G where
  aV   := sub (sub (add (smul resp.sZ1 pp.x1Pub) (smul resp.sZ2 pp.x2Pub)) (smul resp.sR gen))
              (smul chal vCheck)
  aCm1 := sub (add (smul resp.sM1 pres.uBar) (smul resp.sZ1 gens.h)) (smul chal pres.cM1)
  aCm2 := sub (add (smul resp.sM2 pres.uBar) (smul resp.sZ2 gens.h)) (smul chal pres.cM2)
  aNf  := sub (smul resp.sM2 gens.hNf) (smul chal pres.nullifier)
  aPed := sub (add (smul resp.sM1 gen) (smul resp.sRho gens.h)) (smul chal pres.pedersenVal)

/-- Exact 5-equation verification predicate for the blinded CMZ14 `ShowPresentation` transcript. -/
def kvacShow5EqVerifies
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G) (vCheck : G)
    (tr : KvacShow5EqTranscript q G) : Prop :=
  verifyKvacShow5EqAnnouncements gens pp tr.pres vCheck tr.chal tr.resp = tr.ann

/--
  Real 5-equation blinded CMZ14 `ShowPresentation` prover (`kvac.rs:777-868`, `reveal_m1 = false`):
  takes the blinded `pres = Kvac.buildPresentation gens (Kvac.rerandomizeMac t mac) m1 m2 z1 z2 r rho`,
  the 6 secret witnesses `(m1, m2, z1, z2, r, rho)`, challenge `chal`, and 6 fresh uniform
  commitment nonces `(wm1, wm2, wz1, wz2, wr, wrho)`.
-/
def kvacShow5EqReal
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G)
    (m1 m2 z1 z2 r rho chal wm1 wm2 wz1 wz2 wr wrho : Scalar q) :
    KvacShow5EqTranscript q G where
  pres := pres
  ann  :=
    { aV   := sub (add (smul wz1 pp.x1Pub) (smul wz2 pp.x2Pub)) (smul wr gen)
      aCm1 := add (smul wm1 pres.uBar) (smul wz1 gens.h)
      aCm2 := add (smul wm2 pres.uBar) (smul wz2 gens.h)
      aNf  := smul wm2 gens.hNf
      aPed := add (smul wm1 gen) (smul wrho gens.h) }
  chal := chal
  resp :=
    { sM1  := wm1  + chal * m1
      sM2  := wm2  + chal * m2
      sZ1  := wz1  + chal * z1
      sZ2  := wz2  + chal * z2
      sR   := wr   + chal * r
      sRho := wrho + chal * rho }

/--
  Witness-free 6-response CMZ14 `ShowPresentation` SHVZK simulator:
  takes ONLY public `(gens, pp, pres, vCheck, chal)` and 6 uniform simulated responses
  `resp : KvacShow5EqResponses q` (ZERO unblinded MAC, ZERO witness `(m1, m2, z1, z2, r, rho)`!),
  reconstructing all 5 announcements algebraically from the 5 verification equations of `kvac.rs`.
-/
def kvacShow5EqSim
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G) (vCheck : G)
    (chal : Scalar q) (resp : KvacShow5EqResponses q) : KvacShow5EqTranscript q G where
  pres := pres
  ann  := verifyKvacShow5EqAnnouncements gens pp pres vCheck chal resp
  chal := chal
  resp := resp

private theorem group_neg_add (x y : G) : neg (add x y) = add (neg x) (neg y) := by
  apply add_right_cancel (z := add x y)
  rw [add_left_neg]
  rw [add_assoc (neg x) (neg y) (add x y), ← add_assoc (neg y) x y,
      add_comm (neg y) x, add_assoc x (neg y) y, add_left_neg, add_zero, add_left_neg]

private theorem sigma2_sub1_point_cancel
    (w1 w2 w3 c v1 v2 v3 : Scalar q) (P1 P2 P3 : G) :
    sub (sub (add (smul (w1 + c * v1) P1) (smul (w2 + c * v2) P2)) (smul (w3 + c * v3) P3))
        (smul c (sub (add (smul v1 P1) (smul v2 P2)) (smul v3 P3))) =
    sub (add (smul w1 P1) (smul w2 P2)) (smul w3 P3) := by
  rw [smul_add_scalar, smul_add_scalar, smul_add_scalar,
      smul_sub_point, smul_add_point, ← smul_mul, ← smul_mul, ← smul_mul]
  let A1 : G := smul w1 P1
  let B1 : G := smul (c * v1) P1
  let A2 : G := smul w2 P2
  let B2 : G := smul (c * v2) P2
  let A3 : G := smul w3 P3
  let B3 : G := smul (c * v3) P3
  change sub (sub (add (add A1 B1) (add A2 B2)) (add A3 B3)) (sub (add B1 B2) B3) =
         sub (add A1 A2) A3
  have h1 : add (add A1 B1) (add A2 B2) = add (add A1 A2) (add B1 B2) := by
    rw [add_assoc, ← add_assoc B1 A2 B2, add_comm B1 A2, add_assoc A2 B1 B2, ← add_assoc]
  have h2 : sub (add (add A1 A2) (add B1 B2)) (add A3 B3) =
      add (sub (add A1 A2) A3) (sub (add B1 B2) B3) := by
    unfold sub
    rw [group_neg_add A3 B3]
    rw [add_assoc, ← add_assoc (add B1 B2) (neg A3) (neg B3), add_comm (add B1 B2) (neg A3),
        add_assoc (neg A3) (add B1 B2) (neg B3), ← add_assoc]
  rw [h1, h2, add_sub_cancel]

/--
  **Theorem 3b (Simulated 5-Equation CMZ14 `ShowPresentation` Transcript Always Verifies):**
  Every transcript produced by `kvacShow5EqSim` satisfies ALL 5 exact verification equations
  of `rust/ark-shield-core/src/kvac.rs:912-943` (both in subtractive `verifyKvacShow5EqAnnouncements`
  form and explicit additive Sigma form).
-/
theorem kvacShow5EqSim_verifies
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G) (vCheck : G)
    (chal : Scalar q) (resp : KvacShow5EqResponses q) :
    kvacShow5EqVerifies gens pp vCheck (kvacShow5EqSim gens pp pres vCheck chal resp) :=
  rfl

/-- Explicit 5-equation additive verification form for `kvacShow5EqSim`. -/
theorem kvacShow5EqSim_verifies_5eq
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G) (vCheck : G)
    (chal : Scalar q) (resp : KvacShow5EqResponses q) :
    let tr := kvacShow5EqSim gens pp pres vCheck chal resp
    sub (add (smul resp.sZ1 pp.x1Pub) (smul resp.sZ2 pp.x2Pub)) (smul resp.sR gen) =
      add tr.ann.aV (smul chal vCheck) ∧
    add (smul resp.sM1 pres.uBar) (smul resp.sZ1 gens.h) =
      add tr.ann.aCm1 (smul chal pres.cM1) ∧
    add (smul resp.sM2 pres.uBar) (smul resp.sZ2 gens.h) =
      add tr.ann.aCm2 (smul chal pres.cM2) ∧
    smul resp.sM2 gens.hNf =
      add tr.ann.aNf (smul chal pres.nullifier) ∧
    add (smul resp.sM1 gen) (smul resp.sRho gens.h) =
      add tr.ann.aPed (smul chal pres.pedersenVal) := by
  dsimp only [kvacShow5EqSim, verifyKvacShow5EqAnnouncements]
  exact ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm,
         (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩

/-- Pointwise algebraic coupling between `kvacShow5EqReal` and `kvacShow5EqSim`, directly invoking
    `Kvac.kvac_show_exact_iff` on the re-randomized blinded MAC `Kvac.rerandomizeMac t mac`. -/
theorem kvacShow5EqReal_eq_sim
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (mac : Kvac.Mac G) (m1 m2 z1 z2 r rho t chal wm1 wm2 wz1 wz2 wr wrho : Scalar q)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let pp := Kvac.derivePublicParams gens sk
    let macBar := Kvac.rerandomizeMac t mac
    let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
    let vCheck := Kvac.verifierCheckPoint sk pres
    let resp : KvacShow5EqResponses q :=
      { sM1  := wm1  + chal * m1
        sM2  := wm2  + chal * m2
        sZ1  := wz1  + chal * z1
        sZ2  := wz2  + chal * z2
        sR   := wr   + chal * r
        sRho := wrho + chal * rho }
    kvacShow5EqReal gens pp pres m1 m2 z1 z2 r rho chal wm1 wm2 wz1 wz2 wr wrho =
    kvacShow5EqSim gens pp pres vCheck chal resp := by
  let pp := Kvac.derivePublicParams gens sk
  let macBar := Kvac.rerandomizeMac t mac
  let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
  let vCheck := Kvac.verifierCheckPoint sk pres
  have hMacBar : macBar.uPrime = smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) macBar.u := by
    dsimp only [macBar, Kvac.rerandomizeMac]
    rw [hValid.2, ← smul_mul, ← smul_mul, Scalar.mul_comm]
  have hVCheck : vCheck = Kvac.proverTargetPoint pp z1 z2 r :=
    (Kvac.kvac_show_exact_iff gens sk macBar m1 m2 z1 z2 r rho).mpr hMacBar
  dsimp only [kvacShow5EqReal, kvacShow5EqSim, verifyKvacShow5EqAnnouncements]
  congr 1
  change KvacShow5EqAnnouncements.mk _ _ _ _ _ = KvacShow5EqAnnouncements.mk _ _ _ _ _
  congr 1
  · rw [show Kvac.verifierCheckPoint sk pres = Kvac.proverTargetPoint pp z1 z2 r from hVCheck]
    unfold Kvac.proverTargetPoint
    exact (sigma2_sub1_point_cancel wz1 wz2 wr chal z1 z2 r pp.x1Pub pp.x2Pub gen).symm
  · dsimp only [pres, Kvac.buildPresentation]
    exact (sigma2_point_cancel wm1 wz1 chal m1 z1 macBar.u gens.h).symm
  · dsimp only [pres, Kvac.buildPresentation]
    exact (sigma2_point_cancel wm2 wz2 chal m2 z2 macBar.u gens.h).symm
  · dsimp only [pres, Kvac.buildPresentation]
    rw [smul_add_scalar, ← smul_mul, add_sub_cancel]
  · dsimp only [pres, Kvac.buildPresentation]
    exact (sigma2_point_cancel wm1 wrho chal m1 rho gen gens.h).symm

/--
  **Theorem 3c (Exact Perfect SHVZK for the Real Blinded 5-Equation CMZ14 `ShowPresentation`):**
  Matches `rust/ark-shield-core/src/kvac.rs:777-963` (`build_show_presentation` /
  `verify_show_presentation`, hidden-`m1` mode) 1-to-1!
  For ANY valid issuer key `sk` (`pp = Kvac.derivePublicParams gens sk`), ANY valid MAC `mac`
  on `(m1, m2)` (`Kvac.validMac sk m1 m2 mac`), ANY re-randomization scalar `t`, ANY presentation
  blinding scalars `(z1, z2, r, rho)` forming the blinded `pres : Kvac.Presentation G` and
  verifier check point `vCheck = Kvac.verifierCheckPoint sk pres`, and ANY fixed challenge `chal`:
  the real 6-witness prover transcript over uniform `(wm1, wm2, wz1, wz2, wr, wrho) ∈ (Fin q)^6`
  and the witness-free simulator `kvacShow5EqSim gens pp pres vCheck chal` over uniform
  `(sM1, sM2, sZ1, sZ2, sR, sRho) ∈ (Fin q)^6` (with ZERO access to unblinded `mac` or
  `(m1, m2, z1, z2, r, rho)`) have **EXACT ZERO STATISTICAL DISTANCE** (`exactDistEq`)
  for EVERY unbounded distinguisher `D`!
-/
theorem kvacShow_5eq_shvzk_perfect [PrimeOrder q]
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (mac : Kvac.Mac G) (m1 m2 z1 z2 r rho t chal : Scalar q)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let pp := Kvac.derivePublicParams gens sk
    let macBar := Kvac.rerandomizeMac t mac
    let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
    let vCheck := Kvac.verifierCheckPoint sk pres
    exactDistEq
      ((finSpace6 q).map (fun p =>
        kvacShow5EqReal gens pp pres m1 m2 z1 z2 r rho chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2)))
      ((finSpace6 q).map (fun p =>
        kvacShow5EqSim gens pp pres vCheck chal
          { sM1  := finToScalar p.1
            sM2  := finToScalar p.2.1
            sZ1  := finToScalar p.2.2.1
            sZ2  := finToScalar p.2.2.2.1
            sR   := finToScalar p.2.2.2.2.1
            sRho := finToScalar p.2.2.2.2.2 })) := by
  dsimp only
  let pp := Kvac.derivePublicParams gens sk
  let macBar := Kvac.rerandomizeMac t mac
  let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
  let vCheck := Kvac.verifierCheckPoint sk pres
  refine exactDistEq_of_bijection_prod6
    (fun p => kvacShow5EqReal gens pp pres m1 m2 z1 z2 r rho chal
      (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
      (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2))
    (fun p => kvacShow5EqSim gens pp pres vCheck chal
      { sM1  := finToScalar p.1
        sM2  := finToScalar p.2.1
        sZ1  := finToScalar p.2.2.1
        sZ2  := finToScalar p.2.2.2.1
        sR   := finToScalar p.2.2.2.2.1
        sRho := finToScalar p.2.2.2.2.2 })
    (shiftFin (chal * m1)) (shiftFin (-(chal * m1)))
    (shiftFin (chal * m2)) (shiftFin (-(chal * m2)))
    (shiftFin (chal * z1)) (shiftFin (-(chal * z1)))
    (shiftFin (chal * z2)) (shiftFin (-(chal * z2)))
    (shiftFin (chal * r)) (shiftFin (-(chal * r)))
    (shiftFin (chal * rho)) (shiftFin (-(chal * rho)))
    (shiftFin_left_inv (chal * m1)) (shiftFin_right_inv (chal * m1))
    (shiftFin_left_inv (chal * m2)) (shiftFin_right_inv (chal * m2))
    (shiftFin_left_inv (chal * z1)) (shiftFin_right_inv (chal * z1))
    (shiftFin_left_inv (chal * z2)) (shiftFin_right_inv (chal * z2))
    (shiftFin_left_inv (chal * r)) (shiftFin_right_inv (chal * r))
    (shiftFin_left_inv (chal * rho)) (shiftFin_right_inv (chal * rho)) ?_
  intro p
  dsimp only [shiftFin]
  rw [finToScalar_scalarToFin, finToScalar_scalarToFin, finToScalar_scalarToFin,
      finToScalar_scalarToFin, finToScalar_scalarToFin, finToScalar_scalarToFin]
  exact kvacShow5EqReal_eq_sim gens sk mac m1 m2 z1 z2 r rho t chal
    (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
    (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2) hValid

/-! #### 3c. Full CMZ14 Presentation Blindness & Full Joint `(pres, ann, chal, resp)` Issuer-Unlinkability -/

/-- Exact canonical embedding of `Fin (q - 1)` onto the multiplicative group `Z_q* = Scalar q \ {0}`
    via `k ↦ k + 1` (ensuring `t ≠ 0` so `u_bar = t • U ≠ O` ALWAYS!). -/
def nonzeroFinToScalar (a : Fin (q - 1)) : Scalar q :=
  ⟨a.val + 1, by have hq := ValidGroupOrder.gt_one q; omega⟩

theorem nonzeroFinToScalar_ne_zero (a : Fin (q - 1)) :
    nonzeroFinToScalar (q := q) a ≠ 0 := by
  intro hZero
  have hv := congrArg Scalar.val hZero
  rw [Scalar.zero_val] at hv
  change a.val + 1 = 0 at hv
  omega

/-- Exact inverse mapping any nonzero `x : Scalar q` (`x ≠ 0`) back to `Fin (q - 1)` via `x.val - 1`. -/
def scalarToNonzeroFin (x : Scalar q) (hx : x ≠ 0) : Fin (q - 1) :=
  ⟨x.val - 1, by
    have hNe : x.val ≠ 0 := fun hz => hx (Scalar.ext (by rw [Scalar.zero_val]; exact hz))
    have hLt : x.val < q := x.isLt
    omega⟩

theorem nonzeroFinToScalar_scalarToNonzeroFin (x : Scalar q) (hx : x ≠ 0) :
    nonzeroFinToScalar (scalarToNonzeroFin x hx) = x := by
  apply Scalar.ext
  have hNe : x.val ≠ 0 := fun hz => hx (Scalar.ext (by rw [Scalar.zero_val]; exact hz))
  dsimp only [nonzeroFinToScalar, scalarToNonzeroFin]
  omega

theorem scalarToNonzeroFin_nonzeroFinToScalar (a : Fin (q - 1)) :
    scalarToNonzeroFin (nonzeroFinToScalar (q := q) a) (nonzeroFinToScalar_ne_zero a) = a := by
  apply Fin.ext
  dsimp only [nonzeroFinToScalar, scalarToNonzeroFin]
  omega

/-- Multiplicative permutation `t ↦ t * du` on `Z_q* ≅ Fin (q - 1)` under `[PrimeOrder q]`. -/
def mulNonzeroFin [PrimeOrder q] (du : Scalar q) (hdu : du ≠ 0)
    (t : Fin (q - 1)) : Fin (q - 1) :=
  scalarToNonzeroFin (nonzeroFinToScalar t * du) (by
    intro hZero
    rcases (Scalar.mul_eq_zero_iff (nonzeroFinToScalar t) du).mp hZero with ht0 | hdu0
    · exact nonzeroFinToScalar_ne_zero t ht0
    · exact hdu hdu0)

private theorem scalarInv_ne_zero [PrimeOrder q] {a : Scalar q} (ha : a ≠ 0) :
    Forking.scalarInv a ≠ 0 := by
  intro hZero
  have hOne := Forking.mul_scalarInv ha
  rw [hZero, Scalar.mul_zero] at hOne
  have hv := congrArg Scalar.val hOne
  rw [Scalar.zero_val, Scalar.one_val] at hv
  omega

theorem mulNonzeroFin_left_inv [PrimeOrder q] {du : Scalar q} (hdu : du ≠ 0) (t : Fin (q - 1)) :
    mulNonzeroFin (Forking.scalarInv du) (scalarInv_ne_zero hdu) (mulNonzeroFin du hdu t) = t := by
  unfold mulNonzeroFin
  apply Fin.ext
  simp only [nonzeroFinToScalar_scalarToNonzeroFin, Scalar.mul_assoc,
             Forking.mul_scalarInv hdu, Scalar.mul_one]
  exact congrArg Fin.val (scalarToNonzeroFin_nonzeroFinToScalar t)

theorem mulNonzeroFin_right_inv [PrimeOrder q] {du : Scalar q} (hdu : du ≠ 0) (u : Fin (q - 1)) :
    mulNonzeroFin du hdu (mulNonzeroFin (Forking.scalarInv du) (scalarInv_ne_zero hdu) u) = u := by
  unfold mulNonzeroFin
  apply Fin.ext
  simp only [nonzeroFinToScalar_scalarToNonzeroFin, Scalar.mul_assoc,
             Scalar.mul_comm (Forking.scalarInv du) du, Forking.mul_scalarInv hdu, Scalar.mul_one]
  exact congrArg Fin.val (scalarToNonzeroFin_nonzeroFinToScalar u)

/-- Uniform presentation randomness space `Z_q* × Z_q^4` (`(t, (z1, z2, r, rho))`, size `(q - 1) * q^4`). -/
def kvacPresRandSpace (q : Nat) : List (Fin (q - 1) × (Fin q × Fin q × Fin q × Fin q)) :=
  prodSpace (List.finRange (q - 1)) (finSpace4 q)

theorem kvacPresRandSpace_length (q : Nat) :
    (kvacPresRandSpace q).length = (q - 1) * q ^ 4 := by
  unfold kvacPresRandSpace
  rw [prodSpace_length, List.length_finRange, finSpace4_length]

/-- Real blinded CMZ14 `Show` presentation generated from credential `(mac, m1, m2)` and
    uniform randomness `(t ∈ Z_q*, z1, z2, r, rho ∈ Z_q^4)`. -/
def kvacRealPres
    (gens : Kvac.KvacGens q G) (mac : Kvac.Mac G) (m1 m2 : Scalar q)
    (p : Fin (q - 1) × (Fin q × Fin q × Fin q × Fin q)) : Kvac.Presentation G :=
  Kvac.buildPresentation gens
    (Kvac.rerandomizeMac (nonzeroFinToScalar p.1) mac)
    m1 m2 (finToScalar p.2.1) (finToScalar p.2.2.1)
    (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2)

/-- Witness- and credential-free CMZ14 presentation simulator given ONLY the public nullifier `nf`
    (ZERO access to `mac`, `m1`, `m2`, or `sk`!): samples `(uBar, cM1, cM2, cUPrime, pedersenVal)`
    uniformly over `(⟨G⟩ \ {O}) × ⟨G⟩^4`. -/
def kvacSimPres (nf : G)
    (p : Fin (q - 1) × (Fin q × Fin q × Fin q × Fin q)) : Kvac.Presentation G where
  uBar        := smul (nonzeroFinToScalar p.1) gen
  cM1         := smul (finToScalar p.2.1) gen
  cM2         := smul (finToScalar p.2.2.1) gen
  cUPrime     := smul (finToScalar p.2.2.2.1) gen
  nullifier   := nf
  pedersenVal := smul (finToScalar p.2.2.2.2) gen

/--
  **Theorem 3d (Full CMZ14 Presentation Blindness — Exact Zero Statistical Distance):**
  For ANY valid credential `(mac, m1, m2)` (`Kvac.validMac sk m1 m2 mac`, `mac.u = du • G ≠ O`)
  and non-degenerate generator `gens.h = dH • G` (`dH ≠ 0`), when `(t ∈ Z_q*, z1, z2, r, rho ∈ Z_q^4)`
  are sampled uniformly from `kvacPresRandSpace q`:
  the ENTIRE blinded presentation `(uBar, cM1, cM2, cUPrime, nullifier, pedersenVal)` is
  **100% identically distributed (`exactDistEq`)** to `kvacSimPres nf` (uniform over
  `(⟨G⟩ \ {O}) × ⟨G⟩^4` with fixed `nullifier = nf`) — completely independent of `(mac, m1)`
  and even independent of `sk`!
-/
theorem kvacShow_presentation_blindness_perfect [PrimeOrder q]
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (mac : Kvac.Mac G) (m1 m2 du dH : Scalar q) (nf : G)
    (hValid : Kvac.validMac sk m1 m2 mac)
    (hDu : mac.u = smul du gen)
    (hDH : gens.h = smul dH gen) (hdH : dH ≠ 0)
    (hNf : nf = smul m2 gens.hNf) :
    exactDistEq
      ((kvacPresRandSpace q).map (kvacRealPres gens mac m1 m2))
      ((kvacPresRandSpace q).map (kvacSimPres nf)) := by
  have hdu : du ≠ 0 := by
    intro h0
    apply hValid.1
    rw [hDu, h0, smul_zero]
  have hProdFlatMap : ∀ {α β γ : Type} (xs : List α) (ys : List β) (F : α × β → γ),
      (prodSpace xs ys).map F = xs.flatMap (fun a => ys.map (fun b => F (a, b))) := by
    intro α β γ xs ys F
    unfold prodSpace
    induction xs with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_map, ih]
      rfl
  unfold kvacPresRandSpace
  rw [hProdFlatMap, hProdFlatMap]
  -- Step 1: For every fixed `t ∈ Fin (q - 1)`, transform `(z1, z2, r, rho)` via 4 independent bijections
  have hInner : ∀ t : Fin (q - 1),
      exactDistEq
        ((finSpace4 q).map (fun r4 => kvacRealPres gens mac m1 m2 (t, r4)))
        ((finSpace4 q).map (fun b4 => kvacSimPres nf (mulNonzeroFin du hdu t, b4))) := by
    intro t
    let uSc : Scalar q := nonzeroFinToScalar t * du
    let macExp : Scalar q := (sk.x0 + sk.x1 * m1 + sk.x2 * m2) * uSc
    refine exactDistEq_of_bijection_prod4
      (fun r4 => kvacRealPres gens mac m1 m2 (t, r4))
      (fun b4 => kvacSimPres nf (mulNonzeroFin du hdu t, b4))
      (affineFin dH (m1 * uSc)) (affineFinInv dH (m1 * uSc))
      (affineFin dH (m2 * uSc)) (affineFinInv dH (m2 * uSc))
      (shiftFin macExp) (shiftFin (-macExp))
      (affineFin dH m1) (affineFinInv dH m1)
      (affineFin_left_inv hdH (m1 * uSc)) (affineFin_right_inv hdH (m1 * uSc))
      (affineFin_left_inv hdH (m2 * uSc)) (affineFin_right_inv hdH (m2 * uSc))
      (shiftFin_left_inv macExp) (shiftFin_right_inv macExp)
      (affineFin_left_inv hdH m1) (affineFin_right_inv hdH m1) ?_
    intro r4
    dsimp only [kvacRealPres, kvacSimPres, Kvac.buildPresentation, Kvac.rerandomizeMac,
                affineFin, shiftFin, mulNonzeroFin]
    rw [nonzeroFinToScalar_scalarToNonzeroFin, finToScalar_scalarToFin,
        finToScalar_scalarToFin, finToScalar_scalarToFin, finToScalar_scalarToFin]
    have hUBar : smul (nonzeroFinToScalar t) mac.u = smul uSc gen := by
      rw [hDu, ← smul_mul]
    have hUPrime : smul (nonzeroFinToScalar t) mac.uPrime = smul macExp gen := by
      rw [hValid.2, hDu, ← smul_mul, ← smul_mul,
          Scalar.mul_comm (nonzeroFinToScalar t) (sk.x0 + sk.x1 * m1 + sk.x2 * m2),
          Scalar.mul_assoc]
    congr 1
    · rw [hUBar, hDH, ← smul_mul, ← smul_mul, ← smul_add_scalar, Scalar.add_comm]
    · rw [hUBar, hDH, ← smul_mul, ← smul_mul, ← smul_add_scalar, Scalar.add_comm]
    · rw [hUPrime, ← smul_add_scalar, Scalar.add_comm]
    · exact hNf.symm
    · rw [hDH, ← smul_mul, ← smul_add_scalar, Scalar.add_comm]
  have hStep1 :
      exactDistEq
        ((List.finRange (q - 1)).flatMap (fun t => (finSpace4 q).map (fun r4 => kvacRealPres gens mac m1 m2 (t, r4))))
        ((List.finRange (q - 1)).flatMap (fun t => (finSpace4 q).map (fun b4 => kvacSimPres nf (mulNonzeroFin du hdu t, b4)))) :=
    exactDistEq_flatMap (exactDistEq_refl (List.finRange (q - 1))) hInner
  -- Step 2: Re-index `t ↦ mulNonzeroFin du hdu t` over `List.finRange (q - 1)`
  have hStep2 :
      exactDistEq
        ((List.finRange (q - 1)).flatMap (fun t => (finSpace4 q).map (fun b4 => kvacSimPres nf (mulNonzeroFin du hdu t, b4))))
        ((List.finRange (q - 1)).flatMap (fun u => (finSpace4 q).map (fun b4 => kvacSimPres nf (u, b4)))) := by
    let g : Fin (q - 1) → List (Kvac.Presentation G) :=
      fun u => (finSpace4 q).map (fun b4 => kvacSimPres nf (u, b4))
    have hFM :
        ((List.finRange (q - 1)).map (mulNonzeroFin du hdu)).flatMap g =
        (List.finRange (q - 1)).flatMap (fun t => g (mulNonzeroFin du hdu t)) :=
      List.flatMap_map (mulNonzeroFin du hdu) g (List.finRange (q - 1))
    change exactDistEq ((List.finRange (q - 1)).flatMap (fun t => g (mulNonzeroFin du hdu t)))
                       ((List.finRange (q - 1)).flatMap g)
    rw [← hFM]
    exact exactDistEq_flatMap
      (exactDistEq_finRange_bijection
        (mulNonzeroFin du hdu) (mulNonzeroFin (Forking.scalarInv du) (scalarInv_ne_zero hdu))
        (mulNonzeroFin_left_inv hdu) (mulNonzeroFin_right_inv hdu))
      (fun u => exactDistEq_refl (g u))
  exact exactDistEq_trans hStep1 hStep2

/-- Full real CMZ14 `Show` view `(pres, ann, chal, resp)` over ALL randomness
    `(t ∈ Z_q*, z1, z2, r, rho ∈ Z_q^4)` and 6 Sigma commitment nonces `(wm1..wrho ∈ Z_q^6)`. -/
def kvacShowFullRealDist
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (mac : Kvac.Mac G) (m1 m2 chal : Scalar q) : List (KvacShow5EqTranscript q G) :=
  let pp := Kvac.derivePublicParams gens sk
  (kvacPresRandSpace q).flatMap (fun p1 =>
    let pres := kvacRealPres gens mac m1 m2 p1
    (finSpace6 q).map (fun p2 =>
      kvacShow5EqReal gens pp pres m1 m2
        (finToScalar p1.2.1) (finToScalar p1.2.2.1)
        (finToScalar p1.2.2.2.1) (finToScalar p1.2.2.2.2) chal
        (finToScalar p2.1) (finToScalar p2.2.1) (finToScalar p2.2.2.1)
        (finToScalar p2.2.2.2.1) (finToScalar p2.2.2.2.2.1) (finToScalar p2.2.2.2.2.2)))

/-- Full credential-free CMZ14 `Show` simulator taking ONLY `(gens, sk, nf, chal)` —
    ZERO knowledge of `mac`, ZERO knowledge of `m1`, ZERO knowledge of `m2` beyond `nf`!
    Models the adversarial issuer holding `sk` attempting to link a Phase-2 presentation
    back to a Phase-1 issuance `(mac, m1)`. -/
def kvacShowFullSimDist
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (nf : G) (chal : Scalar q) : List (KvacShow5EqTranscript q G) :=
  let pp := Kvac.derivePublicParams gens sk
  (kvacPresRandSpace q).flatMap (fun p1 =>
    let pres := kvacSimPres nf p1
    let vCheck := Kvac.verifierCheckPoint sk pres
    (finSpace6 q).map (fun p2 =>
      kvacShow5EqSim gens pp pres vCheck chal
        { sM1  := finToScalar p2.1
          sM2  := finToScalar p2.2.1
          sZ1  := finToScalar p2.2.2.1
          sZ2  := finToScalar p2.2.2.2.1
          sR   := finToScalar p2.2.2.2.2.1
          sRho := finToScalar p2.2.2.2.2.2 }))

/--
  **Theorem 3e (Full CMZ14 Presentation Blindness & Issuer-Unlinkability — Exact Zero Statistical Distance!):**
  Composes `kvacShow_presentation_blindness_perfect` with `kvacShow_5eq_shvzk_perfect` via
  `exactDistEq_bind` (`exactDistEq_flatMap`): for ANY valid credential `(mac, m1, m2)` with
  `mac.u = du • G ≠ O` and non-degenerate `gens.h = dH • G` (`dH ≠ 0`), over uniform
  `(t ∈ Z_q*, z1, z2, r, rho ∈ Z_q^4)` and uniform Sigma nonces `(wm1..wrho ∈ Z_q^6)`:
    1. **Full presentation blindness:** `(uBar, cM1, cM2, cUPrime, nf, pedersenVal)` is
       identically distributed (`exactDistEq`) to `kvacSimPres nf` (uniform over `(⟨G⟩ \ {O}) × ⟨G⟩^4`),
    2. **Strict non-degeneracy (`t ≠ 0`):** BOTH real and simulated presentations ALWAYS have `uBar ≠ O`,
    3. **Full joint `(pres, ann, chal, resp)` issuer-unlinkability:** the ENTIRE transcript
       `kvacShowFullRealDist gens sk mac m1 m2 chal` has **EXACT ZERO STATISTICAL DISTANCE**
       from `kvacShowFullSimDist gens sk nf chal` (given ONLY `(sk, nf, chal)` — ZERO knowledge
       of `mac` or `m1`!), even against an unbounded adversarial issuer holding `sk`,
    4. **Universal verifier acceptance:** EVERY transcript emitted by `kvacShowFullSimDist`
       passes ALL 5 CMZ14 verification equations under `sk`!
-/
theorem kvacShow_full_issuer_unlinkability_perfect [PrimeOrder q]
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (mac : Kvac.Mac G) (m1 m2 du dH chal : Scalar q) (nf : G)
    (hValid : Kvac.validMac sk m1 m2 mac)
    (hDu : mac.u = smul du gen)
    (hDH : gens.h = smul dH gen) (hdH : dH ≠ 0)
    (hNf : nf = smul m2 gens.hNf) :
    exactDistEq
      ((kvacPresRandSpace q).map (kvacRealPres gens mac m1 m2))
      ((kvacPresRandSpace q).map (kvacSimPres nf)) ∧
    (∀ p1 ∈ kvacPresRandSpace q,
      (kvacRealPres gens mac m1 m2 p1).uBar ≠ zero ∧ (kvacSimPres nf p1).uBar ≠ zero) ∧
    exactDistEq
      (kvacShowFullRealDist gens sk mac m1 m2 chal)
      (kvacShowFullSimDist gens sk nf chal) ∧
    (∀ tr ∈ kvacShowFullSimDist gens sk nf chal,
      kvacShow5EqVerifies gens (Kvac.derivePublicParams gens sk)
        (Kvac.verifierCheckPoint sk tr.pres) tr) := by
  have hdu : du ≠ 0 := by
    intro h0
    apply hValid.1
    rw [hDu, h0, smul_zero]
  have hPresBlind :=
    kvacShow_presentation_blindness_perfect gens sk mac m1 m2 du dH nf hValid hDu hDH hdH hNf
  have hUBarNe : ∀ p1 ∈ kvacPresRandSpace q,
      (kvacRealPres gens mac m1 m2 p1).uBar ≠ zero ∧ (kvacSimPres nf p1).uBar ≠ zero := by
    intro p1 _
    constructor
    · dsimp only [kvacRealPres, Kvac.buildPresentation, Kvac.rerandomizeMac]
      rw [hDu, ← smul_mul]
      intro hZ
      have hSc := gen_inj _ 0 (hZ.trans (smul_zero gen).symm)
      rcases (Scalar.mul_eq_zero_iff (nonzeroFinToScalar p1.1) du).mp hSc with ht0 | hdu0
      · exact nonzeroFinToScalar_ne_zero p1.1 ht0
      · exact hdu hdu0
    · dsimp only [kvacSimPres]
      intro hZ
      have hSc := gen_inj _ 0 (hZ.trans (smul_zero gen).symm)
      exact nonzeroFinToScalar_ne_zero p1.1 hSc
  let pp := Kvac.derivePublicParams gens sk
  let simStage2 : Kvac.Presentation G → List (KvacShow5EqTranscript q G) := fun pres =>
    let vCheck := Kvac.verifierCheckPoint sk pres
    (finSpace6 q).map (fun p2 =>
      kvacShow5EqSim gens pp pres vCheck chal
        { sM1  := finToScalar p2.1
          sM2  := finToScalar p2.2.1
          sZ1  := finToScalar p2.2.2.1
          sZ2  := finToScalar p2.2.2.2.1
          sR   := finToScalar p2.2.2.2.2.1
          sRho := finToScalar p2.2.2.2.2.2 })
  -- Hop 1: Replace real 5-eq Sigma proof with simulated 5-eq Sigma proof pointwise via `exactDistEq_flatMap`
  have hHop1 :
      exactDistEq
        (kvacShowFullRealDist gens sk mac m1 m2 chal)
        (((kvacPresRandSpace q).map (kvacRealPres gens mac m1 m2)).flatMap simStage2) := by
    rw [List.flatMap_map]
    unfold kvacShowFullRealDist
    exact exactDistEq_flatMap (exactDistEq_refl (kvacPresRandSpace q)) (fun p1 =>
      kvacShow_5eq_shvzk_perfect gens sk mac m1 m2
        (finToScalar p1.2.1) (finToScalar p1.2.2.1)
        (finToScalar p1.2.2.2.1) (finToScalar p1.2.2.2.2)
        (nonzeroFinToScalar p1.1) chal hValid)
  -- Hop 2: Replace real blinded presentation with simulated presentation via `hPresBlind`
  have hHop2 :
      exactDistEq
        (((kvacPresRandSpace q).map (kvacRealPres gens mac m1 m2)).flatMap simStage2)
        (kvacShowFullSimDist gens sk nf chal) := by
    have hSimEq :
        kvacShowFullSimDist gens sk nf chal =
        ((kvacPresRandSpace q).map (kvacSimPres nf)).flatMap simStage2 := by
      rw [List.flatMap_map]
      rfl
    rw [hSimEq]
    exact exactDistEq_flatMap hPresBlind (fun pres => exactDistEq_refl (simStage2 pres))
  have hVerAll : ∀ tr ∈ kvacShowFullSimDist gens sk nf chal,
      kvacShow5EqVerifies gens (Kvac.derivePublicParams gens sk)
        (Kvac.verifierCheckPoint sk tr.pres) tr := by
    intro tr hMem
    unfold kvacShowFullSimDist at hMem
    rcases List.mem_flatMap.mp hMem with ⟨p1, _, hIn2⟩
    rcases List.mem_map.mp hIn2 with ⟨p2, _, rfl⟩
    exact kvacShow5EqSim_verifies gens (Kvac.derivePublicParams gens sk)
      (kvacSimPres nf p1) (Kvac.verifierCheckPoint sk (kvacSimPres nf p1)) chal _
  exact ⟨hPresBlind, hUBarNe, exactDistEq_trans hHop1 hHop2, hVerAll⟩

/--
  **Corollary (Information-Theoretic Two-Credential Issuer Unlinkability):**
  For ANY TWO valid credentials `(macA, m1A)` and `(macB, m1B)` issued by `sk` (even with
  completely different `macA ≠ macB` and `m1A ≠ m1B`!), their full joint `(pres, ann, chal, resp)`
  distributions have **EXACT ZERO STATISTICAL DISTANCE** even against the issuer holding `sk`.
-/
theorem kvacShow_full_issuer_unlinkability_two_creds [PrimeOrder q]
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (macA macB : Kvac.Mac G) (m1A m1B m2 duA duB dH chal : Scalar q)
    (hValidA : Kvac.validMac sk m1A m2 macA) (hValidB : Kvac.validMac sk m1B m2 macB)
    (hDuA : macA.u = smul duA gen) (hDuB : macB.u = smul duB gen)
    (hDH : gens.h = smul dH gen) (hdH : dH ≠ 0) :
    exactDistEq
      (kvacShowFullRealDist gens sk macA m1A m2 chal)
      (kvacShowFullRealDist gens sk macB m1B m2 chal) :=
  exactDistEq_trans
    (kvacShow_full_issuer_unlinkability_perfect gens sk macA m1A m2 duA dH chal (smul m2 gens.hNf)
      hValidA hDuA hDH hdH rfl).2.2.1
    (exactDistEq_symm
      (kvacShow_full_issuer_unlinkability_perfect gens sk macB m1B m2 duB dH chal (smul m2 gens.hNf)
        hValidB hDuB hDH hdH rfl).2.2.1)

/-! #### 3d. `reveal_m1 = true` (Anti-DoS Mode) SHVZK (`kvac.rs:823-834, 924-931`) -/

/-- The 5 active Sigma responses `(s_m2, s_z1, s_z2, s_r, s_rho)` in `reveal_m1 = true`
    (Anti-DoS) mode, where `revealed_m1 = Some(m1)` is public and `s_m1 = 0` is enforced. -/
structure KvacShowRevealM1Responses (q : Nat) where
  sM2  : Scalar q
  sZ1  : Scalar q
  sZ2  : Scalar q
  sR   : Scalar q
  sRho : Scalar q

/-- Complete `reveal_m1 = true` (Anti-DoS mode) CMZ14 `ShowPresentation` Sigma transcript
    matching `rust/ark-shield-core/src/kvac.rs:823-834, 924-931` verbatim. -/
structure KvacShowRevealM1Transcript (q : Nat) (G : Type) where
  pres       : Kvac.Presentation G
  revealedM1 : Scalar q
  ann        : KvacShow5EqAnnouncements G
  chal       : Scalar q
  resp       : KvacShowRevealM1Responses q

/--
  Exact verifier announcement recomputation for `reveal_m1 = true` (Anti-DoS mode), matching
  `rust/ark-shield-core/src/kvac.rs:917-949` (`if let Some(m1) = pres.revealed_m1`) verbatim:
    1. `a_v   = (s_z1 • X1 + s_z2 • X2 - s_r • G) - c • v_check`
    2. `a_cm1 = s_z1 • H - c • (c_m1 - m1 • u_bar)`
    3. `a_cm2 = (s_m2 • u_bar + s_z2 • H) - c • c_m2`
    4. `a_nf  = s_m2 • H_nf - c • nullifier`
    5. `a_ped = s_rho • H - c • (pedersen_val - m1 • G)`
  (with `s_m1 = 0` reducing the hidden witness space from 6 scalars to 5 scalars `(m2, z1, z2, r, rho)`!).
-/
def verifyKvacShowRevealM1Announcements
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G) (revealedM1 : Scalar q) (vCheck : G)
    (chal : Scalar q) (resp : KvacShowRevealM1Responses q) : KvacShow5EqAnnouncements G where
  aV   := sub (sub (add (smul resp.sZ1 pp.x1Pub) (smul resp.sZ2 pp.x2Pub)) (smul resp.sR gen))
              (smul chal vCheck)
  aCm1 := sub (smul resp.sZ1 gens.h) (smul chal (sub pres.cM1 (smul revealedM1 pres.uBar)))
  aCm2 := sub (add (smul resp.sM2 pres.uBar) (smul resp.sZ2 gens.h)) (smul chal pres.cM2)
  aNf  := sub (smul resp.sM2 gens.hNf) (smul chal pres.nullifier)
  aPed := sub (smul resp.sRho gens.h) (smul chal (sub pres.pedersenVal (smul revealedM1 gen)))

/-- Exact verification predicate for `reveal_m1 = true` CMZ14 `ShowPresentation` transcripts. -/
def kvacShowRevealM1Verifies
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G) (vCheck : G)
    (tr : KvacShowRevealM1Transcript q G) : Prop :=
  verifyKvacShowRevealM1Announcements gens pp tr.pres tr.revealedM1 vCheck tr.chal tr.resp = tr.ann

/-- Real `reveal_m1 = true` prover matching `kvac.rs:807-873` (`wm1 = 0`, `s_m1 = 0`). -/
def kvacShowRevealM1Real
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G)
    (m1 m2 z1 z2 r rho chal wm2 wz1 wz2 wr wrho : Scalar q) :
    KvacShowRevealM1Transcript q G where
  pres       := pres
  revealedM1 := m1
  ann        :=
    { aV   := sub (add (smul wz1 pp.x1Pub) (smul wz2 pp.x2Pub)) (smul wr gen)
      aCm1 := smul wz1 gens.h
      aCm2 := add (smul wm2 pres.uBar) (smul wz2 gens.h)
      aNf  := smul wm2 gens.hNf
      aPed := smul wrho gens.h }
  chal       := chal
  resp       :=
    { sM2  := wm2  + chal * m2
      sZ1  := wz1  + chal * z1
      sZ2  := wz2  + chal * z2
      sR   := wr   + chal * r
      sRho := wrho + chal * rho }

/-- Witness-free SHVZK simulator for `reveal_m1 = true` mode given ONLY public
    `(gens, pp, pres, revealedM1, vCheck, chal)` and 5 uniform responses `(sM2, sZ1, sZ2, sR, sRho)`. -/
def kvacShowRevealM1Sim
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G) (revealedM1 : Scalar q) (vCheck : G)
    (chal : Scalar q) (resp : KvacShowRevealM1Responses q) :
    KvacShowRevealM1Transcript q G where
  pres       := pres
  revealedM1 := revealedM1
  ann        := verifyKvacShowRevealM1Announcements gens pp pres revealedM1 vCheck chal resp
  chal       := chal
  resp       := resp

/-- Simulated `reveal_m1 = true` transcripts always satisfy `kvacShowRevealM1Verifies`. -/
theorem kvacShowRevealM1Sim_verifies
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G) (revealedM1 : Scalar q) (vCheck : G)
    (chal : Scalar q) (resp : KvacShowRevealM1Responses q) :
    kvacShowRevealM1Verifies gens pp vCheck
      (kvacShowRevealM1Sim gens pp pres revealedM1 vCheck chal resp) :=
  rfl

/-- Explicit additive verification equations for `kvacShowRevealM1Sim` matching `kvac.rs:917-949`. -/
theorem kvacShowRevealM1Sim_verifies_eqs
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (pres : Kvac.Presentation G) (revealedM1 : Scalar q) (vCheck : G)
    (chal : Scalar q) (resp : KvacShowRevealM1Responses q) :
    let tr := kvacShowRevealM1Sim gens pp pres revealedM1 vCheck chal resp
    sub (add (smul resp.sZ1 pp.x1Pub) (smul resp.sZ2 pp.x2Pub)) (smul resp.sR gen) =
      add tr.ann.aV (smul chal vCheck) ∧
    smul resp.sZ1 gens.h =
      add tr.ann.aCm1 (smul chal (sub pres.cM1 (smul revealedM1 pres.uBar))) ∧
    add (smul resp.sM2 pres.uBar) (smul resp.sZ2 gens.h) =
      add tr.ann.aCm2 (smul chal pres.cM2) ∧
    smul resp.sM2 gens.hNf =
      add tr.ann.aNf (smul chal pres.nullifier) ∧
    smul resp.sRho gens.h =
      add tr.ann.aPed (smul chal (sub pres.pedersenVal (smul revealedM1 gen))) := by
  dsimp only [kvacShowRevealM1Sim, verifyKvacShowRevealM1Announcements]
  exact ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm,
         (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩

private theorem add_sub_cancel_left (a b : G) : sub (add a b) a = b := by
  rw [add_comm a b, add_sub_cancel]

/-- Pointwise algebraic coupling between `kvacShowRevealM1Real` and `kvacShowRevealM1Sim`. -/
theorem kvacShowRevealM1Real_eq_sim
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (mac : Kvac.Mac G) (m1 m2 z1 z2 r rho t chal wm2 wz1 wz2 wr wrho : Scalar q)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let pp := Kvac.derivePublicParams gens sk
    let macBar := Kvac.rerandomizeMac t mac
    let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
    let vCheck := Kvac.verifierCheckPoint sk pres
    let resp : KvacShowRevealM1Responses q :=
      { sM2  := wm2  + chal * m2
        sZ1  := wz1  + chal * z1
        sZ2  := wz2  + chal * z2
        sR   := wr   + chal * r
        sRho := wrho + chal * rho }
    kvacShowRevealM1Real gens pp pres m1 m2 z1 z2 r rho chal wm2 wz1 wz2 wr wrho =
    kvacShowRevealM1Sim gens pp pres m1 vCheck chal resp := by
  let pp := Kvac.derivePublicParams gens sk
  let macBar := Kvac.rerandomizeMac t mac
  let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
  let vCheck := Kvac.verifierCheckPoint sk pres
  have hMacBar : macBar.uPrime = smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) macBar.u := by
    dsimp only [macBar, Kvac.rerandomizeMac]
    rw [hValid.2, ← smul_mul, ← smul_mul, Scalar.mul_comm]
  have hVCheck : vCheck = Kvac.proverTargetPoint pp z1 z2 r :=
    (Kvac.kvac_show_exact_iff gens sk macBar m1 m2 z1 z2 r rho).mpr hMacBar
  dsimp only [kvacShowRevealM1Real, kvacShowRevealM1Sim, verifyKvacShowRevealM1Announcements]
  congr 1
  change KvacShow5EqAnnouncements.mk _ _ _ _ _ = KvacShow5EqAnnouncements.mk _ _ _ _ _
  congr 1
  · rw [show Kvac.verifierCheckPoint sk pres = Kvac.proverTargetPoint pp z1 z2 r from hVCheck]
    unfold Kvac.proverTargetPoint
    exact (sigma2_sub1_point_cancel wz1 wz2 wr chal z1 z2 r pp.x1Pub pp.x2Pub gen).symm
  · dsimp only [pres, Kvac.buildPresentation]
    rw [add_sub_cancel_left, smul_add_scalar, ← smul_mul, add_sub_cancel]
  · dsimp only [pres, Kvac.buildPresentation]
    exact (sigma2_point_cancel wm2 wz2 chal m2 z2 macBar.u gens.h).symm
  · dsimp only [pres, Kvac.buildPresentation]
    rw [smul_add_scalar, ← smul_mul, add_sub_cancel]
  · dsimp only [pres, Kvac.buildPresentation]
    rw [add_sub_cancel_left, smul_add_scalar, ← smul_mul, add_sub_cancel]

/--
  **Theorem 3f (Exact Perfect SHVZK for `reveal_m1 = true` Anti-DoS Mode — `kvac.rs:823-834, 924-931`):**
  Matches `rust/ark-shield-core/src/kvac.rs` in `reveal_m1 = true` (Anti-DoS token) mode 1-to-1!
  With `m1` revealed and `s_m1 = 0`, over uniform `(wm2, wz1, wz2, wr, wrho) ∈ (Fin q)^5`,
  the real prover transcript and the witness-free simulator `kvacShowRevealM1Sim` over uniform
  `(sM2, sZ1, sZ2, sR, sRho) ∈ (Fin q)^5` (with ZERO access to `mac` or `(m2, z1, z2, r, rho)`)
  have **EXACT ZERO STATISTICAL DISTANCE (`exactDistEq`)** for EVERY unbounded distinguisher `D`!
-/
theorem kvacShow_revealM1_shvzk_perfect [PrimeOrder q]
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (mac : Kvac.Mac G) (m1 m2 z1 z2 r rho t chal : Scalar q)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let pp := Kvac.derivePublicParams gens sk
    let macBar := Kvac.rerandomizeMac t mac
    let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
    let vCheck := Kvac.verifierCheckPoint sk pres
    exactDistEq
      ((finSpace5 q).map (fun p =>
        kvacShowRevealM1Real gens pp pres m1 m2 z1 z2 r rho chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2)))
      ((finSpace5 q).map (fun p =>
        kvacShowRevealM1Sim gens pp pres m1 vCheck chal
          { sM2  := finToScalar p.1
            sZ1  := finToScalar p.2.1
            sZ2  := finToScalar p.2.2.1
            sR   := finToScalar p.2.2.2.1
            sRho := finToScalar p.2.2.2.2 })) := by
  dsimp only
  let pp := Kvac.derivePublicParams gens sk
  let macBar := Kvac.rerandomizeMac t mac
  let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
  let vCheck := Kvac.verifierCheckPoint sk pres
  refine exactDistEq_of_bijection_prod5
    (fun p => kvacShowRevealM1Real gens pp pres m1 m2 z1 z2 r rho chal
      (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
      (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2))
    (fun p => kvacShowRevealM1Sim gens pp pres m1 vCheck chal
      { sM2  := finToScalar p.1
        sZ1  := finToScalar p.2.1
        sZ2  := finToScalar p.2.2.1
        sR   := finToScalar p.2.2.2.1
        sRho := finToScalar p.2.2.2.2 })
    (shiftFin (chal * m2)) (shiftFin (-(chal * m2)))
    (shiftFin (chal * z1)) (shiftFin (-(chal * z1)))
    (shiftFin (chal * z2)) (shiftFin (-(chal * z2)))
    (shiftFin (chal * r)) (shiftFin (-(chal * r)))
    (shiftFin (chal * rho)) (shiftFin (-(chal * rho)))
    (shiftFin_left_inv (chal * m2)) (shiftFin_right_inv (chal * m2))
    (shiftFin_left_inv (chal * z1)) (shiftFin_right_inv (chal * z1))
    (shiftFin_left_inv (chal * z2)) (shiftFin_right_inv (chal * z2))
    (shiftFin_left_inv (chal * r)) (shiftFin_right_inv (chal * r))
    (shiftFin_left_inv (chal * rho)) (shiftFin_right_inv (chal * rho)) ?_
  intro p
  dsimp only [shiftFin]
  rw [finToScalar_scalarToFin, finToScalar_scalarToFin, finToScalar_scalarToFin,
      finToScalar_scalarToFin, finToScalar_scalarToFin]
  exact kvacShowRevealM1Real_eq_sim gens sk mac m1 m2 z1 z2 r rho t chal
    (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
    (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2) hValid

end KvacShowSHVZK

/-! ### 4. Exact SHVZK Simulator for the 9-Equation `HonestIssue` Sigma Protocol (`KvacSoundness.lean`) -/

section HonestIssueSHVZK

variable {q : Nat} [PrimeOrder q] {G : Type} [PrimeGroup G q]

/-- Full 9-equation `HonestIssue` Sigma transcript reusing the exact structures from `KvacSoundness.lean`. -/
structure HonestIssueTranscript (q : Nat) (G : Type) where
  ann : Kvac.HonestIssueAnnouncements G
  chal : Scalar q
  resp : Kvac.HonestIssueResponses q

/-- Exact 9-equation verification predicate directly from `Kvac.verifyHonestIssueAnnouncements`. -/
def honestIssueVerifies
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (stmt : Kvac.HonestIssueStatement G)
    (tr : HonestIssueTranscript q G) : Prop :=
  Kvac.verifyHonestIssueAnnouncements gens pp userPk ct1 ct2 stmt tr.chal tr.resp = tr.ann

/-- Honest issuer statement `(u, pCx0, pX1, pX2, e1Tilde, e2Tilde)` matching `Kvac.honest_issue_sigma_9eq_complete`. -/
def honestIssueStatement
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (b rIss : Scalar q) : Kvac.HonestIssueStatement G :=
  let pp := Kvac.derivePublicParams gens sk
  { u := smul b gen
    pCx0 := smul b pp.cX0
    pX1 := smul b pp.x1Pub
    pX2 := smul b pp.x2Pub
    e1Tilde := add (smul rIss gen) (add (smul (b * sk.x1) ct1.c1) (smul (b * sk.x2) ct2.c1))
    e2Tilde := add (smul rIss userPk)
                   (add (smul (b * sk.x0) gen)
                        (add (smul (b * sk.x1) ct1.c2) (smul (b * sk.x2) ct2.c2))) }

/--
  Real 9-equation `HonestIssue` prover: uses issuer secret key `sk = (x0, x1, x2, x0Blind)`,
  issuance nonce `b`, ElGamal re-randomization scalar `rIss`, and 6 fresh commitment nonces
  `(wb, wBx0, wBx1, wBx2, wBx0b, wRIss)` matching `Kvac.HonestIssueResponses`.
-/
def honestIssueReal
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (b rIss chal : Scalar q)
    (wb wBx0 wBx1 wBx2 wBx0b wRIss : Scalar q) : HonestIssueTranscript q G :=
  let pp := Kvac.derivePublicParams gens sk
  { ann :=
      { tU := smul wb gen
        tBCx0 := smul wb pp.cX0
        tBX1 := smul wb pp.x1Pub
        tBX2 := smul wb pp.x2Pub
        tCx0 := add (smul wBx0 gen) (smul wBx0b gens.h)
        tX1 := smul wBx1 gens.h
        tX2 := smul wBx2 gens.h
        tE1 := add (smul wRIss gen) (add (smul wBx1 ct1.c1) (smul wBx2 ct2.c1))
        tE2 := add (smul wRIss userPk)
                   (add (smul wBx0 gen) (add (smul wBx1 ct1.c2) (smul wBx2 ct2.c2))) }
    chal := chal
    resp :=
      { sB := wb + chal * b
        sBx0 := wBx0 + chal * (b * sk.x0)
        sBx1 := wBx1 + chal * (b * sk.x1)
        sBx2 := wBx2 + chal * (b * sk.x2)
        sBx0Blind := wBx0b + chal * (b * sk.x0Blind)
        sRIss := wRIss + chal * rIss } }

/--
  Witness-free 9-equation `HonestIssue` SHVZK simulator: takes ONLY public issuer keys
  `pp = (cX0, x1Pub, x2Pub)`, user key `userPk`, ciphertexts `(ct1, ct2)`, public statement `stmt`,
  challenge `chal`, and 6 uniform simulated responses `resp : Kvac.HonestIssueResponses q`
  (NO `sk`, NO `b`, NO `rIss`!), computing all 9 commitment announcements algebraically via
  `Kvac.verifyHonestIssueAnnouncements`.
-/
def honestIssueSim
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (stmt : Kvac.HonestIssueStatement G)
    (chal : Scalar q) (resp : Kvac.HonestIssueResponses q) : HonestIssueTranscript q G where
  ann := Kvac.verifyHonestIssueAnnouncements gens pp userPk ct1 ct2 stmt chal resp
  chal := chal
  resp := resp

/--
  **Theorem 4a (Simulated 9-Equation `HonestIssue` Transcript Always Verifies):**
  Every transcript produced by `honestIssueSim` satisfies `honestIssueVerifies`
  (i.e. the exact 9-equation `Kvac.verifyHonestIssueAnnouncements` check from `KvacSoundness.lean`).
-/
theorem honestIssueSim_verifies
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (stmt : Kvac.HonestIssueStatement G)
    (chal : Scalar q) (resp : Kvac.HonestIssueResponses q) :
    honestIssueVerifies gens pp userPk ct1 ct2 stmt
      (honestIssueSim gens pp userPk ct1 ct2 stmt chal resp) :=
  rfl

/-- Explicit 9-equation additive verification form for `honestIssueSim`. -/
theorem honestIssueSim_verifies_9eq
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (stmt : Kvac.HonestIssueStatement G)
    (chal : Scalar q) (resp : Kvac.HonestIssueResponses q) :
    let tr := honestIssueSim gens pp userPk ct1 ct2 stmt chal resp
    smul resp.sB gen = add tr.ann.tU (smul chal stmt.u) ∧
    smul resp.sB pp.cX0 = add tr.ann.tBCx0 (smul chal stmt.pCx0) ∧
    smul resp.sB pp.x1Pub = add tr.ann.tBX1 (smul chal stmt.pX1) ∧
    smul resp.sB pp.x2Pub = add tr.ann.tBX2 (smul chal stmt.pX2) ∧
    add (smul resp.sBx0 gen) (smul resp.sBx0Blind gens.h) = add tr.ann.tCx0 (smul chal stmt.pCx0) ∧
    smul resp.sBx1 gens.h = add tr.ann.tX1 (smul chal stmt.pX1) ∧
    smul resp.sBx2 gens.h = add tr.ann.tX2 (smul chal stmt.pX2) ∧
    add (smul resp.sRIss gen) (add (smul resp.sBx1 ct1.c1) (smul resp.sBx2 ct2.c1)) =
      add tr.ann.tE1 (smul chal stmt.e1Tilde) ∧
    add (smul resp.sRIss userPk)
        (add (smul resp.sBx0 gen) (add (smul resp.sBx1 ct1.c2) (smul resp.sBx2 ct2.c2))) =
      add tr.ann.tE2 (smul chal stmt.e2Tilde) := by
  dsimp only [honestIssueSim, Kvac.verifyHonestIssueAnnouncements]
  exact ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm,
         (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm,
         (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩

/-- Pointwise coupling between `honestIssueReal` and `honestIssueSim`, directly invoking
    `Kvac.honest_issue_sigma_9eq_complete` from `KvacSoundness.lean`. -/
theorem honestIssueReal_eq_honestIssueSim
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (b rIss chal wb wBx0 wBx1 wBx2 wBx0b wRIss : Scalar q) :
    let pp := Kvac.derivePublicParams gens sk
    let stmt := honestIssueStatement gens sk userPk ct1 ct2 b rIss
    let resp : Kvac.HonestIssueResponses q :=
      { sB := wb + chal * b
        sBx0 := wBx0 + chal * (b * sk.x0)
        sBx1 := wBx1 + chal * (b * sk.x1)
        sBx2 := wBx2 + chal * (b * sk.x2)
        sBx0Blind := wBx0b + chal * (b * sk.x0Blind)
        sRIss := wRIss + chal * rIss }
    honestIssueReal gens sk userPk ct1 ct2 b rIss chal wb wBx0 wBx1 wBx2 wBx0b wRIss =
    honestIssueSim gens pp userPk ct1 ct2 stmt chal resp := by
  have hComp := Kvac.honest_issue_sigma_9eq_complete gens sk userPk ct1 ct2 b rIss
    wb wBx0 wBx1 wBx2 wBx0b wRIss chal
  dsimp only [honestIssueReal, honestIssueSim, honestIssueStatement]
  congr 1
  exact hComp.symm

/--
  **Theorem 4b (Exact Perfect SHVZK for the 9-Equation `HonestIssue` Sigma Protocol):**
  For ANY valid issuer secret key `sk = (x0, x1, x2, x0Blind)` with public parameters
  `pp = Kvac.derivePublicParams gens sk`, ANY blind-issuance nonce `b`, ANY ElGamal
  re-randomization scalar `rIss`, ANY user key `userPk`, ANY ciphertexts `(ct1, ct2)`,
  and ANY fixed verifier challenge `chal`:
  the real prover distribution over uniform `(wb, wBx0, wBx1, wBx2, wBx0b, wRIss) ∈ (Fin q)^6`
  and the witness-free simulator `honestIssueSim` over uniform
  `(sB, sBx0, sBx1, sBx2, sBx0Blind, sRIss) ∈ (Fin q)^6` are **100% identically distributed**
  (exact zero statistical distance for EVERY unbounded distinguisher `D`).
-/
theorem honestIssue_shvzk_perfect
    (gens : Kvac.KvacGens q G) (sk : Kvac.IssuerSecretKey q)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (b rIss chal : Scalar q) :
    let pp := Kvac.derivePublicParams gens sk
    let stmt := honestIssueStatement gens sk userPk ct1 ct2 b rIss
    exactDistEq
      ((finSpace6 q).map (fun p =>
        honestIssueReal gens sk userPk ct1 ct2 b rIss chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2)))
      ((finSpace6 q).map (fun p =>
        honestIssueSim gens pp userPk ct1 ct2 stmt chal
          { sB := finToScalar p.1
            sBx0 := finToScalar p.2.1
            sBx1 := finToScalar p.2.2.1
            sBx2 := finToScalar p.2.2.2.1
            sBx0Blind := finToScalar p.2.2.2.2.1
            sRIss := finToScalar p.2.2.2.2.2 })) := by
  dsimp only
  let dB := chal * b
  let d0 := chal * (b * sk.x0)
  let d1 := chal * (b * sk.x1)
  let d2 := chal * (b * sk.x2)
  let dBl := chal * (b * sk.x0Blind)
  let dR := chal * rIss
  refine exactDistEq_of_bijection_prod6
    (fun p => honestIssueReal gens sk userPk ct1 ct2 b rIss chal
      (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
      (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2))
    (fun p => honestIssueSim gens (Kvac.derivePublicParams gens sk) userPk ct1 ct2
      (honestIssueStatement gens sk userPk ct1 ct2 b rIss) chal
      { sB := finToScalar p.1
        sBx0 := finToScalar p.2.1
        sBx1 := finToScalar p.2.2.1
        sBx2 := finToScalar p.2.2.2.1
        sBx0Blind := finToScalar p.2.2.2.2.1
        sRIss := finToScalar p.2.2.2.2.2 })
    (shiftFin dB) (shiftFin (-dB))
    (shiftFin d0) (shiftFin (-d0))
    (shiftFin d1) (shiftFin (-d1))
    (shiftFin d2) (shiftFin (-d2))
    (shiftFin dBl) (shiftFin (-dBl))
    (shiftFin dR) (shiftFin (-dR))
    (shiftFin_left_inv dB) (shiftFin_right_inv dB)
    (shiftFin_left_inv d0) (shiftFin_right_inv d0)
    (shiftFin_left_inv d1) (shiftFin_right_inv d1)
    (shiftFin_left_inv d2) (shiftFin_right_inv d2)
    (shiftFin_left_inv dBl) (shiftFin_right_inv dBl)
    (shiftFin_left_inv dR) (shiftFin_right_inv dR) ?_
  intro p
  dsimp only [shiftFin, dB, d0, d1, d2, dBl, dR]
  rw [finToScalar_scalarToFin, finToScalar_scalarToFin, finToScalar_scalarToFin,
      finToScalar_scalarToFin, finToScalar_scalarToFin, finToScalar_scalarToFin]
  exact honestIssueReal_eq_honestIssueSim gens sk userPk ct1 ct2 b rIss chal
    (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
    (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2)

end HonestIssueSHVZK

/-! ### 5. Exact HVZK for Bulletproofs Blinding & WHIR-STARK Linear Mask-Oracle -/

section BulletproofSHVZK

variable {q : Nat} [PrimeOrder q] {G : Type} [PrimeGroup G q]

/-- Real Bulletproofs blinding scalars `(tau_x, mu)` revealing
    `tau_x = tau2 * x^2 + tau1 * x + z^2 * gamma` and `mu = alpha + rho * x`. -/
def bpBlindingScalars (gamma alpha tau2 z x tau1 rho : Scalar q) : Scalar q × Scalar q :=
  (tau2 * (x * x) + tau1 * x + (z * z) * gamma, alpha + rho * x)

/--
  **Theorem 5a (Exact Perfect Uniformity / Zero-Leakage of Bulletproofs Blinding `(tau_x, mu)`):**
  For ANY witness blinding `gamma`, bit-commitment blinding `alpha`, quadratic blinding `tau2`,
  and ANY verifier challenges `z` and `x ≠ 0`:
  over uniform `(tau1, rho) ∈ (Fin q)^2`, the revealed scalar pair
    `(tau_x, mu) = (tau2 * x^2 + tau1 * x + z^2 * gamma, alpha + rho * x)`
  is **perfectly identically distributed to uniform `(Fin q)^2`** — independent of
  `(gamma, alpha, tau2, z, x)` for EVERY unbounded distinguisher `D`!
-/
theorem bulletproof_poly_blinding_shvzk
    (gamma alpha tau2 z x : Scalar q) (hx : x ≠ 0) :
    exactDistEq
      ((abSpace q).map (fun p =>
        bpBlindingScalars gamma alpha tau2 z x (finToScalar p.1) (finToScalar p.2)))
      ((abSpace q).map (fun p => (finToScalar p.1, finToScalar p.2))) := by
  let shiftTau : Scalar q := tau2 * (x * x) + (z * z) * gamma
  refine exactDistEq_of_bijection_prod2
    (fun p => bpBlindingScalars gamma alpha tau2 z x (finToScalar p.1) (finToScalar p.2))
    (fun p => (finToScalar p.1, finToScalar p.2))
    (affineFin x shiftTau) (affineFinInv x shiftTau)
    (affineFin x alpha) (affineFinInv x alpha)
    (affineFin_left_inv hx shiftTau) (affineFin_right_inv hx shiftTau)
    (affineFin_left_inv hx alpha) (affineFin_right_inv hx alpha) ?_
  intro p
  dsimp only [bpBlindingScalars, affineFin, shiftTau]
  rw [finToScalar_scalarToFin, finToScalar_scalarToFin]
  congr 1
  · rw [Scalar.add_comm (finToScalar p.1 * x), Scalar.add_assoc,
        Scalar.add_comm (finToScalar p.1 * x) ((z * z) * gamma), ← Scalar.add_assoc]
  · exact Scalar.add_comm alpha (finToScalar p.2 * x)

/-- Real Bulletproofs polynomial-check transcript `(T1, tau_x, mu)`. -/
def bpPolyTranscriptReal (hGen : G) (t1 gamma alpha tau2 z x tau1 rho : Scalar q) :
    G × Scalar q × Scalar q :=
  (add (smul t1 gen) (smul tau1 hGen),
   tau2 * (x * x) + tau1 * x + (z * z) * gamma,
   alpha + rho * x)

/-- Witness-free Bulletproofs polynomial-check SHVZK simulator computing
    `T1_sim = x^{-1} • ((t_hat • G + tau_x • H) - (z^2 • V + delta • G + x^2 • T2))`
    from ONLY public `(hGen, V, T2, delta, t_hat, z, x)` and uniform `(tau_x, mu)`. -/
def bpPolyTranscriptSim (hGen V T2 : G) (delta tHat z x tauX mu : Scalar q) :
    G × Scalar q × Scalar q :=
  let rhsBase := add (add (smul (z * z) V) (smul delta gen)) (smul (x * x) T2)
  let lhs := add (smul tHat gen) (smul tauX hGen)
  (smul (Forking.scalarInv x) (sub lhs rhsBase), tauX, mu)

/-- Bulletproofs polynomial commitment verification equation:
    `t_hat • G + tau_x • H = z^2 • V + delta • G + x • T1 + x^2 • T2`. -/
def bpPolyCheckVerifies (hGen V T2 : G) (delta tHat z x : Scalar q)
    (tr : G × Scalar q × Scalar q) : Prop :=
  add (smul tHat gen) (smul tr.2.1 hGen) =
  add (add (add (smul (z * z) V) (smul delta gen)) (smul x tr.1)) (smul (x * x) T2)

/--
  **Theorem 5b (Simulated Bulletproofs Polynomial Transcript Always Verifies):**
  For any `x ≠ 0` and any public `(V, T2, delta, tHat, z)`, `bpPolyTranscriptSim`
  satisfies the exact Bulletproofs polynomial-check equation identically.
-/
theorem bulletproof_poly_sim_verifies
    (hGen V T2 : G) (delta tHat z x tauX mu : Scalar q) (hx : x ≠ 0) :
    bpPolyCheckVerifies hGen V T2 delta tHat z x
      (bpPolyTranscriptSim hGen V T2 delta tHat z x tauX mu) := by
  dsimp only [bpPolyCheckVerifies, bpPolyTranscriptSim]
  rw [← smul_mul, Forking.mul_scalarInv hx, smul_one]
  let A := add (smul (z * z) V) (smul delta gen)
  let B := smul (x * x) T2
  let L := add (smul tHat gen) (smul tauX hGen)
  change L = add (add A (sub L (add A B))) B
  rw [add_assoc, add_comm (sub L (add A B)) B, ← add_assoc, add_comm (add A B), sub_add_cancel]

/--
  **Theorem 5c (Full Bulletproofs Polynomial-Check Transcript SHVZK):**
  Given ANY valid witness commitment `V = v • G + gamma • H`, `T2 = t2 • G + tau2 • H`,
  polynomial evaluation `tHat = (z^2 * v + delta) + t1 * x + t2 * x^2`, and challenge `x ≠ 0`:
  the real prover's full polynomial-check transcript `(T1, tau_x, mu)` (over uniform `(tau1, rho)`)
  and the witness-free simulator `bpPolyTranscriptSim` (over uniform `(tauX, mu)`) have
  **exact zero statistical distance** for EVERY unbounded distinguisher `D`!
-/
theorem bulletproof_poly_transcript_shvzk_perfect
    (hGen V T2 : G) (v gamma alpha t1 t2 tau2 delta z x : Scalar q)
    (hx : x ≠ 0)
    (hV : V = add (smul v gen) (smul gamma hGen))
    (hT2 : T2 = add (smul t2 gen) (smul tau2 hGen)) :
    let tHat : Scalar q := ((z * z) * v + delta) + t1 * x + t2 * (x * x)
    exactDistEq
      ((abSpace q).map (fun p =>
        bpPolyTranscriptReal hGen t1 gamma alpha tau2 z x (finToScalar p.1) (finToScalar p.2)))
      ((abSpace q).map (fun p =>
        bpPolyTranscriptSim hGen V T2 delta tHat z x (finToScalar p.1) (finToScalar p.2))) := by
  dsimp only
  let tHat : Scalar q := ((z * z) * v + delta) + t1 * x + t2 * (x * x)
  let shiftTau : Scalar q := tau2 * (x * x) + (z * z) * gamma
  refine exactDistEq_of_bijection_prod2
    (fun p => bpPolyTranscriptReal hGen t1 gamma alpha tau2 z x (finToScalar p.1) (finToScalar p.2))
    (fun p => bpPolyTranscriptSim hGen V T2 delta tHat z x (finToScalar p.1) (finToScalar p.2))
    (affineFin x shiftTau) (affineFinInv x shiftTau)
    (affineFin x alpha) (affineFinInv x alpha)
    (affineFin_left_inv hx shiftTau) (affineFin_right_inv hx shiftTau)
    (affineFin_left_inv hx alpha) (affineFin_right_inv hx alpha) ?_
  intro p
  let tau1 := finToScalar p.1
  let rho := finToScalar p.2
  have hTauEq : tau2 * (x * x) + tau1 * x + (z * z) * gamma = tau1 * x + shiftTau := by
    dsimp only [shiftTau]
    rw [Scalar.add_comm (tau1 * x), Scalar.add_assoc,
        Scalar.add_comm (tau1 * x) ((z * z) * gamma), ← Scalar.add_assoc]
  have hMuEq : alpha + rho * x = rho * x + alpha := Scalar.add_comm alpha (rho * x)
  dsimp only [bpPolyTranscriptReal, bpPolyTranscriptSim, affineFin]
  rw [finToScalar_scalarToFin, finToScalar_scalarToFin]
  change (add (smul t1 gen) (smul tau1 hGen),
          tau2 * (x * x) + tau1 * x + (z * z) * gamma, alpha + rho * x) =
         (smul (Forking.scalarInv x)
            (sub (add (smul tHat gen) (smul (tau1 * x + shiftTau) hGen))
                 (add (add (smul (z * z) V) (smul delta gen)) (smul (x * x) T2))),
          tau1 * x + shiftTau, rho * x + alpha)
  rw [hTauEq, hMuEq]
  congr 1
  -- Show `T1 = x^{-1} • ((tHat • G + tauX • H) - (z^2 • V + delta • G + x^2 • T2))`.
  have hPolyEq :
      add (smul tHat (gen : G)) (smul (tau1 * x + shiftTau) hGen) =
      add (smul x (add (smul t1 gen) (smul tau1 hGen)))
          (add (add (smul (z * z) V) (smul delta gen)) (smul (x * x) T2)) := by
    subst hV hT2
    dsimp only [tHat, shiftTau]
    rw [smul_add_scalar, smul_add_scalar, smul_add_scalar, smul_add_scalar, smul_add_scalar]
    rw [smul_add_point, smul_add_point, smul_add_point,
        ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul]
    rw [Scalar.mul_comm t1 x, Scalar.mul_comm t2 (x * x),
        Scalar.mul_comm tau1 x, Scalar.mul_comm tau2 (x * x)]
    let gZ : G := smul ((z * z) * v) gen
    let gD : G := smul delta gen
    let g1 : G := smul (x * t1) gen
    let g2 : G := smul ((x * x) * t2) gen
    let h1 : G := smul (x * tau1) hGen
    let h2 : G := smul ((x * x) * tau2) hGen
    let hZ : G := smul ((z * z) * gamma) hGen
    change add (add (add (add gZ gD) g1) g2) (add h1 (add h2 hZ)) =
           add (add g1 h1) (add (add (add gZ hZ) gD) (add g2 h2))
    have h4 : ∀ (a1 b1 a2 b2 : G), add (add a1 b1) (add a2 b2) = add (add a1 a2) (add b1 b2) := by
      intro a1 b1 a2 b2
      rw [add_assoc, ← add_assoc b1 a2 b2, add_comm b1 a2, add_assoc a2 b1 b2, ← add_assoc]
    calc add (add (add (add gZ gD) g1) g2) (add h1 (add h2 hZ))
        = add (add (add (add gZ gD) g1) h1) (add g2 (add h2 hZ)) := h4 _ g2 h1 (add h2 hZ)
      _ = add (add (add gZ gD) (add g1 h1)) (add (add g2 h2) hZ) := by
            rw [add_assoc (add gZ gD) g1 h1, add_assoc g2 h2 hZ]
      _ = add (add (add g1 h1) (add gZ gD)) (add hZ (add g2 h2)) := by
            rw [add_comm (add gZ gD) (add g1 h1), add_comm (add g2 h2) hZ]
      _ = add (add g1 h1) (add (add (add gZ gD) hZ) (add g2 h2)) := by
            rw [add_assoc (add g1 h1), ← add_assoc (add gZ gD) hZ (add g2 h2)]
      _ = add (add g1 h1) (add (add (add gZ hZ) gD) (add g2 h2)) := by
            rw [add_assoc gZ gD hZ, add_comm gD hZ, ← add_assoc gZ hZ gD]
  rw [hPolyEq, add_sub_cancel, ← smul_mul, Scalar.mul_comm (Forking.scalarInv x) x,
      Forking.mul_scalarInv hx, smul_one]

end BulletproofSHVZK

/-! #### 5b. WHIR-STARK / CFS17 Linear Mask-Oracle Perfect HVZK -/

/-- Exact modular addition on `Fin p` (valid for ANY positive modulus `p`, including KoalaBear `KOALA_P`). -/
def finAddMod {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

/-- Exact modular subtraction on `Fin p` (two-sided inverse of `finAddMod`). -/
def finSubMod {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + (p - b.val)) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

theorem finSubMod_finAddMod {p : Nat} (f m : Fin p) :
    finSubMod (finAddMod f m) f = m := by
  apply Fin.ext
  dsimp only [finSubMod, finAddMod]
  rw [Nat.mod_add_mod]
  have hf : f.val < p := f.isLt
  have hSum : f.val + m.val + (p - f.val) = p + m.val := by omega
  rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt m.isLt]

theorem finAddMod_finSubMod {p : Nat} (f y : Fin p) :
    finAddMod f (finSubMod y f) = y := by
  apply Fin.ext
  dsimp only [finSubMod, finAddMod]
  rw [Nat.add_mod_mod]
  have hf : f.val < p := f.isLt
  have hSum : f.val + (y.val + (p - f.val)) = p + y.val := by omega
  rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt]

/-- Exact uniform finite sample space of all length-`k` vectors over `Fin p` (cardinality `p ^ k`). -/
def uniformVecSpace (p : Nat) : Nat → List (List (Fin p))
  | 0 => [[]]
  | k + 1 =>
      (prodSpace (List.finRange p) (uniformVecSpace p k)).map (fun pair => pair.1 :: pair.2)

theorem uniformVecSpace_length (p : Nat) : ∀ k : Nat, (uniformVecSpace p k).length = p ^ k
  | 0 => rfl
  | k + 1 => by
    unfold uniformVecSpace
    rw [List.length_map, prodSpace_length, List.length_finRange, uniformVecSpace_length p k,
        Nat.pow_succ, Nat.mul_comm]

/-- Componentwise additive masking `(f_1 + m_1, ..., f_k + m_k) mod p` over `Fin p`. -/
def vecMaskFin {p : Nat} : List (Fin p) → List (Fin p) → List (Fin p)
  | f :: fs, m :: ms => finAddMod f m :: vecMaskFin fs ms
  | _, _ => []

/--
  Core inductive lemma: masking ANY deterministic vector `fs : List (Fin p)` of length `k`
  by an independent uniform mask vector `ms ∈ (Fin p)^k` yields the exact uniform
  distribution `uniformVecSpace p k`.
-/
theorem exactDistEq_vecMaskFin {p : Nat} (fs : List (Fin p)) :
    exactDistEq
      ((uniformVecSpace p fs.length).map (fun ms => vecMaskFin fs ms))
      (uniformVecSpace p fs.length) := by
  induction fs with
  | nil =>
    exact exactDistEq_refl [[]]
  | cons f rest ih =>
    simp only [List.length_cons, uniformVecSpace]
    have hMap :
        ((prodSpace (List.finRange p) (uniformVecSpace p rest.length)).map
            (fun pair => pair.1 :: pair.2)).map (fun ms => vecMaskFin (f :: rest) ms) =
        (prodSpace ((List.finRange p).map (finAddMod f))
            ((uniformVecSpace p rest.length).map (vecMaskFin rest))).map
            (fun pair => pair.1 :: pair.2) := by
      rw [prodSpace_map, List.map_map, List.map_map]
      rfl
    rw [hMap]
    have hHead : exactDistEq ((List.finRange p).map (finAddMod f)) (List.finRange p) :=
      exactDistEq_finRange_bijection (finAddMod f) (fun y => finSubMod y f)
        (finSubMod_finAddMod f) (finAddMod_finSubMod f)
    exact exactDistEq_map (fun pair => pair.1 :: pair.2) (exactDistEq_prod hHead ih)

/--
  **Theorem 5d (Conditional WHIR-STARK Linear Mask-Oracle Perfect HVZK over Any Prime Field `F_p`):**
  In ANY prime field `F_p` (`Primality.IsPrime p` — covering KoalaBear `KOALA_P` via
  `Primality.koala_p_prime`, `SECP_N`, `SECP_P`, `P521_P`, etc.), **assuming** the verifier's
  `k` linear witness functionals `evals w : List (Fin p)` are masked by an **independent uniform**
  mask vector `ms ∈ (Fin p)^k`: the joint masked view `(f_1(w) + m_1, ..., f_k(w) + m_k)` is
  perfectly identically distributed to uniform `(Fin p)^k` for every unbounded distinguisher `D`.

  **Scope note (honest framing):** This theorem proves *conditional* HVZK given an independent
  uniform mask vector `ms`; it does **NOT** prove that a specific sparse blinding layout (such as
  `spartan_whir.rs`'s 3.125% `subcube_blind_start` schedule) induces a uniform mask distribution.
-/
theorem whir_hvzk_mask_perfect_hiding
    {p k : Nat} (_hp : Primality.IsPrime p)
    {W : Type} (evals : W → List (Fin p)) (w : W) (hLen : (evals w).length = k) :
    exactDistEq
      ((uniformVecSpace p k).map (fun ms => vecMaskFin (evals w) ms))
      (uniformVecSpace p k) := by
  subst hLen
  exact exactDistEq_vecMaskFin (evals w)

/--
  **Theorem 5e (Conditional Full-Rank Linear Mask-Oracle HVZK):**
  **Assuming** an explicit hypothesis `hFullRank` that a linear blinding map
  `M : List (Fin p) → List (Fin p)` pushes uniform randomness on `(Fin p)^k` onto uniform
  `(Fin p)^k` (i.e. full-rank / surjective-on-queries), adding ANY deterministic witness
  functional vector `evals w` to `M r` remains perfectly uniform and witness-independent.

  **Scope note (honest framing):** This proves *conditional* HVZK parameterized by the explicit
  full-rank hypothesis `hFullRank`; it does **NOT** formally verify full-rankness of
  `spartan_whir.rs`'s concrete 3.125% `subcube_blind_start` layout (which is instead empirically
  checked across randomized query/challenge trials by `verify_whir_zk_joint_rank` in Rust).
-/
theorem whir_full_rank_mask_perfect_hiding
    {p k : Nat} (hp : Primality.IsPrime p)
    {W : Type} (evals : W → List (Fin p)) (w : W) (hLen : (evals w).length = k)
    (M : List (Fin p) → List (Fin p))
    (hFullRank : exactDistEq ((uniformVecSpace p k).map M) (uniformVecSpace p k)) :
    exactDistEq
      ((uniformVecSpace p k).map (fun r => vecMaskFin (evals w) (M r)))
      (uniformVecSpace p k) := by
  have h1 :
      exactDistEq
        (((uniformVecSpace p k).map M).map (fun ms => vecMaskFin (evals w) ms))
        ((uniformVecSpace p k).map (fun ms => vecMaskFin (evals w) ms)) :=
    exactDistEq_map (fun ms => vecMaskFin (evals w) ms) hFullRank
  rw [List.map_map] at h1
  exact exactDistEq_trans h1 (whir_hvzk_mask_perfect_hiding hp evals w hLen)

/-- Unconditional KoalaBear (`KOALA_P = 2^31 - 2^24 + 1`) conditional WHIR-STARK HVZK Mask-Oracle
    theorem (assuming an independent uniform mask vector `ms ∈ (Fin KOALA_P)^k`; discharges
    primality via kernel-checked `Primality.koala_p_prime`). -/
theorem whir_koala_hvzk_mask_perfect_hiding
    {k : Nat} {W : Type} (evals : W → List (Fin WhirComp.KOALA_P))
    (w : W) (hLen : (evals w).length = k) :
    exactDistEq
      ((uniformVecSpace WhirComp.KOALA_P k).map (fun ms => vecMaskFin (evals w) ms))
      (uniformVecSpace WhirComp.KOALA_P k) :=
  whir_hvzk_mask_perfect_hiding Primality.koala_p_prime evals w hLen

/--
  **Conditional KoalaBear Degree-5 Extension Field `F_{p^5}` WHIR-STARK HVZK Mask-Oracle Theorem:**
  **Assuming** an independent uniform mask vector `ms ∈ (Fin KOALA_P)^(5 * r)` (representing `r`
  extension-field queries = `5 * r` base-field coordinates with exact sample-space cardinality
  `KOALA_P ^ (5 * r) = KOALA_EXT_SIZE ^ r`), the masked view is perfectly uniform and
  witness-independent.

  **Scope note (honest framing):** Proves *conditional* HVZK under the independent uniform mask
  assumption; does **NOT** prove full-rankness of `spartan_whir.rs`'s concrete 3.125%
  `subcube_blind_start` blinding layout.
-/
theorem whir_koala_ext5_hvzk_mask_perfect_hiding
    {r : Nat} {W : Type} (evals : W → List (Fin WhirComp.KOALA_P))
    (w : W) (hLen : (evals w).length = 5 * r) :
    exactDistEq
      ((uniformVecSpace WhirComp.KOALA_P (5 * r)).map (fun ms => vecMaskFin (evals w) ms))
      (uniformVecSpace WhirComp.KOALA_P (5 * r)) ∧
    (uniformVecSpace WhirComp.KOALA_P (5 * r)).length = WhirComp.KOALA_EXT_SIZE ^ r := by
  refine ⟨whir_koala_hvzk_mask_perfect_hiding evals w hLen, ?_⟩
  rw [uniformVecSpace_length, WhirComp.KOALA_EXT_SIZE, ← Nat.pow_mul]

/-! #### 5c. CFS17 / WHIR-STARK Linear Mask-Oracle Perfect HVZK over `Scalar q` (`[PrimeOrder q]`) -/

/-- Exact uniform finite sample space of all length-`k` scalar vectors `(Scalar q)^k` (size `q ^ k`). -/
def uniformScalarVecSpace (q : Nat) : Nat → List (List (Scalar q))
  | 0 => [[]]
  | k + 1 =>
      (prodSpace (List.finRange q) (uniformScalarVecSpace q k)).map
        (fun pair => finToScalar pair.1 :: pair.2)

theorem uniformScalarVecSpace_length (q : Nat) :
    ∀ k : Nat, (uniformScalarVecSpace q k).length = q ^ k
  | 0 => rfl
  | k + 1 => by
    unfold uniformScalarVecSpace
    rw [List.length_map, prodSpace_length, List.length_finRange,
        uniformScalarVecSpace_length q k, Nat.pow_succ, Nat.mul_comm]

/-- Componentwise scalar vector masking `(f_1 + m_1, ..., f_k + m_k)` in `Scalar q`. -/
def vecAddScalar {q : Nat} [ValidGroupOrder q] :
    List (Scalar q) → List (Scalar q) → List (Scalar q)
  | f :: fs, m :: ms => (f + m) :: vecAddScalar fs ms
  | _, _ => []

theorem exactDistEq_vecAddScalar {q : Nat} [ValidGroupOrder q] (fs : List (Scalar q)) :
    exactDistEq
      ((uniformScalarVecSpace q fs.length).map (fun ms => vecAddScalar fs ms))
      (uniformScalarVecSpace q fs.length) := by
  induction fs with
  | nil =>
    exact exactDistEq_refl [[]]
  | cons f rest ih =>
    simp only [List.length_cons, uniformScalarVecSpace]
    have hMap :
        ((prodSpace (List.finRange q) (uniformScalarVecSpace q rest.length)).map
            (fun pair => finToScalar pair.1 :: pair.2)).map (fun ms => vecAddScalar (f :: rest) ms) =
        (prodSpace ((List.finRange q).map (shiftFin f))
            ((uniformScalarVecSpace q rest.length).map (vecAddScalar rest))).map
            (fun pair => finToScalar pair.1 :: pair.2) := by
      rw [prodSpace_map, List.map_map, List.map_map]
      apply List.map_congr_left
      intro pair _
      simp only [Function.comp_apply, vecAddScalar, shiftFin, finToScalar_scalarToFin,
                 Scalar.add_comm f (finToScalar pair.1)]
    rw [hMap]
    have hHead : exactDistEq ((List.finRange q).map (shiftFin f)) (List.finRange q) :=
      exactDistEq_finRange_bijection (shiftFin f) (shiftFin (-f))
        (shiftFin_left_inv f) (shiftFin_right_inv f)
    exact exactDistEq_map (fun pair => finToScalar pair.1 :: pair.2) (exactDistEq_prod hHead ih)

/--
  **Theorem 5f (`whir_cfs17_mask_perfect_hiding` — Prime-Order Field CFS17 Linear Mask-Oracle HVZK):**
  In ANY prime-order scalar field `Scalar q` (`[PrimeOrder q]`), given ANY witness `w : W`
  and ANY sequence of `k` deterministic witness linear functionals `evals w : List (Scalar q)`
  masked by an independent uniform mask vector `ms ∈ (Scalar q)^k`:
  the joint masked view `(f_1(w) + m_1, ..., f_k(w) + m_k)` is **perfectly identically
  distributed to uniform `(Scalar q)^k`** — completely independent of the witness `w`
  for EVERY unbounded distinguisher `D`!
-/
theorem whir_cfs17_mask_perfect_hiding
    {q k : Nat} [PrimeOrder q]
    {W : Type} (evals : W → List (Scalar q)) (w : W) (hLen : (evals w).length = k) :
    exactDistEq
      ((uniformScalarVecSpace q k).map (fun ms => vecAddScalar (evals w) ms))
      (uniformScalarVecSpace q k) := by
  subst hLen
  exact exactDistEq_vecAddScalar (evals w)

/--
  **Corollary (Exact Witness Indistinguishability of CFS17 / WHIR Masked Linear Views):**
  For ANY two witnesses `w1 w2 : W` producing `k` linear functionals, their masked views
  have **exact zero statistical distance** against every unbounded distinguisher `D`.
-/
theorem whir_cfs17_witness_indistinguishable
    {q k : Nat} [PrimeOrder q]
    {W : Type} (evals : W → List (Scalar q)) (w1 w2 : W)
    (h1 : (evals w1).length = k) (h2 : (evals w2).length = k) :
    exactDistEq
      ((uniformScalarVecSpace q k).map (fun ms => vecAddScalar (evals w1) ms))
      ((uniformScalarVecSpace q k).map (fun ms => vecAddScalar (evals w2) ms)) :=
  exactDistEq_trans
    (whir_cfs17_mask_perfect_hiding evals w1 h1)
    (exactDistEq_symm (whir_cfs17_mask_perfect_hiding evals w2 h2))

/-! ### 6. Concrete Unconditional `secp256k1` Instantiations & Explicit-Hypothesis `P-521` -/

/--
  **Unconditional `secp256k1` Real Blinded 5-Equation CMZ14 `ShowPresentation` Perfect SHVZK**
  (automatically discharges `[PrimeOrder SECP_N]` via kernel-checked `Primality.instPrimeSecpN`!).
-/
theorem secp256k1_kvacShow_5eq_shvzk_perfect
    {G : Type} [PrimeGroup G SECP_N]
    (gens : Kvac.KvacGens SECP_N G) (sk : Kvac.IssuerSecretKey SECP_N)
    (mac : Kvac.Mac G) (m1 m2 z1 z2 r rho t chal : Scalar SECP_N)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let pp := Kvac.derivePublicParams gens sk
    let macBar := Kvac.rerandomizeMac t mac
    let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
    let vCheck := Kvac.verifierCheckPoint sk pres
    exactDistEq
      ((finSpace6 SECP_N).map (fun p =>
        kvacShow5EqReal gens pp pres m1 m2 z1 z2 r rho chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2)))
      ((finSpace6 SECP_N).map (fun p =>
        kvacShow5EqSim gens pp pres vCheck chal
          { sM1  := finToScalar p.1
            sM2  := finToScalar p.2.1
            sZ1  := finToScalar p.2.2.1
            sZ2  := finToScalar p.2.2.2.1
            sR   := finToScalar p.2.2.2.2.1
            sRho := finToScalar p.2.2.2.2.2 })) :=
  kvacShow_5eq_shvzk_perfect gens sk mac m1 m2 z1 z2 r rho t chal hValid

/--
  **Unconditional `secp256k1` Full CMZ14 Presentation Blindness & Issuer-Unlinkability**
  (automatically discharges `[PrimeOrder SECP_N]` via kernel-checked `Primality.instPrimeSecpN`!):
  proves the ENTIRE joint `(pres, ann, chal, resp)` view is information-theoretically unlinkable
  to `(mac, m1)` even against the adversarial issuer holding `sk`!
-/
theorem secp256k1_kvacShow_full_issuer_unlinkability_perfect
    {G : Type} [PrimeGroup G SECP_N]
    (gens : Kvac.KvacGens SECP_N G) (sk : Kvac.IssuerSecretKey SECP_N)
    (mac : Kvac.Mac G) (m1 m2 du dH chal : Scalar SECP_N) (nf : G)
    (hValid : Kvac.validMac sk m1 m2 mac)
    (hDu : mac.u = smul du gen)
    (hDH : gens.h = smul dH gen) (hdH : dH ≠ 0)
    (hNf : nf = smul m2 gens.hNf) :
    exactDistEq
      ((kvacPresRandSpace SECP_N).map (kvacRealPres gens mac m1 m2))
      ((kvacPresRandSpace SECP_N).map (kvacSimPres nf)) ∧
    (∀ p1 ∈ kvacPresRandSpace SECP_N,
      (kvacRealPres gens mac m1 m2 p1).uBar ≠ zero ∧ (kvacSimPres nf p1).uBar ≠ zero) ∧
    exactDistEq
      (kvacShowFullRealDist gens sk mac m1 m2 chal)
      (kvacShowFullSimDist gens sk nf chal) ∧
    (∀ tr ∈ kvacShowFullSimDist gens sk nf chal,
      kvacShow5EqVerifies gens (Kvac.derivePublicParams gens sk)
        (Kvac.verifierCheckPoint sk tr.pres) tr) :=
  kvacShow_full_issuer_unlinkability_perfect gens sk mac m1 m2 du dH chal nf
    hValid hDu hDH hdH hNf

/--
  **Unconditional `secp256k1` `reveal_m1 = true` (Anti-DoS Mode) CMZ14 Perfect SHVZK**
  (automatically discharges `[PrimeOrder SECP_N]` via kernel-checked `Primality.instPrimeSecpN`!).
-/
theorem secp256k1_kvacShow_revealM1_shvzk_perfect
    {G : Type} [PrimeGroup G SECP_N]
    (gens : Kvac.KvacGens SECP_N G) (sk : Kvac.IssuerSecretKey SECP_N)
    (mac : Kvac.Mac G) (m1 m2 z1 z2 r rho t chal : Scalar SECP_N)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let pp := Kvac.derivePublicParams gens sk
    let macBar := Kvac.rerandomizeMac t mac
    let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
    let vCheck := Kvac.verifierCheckPoint sk pres
    exactDistEq
      ((finSpace5 SECP_N).map (fun p =>
        kvacShowRevealM1Real gens pp pres m1 m2 z1 z2 r rho chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2)))
      ((finSpace5 SECP_N).map (fun p =>
        kvacShowRevealM1Sim gens pp pres m1 vCheck chal
          { sM2  := finToScalar p.1
            sZ1  := finToScalar p.2.1
            sZ2  := finToScalar p.2.2.1
            sR   := finToScalar p.2.2.2.1
            sRho := finToScalar p.2.2.2.2 })) :=
  kvacShow_revealM1_shvzk_perfect gens sk mac m1 m2 z1 z2 r rho t chal hValid

/--
  **Unconditional `secp256k1` 9-Equation `HonestIssue` Perfect SHVZK**
  (automatically discharges `[PrimeOrder SECP_N]` via kernel-checked `Primality.instPrimeSecpN`!).
-/
theorem secp256k1_honest_issue_shvzk_perfect
    {G : Type} [PrimeGroup G SECP_N]
    (gens : Kvac.KvacGens SECP_N G) (sk : Kvac.IssuerSecretKey SECP_N)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (b rIss chal : Scalar SECP_N) :
    let pp := Kvac.derivePublicParams gens sk
    let stmt := honestIssueStatement gens sk userPk ct1 ct2 b rIss
    exactDistEq
      ((finSpace6 SECP_N).map (fun p =>
        honestIssueReal gens sk userPk ct1 ct2 b rIss chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2)))
      ((finSpace6 SECP_N).map (fun p =>
        honestIssueSim gens pp userPk ct1 ct2 stmt chal
          { sB := finToScalar p.1
            sBx0 := finToScalar p.2.1
            sBx1 := finToScalar p.2.2.1
            sBx2 := finToScalar p.2.2.2.1
            sBx0Blind := finToScalar p.2.2.2.2.1
            sRIss := finToScalar p.2.2.2.2.2 })) :=
  honestIssue_shvzk_perfect gens sk userPk ct1 ct2 b rIss chal

/-- **Unconditional `secp256k1` Schnorr Perfect SHVZK**. -/
theorem secp256k1_schnorr_shvzk_perfect
    {G : Type} [PrimeGroup G SECP_N]
    (x c : Scalar SECP_N) (pk : G) (hpk : pk = smul x gen) :
    exactDistEq
      ((List.finRange SECP_N).map (fun k => schnorrReal x (finToScalar k) c))
      ((List.finRange SECP_N).map (fun s => schnorrSim pk (finToScalar s) c)) :=
  schnorr_shvzk_perfect x c pk hpk

/-- **Unconditional `secp256k1` CMZ14 `Show` Pedersen/Okamoto Perfect SHVZK**. -/
theorem secp256k1_kvacShow_pedersen_shvzk_perfect
    {G : Type} [PrimeGroup G SECP_N]
    (hGen C : G) (v r c : Scalar SECP_N)
    (hC : C = add (smul v gen) (smul r hGen)) :
    exactDistEq
      ((abSpace SECP_N).map (fun p => pedersenOpenReal hGen v r (finToScalar p.1) (finToScalar p.2) c))
      ((abSpace SECP_N).map (fun p => pedersenOpenSim hGen C (finToScalar p.1) (finToScalar p.2) c)) :=
  kvacShow_pedersen_shvzk_perfect hGen C v r c hC

/-- **Unconditional `secp256k1` Bulletproofs Polynomial Blinding Perfect SHVZK**
    (automatically discharges `[PrimeOrder SECP_N]` via `Primality.instPrimeSecpN`). -/
theorem secp256k1_bulletproof_poly_blinding_shvzk
    (gamma alpha tau2 z x : Scalar SECP_N) (hx : x ≠ 0) :
    exactDistEq
      ((abSpace SECP_N).map (fun p =>
        bpBlindingScalars gamma alpha tau2 z x (finToScalar p.1) (finToScalar p.2)))
      ((abSpace SECP_N).map (fun p => (finToScalar p.1, finToScalar p.2))) :=
  bulletproof_poly_blinding_shvzk gamma alpha tau2 z x hx

/-- **Unconditional `secp256k1` Full Bulletproofs Polynomial-Check Transcript SHVZK**
    (automatically discharges `[PrimeOrder SECP_N]` via `Primality.instPrimeSecpN`). -/
theorem secp256k1_bulletproof_poly_transcript_shvzk_perfect
    {G : Type} [PrimeGroup G SECP_N]
    (hGen V T2 : G) (v gamma alpha t1 t2 tau2 delta z x : Scalar SECP_N)
    (hx : x ≠ 0)
    (hV : V = add (smul v gen) (smul gamma hGen))
    (hT2 : T2 = add (smul t2 gen) (smul tau2 hGen)) :
    let tHat : Scalar SECP_N := ((z * z) * v + delta) + t1 * x + t2 * (x * x)
    exactDistEq
      ((abSpace SECP_N).map (fun p =>
        bpPolyTranscriptReal hGen t1 gamma alpha tau2 z x (finToScalar p.1) (finToScalar p.2)))
      ((abSpace SECP_N).map (fun p =>
        bpPolyTranscriptSim hGen V T2 delta tHat z x (finToScalar p.1) (finToScalar p.2))) :=
  bulletproof_poly_transcript_shvzk_perfect hGen V T2 v gamma alpha t1 t2 tau2 delta z x hx hV hT2

/-- **Unconditional `secp256k1` CFS17 Linear Mask-Oracle Perfect HVZK**
    (automatically discharges `[PrimeOrder SECP_N]` via `Primality.instPrimeSecpN`). -/
theorem secp256k1_whir_cfs17_mask_perfect_hiding
    {k : Nat} {W : Type} (evals : W → List (Scalar SECP_N))
    (w : W) (hLen : (evals w).length = k) :
    exactDistEq
      ((uniformScalarVecSpace SECP_N k).map (fun ms => vecAddScalar (evals w) ms))
      (uniformScalarVecSpace SECP_N k) :=
  whir_cfs17_mask_perfect_hiding evals w hLen

/-- **Unconditional NIST `P-521` Blinded 5-Equation CMZ14 `ShowPresentation` Perfect SHVZK**
    (automatically discharges `[PrimeOrder P521_N]` via `Primality.instPrimeP521N`). -/
theorem p521_kvacShow_5eq_shvzk_perfect
    {G : Type} [PrimeGroup G P521_N]
    (gens : Kvac.KvacGens P521_N G) (sk : Kvac.IssuerSecretKey P521_N)
    (mac : Kvac.Mac G) (m1 m2 z1 z2 r rho t chal : Scalar P521_N)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let pp := Kvac.derivePublicParams gens sk
    let macBar := Kvac.rerandomizeMac t mac
    let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
    let vCheck := Kvac.verifierCheckPoint sk pres
    exactDistEq
      ((finSpace6 P521_N).map (fun p =>
        kvacShow5EqReal gens pp pres m1 m2 z1 z2 r rho chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2)))
      ((finSpace6 P521_N).map (fun p =>
        kvacShow5EqSim gens pp pres vCheck chal
          { sM1  := finToScalar p.1
            sM2  := finToScalar p.2.1
            sZ1  := finToScalar p.2.2.1
            sZ2  := finToScalar p.2.2.2.1
            sR   := finToScalar p.2.2.2.2.1
            sRho := finToScalar p.2.2.2.2.2 })) :=
  kvacShow_5eq_shvzk_perfect gens sk mac m1 m2 z1 z2 r rho t chal hValid

/-- **Unconditional NIST `P-521` Full CMZ14 Presentation Blindness & Issuer-Unlinkability**
    (automatically discharges `[PrimeOrder P521_N]` via `Primality.instPrimeP521N`). -/
theorem p521_kvacShow_full_issuer_unlinkability_perfect
    {G : Type} [PrimeGroup G P521_N]
    (gens : Kvac.KvacGens P521_N G) (sk : Kvac.IssuerSecretKey P521_N)
    (mac : Kvac.Mac G) (m1 m2 du dH chal : Scalar P521_N) (nf : G)
    (hValid : Kvac.validMac sk m1 m2 mac)
    (hDu : mac.u = smul du gen)
    (hDH : gens.h = smul dH gen) (hdH : dH ≠ 0)
    (hNf : nf = smul m2 gens.hNf) :
    exactDistEq
      ((kvacPresRandSpace P521_N).map (kvacRealPres gens mac m1 m2))
      ((kvacPresRandSpace P521_N).map (kvacSimPres nf)) ∧
    (∀ p1 ∈ kvacPresRandSpace P521_N,
      (kvacRealPres gens mac m1 m2 p1).uBar ≠ zero ∧ (kvacSimPres nf p1).uBar ≠ zero) ∧
    exactDistEq
      (kvacShowFullRealDist gens sk mac m1 m2 chal)
      (kvacShowFullSimDist gens sk nf chal) ∧
    (∀ tr ∈ kvacShowFullSimDist gens sk nf chal,
      kvacShow5EqVerifies gens (Kvac.derivePublicParams gens sk)
        (Kvac.verifierCheckPoint sk tr.pres) tr) :=
  kvacShow_full_issuer_unlinkability_perfect gens sk mac m1 m2 du dH chal nf
    hValid hDu hDH hdH hNf

/-- **Unconditional NIST `P-521` `reveal_m1 = true` (Anti-DoS Mode) CMZ14 Perfect SHVZK**
    (automatically discharges `[PrimeOrder P521_N]` via `Primality.instPrimeP521N`). -/
theorem p521_kvacShow_revealM1_shvzk_perfect
    {G : Type} [PrimeGroup G P521_N]
    (gens : Kvac.KvacGens P521_N G) (sk : Kvac.IssuerSecretKey P521_N)
    (mac : Kvac.Mac G) (m1 m2 z1 z2 r rho t chal : Scalar P521_N)
    (hValid : Kvac.validMac sk m1 m2 mac) :
    let pp := Kvac.derivePublicParams gens sk
    let macBar := Kvac.rerandomizeMac t mac
    let pres := Kvac.buildPresentation gens macBar m1 m2 z1 z2 r rho
    let vCheck := Kvac.verifierCheckPoint sk pres
    exactDistEq
      ((finSpace5 P521_N).map (fun p =>
        kvacShowRevealM1Real gens pp pres m1 m2 z1 z2 r rho chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2)))
      ((finSpace5 P521_N).map (fun p =>
        kvacShowRevealM1Sim gens pp pres m1 vCheck chal
          { sM2  := finToScalar p.1
            sZ1  := finToScalar p.2.1
            sZ2  := finToScalar p.2.2.1
            sR   := finToScalar p.2.2.2.1
            sRho := finToScalar p.2.2.2.2 })) :=
  kvacShow_revealM1_shvzk_perfect gens sk mac m1 m2 z1 z2 r rho t chal hValid

/-- **Unconditional NIST `P-521` 9-Equation `HonestIssue` Perfect SHVZK**
    (automatically discharges `[PrimeOrder P521_N]` via `Primality.instPrimeP521N`). -/
theorem p521_honest_issue_shvzk_perfect
    {G : Type} [PrimeGroup G P521_N]
    (gens : Kvac.KvacGens P521_N G) (sk : Kvac.IssuerSecretKey P521_N)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G) (b rIss chal : Scalar P521_N) :
    let pp := Kvac.derivePublicParams gens sk
    let stmt := honestIssueStatement gens sk userPk ct1 ct2 b rIss
    exactDistEq
      ((finSpace6 P521_N).map (fun p =>
        honestIssueReal gens sk userPk ct1 ct2 b rIss chal
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2.1)
          (finToScalar p.2.2.2.1) (finToScalar p.2.2.2.2.1) (finToScalar p.2.2.2.2.2)))
      ((finSpace6 P521_N).map (fun p =>
        honestIssueSim gens pp userPk ct1 ct2 stmt chal
          { sB := finToScalar p.1
            sBx0 := finToScalar p.2.1
            sBx1 := finToScalar p.2.2.1
            sBx2 := finToScalar p.2.2.2.1
            sBx0Blind := finToScalar p.2.2.2.2.1
            sRIss := finToScalar p.2.2.2.2.2 })) :=
  honestIssue_shvzk_perfect gens sk userPk ct1 ct2 b rIss chal

/-- **Unconditional NIST `P-521` Bulletproofs Polynomial Blinding Perfect SHVZK**
    (automatically discharges `[PrimeOrder P521_N]` via `Primality.instPrimeP521N`). -/
theorem p521_bulletproof_poly_blinding_shvzk
    (gamma alpha tau2 z x : Scalar P521_N) (hx : x ≠ 0) :
    exactDistEq
      ((abSpace P521_N).map (fun p =>
        bpBlindingScalars gamma alpha tau2 z x (finToScalar p.1) (finToScalar p.2)))
      ((abSpace P521_N).map (fun p => (finToScalar p.1, finToScalar p.2))) :=
  bulletproof_poly_blinding_shvzk gamma alpha tau2 z x hx

end ArkPrivacy.ZK
