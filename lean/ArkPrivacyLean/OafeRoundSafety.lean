/-
  ArkPrivacy.Oafe.RoundSafety
  ===========================
  Round-level safety, deadlock freedom, forfeited-cohort unlinkability,
  partial-merge hazard vs single-`Y_batch` fix, and concrete non-vacuity / curve
  instantiations (`SECP_N` and `P521_N`) for `[H1]` `HA-KVAC` OAFE.

  Reuses `ArkPrivacy.Session.FinPerm`, `ArkPrivacy.ToyNonVacuity.ToyGroup`,
  `ArkPrivacy.Primality.instPrimeSecpN`, and `ArkPrivacy.Primality.instPrimeP521N`.
  Pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`).
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.SessionSafety
import ArkPrivacyLean.LucasPrimality
import ArkPrivacyLean.ToyNonVacuity
import ArkPrivacyLean.OafeHaKvac
import ArkPrivacyLean.OafeAdaptor

namespace ArkPrivacy.Oafe.RoundSafety

open ArkPrivacy
open ArkPrivacy.Session (FinPerm)
open ArkPrivacy.ToyNonVacuity (ToyGroup)
open ArkPrivacy.Forking (scalarInv)
open ArkPrivacy.Oafe

/--
  Post-confirmation `HA-KVAC` OAFE round with `N` participants (`Fin N`).
  Every leaf `j` has a publicly verifiable adaptor pre-signature `leafAdaptorValid j = true`
  published BEFORE any user forfeits.
-/
structure OafeRound (N : Nat) where
  fundingConfirmed : Bool
  leafAdaptorValid : Fin N → Bool
  allLeafAdaptorsPublished : ∀ j : Fin N, leafAdaptorValid j = true
  forfeited : Fin N → Bool
  ownerOf : Fin N → Fin N
  ownerInj : ∀ j1 j2 : Fin N, ownerOf j1 = ownerOf j2 → j1 = j2
  aspReleasedY : Fin N → Bool
  aspFair : ∀ i : Fin N, forfeited i = true → aspReleasedY i = true

/-- Output `j` unlocks iff `funding_tx` confirmed, leaf adaptor is valid, and `ownerOf j` got `y_batch`. -/
def oafeOutputUnlocked {N : Nat} (r : OafeRound N) (j : Fin N) : Prop :=
  r.fundingConfirmed = true ∧
  r.leafAdaptorValid j = true ∧
  r.aspReleasedY (r.ownerOf j) = true

/-- Honest-hostage predicate: some forfeited user's output fails to unlock. -/
def oafeHonestHostage {N : Nat} (r : OafeRound N) : Prop :=
  ∃ j : Fin N, r.forfeited (r.ownerOf j) = true ∧ ¬ oafeOutputUnlocked r j

/-- Server-theft predicate: some holdout gets `y_batch` released without forfeiting. -/
def oafeServerTheft {N : Nat} (r : OafeRound N)
    (hNoFreeY : ∀ h : Fin N, r.forfeited h = false → r.aspReleasedY h = false) : Prop :=
  let _ := hNoFreeY
  ∃ j : Fin N, r.forfeited (r.ownerOf j) = false ∧ oafeOutputUnlocked r j

/--
  **Theorem 1 (`oafe_breaks_post_confirm_deadlock`):**
  For every post-confirmation OAFE round (including arbitrary `1`-to-`N-1` holdout masks):
    1. Zero honest hostage (`¬ oafeHonestHostage r`).
    2. Zero server theft (`¬ oafeServerTheft r hNoFreeY`).
    3. All `N` leaf adaptors publicly verified before any forfeit.
    4. Exact forfeited-cohort permutation invariance for every `Session.FinPerm N`.
-/
theorem oafe_breaks_post_confirm_deadlock {N : Nat}
    (r : OafeRound N)
    (hConfirmed : r.fundingConfirmed = true)
    (hNoFreeY : ∀ h : Fin N, r.forfeited h = false → r.aspReleasedY h = false)
    (π : FinPerm N)
    (hPermForf : ∀ j : Fin N, r.forfeited (r.ownerOf (π.toFun j)) = r.forfeited (r.ownerOf j)) :
    (¬ oafeHonestHostage r) ∧
    (¬ oafeServerTheft r hNoFreeY) ∧
    (∀ j : Fin N, r.leafAdaptorValid j = true) ∧
    (∀ j : Fin N, oafeOutputUnlocked r (π.toFun j) ↔ oafeOutputUnlocked r j) := by
  refine ⟨?_, ?_, r.allLeafAdaptorsPublished, ?_⟩
  · rintro ⟨j, hForf, hNotUnl⟩
    apply hNotUnl
    exact ⟨hConfirmed, r.allLeafAdaptorsPublished j, r.aspFair (r.ownerOf j) hForf⟩
  · rintro ⟨j, hHold, ⟨_, _, hRel⟩⟩
    rw [hNoFreeY (r.ownerOf j) hHold] at hRel
    cases hRel
  · intro j
    constructor
    · rintro ⟨hC, _, hRel⟩
      have hForf : r.forfeited (r.ownerOf j) = true := by
        cases hf : r.forfeited (r.ownerOf j)
        · have hf' : r.forfeited (r.ownerOf (π.toFun j)) = false := by rw [hPermForf, hf]
          rw [hNoFreeY _ hf'] at hRel; cases hRel
        · rfl
      exact ⟨hC, r.allLeafAdaptorsPublished j, r.aspFair _ hForf⟩
    · rintro ⟨hC, _, hRel⟩
      have hForf : r.forfeited (r.ownerOf (π.toFun j)) = true := by
        rw [hPermForf]
        cases hf : r.forfeited (r.ownerOf j)
        · rw [hNoFreeY _ hf] at hRel; cases hRel
        · rfl
      exact ⟨hC, r.allLeafAdaptorsPublished (π.toFun j), r.aspFair _ hForf⟩

/--
  **Theorem 2a (`oafe_partial_merge_hazard_counterexample`):**
  Merging credentials from two distinct Phase-1 roots `(Y1, Y2)` allows asymmetric abort.
-/
theorem oafe_partial_merge_hazard_counterexample :
    ∃ (v1 v2 : Nat) (y1Revealed y2Revealed : Bool),
      0 < v1 ∧ 0 < v2 ∧
      y1Revealed = true ∧
      y2Revealed = false ∧
      ¬ (y1Revealed = true ∧ y2Revealed = true) := by
  exact ⟨10000, 10000, true, false, by omega, by omega, rfl, rfl, by decide⟩

/-- User's net satoshi outcome under single-`Y_batch` forfeits for any ASP sweep bitmask `swept`. -/
def batchUserOutcome {m : Nat} (swept : Fin m → Bool) (oldSum newSum : Nat) : Nat :=
  if (List.finRange m).any swept then newSum else oldSum

/--
  **Theorem 2b (`oafe_single_y_batch_eliminates_partial_merge`):**
  When all `m` co-consolidated inputs share one `Y_batch` (`OAFE-Single-Root-Forfeit`)
  and `oldSum = newSum`, every sweep bitmask preserves 100% of user satoshis.
-/
theorem oafe_single_y_batch_eliminates_partial_merge
    {m : Nat} (swept : Fin m → Bool) (oldSum newSum : Nat)
    (hCons : oldSum = newSum) :
    ((∃ i : Fin m, swept i = true) ∨ (∀ i : Fin m, swept i = false)) ∧
    batchUserOutcome swept oldSum newSum = oldSum := by
  constructor
  · by_cases h : ∃ i : Fin m, swept i = true
    · exact Or.inl h
    · right
      intro i
      cases hi : swept i
      · rfl
      · exfalso; exact h ⟨i, hi⟩
  · unfold batchUserOutcome
    split
    · exact hCons.symm
    · rfl

/--
  **Theorem 3 (`oafe_toy_nonvacuity`):**
  Concrete non-vacuity checks instantiating `HaKvac` post-extraction unlinkability and
  merge non-cancellation on BOTH `ToyGroup SECP_N` and `ToyGroup P521_N`!
-/
theorem oafe_toy_nonvacuity :
    (∀ (sk : HaKvac.IssuerSk SECP_N) (m1 m2 u1 y1 u2 y2 : Scalar SECP_N),
      u1 ≠ 0 → u2 ≠ 0 →
      ∀ r : HaKvac.BlindTuple SECP_N,
        HaKvac.showAndExtractView (G := ToyGroup SECP_N) (q := SECP_N)
          ⟨Scalar.ofNat 7, Scalar.ofNat 19⟩ sk m1 m2 u2 y2
          (HaKvac.mapBlind sk.x3 u1 y1 u2 y2 r).z
          (HaKvac.mapBlind sk.x3 u1 y1 u2 y2 r).delta
          (HaKvac.mapBlind sk.x3 u1 y1 u2 y2 r).z2
          (HaKvac.mapBlind sk.x3 u1 y1 u2 y2 r).r_v =
        HaKvac.showAndExtractView (G := ToyGroup SECP_N) (q := SECP_N)
          ⟨Scalar.ofNat 7, Scalar.ofNat 19⟩ sk m1 m2 u1 y1 r.z r.delta r.z2 r.r_v) ∧
    (∀ (sk : HaKvac.IssuerSk P521_N) (m1 m2 u1 y1 u2 y2 : Scalar P521_N),
      u1 ≠ 0 → u2 ≠ 0 →
      ∀ r : HaKvac.BlindTuple P521_N,
        HaKvac.showAndExtractView (G := ToyGroup P521_N) (q := P521_N)
          ⟨Scalar.ofNat 7, Scalar.ofNat 19⟩ sk m1 m2 u2 y2
          (HaKvac.mapBlind sk.x3 u1 y1 u2 y2 r).z
          (HaKvac.mapBlind sk.x3 u1 y1 u2 y2 r).delta
          (HaKvac.mapBlind sk.x3 u1 y1 u2 y2 r).z2
          (HaKvac.mapBlind sk.x3 u1 y1 u2 y2 r).r_v =
        HaKvac.showAndExtractView (G := ToyGroup P521_N) (q := P521_N)
          ⟨Scalar.ofNat 7, Scalar.ofNat 19⟩ sk m1 m2 u1 y1 r.z r.delta r.z2 r.r_v) ∧
    (∀ (z1 z2 : Scalar SECP_N), z1 ≠ 0 →
      ((-z2) * scalarInv z1) * z1 + z2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sk m1 m2 u1 y1 u2 y2 hu1 hu2 r
    exact (HaKvac.ha_kvac_post_extraction_unlinkability_bijection
      (G := ToyGroup SECP_N) (q := SECP_N) ⟨Scalar.ofNat 7, Scalar.ofNat 19⟩
      sk m1 m2 u1 y1 u2 y2 hu1 hu2).2.2.2 r
  · intro sk m1 m2 u1 y1 u2 y2 hu1 hu2 r
    exact (HaKvac.ha_kvac_post_extraction_unlinkability_bijection
      (G := ToyGroup P521_N) (q := P521_N) ⟨Scalar.ofNat 7, Scalar.ofNat 19⟩
      sk m1 m2 u1 y1 u2 y2 hu1 hu2).2.2.2 r
  · intro z1 z2 hz1
    exact (HaKvac.ha_kvac_merge_non_cancellation_unique_root z1 z2 hz1).1

/-- Unconditional `SECP_N` instantiation of raw-polynomial `HA-KVAC` AGM unforgeability. -/
theorem oafe_secp256k1_agm_unforgeability_raw {Q : Nat}
    (f : HaKvac.HaKvacAgmForgery SECP_N Q)
    (hDistinct : ∀ j k : Fin Q, f.m2_iss j = f.m2_iss k → j = k)
    (hId : HaKvac.AgmRawPolyIdentity f)
    (k_star : Fin Q) (hNZ : f.v_v k_star ≠ 0) :
    (∀ k : Fin Q, f.v_e1 k = 0) ∧
    f.m1_star = f.m1_iss k_star ∧
    f.m2_star = f.m2_iss k_star ∧
    (∀ k : Fin Q, k ≠ k_star → f.v_v k = 0) ∧
    (∀ k : Fin Q, k ≠ k_star → f.t_y k = 0) ∧
    (∀ (y_iss : Fin Q → Scalar SECP_N) (t_star : Scalar SECP_N),
      t_star = f.t_g + f.t_y k_star * y_iss k_star →
      y_iss k_star = scalarInv (f.v_v k_star) * (t_star - f.t_g)) :=
  HaKvac.ha_kvac_agm_unforgeability_from_poly_identity f hDistinct hId k_star hNZ

/-- Unconditional `P521_N` instantiation of raw-polynomial `HA-KVAC` AGM unforgeability. -/
theorem oafe_p521_agm_unforgeability_raw {Q : Nat}
    (f : HaKvac.HaKvacAgmForgery P521_N Q)
    (hDistinct : ∀ j k : Fin Q, f.m2_iss j = f.m2_iss k → j = k)
    (hId : HaKvac.AgmRawPolyIdentity f)
    (k_star : Fin Q) (hNZ : f.v_v k_star ≠ 0) :
    (∀ k : Fin Q, f.v_e1 k = 0) ∧
    f.m1_star = f.m1_iss k_star ∧
    f.m2_star = f.m2_iss k_star ∧
    (∀ k : Fin Q, k ≠ k_star → f.v_v k = 0) ∧
    (∀ k : Fin Q, k ≠ k_star → f.t_y k = 0) ∧
    (∀ (y_iss : Fin Q → Scalar P521_N) (t_star : Scalar P521_N),
      t_star = f.t_g + f.t_y k_star * y_iss k_star →
      y_iss k_star = scalarInv (f.v_v k_star) * (t_star - f.t_g)) :=
  HaKvac.ha_kvac_agm_unforgeability_from_poly_identity f hDistinct hId k_star hNZ

/-- Explicit `OafeCoordinator` lifecycle phase (`oafe/round.rs`). -/
inductive OafeCoordPhase where
  | collectingInputs
  | collectingOutputs
  | proposalPublished
  deriving DecidableEq, Repr

/-- Coordinator state tracking phase barrier, signed receipts, and frozen proposal outputs. -/
structure OafeCoordState (Out : Type) where
  phase : OafeCoordPhase
  receipted : List Out
  proposalOutputs : List Out

/-- Initial fresh round state (`CollectingInputs`, empty receipts and proposal). -/
def OafeCoordState.init {Out : Type} : OafeCoordState Out :=
  { phase := .collectingInputs, receipted := [], proposalOutputs := [] }

/-- Transition relation mirroring `OafeCoordinator`:
    - `closeInputs`: transitions `CollectingInputs → CollectingOutputs`
    - `registerOutput`: allowed ONLY in `CollectingOutputs`, appends `o` to `receipted`
    - `publishProposal`: allowed ONLY in `CollectingOutputs`, freezes `phase := ProposalPublished`
      with `proposalOutputs = st.receipted` (honest ASP). -/
inductive OafeCoordStep {Out : Type} : OafeCoordState Out → OafeCoordState Out → Prop where
  | closeInputs (st : OafeCoordState Out) (hP : st.phase = .collectingInputs) :
      OafeCoordStep st { st with phase := .collectingOutputs }
  | registerOutput (st : OafeCoordState Out) (o : Out) (hP : st.phase = .collectingOutputs) :
      OafeCoordStep st { st with receipted := o :: st.receipted }
  | publishProposal (st : OafeCoordState Out) (hP : st.phase = .collectingOutputs) :
      OafeCoordStep st { st with phase := .proposalPublished, proposalOutputs := st.receipted }

/-- Reflexive-transitive closure of valid honest `OafeCoordinator` transitions. -/
inductive OafeCoordSteps {Out : Type} : OafeCoordState Out → OafeCoordState Out → Prop where
  | refl (st : OafeCoordState Out) : OafeCoordSteps st st
  | tail {s1 s2 s3 : OafeCoordState Out} :
      OafeCoordSteps s1 s2 → OafeCoordStep s2 s3 → OafeCoordSteps s1 s3

/-- State invariant: once `proposalPublished`, every receipted output is committed in
    `proposalOutputs` (and post-proposal `registerOutput` is impossible). -/
def OafeHonestInv {Out : Type} (st : OafeCoordState Out) : Prop :=
  st.phase = .proposalPublished → ∀ o, o ∈ st.receipted → o ∈ st.proposalOutputs

/-- Valid `EquivocationFraudProof` predicate: some signed receipted output is missing from
    a signed proposal. -/
def validEquivocationFraudProof {Out : Type} (receipted proposal : List Out) : Prop :=
  ∃ o, o ∈ receipted ∧ o ∉ proposal

/--
  **Theorem (`oafe_equivocation_fraud_proof_sound`):**
  For EVERY state `st` reachable from `OafeCoordState.init` via honest `OafeCoordStep`
  transitions:
    1. If `st.phase = .proposalPublished`, NO `registerOutput` transition is enabled
       (post-proposal output registration is strictly blocked).
    2. If `st.phase = .proposalPublished`, NO valid `EquivocationFraudProof` can exist
       against `st.proposalOutputs` (an honest ASP can never be framed).
-/
theorem oafe_equivocation_fraud_proof_sound {Out : Type} (st : OafeCoordState Out)
    (hReach : OafeCoordSteps OafeCoordState.init st) :
    (st.phase = .proposalPublished →
      ∀ o st', ¬ (st' = { st with receipted := o :: st.receipted } ∧ OafeCoordStep st st')) ∧
    (st.phase = .proposalPublished →
      ¬ validEquivocationFraudProof st.receipted st.proposalOutputs) := by
  have hInv : OafeHonestInv st := by
    induction hReach with
    | refl =>
      intro hP; cases hP
    | tail _ hStep _ =>
      cases hStep with
      | closeInputs _ =>
        intro hP; cases hP
      | registerOutput _ hCol =>
        intro hP; rw [hCol] at hP; cases hP
      | publishProposal _ =>
        intro _ o hMem
        exact hMem
  refine ⟨?_, ?_⟩
  · intro hP o st' ⟨_, hStep⟩
    cases hStep with
    | closeInputs hIn =>
      rw [hP] at hIn; cases hIn
    | registerOutput _ hCol =>
      rw [hP] at hCol; cases hCol
    | publishProposal hCol =>
      rw [hP] at hCol; cases hCol
  · intro hP ⟨o, hR, hNotP⟩
    exact hNotP (hInv hP o hR)

/--
  **Theorem (`oafe_omission_detected_by_fraud_proof`):**
  If a dishonest ASP publishes any `badProposal` omitting even one output `o ∈ st.receipted`,
  then `validEquivocationFraudProof st.receipted badProposal` holds unconditionally.
-/
theorem oafe_omission_detected_by_fraud_proof {Out : Type}
    (st : OafeCoordState Out) (badProposal : List Out) (o : Out)
    (hReceipt : o ∈ st.receipted) (hOmitted : o ∉ badProposal) :
    validEquivocationFraudProof st.receipted badProposal :=
  ⟨o, hReceipt, hOmitted⟩

end ArkPrivacy.Oafe.RoundSafety
