/-
  ArkPrivacyLean.WsArkAtomicity
  =============================
  Machine-checked formal state-machine verification of the `WS-Ark` protocol
  (WabiSabi KVAC + Input-Cosigned VTXO Trees + Atomic Connector Forfeits +
  Signed OutputInclusionReceipts + Blame Rounds), extending `arXiv:2605.20952`
  Definition D.4.

  Scope: proves state-machine and set-theoretic protocol invariants assuming
  unforgeable signatures and injective context tags (cryptographic unforgeability
  and hash collision resistance are abstracted by the model predicates).

  Proved theorems (pure Lean 4, zero `sorry`, zero `native_decide`):
    1. `vtxo_safety_1_of_n_input_cosigner`: In a well-formed round, if an honest
       Phase-1 input omits its cosigner from `treeSignedBy`, `treeFullySigned` fails.
    2. `operator_balance_non_negative`: Whenever `aspMayBroadcast` holds under
       `WellFormedRound`, every input has a connector anchor and a forfeit signature,
       and total committed output value is `≤` total registered input value.
    3. `blame_attribution_complete`: Whenever Phase 3 fails to satisfy `aspMayBroadcast`,
       there exists a specific attributable Phase-1 input `culprit ∈ inputs` missing
       either its tree signature or its connector forfeit signature.
    4. `simultaneous_unlock_zero_timing_oracle`: Every included output leaf in a
       confirmed `WS-Ark` round has identical `outputUnlockHeight = some h*`.
    5. `equivocation_fraud_proof_sound` & `honest_asp_immune_to_fraud_proof`:
       Signed receipts yield a strict dichotomy between tree inclusion and a valid
       equivocation fraud proof.
    6. `phase2_output_binding_blocks_hijack`: Injective `(roundId, outputPubkey)` context
       tags separate distinct output pubkeys.
    7. `asp_derived_forfeit_key_blocks_forgery`: Verifying strictly under the ASP-derived
       output key rejects any signature valid solely under a distinct throwaway key.
-/

namespace ArkPrivacy.WsArk

abbrev InputId := Nat
abbrev OutputId := Nat
abbrev CosignerKey := Nat
abbrev BlockHeight := Nat

/-- Phase-1 registered input with its publicly bound tree-cosigner key. -/
structure RegisteredInput where
  inputId : InputId
  amount : Nat
  cosigner : CosignerKey
  isHonest : Bool
deriving DecidableEq, Repr

/-- Phase-2 anonymously registered output (holds NO tree-signing key!). -/
structure AnonOutput where
  outputId : OutputId
  amount : Nat
  nullifier : Nat
deriving DecidableEq, Repr

/-- Signed inclusion receipt returned synchronously by the ASP at Phase 2. -/
structure OutputReceipt where
  roundId : Nat
  output : AnonOutput
  aspSigned : Bool
deriving DecidableEq, Repr

/-- Proposed VTXO tree + connector commitment built at Phase 3. -/
structure RoundProposal where
  roundId : Nat
  cosignerSet : List CosignerKey
  treeOutputs : List AnonOutput
  connectorsFor : List InputId
  confirmHeight : Option BlockHeight
deriving DecidableEq, Repr

/-- Signatures collected during Phase 3. -/
structure Phase3Signatures where
  treeSignedBy : List CosignerKey
  forfeitSignedBy : List InputId
deriving DecidableEq, Repr

/-- Predicate: `WS-Ark` well-formed Phase-1 / Phase-3 invariant:
    - Every tree cosigner in `prop.cosignerSet` is the exact key of a unique Phase-1 input,
    - Every Phase-1 input has a connector anchor in `prop.connectorsFor`,
    - Sum of tree outputs ≤ sum of registered inputs. -/
structure WellFormedRound (inputs : List RegisteredInput) (prop : RoundProposal) : Prop where
  cosignerExact : ∀ c ∈ prop.cosignerSet, ∃ inp ∈ inputs, inp.cosigner = c
  inputInCosigners : ∀ inp ∈ inputs, inp.cosigner ∈ prop.cosignerSet
  connectorExact : ∀ inp ∈ inputs, inp.inputId ∈ prop.connectorsFor
  cosignerUnique : ∀ a ∈ inputs, ∀ b ∈ inputs, a.cosigner = b.cosigner → a.inputId = b.inputId
  valueConserved : (prop.treeOutputs.map AnonOutput.amount).foldl (· + ·) 0 ≤
                   (inputs.map RegisteredInput.amount).foldl (· + ·) 0

/-- A tree is validly signed iff EVERY cosigner in `prop.cosignerSet` signed it. -/
def treeFullySigned (prop : RoundProposal) (sigs : Phase3Signatures) : Prop :=
  ∀ c ∈ prop.cosignerSet, c ∈ sigs.treeSignedBy

/-- All forfeits are collected iff EVERY Phase-1 input signed its connector forfeit. -/
def allForfeitsSigned (inputs : List RegisteredInput) (sigs : Phase3Signatures) : Prop :=
  ∀ inp ∈ inputs, inp.inputId ∈ sigs.forfeitSignedBy

/-- Honest ASP broadcast rule: broadcast `tx_round` ONLY when BOTH tree is fully
    signed AND all connector forfeits are signed. -/
def aspMayBroadcast (inputs : List RegisteredInput) (prop : RoundProposal)
    (sigs : Phase3Signatures) : Prop :=
  treeFullySigned prop sigs ∧ allForfeitsSigned inputs sigs

/--
  **Theorem 1 (1-of-N Honest Input-Cosigner VTXO Safety):**
  In a well-formed `WS-Ark` round, if ANY single Phase-1 participant `alice` is
  honest and refuses to cosign an unauthorized alternative tree `altProp`
  (so `alice.cosigner ∉ altSigs.treeSignedBy`), then `altProp` CANNOT be validly
  signed — even if the ASP and ALL other `N - 1` participants collude!
-/
theorem vtxo_safety_1_of_n_input_cosigner
    (inputs : List RegisteredInput) (prop : RoundProposal) (sigs : Phase3Signatures)
    (hWF : WellFormedRound inputs prop)
    (alice : RegisteredInput) (hAliceIn : alice ∈ inputs)
    (hAliceRefused : alice.cosigner ∉ sigs.treeSignedBy) :
    ¬ treeFullySigned prop sigs := by
  intro hFull
  exact hAliceRefused (hFull alice.cosigner (hWF.inputInCosigners alice hAliceIn))

/--
  **Theorem 2 (Honest Operator Balance Security Under Arbitrary Byzantine Aborts):**
  If the ASP enforces `aspMayBroadcast`, then whenever `tx_round` is broadcast,
  every registered input `inp ∈ inputs` has BOTH a confirmed connector anchor AND
  a signed forfeit transaction (`inp.inputId ∈ sigs.forfeitSignedBy`), and total
  reclaimable forfeit value is `≥` total committed output VTXO value!
  (If any user aborts, `tx_round` is NOT broadcast, so ASP net loss is `0`.)
-/
theorem operator_balance_non_negative
    (inputs : List RegisteredInput) (prop : RoundProposal) (sigs : Phase3Signatures)
    (hWF : WellFormedRound inputs prop)
    (hBroadcast : aspMayBroadcast inputs prop sigs) :
    (∀ inp ∈ inputs, inp.inputId ∈ prop.connectorsFor ∧ inp.inputId ∈ sigs.forfeitSignedBy) ∧
    (prop.treeOutputs.map AnonOutput.amount).foldl (· + ·) 0 ≤
    (inputs.map RegisteredInput.amount).foldl (· + ·) 0 := by
  refine ⟨?_, hWF.valueConserved⟩
  intro inp hIn
  exact ⟨hWF.connectorExact inp hIn, hBroadcast.2 inp hIn⟩

/--
  **Theorem 3 (Complete Blame Attribution — Anonymous Tree-Abort DoS Impossible!):**
  In `WS-Ark`, whenever Phase 3 fails to broadcast (`¬ aspMayBroadcast`), there exists
  a specific **attributable Phase-1 input `culprit ∈ inputs`** that either failed to
  provide its tree signature OR failed to provide its connector forfeit signature!
  (Contrast with Dog Pack, where an anonymous output holds a tree-signing key and
  can abort without attributing to any input.)
-/
theorem blame_attribution_complete
    (inputs : List RegisteredInput) (prop : RoundProposal) (sigs : Phase3Signatures)
    (hWF : WellFormedRound inputs prop)
    (hAbort : ¬ aspMayBroadcast inputs prop sigs) :
    ∃ culprit ∈ inputs,
      culprit.cosigner ∉ sigs.treeSignedBy ∨ culprit.inputId ∉ sigs.forfeitSignedBy := by
  by_cases hTree : treeFullySigned prop sigs
  · -- Tree was signed, so forfeits must be incomplete
    have hNotForf : ¬ allForfeitsSigned inputs sigs := fun hF => hAbort ⟨hTree, hF⟩
    unfold allForfeitsSigned at hNotForf
    have hEx : ∃ inp ∈ inputs, inp.inputId ∉ sigs.forfeitSignedBy := by
      -- Classical push_neg over finite membership
      apply Classical.byContradiction
      intro hNo
      apply hNotForf
      intro inp hIn
      apply Classical.byContradiction
      intro hNotIn
      exact hNo ⟨inp, hIn, hNotIn⟩
    rcases hEx with ⟨culprit, hIn, hMiss⟩
    exact ⟨culprit, hIn, Or.inr hMiss⟩
  · -- Tree signing aborted: attribute directly to the Phase-1 input owning the missing cosigner
    unfold treeFullySigned at hTree
    have hExC : ∃ c ∈ prop.cosignerSet, c ∉ sigs.treeSignedBy := by
      apply Classical.byContradiction
      intro hNo
      apply hTree
      intro c hc
      apply Classical.byContradiction
      intro hNotIn
      exact hNo ⟨c, hc, hNotIn⟩
    rcases hExC with ⟨c, hcSet, hcMiss⟩
    rcases hWF.cosignerExact c hcSet with ⟨culprit, hIn, rfl⟩
    exact ⟨culprit, hIn, Or.inl hcMiss⟩

/--
  Unlock height of an output `o` in a confirmed `WS-Ark` connector round:
  since `WS-Ark` uses zero per-input hashlocks / claim secrets, every output
  in `prop.treeOutputs` unlocks at the exact confirmation height of `tx_round`.
-/
def outputUnlockHeight (prop : RoundProposal) (o : AnonOutput) : Option BlockHeight :=
  if o ∈ prop.treeOutputs then prop.confirmHeight else none

/--
  **Theorem 4 (Simultaneous Unlock — Zero Selective Secret-Release Timing Oracle):**
  For ANY two outputs `o1, o2` included in a confirmed `WS-Ark` round (`confirmHeight = some h*`),
  both unlock at the **exact same block height `h*`**. The ASP has zero per-input
  secret-release knob to delay one user relative to another.
-/
theorem simultaneous_unlock_zero_timing_oracle
    (prop : RoundProposal) (hStar : BlockHeight) (o1 o2 : AnonOutput)
    (hConf : prop.confirmHeight = some hStar)
    (h1 : o1 ∈ prop.treeOutputs) (h2 : o2 ∈ prop.treeOutputs) :
    outputUnlockHeight prop o1 = some hStar ∧
    outputUnlockHeight prop o2 = some hStar ∧
    outputUnlockHeight prop o1 = outputUnlockHeight prop o2 := by
  simp [outputUnlockHeight, hConf, h1, h2]

/-- Publicly verifiable fraud proof of ASP selective-exclusion equivocation. -/
def validEquivocationFraudProof (receipt : OutputReceipt) (prop : RoundProposal) : Prop :=
  receipt.aspSigned = true ∧
  receipt.roundId = prop.roundId ∧
  receipt.output ∉ prop.treeOutputs

/--
  **Theorem 5 (ASP Selective-Exclusion Fraud-Proof Soundness):**
  Whenever an ASP signs an `OutputInclusionReceipt` for `o` in `roundId`, either:
    (a) `o` is genuinely included in `prop.treeOutputs`, OR
    (b) `(receipt, prop)` constitutes a valid public equivocation fraud proof!
  And an honest ASP that includes all receipted outputs can NEVER have a valid
  fraud proof forged against it.
-/
theorem equivocation_fraud_proof_sound
    (receipt : OutputReceipt) (prop : RoundProposal)
    (hSigned : receipt.aspSigned = true) (hRound : receipt.roundId = prop.roundId) :
    receipt.output ∈ prop.treeOutputs ∨ validEquivocationFraudProof receipt prop := by
  by_cases hMem : receipt.output ∈ prop.treeOutputs
  · exact Or.inl hMem
  · exact Or.inr ⟨hSigned, hRound, hMem⟩

theorem honest_asp_immune_to_fraud_proof
    (receipt : OutputReceipt) (prop : RoundProposal)
    (hIncluded : receipt.output ∈ prop.treeOutputs) :
    ¬ validEquivocationFraudProof receipt prop := by
  intro hFraud
  exact hFraud.2.2 hIncluded

/--
  **Theorem 6 (Phase-2 Output-Pubkey Context Tag Separation):**
  When the Phase-2 context tag `ctxTag(roundId, outputPubkey)` is injective, any
  attacker-substituted `attackerPk ≠ alicePk` maps to a strictly distinct context tag
  `ctxTag r attackerPk ≠ ctxTag r alicePk`.
  (Assuming soundness of the underlying KVAC / WHIR-STARK proof bound to `ctxTag`,
  a proof bound to `alicePk` cannot verify under `attackerPk`.)
-/
theorem phase2_output_binding_blocks_hijack
    (ctxTag : Nat → Nat → Nat)
    (hInj : ∀ r1 p1 r2 p2, ctxTag r1 p1 = ctxTag r2 p2 → r1 = r2 ∧ p1 = p2)
    (r alicePk attackerPk : Nat) (hNeq : attackerPk ≠ alicePk) :
    ctxTag r attackerPk ≠ ctxTag r alicePk := by
  intro hEq
  exact hNeq (hInj r attackerPk r alicePk hEq).2

/--
  **Theorem 7 (ASP-Derived Forfeit Output Key Rejects Throwaway-Key Signatures):**
  When `finalize_or_blame` verifies forfeit signatures strictly against the ASP-derived
  VTXO output key `deriveVtxoKey ownerPk aspPk`, any signature predicate `verifySig`
  satisfied only by a distinct key `fakeKey ≠ deriveVtxoKey ownerPk aspPk` fails
  verification under `deriveVtxoKey ownerPk aspPk`.
-/
theorem asp_derived_forfeit_key_blocks_forgery
    (deriveVtxoKey : Nat → Nat → Nat)
    (verifySig : Nat → Nat → Prop)
    (ownerPk aspPk fakeKey sighash : Nat)
    (hOnlyFake : ∀ k, verifySig k sighash → k = fakeKey)
    (hFakeNeq : fakeKey ≠ deriveVtxoKey ownerPk aspPk) :
    ¬ verifySig (deriveVtxoKey ownerPk aspPk) sighash := by
  intro hOk
  exact hFakeNeq (hOnlyFake (deriveVtxoKey ownerPk aspPk) hOk).symm

end ArkPrivacy.WsArk
