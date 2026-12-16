/-
  ArkPrivacyLean.SessionSafety
  ============================
  Machine-checked state-machine verification of crash-safe signing persistence,
  one-time-only emergency FORS fallback safety, and the hArk post-confirmation
  deadlock vs. pre-broadcast `ConnectorChain` safety dichotomy:

    1. **Crash-Safe WAL Nonce Persistence (`wal_crash_trace_never_reuses_nonce`):**
       Models volatile RAM (`ramNextId`, `ramPending`) vs durable write-ahead log
       (`walNextId`, `walSpent`) across arbitrary interleavings of `Alloc`,
       `FsyncAndSign`, and power-loss `Crash` transitions. Proves that every
       nonce ID appears at most once in `walSpent` and can NEVER sign two
       distinct messages.
    2. **SHRINCS Durable Stateful OTS Leaf Safety & One-Time FORS Fallback
       (`shrincs_wal_crash_never_reuses_leaf`, `shrincs_wal_fors_at_most_once`):**
       Models durable WAL-backed stateful WOTS+C / XMSS leaf advancement alongside
       arbitrary crash/recovery (including mid-fsync crashes) and a strictly
       one-time-only (`forsSpent : Bool`) emergency FORS fallback. Proves arbitrary
       crashes can NEVER cause stateful leaf reuse OR emit more than 1 FORS signature.
    3. **hArk Simultaneous Unlock Unlinkability vs. Post-Confirmation Deadlock &
       Pre-Broadcast `ConnectorChain` Safety (`hark_simultaneous_unlock_zero_leak`,
       `hark_per_user_unlock_leaks_permutation`, `post_confirm_shared_unlock_deadlock`,
       `connector_forfeit_pre_broadcast_safe`):**
       - Proves that sharing ONE round-wide unlock secret makes the observed
         forfeit-unlock relation invariant under every permutation of the `N`
         outputs (whereas per-user `unlockHash(u)` breaks permutation invariance).
       - Proves the **post-confirmation shared-unlock deadlock theorem**: if
         `funding_tx` is ALREADY confirmed on-chain with `N ≥ 2` inputs sharing one
         `roundUnlockPreimage` and 1 user withholds their forfeit, ANY server
         policy causes either `honestHostage` or `serverTheft`.
       - Proves that interactive **pre-broadcast `ConnectorChain` forfeits** avoid
         BOTH horns: any holdout causes `blameAbort` (attributing the exact culprit,
         never broadcasting `funding_tx`, zero hostage, zero server theft), while
         all-forfeit broadcasts `funding_tx` with simultaneous unlock and exact
         output-permutation invariance.

  Pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`).
-/

namespace ArkPrivacy.Session

/-! ### Internal List-Counting Helpers -/

private theorem count_eq_zero_of_forall_ne {a : Nat} {xs : List Nat}
    (hAll : ∀ x ∈ xs, a ≠ x) : xs.count a = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hNe : a ≠ x := hAll x (List.mem_cons_self ..)
    have hRest : ∀ y ∈ rest, a ≠ y := fun y hy => hAll y (List.mem_cons_of_mem x hy)
    have hEqFalse : (x == a) = false := beq_false_of_ne hNe.symm
    simp [List.count_cons, hEqFalse, ih hRest]

private theorem count_cons_le_one {id : Nat} {xs : List Nat}
    (hFresh : ∀ x ∈ xs, id ≠ x)
    (hOld : ∀ k, xs.count k ≤ 1) :
    ∀ k, (id :: xs).count k ≤ 1 := by
  intro k
  by_cases hEq : id = k
  · subst hEq
    have hZero : xs.count id = 0 := count_eq_zero_of_forall_ne hFresh
    simp [hZero]
  · have hBeq : (id == k) = false := beq_false_of_ne hEq
    simpa [List.count_cons, hBeq] using hOld k

/-! ### 1. Crash-Safe WAL Nonce Persistence -/

/--
  Volatile RAM vs durable WAL state for MuSig2 / Schnorr single-use nonces:
  - `ramNextId`: next nonce ID counter in volatile RAM
  - `ramPending`: currently allocated, unsigned secret nonce IDs held in volatile RAM
  - `walNextId`: durable monotonic high-water mark fsynced to the WAL on disk
  - `walSpent`: durable WAL log of `(nonceId, msgHash)` pairs persisted BEFORE
    releasing any partial signature over the network
-/
structure WalNonceState where
  ramNextId : Nat
  ramPending : List Nat
  walNextId : Nat
  walSpent : List (Nat × Nat)
deriving DecidableEq, Repr

/-- Clean initial WAL nonce state before any allocations or signatures. -/
def initialWalNonceState : WalNonceState := ⟨0, [], 0, []⟩

/--
  Inductive safety invariant linking volatile RAM and durable WAL:
  1. `walNextId ≤ ramNextId`,
  2. every pending RAM nonce ID is strictly `< ramNextId`,
  3. every spent WAL nonce ID is strictly `< walNextId`,
  4. pending RAM nonces and spent WAL nonces are strictly disjoint,
  5. every nonce ID appears at most once in `walSpent`,
  6. no nonce ID ever signs two distinct messages.
-/
def WalNonceSafe (st : WalNonceState) : Prop :=
  st.walNextId ≤ st.ramNextId ∧
  (∀ x ∈ st.ramPending, x < st.ramNextId) ∧
  (∀ p ∈ st.walSpent, p.1 < st.walNextId) ∧
  (∀ x ∈ st.ramPending, ∀ p ∈ st.walSpent, x ≠ p.1) ∧
  (∀ id, (st.walSpent.map Prod.fst).count id ≤ 1) ∧
  (∀ id m1 m2, (id, m1) ∈ st.walSpent → (id, m2) ∈ st.walSpent → m1 = m2)

private theorem initial_wal_nonce_safe : WalNonceSafe initialWalNonceState := by
  refine ⟨Nat.le_refl 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro id; simp [initialWalNonceState]
  · intro _ _ _ h; cases h

/--
  Single-step transitions of the crash-safe WAL nonce manager:
  - `alloc`: allocates `id = ramNextId`, atomically bumps `ramNextId` & `walNextId`,
    and inserts `id` into `ramPending`.
  - `fsyncAndSign`: requires `id ∈ ramPending`, removes `id` from `ramPending`,
    durably advances `walNextId` and appends `(id, msg)` to `walSpent` BEFORE
    returning any signature.
  - `crash`: models arbitrary power loss / process crash — wipes volatile
    `ramPending := []` and restores `ramNextId := walNextId`, leaving durable
    `walNextId` and `walSpent` completely intact.
-/
inductive WalStep : WalNonceState → WalNonceState → Prop where
  | alloc (st : WalNonceState) :
      WalStep st
        { ramNextId := st.ramNextId + 1
          ramPending := st.ramNextId :: st.ramPending
          walNextId := max st.walNextId (st.ramNextId + 1)
          walSpent := st.walSpent }
  | fsyncAndSign (st : WalNonceState) (id msg : Nat) (hPending : id ∈ st.ramPending) :
      WalStep st
        { ramNextId := st.ramNextId
          ramPending := st.ramPending.filter (fun x => x != id)
          walNextId := max st.walNextId (id + 1)
          walSpent := (id, msg) :: st.walSpent }
  | crash (st : WalNonceState) :
      WalStep st
        { ramNextId := st.walNextId
          ramPending := []
          walNextId := st.walNextId
          walSpent := st.walSpent }

/-- Multi-step execution trace closure of `WalStep`. -/
inductive WalTrace : WalNonceState → WalNonceState → Prop where
  | refl (st : WalNonceState) : WalTrace st st
  | trans {a b c : WalNonceState} : WalStep a b → WalTrace b c → WalTrace a c

/-- **Theorem 1 (Single-Step Preservation of Crash-Safe WAL Nonce Invariant).** -/
theorem wal_step_preserves_safe {st st' : WalNonceState}
    (hSafe : WalNonceSafe st) (hStep : WalStep st st') : WalNonceSafe st' := by
  rcases hSafe with ⟨hLe, hPendLt, hSpentLt, hDisj, hCount, hUniq⟩
  cases hStep with
  | alloc =>
    dsimp only [WalNonceSafe]
    refine ⟨by omega, ?_, ?_, ?_, hCount, hUniq⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hOld
      · exact Nat.lt_succ_self st.ramNextId
      · exact Nat.lt_succ_of_lt (hPendLt x hOld)
    · intro p hp
      have hLt := hSpentLt p hp
      omega
    · intro x hx p hp
      rcases List.mem_cons.mp hx with rfl | hOld
      · have hLt := hSpentLt p hp
        omega
      · exact hDisj x hOld p hp
  | fsyncAndSign id msg hPending =>
    dsimp only [WalNonceSafe]
    have hIdLt : id < st.ramNextId := hPendLt id hPending
    have hIdFreshPairs : ∀ p ∈ st.walSpent, id ≠ p.1 := hDisj id hPending
    have hIdFreshMap : ∀ x ∈ st.walSpent.map Prod.fst, id ≠ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact hIdFreshPairs p hp
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hMem := (List.mem_filter.mp hx).1
      exact hPendLt x hMem
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hOld
      · omega
      · have hLt := hSpentLt p hOld
        omega
    · intro x hx p hp
      rcases List.mem_filter.mp hx with ⟨hMem, hBne⟩
      have hNeId : x ≠ id := by
        intro hEq
        subst hEq
        simp at hBne
      rcases List.mem_cons.mp hp with rfl | hOld
      · exact hNeId
      · exact hDisj x hMem p hOld
    · simpa [List.map_cons] using count_cons_le_one hIdFreshMap hCount
    · intro k m1 m2 h1 h2
      rcases List.mem_cons.mp h1 with h1eq | h1old
      · rcases List.mem_cons.mp h2 with h2eq | h2old
        · cases h1eq; cases h2eq; rfl
        · cases h1eq
          exact absurd rfl (hIdFreshPairs (id, m2) h2old)
      · rcases List.mem_cons.mp h2 with h2eq | h2old
        · cases h2eq
          exact absurd rfl (hIdFreshPairs (id, m1) h1old)
        · exact hUniq k m1 m2 h1old h2old
  | crash =>
    refine ⟨Nat.le_refl st.walNextId, ?_, hSpentLt, ?_, hCount, hUniq⟩
    · intro _ h; cases h
    · intro _ h; cases h

/--
  **Theorem 2 (Crash-Safe WAL Nonce Persistence Across Arbitrary Traces):**
  Across ANY sequence of `Alloc`, `FsyncAndSign`, and arbitrary `Crash` transitions
  starting from `initialWalNonceState`, every nonce ID appears at most once in
  `walSpent` and it is impossible to sign two distinct messages under the same nonce ID.
-/
theorem wal_crash_trace_never_reuses_nonce {st : WalNonceState}
    (hTrace : WalTrace initialWalNonceState st) :
    (∀ id, (st.walSpent.map Prod.fst).count id ≤ 1) ∧
    (∀ id m1 m2, (id, m1) ∈ st.walSpent → (id, m2) ∈ st.walSpent → m1 = m2) := by
  have hInv : ∀ s0 s1, WalTrace s0 s1 → WalNonceSafe s0 → WalNonceSafe s1 := by
    intro s0 s1 hT hS0
    induction hT with
    | refl => exact hS0
    | trans hStep _ ih => exact ih (wal_step_preserves_safe hS0 hStep)
  have hSafe := hInv initialWalNonceState st hTrace initial_wal_nonce_safe
  exact ⟨hSafe.2.2.2.2.1, hSafe.2.2.2.2.2⟩

/-! ### 2. SHRINCS Durable Stateful OTS Leaf Safety + One-Time Emergency FORS Fallback -/

/--
  Crash-safe WAL state for a SHRINCS pure-hash signer:
  - `maxLeaves`: total stateful WOTS+C / XMSS leaves in the Merkle tree
  - `ramNextLeaf`: volatile in-memory leaf index cursor
  - `walNextLeaf`: durable fsynced leaf index cursor on disk
  - `usedLeaves`: durable log of `(leafIdx, msgDigest)` pairs signed with stateful WOTS+C
  - `forsSpent`: durable WAL bit marking the strictly one-time-only emergency FORS slot consumed
  - `statelessSigs`: durable log of messages signed via the emergency FORS fallback tree
-/
structure ShrincsWalState where
  maxLeaves : Nat
  ramNextLeaf : Nat
  walNextLeaf : Nat
  usedLeaves : List (Nat × Nat)
  forsSpent : Bool
  statelessSigs : List Nat
deriving DecidableEq, Repr

/-- Clean initial SHRINCS WAL state with capacity `maxLeaves`. -/
def initialShrincsWalState (maxLeaves : Nat) : ShrincsWalState :=
  ⟨maxLeaves, 0, 0, [], false, []⟩

/-- Safety invariant for WAL-backed SHRINCS stateful OTS leaves & one-time FORS fallback. -/
def ShrincsWalSafe (st : ShrincsWalState) : Prop :=
  st.walNextLeaf ≤ st.ramNextLeaf ∧
  (∀ p ∈ st.usedLeaves, p.1 < st.walNextLeaf ∧ p.1 < st.maxLeaves) ∧
  (∀ idx, (st.usedLeaves.map Prod.fst).count idx ≤ 1) ∧
  (∀ idx m1 m2, (idx, m1) ∈ st.usedLeaves → (idx, m2) ∈ st.usedLeaves → m1 = m2) ∧
  (st.forsSpent = false → st.statelessSigs = []) ∧
  st.statelessSigs.length ≤ 1

private theorem initial_shrincs_wal_safe (maxLeaves : Nat) :
    ShrincsWalSafe (initialShrincsWalState maxLeaves) := by
  refine ⟨Nat.le_refl 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro idx; simp [initialShrincsWalState]
  · intro _ _ _ h; cases h
  · intro _; rfl
  · simp [initialShrincsWalState]

/--
  Single-step transitions of the WAL-backed SHRINCS signer:
  - `signStateful`: when `ramNextLeaf < maxLeaves`, durably advances `walNextLeaf`
    before releasing the WOTS+C signature and logs `(ramNextLeaf, msg)` in `usedLeaves`.
  - `crashAfterWalAdvance`: power loss occurring strictly AFTER durably fsyncing
    the incremented `walNextLeaf` and BEFORE releasing a signature (safely burns the leaf).
  - `crash`: process crash wiping RAM and restoring `ramNextLeaf := walNextLeaf`,
    preserving durable `walNextLeaf`, `usedLeaves`, `forsSpent`, and `statelessSigs`.
  - `signStatelessFallback`: requires `forsSpent = false`, durably fsyncs
    `forsSpent := true` BEFORE emitting the strictly one-time-only emergency FORS signature.
  - `crashAfterForsWalMark`: power loss strictly AFTER durably fsyncing `forsSpent := true`
    and BEFORE emitting a FORS signature (safely burns the one-time emergency FORS slot).
-/
inductive ShrincsWalStep : ShrincsWalState → ShrincsWalState → Prop where
  | signStateful (st : ShrincsWalState) (msg : Nat) (hAvail : st.ramNextLeaf < st.maxLeaves) :
      ShrincsWalStep st
        { maxLeaves := st.maxLeaves
          ramNextLeaf := st.ramNextLeaf + 1
          walNextLeaf := max st.walNextLeaf (st.ramNextLeaf + 1)
          usedLeaves := (st.ramNextLeaf, msg) :: st.usedLeaves
          forsSpent := st.forsSpent
          statelessSigs := st.statelessSigs }
  | crashAfterWalAdvance (st : ShrincsWalState) (hAvail : st.ramNextLeaf < st.maxLeaves) :
      ShrincsWalStep st
        { maxLeaves := st.maxLeaves
          ramNextLeaf := max st.walNextLeaf (st.ramNextLeaf + 1)
          walNextLeaf := max st.walNextLeaf (st.ramNextLeaf + 1)
          usedLeaves := st.usedLeaves
          forsSpent := st.forsSpent
          statelessSigs := st.statelessSigs }
  | crash (st : ShrincsWalState) :
      ShrincsWalStep st
        { maxLeaves := st.maxLeaves
          ramNextLeaf := st.walNextLeaf
          walNextLeaf := st.walNextLeaf
          usedLeaves := st.usedLeaves
          forsSpent := st.forsSpent
          statelessSigs := st.statelessSigs }
  | signStatelessFallback (st : ShrincsWalState) (msg : Nat) (hForsUnused : st.forsSpent = false) :
      ShrincsWalStep st
        { maxLeaves := st.maxLeaves
          ramNextLeaf := st.ramNextLeaf
          walNextLeaf := st.walNextLeaf
          usedLeaves := st.usedLeaves
          forsSpent := true
          statelessSigs := msg :: st.statelessSigs }
  | crashAfterForsWalMark (st : ShrincsWalState) (hForsUnused : st.forsSpent = false) :
      ShrincsWalStep st
        { maxLeaves := st.maxLeaves
          ramNextLeaf := st.walNextLeaf
          walNextLeaf := st.walNextLeaf
          usedLeaves := st.usedLeaves
          forsSpent := true
          statelessSigs := st.statelessSigs }

/-- Multi-step execution trace closure of `ShrincsWalStep`. -/
inductive ShrincsWalTrace : ShrincsWalState → ShrincsWalState → Prop where
  | refl (st : ShrincsWalState) : ShrincsWalTrace st st
  | trans {a b c : ShrincsWalState} : ShrincsWalStep a b → ShrincsWalTrace b c → ShrincsWalTrace a c

/-- **Theorem 3 (Single-Step Preservation of SHRINCS WAL Leaf & One-Time FORS Safety).** -/
theorem shrincs_wal_step_preserves_safe {st st' : ShrincsWalState}
    (hSafe : ShrincsWalSafe st) (hStep : ShrincsWalStep st st') : ShrincsWalSafe st' := by
  rcases hSafe with ⟨hLe, hBounds, hCount, hUniq, hForsEmpty, hForsLen⟩
  cases hStep with
  | signStateful msg hAvail =>
    dsimp only [ShrincsWalSafe]
    have hFreshPairs : ∀ p ∈ st.usedLeaves, st.ramNextLeaf ≠ p.1 := by
      intro p hp
      have hB := hBounds p hp
      omega
    have hFreshMap : ∀ x ∈ st.usedLeaves.map Prod.fst, st.ramNextLeaf ≠ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact hFreshPairs p hp
    refine ⟨by omega, ?_, ?_, ?_, hForsEmpty, hForsLen⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hOld
      · exact ⟨by omega, hAvail⟩
      · have hB := hBounds p hOld
        exact ⟨by omega, hB.2⟩
    · simpa [List.map_cons] using count_cons_le_one hFreshMap hCount
    · intro idx m1 m2 h1 h2
      rcases List.mem_cons.mp h1 with h1eq | h1old
      · rcases List.mem_cons.mp h2 with h2eq | h2old
        · cases h1eq; cases h2eq; rfl
        · cases h1eq
          exact absurd rfl (hFreshPairs (st.ramNextLeaf, m2) h2old)
      · rcases List.mem_cons.mp h2 with h2eq | h2old
        · cases h2eq
          exact absurd rfl (hFreshPairs (st.ramNextLeaf, m1) h1old)
        · exact hUniq idx m1 m2 h1old h2old
  | crashAfterWalAdvance _ =>
    dsimp only [ShrincsWalSafe]
    refine ⟨Nat.le_refl _, ?_, hCount, hUniq, hForsEmpty, hForsLen⟩
    intro p hp
    have hB := hBounds p hp
    exact ⟨by omega, hB.2⟩
  | crash =>
    exact ⟨Nat.le_refl st.walNextLeaf, hBounds, hCount, hUniq, hForsEmpty, hForsLen⟩
  | signStatelessFallback msg hForsUnused =>
    dsimp only [ShrincsWalSafe]
    have hNil : st.statelessSigs = [] := hForsEmpty hForsUnused
    refine ⟨hLe, hBounds, hCount, hUniq, ?_, ?_⟩
    · intro hFalse; cases hFalse
    · simp [hNil]
  | crashAfterForsWalMark _ =>
    dsimp only [ShrincsWalSafe]
    refine ⟨Nat.le_refl st.walNextLeaf, hBounds, hCount, hUniq, ?_, hForsLen⟩
    intro hFalse; cases hFalse

private theorem shrincs_wal_trace_preserves_safe {s0 s1 : ShrincsWalState}
    (hTrace : ShrincsWalTrace s0 s1) (hS0 : ShrincsWalSafe s0) : ShrincsWalSafe s1 := by
  induction hTrace with
  | refl => exact hS0
  | trans hStep _ ih => exact ih (shrincs_wal_step_preserves_safe hS0 hStep)

/--
  **Theorem 4 (SHRINCS WAL Crash-Safe Stateful OTS Leaf Uniqueness):**
  Across ANY interleaving of stateful WOTS+C signings, mid-fsync crashes,
  arbitrary restart crashes, and one-time emergency FORS fallback signings, every used
  stateful leaf lies strictly in `[0, maxLeaves)`, appears at most once in
  `usedLeaves`, and can NEVER sign two distinct messages.
-/
theorem shrincs_wal_crash_never_reuses_leaf {maxLeaves : Nat} {st : ShrincsWalState}
    (hTrace : ShrincsWalTrace (initialShrincsWalState maxLeaves) st) :
    (∀ p ∈ st.usedLeaves, p.1 < st.maxLeaves) ∧
    (∀ idx, (st.usedLeaves.map Prod.fst).count idx ≤ 1) ∧
    (∀ idx m1 m2, (idx, m1) ∈ st.usedLeaves → (idx, m2) ∈ st.usedLeaves → m1 = m2) := by
  have hSafe := shrincs_wal_trace_preserves_safe hTrace (initial_shrincs_wal_safe maxLeaves)
  exact ⟨fun p hp => (hSafe.2.1 p hp).2, hSafe.2.2.1, hSafe.2.2.2.1⟩

/--
  **Theorem 5 (SHRINCS WAL Emergency FORS Strictly At-Most-Once Safety):**
  Across ANY execution trace with arbitrary crashes (including mid-fsync crashes
  after marking `forsSpent := true`), at most ONE emergency FORS signature can EVER
  be emitted on a keypair (`st.statelessSigs.length ≤ 1`), preventing catastrophic
  multi-signature FORS secret reuse.
-/
theorem shrincs_wal_fors_at_most_once {maxLeaves : Nat} {st : ShrincsWalState}
    (hTrace : ShrincsWalTrace (initialShrincsWalState maxLeaves) st) :
    st.statelessSigs.length ≤ 1 ∧
    (st.forsSpent = false → st.statelessSigs = []) ∧
    (∀ m1 m2, m1 ∈ st.statelessSigs → m2 ∈ st.statelessSigs → m1 = m2) := by
  have hSafe := shrincs_wal_trace_preserves_safe hTrace (initial_shrincs_wal_safe maxLeaves)
  have hLen : st.statelessSigs.length ≤ 1 := hSafe.2.2.2.2.2
  have hEmpty : st.forsSpent = false → st.statelessSigs = [] := hSafe.2.2.2.2.1
  refine ⟨hLen, hEmpty, ?_⟩
  intro m1 m2 h1 h2
  cases hList : st.statelessSigs with
  | nil =>
    rw [hList] at h1
    cases h1
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hList] at h1 h2
      rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · cases h2'
      · cases h1'
    | cons _ _ =>
      rw [hList] at hLen
      simp at hLen

/-! ### 3. hArk Decoupled Simultaneous Unlock Unlinkability -/

/-- A permutation (bijection) of `Fin N` Phase-2 outputs. -/
structure FinPerm (N : Nat) where
  toFun : Fin N → Fin N
  invFun : Fin N → Fin N
  left_inv : ∀ i : Fin N, invFun (toFun i) = i
  right_inv : ∀ j : Fin N, toFun (invFun j) = j

/-- A Phase-2 hArk output leaf locked by `unlockHash`. -/
structure HarkLeaf where
  outputId : Nat
  unlockHash : Nat
deriving DecidableEq, Repr

/--
  A hArk round with `N` Phase-1 inputs (`Fin N`) and `N` Phase-2 `HarkLeaf` outputs (`Fin N`).
  All outputs share a single round-wide `roundUnlockPreimage` released atomically once
  every Phase-1 input has forfeited.
-/
structure HarkRound (N : Nat) where
  hashFn : Nat → Nat
  roundUnlockPreimage : Nat
  forfeitedInputs : Fin N → Bool
  outputs : Fin N → HarkLeaf

/-- Predicate: every Phase-2 `HarkLeaf` output locks to the SAME round-wide unlock hash. -/
def AllShareRoundUnlock {N : Nat} (round : HarkRound N) : Prop :=
  ∀ j : Fin N, (round.outputs j).unlockHash = round.hashFn round.roundUnlockPreimage

/-- Atomic release gate: all `N` Phase-1 inputs have signed their forfeits. -/
def allForfeited {N : Nat} (round : HarkRound N) : Prop :=
  ∀ i : Fin N, round.forfeitedInputs i = true

/--
  Observed forfeit-unlock relation between Phase-1 input `i` and Phase-2 output `j`:
  holds iff all inputs forfeited (triggering atomic release of `roundUnlockPreimage`),
  input `i` forfeited, and `hashFn roundUnlockPreimage` unlocks output `j`.
-/
def observedForfeitUnlockRel {N : Nat} (round : HarkRound N) (i j : Fin N) : Prop :=
  allForfeited round ∧
  round.forfeitedInputs i = true ∧
  round.hashFn round.roundUnlockPreimage = (round.outputs j).unlockHash

/-- Permute the `N` Phase-2 `HarkLeaf` outputs of a round by bijection `π : FinPerm N`. -/
def permuteOutputs {N : Nat} (round : HarkRound N) (π : FinPerm N) : HarkRound N where
  hashFn := round.hashFn
  roundUnlockPreimage := round.roundUnlockPreimage
  forfeitedInputs := round.forfeitedInputs
  outputs := fun j => round.outputs (π.toFun j)

/--
  **Theorem 6 (hArk Shared-Unlock Output Permutation Invariance):**
  When all `N` Phase-2 `HarkLeaf` outputs share ONE single round-wide
  `roundUnlockPreimage` released atomically after all `N` Phase-1 inputs forfeit:
    1. The observed forfeit-unlock relation is invariant under EVERY permutation `π`
       of the `N` Phase-2 outputs.
    2. Every Phase-1 input `i` bears the exact same observed forfeit-unlock relation
       to ANY two Phase-2 outputs `j1, j2` (zero unlock-hash linking signal).
    3. Every Phase-2 output slot exhibits the exact same unlock hash under ANY
       permutation `π`.
  (Important liveness/safety caveat: if forfeits are collected *after* `funding_tx`
  confirms on-chain, sharing one `roundUnlockPreimage` creates the holdout dilemma
  proved in `post_confirm_shared_unlock_deadlock` below — which is resolved by
  interactive pre-broadcast `ConnectorChain` forfeits in `connector_forfeit_pre_broadcast_safe`.)
-/
theorem hark_simultaneous_unlock_zero_leak {N : Nat}
    (round : HarkRound N)
    (hShared : AllShareRoundUnlock round)
    (π : FinPerm N) :
    (∀ i j : Fin N,
      observedForfeitUnlockRel (permuteOutputs round π) i j ↔
      observedForfeitUnlockRel round i j) ∧
    (∀ i j1 j2 : Fin N,
      observedForfeitUnlockRel round i j1 ↔
      observedForfeitUnlockRel round i j2) ∧
    (∀ j : Fin N,
      ((permuteOutputs round π).outputs j).unlockHash = (round.outputs j).unlockHash) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold observedForfeitUnlockRel permuteOutputs allForfeited
    dsimp only
    rw [hShared (π.toFun j), hShared j]
  · intro i j1 j2
    unfold observedForfeitUnlockRel
    rw [hShared j1, hShared j2]
  · intro j
    dsimp only [permuteOutputs]
    rw [hShared (π.toFun j), hShared j]

/--
  **Theorem 7 (Per-User `unlockHash(u)` Breaks Permutation Invariance):**
  By contrast, if each Phase-2 output carries a distinct per-user `unlockHash`,
  then ANY non-trivial permutation `π` moving some output `j` (`π.toFun j ≠ j`)
  strictly alters the observed unlock hash at slot `j`, leaking input-to-output
  correspondence.
-/
theorem hark_per_user_unlock_leaks_permutation {N : Nat}
    (round : HarkRound N)
    (hDistinct : ∀ j1 j2 : Fin N,
      (round.outputs j1).unlockHash = (round.outputs j2).unlockHash → j1 = j2)
    (π : FinPerm N) (j : Fin N) (hMoved : π.toFun j ≠ j) :
    ((permuteOutputs round π).outputs j).unlockHash ≠ (round.outputs j).unlockHash := by
  intro hEq
  exact hMoved (hDistinct (π.toFun j) j hEq)

/-! ### 4. Post-Confirmation Shared-Unlock Deadlock vs. Pre-Broadcast `ConnectorChain` Safety -/

/-- Binary choice available to the ASP after `funding_tx` has ALREADY confirmed on-chain
    in a post-confirmation shared-unlock round (`roundUnlockPreimage` shared by all leaves). -/
inductive PostConfirmPolicy where
  | withholdPreimage
  | releasePreimage
deriving DecidableEq, Repr

/--
  Post-confirmation round with `N` participants (`Fin N`) where `funding_tx` is already
  confirmed on-chain (`fundingConfirmed = true`) and all `N` new `HarkLeaf` outputs are
  locked to ONE shared `roundUnlockPreimage`.
-/
structure PostConfirmSharedRound (N : Nat) where
  fundingConfirmed : Bool
  forfeited : Fin N → Bool
  outputs : Fin N → HarkLeaf
  hashFn : Nat → Nat
  roundUnlockPreimage : Nat
  sharedUnlock : ∀ j : Fin N, (outputs j).unlockHash = hashFn roundUnlockPreimage

/-- In a post-confirmation shared-unlock round, output `j` unlocks iff `funding_tx` is
    confirmed on-chain AND the ASP releases the single shared `roundUnlockPreimage`. -/
def postConfirmOutputUnlocked {N : Nat} (r : PostConfirmSharedRound N)
    (pol : PostConfirmPolicy) (_j : Fin N) : Prop :=
  r.fundingConfirmed = true ∧ pol = .releasePreimage

/--
  Horn (a) of the post-confirmation shared-unlock dilemma (`honestHostage`):
  at least one honest participant has already forfeited their old VTXO, AND every
  forfeited participant is blocked from unlocking ANY new output.
-/
def honestHostage {N : Nat} (r : PostConfirmSharedRound N)
    (pol : PostConfirmPolicy) : Prop :=
  (∃ u : Fin N, r.forfeited u = true) ∧
  (∀ u : Fin N, r.forfeited u = true → ∀ j : Fin N, ¬ postConfirmOutputUnlocked r pol j)

/--
  Horn (b) of the post-confirmation shared-unlock dilemma (`serverTheft`):
  a holdout participant retains their old VTXO (`forfeited h = false`) while ALL `N`
  new on-chain outputs unlock (including the holdout's anonymous output slot, allowing
  the holdout to keep both old & new VTXOs at the ASP's expense).
-/
def serverTheft {N : Nat} (r : PostConfirmSharedRound N)
    (pol : PostConfirmPolicy) : Prop :=
  ∃ h : Fin N, r.forfeited h = false ∧ (∀ j : Fin N, postConfirmOutputUnlocked r pol j)

/--
  **Theorem 8 (Post-Confirmation Shared-Unlock Impossibility / Deadlock Dilemma):**
  In ANY post-confirmation round with `N ≥ 2` inputs where `funding_tx` is already
  confirmed on-chain and all leaves share one `roundUnlockPreimage`:
  if 1 user `holdout` withholds their forfeit while the remaining `N - 1` honest users
  have already forfeited, THEN ANY server policy `pol : PostConfirmPolicy` MUST suffer
  at least one catastrophic failure:
    - either `honestHostage r pol` (if the ASP withholds `roundUnlockPreimage`, holding
      all `N - 1` honest forfeited users hostage), OR
    - `serverTheft r pol` (if the ASP releases `roundUnlockPreimage`, letting the
      holdout keep both their old VTXO and their new confirmed output).
-/
theorem post_confirm_shared_unlock_deadlock {N : Nat} (hN : 2 ≤ N)
    (r : PostConfirmSharedRound N)
    (hConfirmed : r.fundingConfirmed = true)
    (holdout : Fin N)
    (hHoldout : r.forfeited holdout = false)
    (hHonestForfeited : ∀ u : Fin N, u ≠ holdout → r.forfeited u = true)
    (pol : PostConfirmPolicy) :
    honestHostage r pol ∨ serverTheft r pol := by
  cases pol with
  | withholdPreimage =>
    left
    have hExistsHonest : ∃ u : Fin N, r.forfeited u = true := by
      by_cases hZero : holdout.val = 0
      · refine ⟨⟨1, by omega⟩, hHonestForfeited ⟨1, by omega⟩ ?_⟩
        intro hEq
        have hVal : (1 : Nat) = holdout.val := congrArg Fin.val hEq
        omega
      · refine ⟨⟨0, by omega⟩, hHonestForfeited ⟨0, by omega⟩ ?_⟩
        intro hEq
        have hVal : (0 : Nat) = holdout.val := congrArg Fin.val hEq
        omega
    refine ⟨hExistsHonest, ?_⟩
    intro _ _ _ hUnl
    exact nomatch hUnl.2
  | releasePreimage =>
    right
    refine ⟨holdout, hHoldout, ?_⟩
    intro _
    exact ⟨hConfirmed, rfl⟩

/--
  Interactive pre-broadcast `ConnectorChain` round with `N` inputs (`Fin N`) and
  `N` anonymous outputs (`Fin N`). Every input signs a connector-anchored forfeit
  *before* `funding_tx` is broadcast; each output slot `j` carries its concrete
  on-chain unlock height `outputUnlockHeight j` (equal to `confirmHeight` for all `j`
  under `UniformConnectorUnlock`, because all outputs belong to the single shared
  `funding_tx` with zero per-user unlock secrets or staggered delays).
-/
structure ConnectorChainRound (N : Nat) where
  forfeited          : Fin N → Bool
  outputs            : Fin N → Nat
  outputUnlockHeight : Fin N → Nat
  confirmHeight      : Nat

/-- Simultaneous-unlock invariant: every output leaf in `funding_tx` unlocks at the exact
    same confirmation height `r.confirmHeight` (no staggered per-output unlock delays!). -/
def UniformConnectorUnlock {N : Nat} (r : ConnectorChainRound N) : Prop :=
  ∀ j : Fin N, r.outputUnlockHeight j = r.confirmHeight

/-- Outcome of the interactive pre-broadcast `ConnectorChain` phase. -/
inductive ConnectorOutcome (N : Nat) where
  | broadcast (confirmHeight : Nat)
  | blameAbort (culprit : Fin N)
deriving DecidableEq, Repr

/-- Deterministic scan locating a holdout input (if any input withheld its forfeit). -/
def findHoldout {N : Nat} (forfeited : Fin N → Bool) : Option (Fin N) :=
  (List.finRange N).find? (fun i => !forfeited i)

/-- Pre-broadcast `ConnectorChain` ASP decision rule: never broadcast if any input withholds. -/
def runConnectorChain {N : Nat} (r : ConnectorChainRound N) : ConnectorOutcome N :=
  match findHoldout r.forfeited with
  | some culprit => .blameAbort culprit
  | none => .broadcast r.confirmHeight

/-- Predicate: `funding_tx` was broadcast on-chain. -/
def fundingBroadcast {N : Nat} (out : ConnectorOutcome N) : Prop :=
  ∃ h, out = .broadcast h

/-- Connector-anchored forfeit finality: an old VTXO is forfeited on-chain ONLY if
    the user signed their forfeit AND `funding_tx` was actually broadcast (because the
    forfeit spends a connector output of `funding_tx`). -/
def oldVtxoForfeitedOnChain {N : Nat} (r : ConnectorChainRound N)
    (out : ConnectorOutcome N) (i : Fin N) : Prop :=
  r.forfeited i = true ∧ fundingBroadcast out

/-- In `ConnectorChain`, every output slot `j` unlocks once `funding_tx` is broadcast. -/
def connectorOutputUnlocked {N : Nat} (out : ConnectorOutcome N) (_j : Fin N) : Prop :=
  fundingBroadcast out

/-- Observed forfeit-unlock relation between input `i` and output slot `j` under `ConnectorChain`:
    input `i` forfeited on-chain AND output `j`'s concrete unlock height equals the broadcast height `h`. -/
def connectorObservedUnlockRel {N : Nat} (r : ConnectorChainRound N) (i j : Fin N) : Prop :=
  oldVtxoForfeitedOnChain r (runConnectorChain r) i ∧
  ∃ h, runConnectorChain r = .broadcast h ∧ r.outputUnlockHeight j = h

/-- Permute the `N` outputs (both output IDs and per-output unlock heights) of a
    `ConnectorChainRound` by bijection `π : FinPerm N`. -/
def permuteConnectorOutputs {N : Nat} (r : ConnectorChainRound N)
    (π : FinPerm N) : ConnectorChainRound N where
  forfeited          := r.forfeited
  outputs            := fun j => r.outputs (π.toFun j)
  outputUnlockHeight := fun j => r.outputUnlockHeight (π.toFun j)
  confirmHeight      := r.confirmHeight

/-- Honest-hostage predicate for `ConnectorChain`: an honest user's old VTXO is forfeited
    on-chain while new outputs cannot be unlocked. -/
def connectorHonestHostage {N : Nat} (r : ConnectorChainRound N)
    (out : ConnectorOutcome N) : Prop :=
  ∃ u : Fin N, oldVtxoForfeitedOnChain r out u ∧ ∀ j : Fin N, ¬ connectorOutputUnlocked out j

/-- Server-theft predicate for `ConnectorChain`: a holdout retains their old VTXO while
    some new output unlocks on-chain. -/
def connectorServerTheft {N : Nat} (r : ConnectorChainRound N)
    (out : ConnectorOutcome N) : Prop :=
  ∃ h : Fin N, r.forfeited h = false ∧ ∃ j : Fin N, connectorOutputUnlocked out j

/--
  **Theorem 9 (Interactive Pre-Broadcast `ConnectorChain` Safety & Non-Tautological Unlinkability):**
  Pre-broadcast connector-anchored forfeits simultaneously avoid BOTH horns of
  `post_confirm_shared_unlock_deadlock`:
    1. **Always zero hostage and zero server theft** (`¬ connectorHonestHostage` and
       `¬ connectorServerTheft`), for every possible forfeit bitmask.
    2. **Holdout case:** if ANY input withholds its forfeit (`∃ h, r.forfeited h = false`),
       `funding_tx` is NEVER broadcast (`runConnectorChain r = .blameAbort culprit` with
       `r.forfeited culprit = false`), attributing the exact holdout with zero hostage
       and zero server theft.
    3. **All-forfeit + uniform-unlock case:** if ALL inputs forfeit (`∀ i, r.forfeited i = true`)
       AND every output slot unlocks at `r.confirmHeight` (`UniformConnectorUnlock r`),
       `funding_tx` broadcasts (`runConnectorChain r = .broadcast r.confirmHeight`),
       ALL `N` outputs unlock simultaneously at `r.confirmHeight`, and the per-output indexed
       forfeit-unlock relation `connectorObservedUnlockRel` is invariant under EVERY output
       permutation `π : FinPerm N`.
-/
theorem connector_forfeit_pre_broadcast_safe {N : Nat}
    (r : ConnectorChainRound N) (π : FinPerm N) :
    (¬ connectorHonestHostage r (runConnectorChain r)) ∧
    (¬ connectorServerTheft r (runConnectorChain r)) ∧
    ((∃ h : Fin N, r.forfeited h = false) →
      ∃ culprit : Fin N,
        runConnectorChain r = .blameAbort culprit ∧
        r.forfeited culprit = false ∧
        ¬ fundingBroadcast (runConnectorChain r)) ∧
    ((∀ i : Fin N, r.forfeited i = true) →
      UniformConnectorUnlock r →
      runConnectorChain r = .broadcast r.confirmHeight ∧
      (∀ j : Fin N, connectorOutputUnlocked (runConnectorChain r) j ∧
                    r.outputUnlockHeight j = r.confirmHeight) ∧
      (∀ i j : Fin N,
        connectorObservedUnlockRel (permuteConnectorOutputs r π) i j ↔
        connectorObservedUnlockRel r i j) ∧
      (∀ i j1 j2 : Fin N,
        connectorObservedUnlockRel r i j1 ↔
        connectorObservedUnlockRel r i j2)) := by
  have hNoHostage : ¬ connectorHonestHostage r (runConnectorChain r) := by
    rintro ⟨u, ⟨_, hBcast⟩, hNoUnl⟩
    exact hNoUnl u hBcast
  have hNoTheft : ¬ connectorServerTheft r (runConnectorChain r) := by
    rintro ⟨h, hFalse, ⟨_, ⟨ht, hBcast⟩⟩⟩
    unfold runConnectorChain at hBcast
    cases hFind : findHoldout r.forfeited with
    | some culprit =>
      rw [hFind] at hBcast
      cases hBcast
    | none =>
      have hH := List.find?_eq_none.mp hFind h (List.mem_finRange h)
      rw [hFalse] at hH
      exact hH rfl
  refine ⟨hNoHostage, hNoTheft, ?_, ?_⟩
  · rintro ⟨h, hFalse⟩
    cases hFind : findHoldout r.forfeited with
    | none =>
      have hH := List.find?_eq_none.mp hFind h (List.mem_finRange h)
      rw [hFalse] at hH
      exact False.elim (hH rfl)
    | some culprit =>
      have hFind' : (List.finRange N).find? (fun i => !r.forfeited i) = some culprit := hFind
      have hPred : (!r.forfeited culprit) = true :=
        List.find?_some (p := fun i => !r.forfeited i) hFind'
      have hCulpritFalse : r.forfeited culprit = false := by
        cases hc : r.forfeited culprit
        · rfl
        · rw [hc] at hPred; cases hPred
      have hOut : runConnectorChain r = .blameAbort culprit := by
        unfold runConnectorChain
        rw [hFind]
      refine ⟨culprit, hOut, hCulpritFalse, ?_⟩
      rintro ⟨ht, hEq⟩
      rw [hOut] at hEq
      cases hEq
  · intro hAllTrue hUniform
    have hFindNone : findHoldout r.forfeited = none := by
      unfold findHoldout
      rw [List.find?_eq_none]
      intro x _
      rw [hAllTrue x]
      decide
    have hOut : runConnectorChain r = .broadcast r.confirmHeight := by
      unfold runConnectorChain
      rw [hFindNone]
    have hPermOut : runConnectorChain (permuteConnectorOutputs r π) = runConnectorChain r := by
      rfl
    refine ⟨hOut, ?_, ?_, ?_⟩
    · intro j
      exact ⟨⟨r.confirmHeight, hOut⟩, hUniform j⟩
    · intro i j
      unfold connectorObservedUnlockRel oldVtxoForfeitedOnChain
      rw [hPermOut]
      dsimp only [permuteConnectorOutputs]
      rw [hUniform (π.toFun j), hUniform j]
    · intro i j1 j2
      unfold connectorObservedUnlockRel oldVtxoForfeitedOnChain
      rw [hUniform j1, hUniform j2]

end ArkPrivacy.Session
