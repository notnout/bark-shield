/-
  ArkPrivacyLean.StateMachinePrivacy
  ==================================
  Machine-checked verification of Bark-Shield's wallet-level taint-graph invariants,
  persisted crash/retry nonce uniqueness, and average wakeup bucket density bounds:

    1. **Quarantine Taint-Graph Isolation (`quarantine_severs_wallet_linkage`,
       `quarantine_never_links_two_ln_sessions`):**
       Models the ASP's deterministic observable linkage graph (Boarding UTXOs,
       WS-Ark barrier, Clean VTXOs, Quarantined LN Change/Receive VTXOs, Lightning
       Sessions) and proves that — assuming the KVAC/WHIR-STARK barrier and wallet
       isolation policy enforce the modeled edge relation — no directed graph path
       connects `preMixWallet` or `quarantinedVtxo` to `lnPaymentSession`.
       (Statistical timing, volume, and network-layer side channels are outside this
       deterministic graph model.)
    2. **Persisted Crash/Retry Nonce Safety (`crash_retry_trace_never_reuses_nonce`):**
       Formalizes an idealized atomic-checkpoint client nonce state machine and proves
       that no `NonceId` is ever signed under two distinct messages across retries and
       reloads (see `SessionSafety.wal_crash_trace_never_reuses_nonce` for the finer
       volatile-RAM vs. durable-WAL crash model).
    3. **Prefix-Bucket Average Wakeup Density (`prefix_bucket_capacity`,
       `wakeup_12bit_concrete`, `wakeup_adaptive_6bit_concrete`):**
       Proves exact integer lower bounds on average bucket density `W / B ≥ k` for
       12-bit global wakeup buckets (`65536 / 2^12 ≥ 16`) and adaptive 6-bit buckets
       for 500-user rounds (`500 / 2^6 ≥ 7`).
-/

namespace ArkPrivacy.StateMachine

/-- Observable node types in the ASP's view of the Ark + Lightning ledger. -/
inductive NodeKind where
  | preMixWallet      -- Boarding UTXOs & pre-mix VTXOs (linked to user L1 identity)
  | wsArkBarrier      -- WS-Ark KVAC anonymous round boundary (unlinks inputs ↔ outputs)
  | cleanVtxo         -- Post-mix canonical denomination VTXO
  | lnPaymentSession  -- Outbound or inbound LN session (ephemeral mailbox + KVAC anti-DoS)
  | quarantinedVtxo   -- Odd-sat LN change or inbound LN claim VTXO (isolated!)
deriving DecidableEq, Repr

/-- Directed observable linkage edge in the ASP's graph (excluding broken KVAC hops). -/
def aspObservableEdge : NodeKind → NodeKind → Prop
  | .preMixWallet, .wsArkBarrier => True     -- ASP sees Phase-1 input enter WS-Ark
  -- CRITICAL: NO deterministic edge `wsArkBarrier → cleanVtxo` (broken by CMZ14 KVAC!)
  | .cleanVtxo, .lnPaymentSession => True    -- ASP sees clean VTXO fund an LN session
  | .lnPaymentSession, .quarantinedVtxo => True -- ASP sees LN change / LN claim VTXO
  | .quarantinedVtxo, .wsArkBarrier => True  -- Quarantined VTXO ONLY exits into next WS-Ark!
  | _, _ => False

/-- Reflexive-transitive reachability in the ASP's observable linkage graph. -/
inductive AspReach : NodeKind → NodeKind → Prop where
  | refl (x : NodeKind) : AspReach x x
  | step {x y z : NodeKind} : aspObservableEdge x y → AspReach y z → AspReach x z

/-- Helper: nothing is reachable from `wsArkBarrier` except itself. -/
theorem wsArkBarrier_sink (z : NodeKind) (h : AspReach .wsArkBarrier z) :
    z = .wsArkBarrier := by
  cases h with
  | refl => rfl
  | step hEdge _ =>
    rename_i y
    cases y <;> cases hEdge

theorem quarantine_severs_wallet_linkage :
    (¬ AspReach .preMixWallet .lnPaymentSession) ∧
    (¬ AspReach .preMixWallet .quarantinedVtxo) ∧
    (¬ AspReach .preMixWallet .cleanVtxo) := by
  have hReach : ∀ z, AspReach .preMixWallet z → z = .preMixWallet ∨ z = .wsArkBarrier := by
    intro z h
    cases h with
    | refl => exact Or.inl rfl
    | step hEdge hRest =>
      rename_i y
      cases y
      · cases hEdge
      · exact Or.inr (wsArkBarrier_sink z hRest)
      · cases hEdge
      · cases hEdge
      · cases hEdge
  refine ⟨?_, ?_, ?_⟩
  · intro h; rcases hReach _ h with h1 | h2
    · cases h1
    · cases h2
  · intro h; rcases hReach _ h with h1 | h2
    · cases h1
    · cases h2
  · intro h; rcases hReach _ h with h1 | h2
    · cases h1
    · cases h2

/-- Even starting from a `quarantinedVtxo` (e.g. inbound LN receive or odd-sat LN change),
    the wallet NEVER lets it reach another `lnPaymentSession` or `cleanVtxo` without first
    crossing `wsArkBarrier`! -/
theorem quarantine_never_links_two_ln_sessions :
    ¬ AspReach .quarantinedVtxo .lnPaymentSession := by
  intro h
  cases h with
  | step hEdge hRest =>
    rename_i y
    cases y
    · cases hEdge
    · have hz := wsArkBarrier_sink .lnPaymentSession hRest; cases hz
    · cases hEdge
    · cases hEdge
    · cases hEdge

/-! ### Crash/Retry Single-Use MuSig2 Nonce State Machine -/

abbrev NonceId := Nat
abbrev MsgHash := Nat

/-- Persisted client signing state on disk (written atomically BEFORE transmitting
    any partial signature over the network!). -/
structure PersistedNonceState where
  nextFreshId : NonceId
  spentNonces : List (NonceId × MsgHash)
deriving DecidableEq, Repr

/-- Safety invariant: every recorded spent nonce ID is strictly `< nextFreshId` and
    appears at most once (zero nonce reuse across different messages!). -/
def NonceSafe (st : PersistedNonceState) : Prop :=
  (∀ p ∈ st.spentNonces, p.1 < st.nextFreshId) ∧
  (∀ i m1 m2, (i, m1) ∈ st.spentNonces → (i, m2) ∈ st.spentNonces → m1 = m2)

/-- Initial clean state. -/
def initialNonceState : PersistedNonceState := ⟨0, []⟩

theorem initial_nonce_safe : NonceSafe initialNonceState := by
  constructor
  · intro _ h; cases h
  · intro _ _ _ h _; cases h

/-- Protocol action: allocate a fresh nonce, sign `msg`, and atomically persist
    BEFORE sending (or crash/retry on a new round attempt). -/
inductive NonceStep : PersistedNonceState → PersistedNonceState → Prop where
  | signFresh (st : PersistedNonceState) (msg : MsgHash) :
      NonceStep st ⟨st.nextFreshId + 1, (st.nextFreshId, msg) :: st.spentNonces⟩
  | crashAndReload (st : PersistedNonceState) :
      -- Reloading persisted disk state after a mobile crash leaves `spentNonces` intact
      -- and NEVER rolls back `nextFreshId`!
      NonceStep st st
  | retryPhase2Idempotent (st : PersistedNonceState) :
      -- Retrying Phase-2 KVAC output registration uses deterministic nullifier `nf`,
      -- consuming zero MuSig2 nonces.
      NonceStep st st

/--
  **Theorem 2 (Crash/Retry Single-Use MuSig2 Nonce Safety):**
  Every single step (fresh signing, mobile crash+reload, or Phase-2 idempotent retry)
  preserves `NonceSafe`: NO `NonceId` is EVER signed under two distinct messages!
-/
theorem nonce_step_preserves_safe {st st' : PersistedNonceState}
    (hSafe : NonceSafe st) (hStep : NonceStep st st') : NonceSafe st' := by
  cases hStep with
  | crashAndReload => exact hSafe
  | retryPhase2Idempotent => exact hSafe
  | signFresh msg =>
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hOld
      · exact Nat.lt_succ_self st.nextFreshId
      · exact Nat.lt_succ_of_lt (hSafe.1 p hOld)
    · intro i m1 m2 h1 h2
      rcases List.mem_cons.mp h1 with h1eq | h1old
      · rcases List.mem_cons.mp h2 with h2eq | h2old
        · cases h1eq; cases h2eq; rfl
        · cases h1eq
          have hlt := hSafe.1 (st.nextFreshId, m2) h2old
          exact absurd hlt (Nat.lt_irrefl _)
      · rcases List.mem_cons.mp h2 with h2eq | h2old
        · cases h2eq
          have hlt := hSafe.1 (st.nextFreshId, m1) h1old
          exact absurd hlt (Nat.lt_irrefl _)
        · exact hSafe.2 i m1 m2 h1old h2old

/-- Multi-step execution closure of `NonceStep`. -/
inductive NonceTrace : PersistedNonceState → PersistedNonceState → Prop where
  | refl (st : PersistedNonceState) : NonceTrace st st
  | trans {a b c : PersistedNonceState} : NonceStep a b → NonceTrace b c → NonceTrace a c

theorem crash_retry_trace_never_reuses_nonce {st : PersistedNonceState}
    (hTrace : NonceTrace initialNonceState st) : NonceSafe st := by
  suffices ∀ s0 s1, NonceTrace s0 s1 → NonceSafe s0 → NonceSafe s1 from
    this initialNonceState st hTrace initial_nonce_safe
  intro s0 s1 hT hS0
  induction hT with
  | refl => exact hS0
  | trans hStep _ ih => exact ih (nonce_step_preserves_safe hS0 hStep)

/-! ### Prefix-Bucket Average Wakeup Density Bounds -/

/--
  **Theorem 3 (Prefix-Bucket Average Density Bound):**
  When `W` wallets are partitioned across `B > 0` prefix buckets with `k * B ≤ W`,
  the integer-floored **average bucket density** satisfies `k ≤ W / B`.
  (Scope: exact integer average / pigeonhole bound; under random hash assignment,
  individual bucket sizes follow a binomial/Poisson distribution around mean `W / B`,
  rather than guaranteeing every single bucket deterministically has size `≥ k`.)
-/
theorem prefix_bucket_capacity (W B k : Nat) (hB : 0 < B) (hW : k * B ≤ W) :
    k ≤ W / B := by
  exact (Nat.le_div_iff_mul_le hB).mpr hW

/-- Concrete mainnet parameter check: 12-bit prefix bucket (`4,096` buckets) over
    `65,536` active Bark mobile wallets yields **average bucket density** `≥ 16`
    (`65536 / 2^12 = 16` wallets per bucket on average; not a worst-case per-bucket
    guarantee under random hashing). -/
theorem wakeup_12bit_concrete : 16 ≤ 65536 / (2 ^ 12) := by
  exact prefix_bucket_capacity 65536 (2 ^ 12) 16 (by omega) (by omega)

/-- Concrete adaptive parameter check: 6-bit prefix bucket (`64` buckets) over a
    `500`-user round yields **average bucket density** `≥ 7` (`500 / 2^6 = 7`
    wallets per bucket on average; not a worst-case per-bucket guarantee under
    random hashing). -/
theorem wakeup_adaptive_6bit_concrete : 7 ≤ 500 / (2 ^ 6) := by
  exact prefix_bucket_capacity 500 (2 ^ 6) 7 (by omega) (by omega)

end ArkPrivacy.StateMachine
