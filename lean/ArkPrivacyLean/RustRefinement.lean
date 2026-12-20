/-
  ArkPrivacyLean.RustRefinement
  =============================
  Pure Lean 4 concrete-representation forward-simulation refinement connecting
  the exact safe-Rust functional mirror of `ark-shield-verified-core`
  (explicit `UInt64`/`UInt32`/`UInt16`/`UInt8`/`Bool`/`List`/`Except String α`,
  checked arithmetic, and identical protocol constants) directly to the abstract
  machine-checked theorems in `SessionSafety.lean`, `StateMachinePrivacy.lean`,
  and `PqVoucherSoundness.lean`.

  Refinement theorems audited in `AxiomCheck.lean`:
    1. `rust_nonce_wal_refines_abstract_safety`
       (forward simulation of `RustNonceWal` -> `Session.wal_crash_trace_never_reuses_nonce`)
    2. `rust_shrincs_wal_refines_abstract_safety`
       (forward simulation of `RustShrincsWal` -> `Session.shrincs_wal_crash_never_reuses_leaf`
       AND `Session.shrincs_wal_fors_at_most_once`)
    3. `rust_connector_gate_refines_abstract_safety`
       (pre-broadcast `RustConnectorGate` -> `Session.connector_forfeit_pre_broadcast_safe`)
    4. `rust_canonical_denoms_exact_conservation` & `rust_pr1_stock_refresh_exact_conservation_and_bounds`
       (exact `Nat` conservation, output count cap, canonical membership, and non-dust quarantined
       remainder for ALL `UInt64`, mirroring `plan_canonical_denoms` and `plan_pr1_stock_refresh_outputs`)
    5. `rust_koala_limb_refines_exact_conservation` & `rust_koala_limb_no_overflow_8in_8out`
       (two-limb `(24-bit lo, 27-bit hi)` KoalaBear conservation -> exact `Nat` balance,
       `Pq.koala_51bit_limb_conservation_exact`, and zero false rejections on 8-in/8-out 51-bit spends)
    6. `rust_merkle_cond_swap_refines_exact`
       (KoalaBear `Fp` conditional swap -> exact swap + `Pq.merkle_cond_swap_sound`)
    7. `rust_wire_header_bounds_safe`
       (`BSHW` / `BSPQ` header and overflow-checked vector length safety)

  Pure Lean 4 (zero Mathlib, `autoImplicit := false`, zero `sorry`, zero `native_decide`).
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.SessionSafety
import ArkPrivacyLean.StateMachinePrivacy
import ArkPrivacyLean.PqVoucherSoundness
import ArkPrivacyLean.ArbitraryAmountPrivacy

namespace ArkPrivacy.RustRefinement

/-! ### Exact Protocol Constants (1-to-1 with `ark-shield-verified-core`) -/

/-- Canonical WabiSabi-style satoshi denomination schedule (19 entries, descending: `5 BTC` down to `500` sat). -/
def CANONICAL_DENOMS_SAT : List UInt64 :=
  [500000000, 200000000, 100000000, 50000000, 20000000, 10000000, 5000000, 2000000,
   1000000, 500000, 200000, 100000, 50000, 20000, 10000, 5000, 2000, 1000, 500]

/-- Bitcoin Taproot (P2TR) relay dust threshold (`330` sat). -/
def P2TR_DUST_SAT : UInt64 := 330

/-- BIP-433 Pay-to-Anchor (P2A) dust threshold (`240` sat). -/
def BIP433_P2A_DUST_SAT : UInt64 := 240

/-- Backwards-compatible alias for `P2TR_DUST_SAT` (`330` sat). -/
abbrev P2A_DUST_SAT : UInt64 := P2TR_DUST_SAT

/-- Default SHRINCS stateful XMSS / WOTS+C leaf capacity (`2,048` leaves). -/
def DEFAULT_MAX_LEAVES : UInt64 := 2048

/-- KoalaBear prime modulus `p = 2^31 - 2^24 + 1 = 2,130,706,433` (`0x7f000001`). -/
def KOALA_P_U64 : UInt64 := 2130706433

/-- Low-limb bit width (`24` bits, matching `voucher_circuit.rs:444-499`). -/
def LIMB_LO_BITS : Nat := 24

/-- Low 24-bit limb base (`2^24 = 16,777,216`). -/
def LIMB_LO_BASE_U64 : UInt64 := 16777216

/-- High-limb bit width (`27` bits; `24 + 27 = 51` bits). -/
def LIMB_HI_BITS : Nat := 27

/-- High 27-bit limb upper bound (`2^27 = 134,217,728`). -/
def LIMB_HI_BASE_U64 : UInt64 := 134217728

/-- Maximum canonical wire vector length (`4,096`). -/
def MAX_WIRE_VEC_LEN_U32 : UInt32 := 4096

/-- Maximum canonical wire payload size (`1 MiB = 1,048,576` bytes). -/
def MAX_WIRE_BYTES_U64 : UInt64 := 1048576

/-- Maximum `UInt64` value (`2^64 - 1 = 0xFFFFFFFFFFFFFFFF`). -/
def UINT64_MAX : UInt64 := 0xFFFFFFFFFFFFFFFF

/-! ### Internal Arithmetic & List Helpers -/

/-- Checked `UInt64` multiplication returning `none` on overflow (`a * b ≥ 2^64`). -/
def checkedMulU64 (a b : UInt64) : Option UInt64 :=
  if a.toNat * b.toNat < UInt64.size then
    some (UInt64.ofNat (a.toNat * b.toNat))
  else
    none

/-- Linear duplicate check over `List UInt64`. -/
def hasDuplicateU64 : List UInt64 → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDuplicateU64 xs

/-- Sum of `List UInt64` using wrapping `UInt64` addition (proved overflow-free under bounds). -/
def sumU64 (xs : List UInt64) : UInt64 :=
  xs.foldl (· + ·) 0

private theorem listSum_foldl_shift (acc : Nat) (xs : List Nat) :
    xs.foldl (· + ·) acc = acc + listSum xs := by
  induction xs generalizing acc with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum, List.foldl_cons, Nat.zero_add]
    rw [ih (acc + a), ih a]
    omega

private theorem listSum_cons_eq (a : Nat) (t : List Nat) :
    listSum (a :: t) = a + listSum t := by
  simpa [listSum] using listSum_foldl_shift a t

private theorem listSum_map_lt_of_bound (xs : List Nat) (B : Nat)
    (hB : ∀ x ∈ xs, x ≤ B) :
    listSum xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [listSum]
  | cons a t ih =>
    have ha : a ≤ B := hB a (List.mem_cons_self ..)
    have ht : listSum t ≤ t.length * B := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    rw [listSum_cons_eq, List.length_cons, Nat.succ_mul]
    omega

private theorem sumU64_foldl_toNat (xs : List UInt64) (acc : UInt64)
    (hNoOvf : acc.toNat + listSum (xs.map UInt64.toNat) < UInt64.size) :
    (xs.foldl (· + ·) acc).toNat = acc.toNat + listSum (xs.map UInt64.toNat) := by
  induction xs generalizing acc with
  | nil =>
    simp [listSum]
  | cons x t ih =>
    simp only [List.foldl_cons, List.map_cons, listSum_cons_eq] at hNoOvf ⊢
    have hAdd : acc.toNat + x.toNat < UInt64.size := by omega
    have hStep : (acc + x).toNat = acc.toNat + x.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAdd]
    have hNext : (acc + x).toNat + listSum (t.map UInt64.toNat) < UInt64.size := by
      omega
    rw [ih (acc + x) hNext, hStep]
    omega

private theorem sumU64_toNat_eq (xs : List UInt64)
    (hNoOvf : listSum (xs.map UInt64.toNat) < UInt64.size) :
    (sumU64 xs).toNat = listSum (xs.map UInt64.toNat) := by
  unfold sumU64
  have h0 : (0 : UInt64).toNat + listSum (xs.map UInt64.toNat) < UInt64.size := by
    simpa using hNoOvf
  simpa using sumU64_foldl_toNat xs 0 h0

private theorem count_map_u64_toNat (xs : List UInt64) (a : UInt64) :
    (xs.map UInt64.toNat).count a.toNat = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.count_cons]
    by_cases hEq : x = a
    · subst hEq
      simp [ih]
    · have hNeNat : x.toNat ≠ a.toNat := fun h => hEq (UInt64.toNat_inj.mp h)
      have hB1 : (x.toNat == a.toNat) = false := beq_false_of_ne hNeNat
      have hB2 : (x == a) = false := beq_false_of_ne hEq
      simp [hB1, hB2, ih]

private theorem map_filter_u64_bne (xs : List UInt64) (id : UInt64) :
    (xs.filter (fun x => x != id)).map UInt64.toNat =
    (xs.map UInt64.toNat).filter (fun x => x != id.toNat) := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    by_cases hEq : x = id
    · subst hEq
      simp [ih]
    · have hNeNat : x.toNat ≠ id.toNat := fun h => hEq (UInt64.toNat_inj.mp h)
      have hB1 : (x != id) = true := by simp [bne, beq_false_of_ne hEq]
      have hB2 : (x.toNat != id.toNat) = true := by simp [bne, beq_false_of_ne hNeNat]
      simp [hB1, hB2, ih]

/-! ### 1. Canonical Denomination Planner (`rustPlanCanonicalDenoms`) -/

/-- Take denomination `d` greedily up to `budget` times while `d ≤ rem`. -/
def greedyTakeDenom (d : UInt64) : Nat → UInt64 → List UInt64 × UInt64
  | 0, rem => ([], rem)
  | budget + 1, rem =>
    if d ≤ rem then
      let (rest, finalRem) := greedyTakeDenom d budget (rem - d)
      (d :: rest, finalRem)
    else
      ([], rem)

/-- Walk descending canonical denominations stopping when `budget = 0` or `rem < 500`. -/
def planDenomsAux : List UInt64 → Nat → UInt64 → List UInt64 × UInt64
  | [], _, rem => ([], rem)
  | _, 0, rem => ([], rem)
  | d :: ds, budget, rem =>
    if rem < 500 then
      ([], rem)
    else
      let (taken, rem1) := greedyTakeDenom d budget rem
      let (rest, rem2) := planDenomsAux ds (budget - taken.length) rem1
      (taken ++ rest, rem2)

/--
  Concrete executable mirror of `ark_shield_verified_core::plan_canonical_denoms`:
  greedily selects descending denominations from `CANONICAL_DENOMS_SAT` (19 entries,
  `500,000,000` down to `500` sat), stopping when `outs.length = maxOutputs` or remaining `< 500`.
-/
def rustPlanCanonicalDenoms (amount : UInt64) (maxOutputs : Nat) : List UInt64 × UInt64 :=
  planDenomsAux CANONICAL_DENOMS_SAT maxOutputs amount

private theorem greedyTakeDenom_spec (d : UInt64) (budget : Nat) (rem : UInt64) :
    let r := greedyTakeDenom d budget rem
    (r.1.map UInt64.toNat).sum + r.2.toNat = rem.toNat ∧
    r.1.length ≤ budget ∧
    (∀ x ∈ r.1, x = d) := by
  induction budget generalizing rem with
  | zero =>
    simp [greedyTakeDenom]
  | succ b ih =>
    unfold greedyTakeDenom
    split
    · rename_i hLe
      have hSub := ih (rem - d)
      have hLeNat : d.toNat ≤ rem.toNat := UInt64.le_iff_toNat_le.mp hLe
      have hSubNat : (rem - d).toNat = rem.toNat - d.toNat := by
        rw [UInt64.toNat_sub_of_le rem d hLe]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        have h1 := hSub.1
        rw [hSubNat] at h1
        omega
      · simp only [List.length_cons]
        have h2 := hSub.2.1
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hRest
        · rfl
        · exact hSub.2.2 x hRest
    · simp

private theorem planDenomsAux_spec (ds : List UInt64) (budget : Nat) (rem : UInt64) :
    let r := planDenomsAux ds budget rem
    (r.1.map UInt64.toNat).sum + r.2.toNat = rem.toNat ∧
    r.1.length ≤ budget ∧
    (∀ x ∈ r.1, x ∈ ds) := by
  induction ds generalizing budget rem with
  | nil =>
    simp [planDenomsAux]
  | cons d rest ih =>
    cases budget with
    | zero =>
      simp [planDenomsAux]
    | succ b =>
      simp only [planDenomsAux]
      split
      · simp
      · have hTake := greedyTakeDenom_spec d (b + 1) rem
        rcases hTakeEq : greedyTakeDenom d (b + 1) rem with ⟨taken, rem1⟩
        rw [hTakeEq] at hTake
        dsimp only at hTake
        have hRest := ih (b + 1 - taken.length) rem1
        rcases hRestEq : planDenomsAux rest (b + 1 - taken.length) rem1 with ⟨restOut, rem2⟩
        rw [hRestEq] at hRest
        dsimp only at hRest
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_append, List.sum_append]
          have h1 : (taken.map UInt64.toNat).sum + rem1.toNat = rem.toNat := hTake.1
          have h2 : (restOut.map UInt64.toNat).sum + rem2.toNat = rem1.toNat := hRest.1
          omega
        · simp only [List.length_append]
          have h1 : taken.length ≤ b + 1 := hTake.2.1
          have h2 : restOut.length ≤ b + 1 - taken.length := hRest.2.1
          omega
        · intro x hx
          rcases List.mem_append.mp hx with hInT | hInR
          · have hEq : x = d := hTake.2.2 x hInT
            subst hEq
            exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem d (hRest.2.2 x hInR)

/--
  **Refinement Theorem 4 (Canonical Denomination Planner Exact Conservation):**
  For ALL `amount : UInt64` and `maxOutputs : Nat`, letting `(outs, res) := rustPlanCanonicalDenoms amount maxOutputs`:
    1. `(outs.map UInt64.toNat).sum + res.toNat = amount.toNat` (exact `Nat` conservation, zero wraparound),
    2. `outs.length ≤ maxOutputs`,
    3. every emitted denomination `d ∈ outs` belongs to `CANONICAL_DENOMS_SAT`.
-/
theorem rust_canonical_denoms_exact_conservation (amount : UInt64) (maxOutputs : Nat) :
    let res := rustPlanCanonicalDenoms amount maxOutputs
    (res.1.map UInt64.toNat).sum + res.2.toNat = amount.toNat ∧
    res.1.length ≤ maxOutputs ∧
    (∀ d ∈ res.1, d ∈ CANONICAL_DENOMS_SAT) :=
  planDenomsAux_spec CANONICAL_DENOMS_SAT maxOutputs amount

private theorem canonical_denom_ge_500 {d : UInt64} (hd : d ∈ CANONICAL_DENOMS_SAT) :
    500 ≤ d.toNat := by
  simp only [CANONICAL_DENOMS_SAT, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem eq_append_singleton_of_reverse_cons {α : Type} {xs revInit : List α} {lastD : α}
    (h : xs.reverse = lastD :: revInit) :
    xs = revInit.reverse ++ [lastD] := by
  have hRev := congrArg List.reverse h
  simpa [List.reverse_reverse, List.reverse_cons] using hRev

/--
  Concrete executable mirror of `ark_shield_verified_core::quarantine::plan_pr1_stock_refresh_outputs`:
  - `amountSat = 0` → `([], none)`
  - `maxOutputs = 0 ∨ amountSat < P2TR_DUST_SAT` → `([], some amountSat)` (conserving 100% of satoshis!)
  - `maxOutputs = 1` → single exact canonical denomination if `rem = 0`, else `([], some amountSat)`
  - `maxOutputs ≥ 2 ∧ amountSat ≥ P2TR_DUST_SAT`:
    1. If `rustPlanCanonicalDenoms amountSat maxOutputs` has `fullRem = 0`, return `(fullOuts, none)`,
    2. Otherwise reserve 1 slot (`cleanCap = maxOutputs - 1`) and plan `(outs, rem) := rustPlanCanonicalDenoms amountSat cleanCap`,
    3. If `P2TR_DUST_SAT ≤ rem`, return `(outs, some rem)`,
    4. Otherwise (`rem < P2TR_DUST_SAT`, the `D + r` greedy cliff): pop `lastD` from `outs`, split
       `cleanable := (lastD + rem) - P2TR_DUST_SAT` into `slotsLeft := cleanCap - outsInit.length`,
       and return `(outsInit ++ subOuts, some (subRem + P2TR_DUST_SAT))`!
-/
def rustPlanPr1StockRefresh (amountSat : UInt64) (maxOutputs : Nat) : List UInt64 × Option UInt64 :=
  if amountSat == 0 then
    ([], none)
  else if maxOutputs == 0 || amountSat < P2TR_DUST_SAT then
    ([], some amountSat)
  else if maxOutputs == 1 then
    let (outs1, rem1) := rustPlanCanonicalDenoms amountSat 1
    if rem1 == 0 then (outs1, none) else ([], some amountSat)
  else
    let (fullOuts, fullRem) := rustPlanCanonicalDenoms amountSat maxOutputs
    if fullRem == 0 then
      (fullOuts, none)
    else
      let cleanCap := maxOutputs - 1
      let (outs, rem) := rustPlanCanonicalDenoms amountSat cleanCap
      if P2TR_DUST_SAT ≤ rem then
        (outs, some rem)
      else
        match outs.reverse with
        | [] => ([], some amountSat)
        | lastD :: revInit =>
          let outsInit := revInit.reverse
          let budget := lastD + rem
          let slotsLeft := cleanCap - outsInit.length
          let cleanable := budget - P2TR_DUST_SAT
          let (subOuts, subRem) := rustPlanCanonicalDenoms cleanable slotsLeft
          (outsInit ++ subOuts, some (subRem + P2TR_DUST_SAT))

/--
  **Refinement Theorem 4b (PR-1 Stock Refresh Planner Exact Conservation & Bounds):**
  For ALL `amountSat : UInt64` and `maxOutputs : Nat`, letting
  `(clean, quarantined) := rustPlanPr1StockRefresh amountSat maxOutputs`:
    1. **Exact satoshi conservation (zero `UInt64` wraparound, zero silent drop):**
       `(clean.map UInt64.toNat).sum + (quarantined.map UInt64.toNat).getD 0 = amountSat.toNat`,
    2. **Output count bound (when `maxOutputs ≥ 1`):**
       `clean.length + (if quarantined.isSome then 1 else 0) ≤ maxOutputs`,
    3. **Canonical clean denominations:**
       `∀ d ∈ clean, d ∈ CANONICAL_DENOMS_SAT`,
    4. **Non-dust quarantined remainder:**
       whenever `P2TR_DUST_SAT ≤ amountSat` and `quarantined = some q`, `P2TR_DUST_SAT ≤ q`!
-/
theorem rust_pr1_stock_refresh_exact_conservation_and_bounds
    (amountSat : UInt64) (maxOutputs : Nat) :
    let res := rustPlanPr1StockRefresh amountSat maxOutputs
    let clean := res.1
    let quarantined := res.2
    ((clean.map UInt64.toNat).sum + (quarantined.map UInt64.toNat).getD 0 = amountSat.toNat) ∧
    (1 ≤ maxOutputs → clean.length + (if quarantined.isSome then 1 else 0) ≤ maxOutputs) ∧
    (∀ d ∈ clean, d ∈ CANONICAL_DENOMS_SAT) ∧
    (P2TR_DUST_SAT ≤ amountSat → ∀ q : UInt64, quarantined = some q → P2TR_DUST_SAT ≤ q) := by
  dsimp only
  unfold rustPlanPr1StockRefresh
  split
  · rename_i hAmt0
    have hEq0 : amountSat = 0 := beq_iff_eq.mp hAmt0
    subst hEq0
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro _; simp
    · intro _ hMem; cases hMem
    · intro _ _ hNone; cases hNone
  · split
    · refine ⟨by simp, ?_, ?_, ?_⟩
      · intro hMax; simp; omega
      · intro _ hMem; cases hMem
      · intro hGe q hQ; cases hQ; exact hGe
    · rename_i hNotEarly
      have hNotMax0 : maxOutputs ≠ 0 := by
        intro h0
        apply hNotEarly
        simp [h0]
      split
      · rename_i hMax1
        have hMaxEq1 : maxOutputs = 1 := beq_iff_eq.mp hMax1
        have hPlan1 := rust_canonical_denoms_exact_conservation amountSat 1
        rcases hEq1 : rustPlanCanonicalDenoms amountSat 1 with ⟨outs1, rem1⟩
        rw [hEq1] at hPlan1
        dsimp only at hPlan1 ⊢
        split
        · rename_i hRem0
          have hR0 : rem1 = 0 := beq_iff_eq.mp hRem0
          subst hR0
          refine ⟨?_, ?_, hPlan1.2.2, ?_⟩
          · have hSum := hPlan1.1
            have hZero : (0 : UInt64).toNat = 0 := rfl
            simp only [Option.map_none, Option.getD_none, Nat.add_zero]
            omega
          · intro _
            have hL := hPlan1.2.1
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
          · intro _ _ hNone; cases hNone
        · refine ⟨by simp, ?_, ?_, ?_⟩
          · intro _; simp; omega
          · intro _ hMem; cases hMem
          · intro hGe q hQ; cases hQ; exact hGe
      · rename_i hNotMax1
        have hMaxGe2 : 2 ≤ maxOutputs := by
          have hNe1 : maxOutputs ≠ 1 := fun h1 => hNotMax1 (by simp [h1])
          omega
        have hFull := rust_canonical_denoms_exact_conservation amountSat maxOutputs
        rcases hFullEq : rustPlanCanonicalDenoms amountSat maxOutputs with ⟨fullOuts, fullRem⟩
        rw [hFullEq] at hFull
        dsimp only at hFull ⊢
        split
        · rename_i hFullRem0
          have hFR0 : fullRem = 0 := beq_iff_eq.mp hFullRem0
          subst hFR0
          refine ⟨?_, ?_, hFull.2.2, ?_⟩
          · have hSum := hFull.1
            have hZero : (0 : UInt64).toNat = 0 := rfl
            simp only [Option.map_none, Option.getD_none, Nat.add_zero]
            omega
          · intro _
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact hFull.2.1
          · intro _ _ hNone; cases hNone
        · let cleanCap := maxOutputs - 1
          have hClean := rust_canonical_denoms_exact_conservation amountSat cleanCap
          rcases hCleanEq : rustPlanCanonicalDenoms amountSat cleanCap with ⟨outs, rem⟩
          rw [hCleanEq] at hClean
          dsimp only at hClean ⊢
          split
          · rename_i hRemGe
            refine ⟨?_, ?_, hClean.2.2, ?_⟩
            · simp only [Option.map_some, Option.getD_some]
              exact hClean.1
            · intro _
              simp only [Option.isSome_some, ↓reduceIte]
              have hL := hClean.2.1
              omega
            · intro _ q hQ; cases hQ; exact hRemGe
          · cases hRev : outs.reverse with
            | nil =>
              refine ⟨by simp, ?_, ?_, ?_⟩
              · intro hMax; simp; omega
              · intro _ hMem; cases hMem
              · intro hGe q hQ; cases hQ; exact hGe
            | cons lastD revInit =>
              dsimp only
              have hOutsEq : outs = revInit.reverse ++ [lastD] :=
                eq_append_singleton_of_reverse_cons hRev
              have hOutsSum :
                  (outs.map UInt64.toNat).sum =
                  (revInit.reverse.map UInt64.toNat).sum + lastD.toNat := by
                rw [hOutsEq, List.map_append, List.sum_append]
                simp
              have hOutsLen : outs.length = revInit.reverse.length + 1 := by
                rw [hOutsEq, List.length_append]
                simp
              have hLastMem : lastD ∈ CANONICAL_DENOMS_SAT := by
                apply hClean.2.2
                rw [hOutsEq]
                exact List.mem_append_right _ (List.mem_cons_self ..)
              have hInitMem : ∀ d ∈ revInit.reverse, d ∈ CANONICAL_DENOMS_SAT := by
                intro d hd
                apply hClean.2.2
                rw [hOutsEq]
                exact List.mem_append_left _ hd
              have hLastGe500 : 500 ≤ lastD.toNat := canonical_denom_ge_500 hLastMem
              have hDustVal : P2TR_DUST_SAT.toNat = 330 := rfl
              have hAmtLtSize : amountSat.toNat < UInt64.size := UInt64.toNat_lt_size amountSat
              have hSumEq : (revInit.reverse.map UInt64.toNat).sum + lastD.toNat + rem.toNat =
                  amountSat.toNat := by
                have h1 := hClean.1
                rw [hOutsSum] at h1
                exact h1
              have hBudgetNoOvf : lastD.toNat + rem.toNat < UInt64.size := by omega
              have hBudgetNat : (lastD + rem).toNat = lastD.toNat + rem.toNat := by
                rw [UInt64.toNat_add, Nat.mod_eq_of_lt hBudgetNoOvf]
              have hDustLeBudget : P2TR_DUST_SAT ≤ lastD + rem :=
                UInt64.le_iff_toNat_le.mpr (by omega)
              have hCleanableNat : ((lastD + rem) - P2TR_DUST_SAT).toNat =
                  lastD.toNat + rem.toNat - P2TR_DUST_SAT.toNat := by
                rw [UInt64.toNat_sub_of_le (lastD + rem) P2TR_DUST_SAT hDustLeBudget, hBudgetNat]
              have hSub := rust_canonical_denoms_exact_conservation
                ((lastD + rem) - P2TR_DUST_SAT) (cleanCap - revInit.reverse.length)
              rcases hSubEq : rustPlanCanonicalDenoms
                  ((lastD + rem) - P2TR_DUST_SAT) (cleanCap - revInit.reverse.length) with ⟨subOuts, subRem⟩
              rw [hSubEq] at hSub
              dsimp only at hSub ⊢
              have hSubSum : (subOuts.map UInt64.toNat).sum + subRem.toNat =
                  lastD.toNat + rem.toNat - P2TR_DUST_SAT.toNat := by
                rw [← hCleanableNat]
                exact hSub.1
              have hSubRemNoOvf : subRem.toNat + P2TR_DUST_SAT.toNat < UInt64.size := by
                omega
              have hQuarNat : (subRem + P2TR_DUST_SAT).toNat = subRem.toNat + P2TR_DUST_SAT.toNat := by
                rw [UInt64.toNat_add, Nat.mod_eq_of_lt hSubRemNoOvf]
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp only [List.map_append, List.sum_append, Option.map_some, Option.getD_some, hQuarNat]
                omega
              · intro _
                simp only [List.length_append, Option.isSome_some, ↓reduceIte]
                have hOL := hClean.2.1
                have hSL := hSub.2.1
                omega
              · intro d hd
                rcases List.mem_append.mp hd with hInInit | hInSub
                · exact hInitMem d hInInit
                · exact hSub.2.2 d hInSub
              · intro _ q hQ
                cases hQ
                exact UInt64.le_iff_toNat_le.mpr (by omega)

/-! ### 1c. Arbitrary-Amount Blinded-Send Planner & Mod-500 Complement Pair Counter -/

inductive RustArbitrarySendPolicy where
  | exactWithQuarantinedChange
  | phase2UnredeemedBurn
deriving DecidableEq, Repr

structure RustArbitrarySendPlan where
  recipClean : List UInt64
  recipQuarantined : Option UInt64
  changeClean : List UInt64
  changeQuarantined : Option UInt64
  phase2UnredeemedBurnSat : UInt64
deriving DecidableEq, Repr

/-- Exact Lean transcription of `ark_shield_verified_core::quarantine::plan_arbitrary_blinded_send`.
    Fails closed (`none`) under `.phase2UnredeemedBurn` when `maxOutputsPerSide` is too tight to
    represent the canonical change floor (`rem ≥ 500`), guaranteeing `burn < 500` always! -/
def rustPlanArbitraryBlindedSend
    (totalCleanIn amountSat : UInt64)
    (maxOutputsPerSide : Nat)
    (policy : RustArbitrarySendPolicy) : Option RustArbitrarySendPlan :=
  if maxOutputsPerSide == 0 || amountSat < P2TR_DUST_SAT ||
      totalCleanIn < amountSat || totalCleanIn % 500 != 0 then
    none
  else
    let (recipClean, recipQuar) := rustPlanPr1StockRefresh amountSat maxOutputsPerSide
    let chg := totalCleanIn - amountSat
    if chg == 0 then
      some ⟨recipClean, recipQuar, [], none, 0⟩
    else
      match policy with
      | .exactWithQuarantinedChange =>
        if chg < P2TR_DUST_SAT then
          some ⟨recipClean, recipQuar, [], none, chg⟩
        else
          let (cc, cq) := rustPlanPr1StockRefresh chg maxOutputsPerSide
          some ⟨recipClean, recipQuar, cc, cq, 0⟩
      | .phase2UnredeemedBurn =>
        let (cc, rem) := rustPlanCanonicalDenoms chg maxOutputsPerSide
        if 500 ≤ rem then
          none
        else
          some ⟨recipClean, recipQuar, cc, none, rem⟩

private def countComplementAux (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if (x + y) % 500 == 0 then 1 else 0) + countComplementAux x ys

private def countPairsAux : List Nat → Nat
  | [] => 0
  | x :: xs => countComplementAux x xs + countPairsAux xs

/-- Exact Lean transcription of `ark_shield_verified_core::quarantine::count_mod500_complement_pairs`.
    Filters strictly on `a.toNat % 500 != 0`, excluding canonical denominations, non-canonical
    500-multiples (`1,500`, `3,000`), and `0`. -/
def rustCountMod500ComplementPairs (roundOutputsSat : List UInt64) : Nat :=
  let oddResidues := (roundOutputsSat.filter (fun a => a.toNat % 500 != 0)).map
    (fun a => a.toNat % 500)
  countPairsAux oddResidues

/-- Helper: every element of `CANONICAL_DENOMS_SAT` is divisible by `500`. -/
private theorem canonical_denom_dvd_500 {d : UInt64} (hd : d ∈ CANONICAL_DENOMS_SAT) :
    500 ∣ d.toNat := by
  unfold CANONICAL_DENOMS_SAT at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_list_sum_dvd_500 : ∀ (xs : List UInt64),
    (∀ d ∈ xs, d ∈ CANONICAL_DENOMS_SAT) → 500 ∣ (xs.map UInt64.toNat).sum
  | [], _ => ⟨0, rfl⟩
  | x :: xs, hAll => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.dvd_add
      (canonical_denom_dvd_500 (hAll x (by simp)))
      (canonical_list_sum_dvd_500 xs (fun d hd => hAll d (by simp [hd])))

/--
  **Refinement Theorem 4c (Arbitrary Blinded-Send Conservation & Policy Invariants):**
  For ALL `totalCleanIn`, `amountSat`, `maxOutputsPerSide`, and `policy`, whenever
  `rustPlanArbitraryBlindedSend` returns `some plan`:
    1. Exact `Nat` conservation (zero `UInt64` wraparound) across all leaves + burn.
    2. Recipient exactness (`recipClean.sum + recipQuar = amountSat`).
    3. Every clean leaf (recipient and change) belongs to `CANONICAL_DENOMS_SAT`.
    4. Every emitted quarantined leaf satisfies `q ≥ P2TR_DUST_SAT (330 sat)`.
    5. Under `.phase2UnredeemedBurn`, `plan.changeQuarantined = none` (zero sender odd leaf).
    6. Burn is strictly bounded: `plan.phase2UnredeemedBurnSat.toNat < 500` (ALWAYS!).
    7. Under `.phase2UnredeemedBurn`, `burn = (totalCleanIn - amountSat) % 500` (links to
       `ArbitraryAmount.phase2_unredeemed_burn_eliminates_sender_odd_leaf`).
    8. Whenever `500 ∣ amountSat.toNat`, `plan.phase2UnredeemedBurnSat = 0` (links to
       `ArbitraryAmount.canonical_amount_zero_odd_zero_burn`).
-/
theorem rust_arbitrary_send_conservation_and_policy
    (totalCleanIn amountSat : UInt64)
    (maxOutputsPerSide : Nat)
    (policy : RustArbitrarySendPolicy)
    (plan : RustArbitrarySendPlan)
    (hSome : rustPlanArbitraryBlindedSend totalCleanIn amountSat maxOutputsPerSide policy = some plan) :
    (plan.recipClean.map UInt64.toNat).sum + (plan.recipQuarantined.map UInt64.toNat).getD 0 +
      (plan.changeClean.map UInt64.toNat).sum + (plan.changeQuarantined.map UInt64.toNat).getD 0 +
      plan.phase2UnredeemedBurnSat.toNat = totalCleanIn.toNat ∧
    (plan.recipClean.map UInt64.toNat).sum + (plan.recipQuarantined.map UInt64.toNat).getD 0 =
      amountSat.toNat ∧
    (∀ d ∈ plan.recipClean, d ∈ CANONICAL_DENOMS_SAT) ∧
    (∀ d ∈ plan.changeClean, d ∈ CANONICAL_DENOMS_SAT) ∧
    (∀ q, plan.recipQuarantined = some q → P2TR_DUST_SAT ≤ q) ∧
    (∀ q, plan.changeQuarantined = some q → P2TR_DUST_SAT ≤ q) ∧
    (policy = .phase2UnredeemedBurn → plan.changeQuarantined = none) ∧
    plan.phase2UnredeemedBurnSat.toNat < 500 ∧
    (policy = .phase2UnredeemedBurn →
      plan.phase2UnredeemedBurnSat.toNat = (totalCleanIn.toNat - amountSat.toNat) % 500) ∧
    (500 ∣ amountSat.toNat → plan.phase2UnredeemedBurnSat = 0) := by
  unfold rustPlanArbitraryBlindedSend at hSome
  by_cases hBad : maxOutputsPerSide == 0 || amountSat < P2TR_DUST_SAT ||
      totalCleanIn < amountSat || totalCleanIn % 500 != 0
  · simp [hBad] at hSome
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hSome
    have hAmtGe : P2TR_DUST_SAT ≤ amountSat := by
      have hNotLt : ¬(amountSat < P2TR_DUST_SAT) := fun hLt => hBad (by simp [hLt])
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun h => hNotLt (UInt64.lt_iff_toNat_lt.mpr h)))
    have hAmtLe : amountSat ≤ totalCleanIn := by
      have hNotLt : ¬(totalCleanIn < amountSat) := fun hLt => hBad (by simp [hLt])
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun h => hNotLt (UInt64.lt_iff_toNat_lt.mpr h)))
    have hInDvd : 500 ∣ totalCleanIn.toNat := by
      have hModFalse : (totalCleanIn % 500 != 0) = false := by
        cases hB : (totalCleanIn % 500 != 0) with
        | false => rfl
        | true => exfalso; exact hBad (by simp [hB])
      have hModZero : (totalCleanIn % 500).toNat = 0 := by
        have hEq : totalCleanIn % 500 = 0 := by
          simp only [bne_eq_false_iff_eq] at hModFalse
          exact hModFalse
        simp [hEq]
      rw [UInt64.toNat_mod] at hModZero
      exact Nat.dvd_of_mod_eq_zero hModZero
    have hChgNat : (totalCleanIn - amountSat).toNat = totalCleanIn.toNat - amountSat.toNat :=
      UInt64.toNat_sub_of_le totalCleanIn amountSat hAmtLe
    have hRecip := rust_pr1_stock_refresh_exact_conservation_and_bounds amountSat maxOutputsPerSide
    rcases hREq : rustPlanPr1StockRefresh amountSat maxOutputsPerSide with ⟨rClean, rQuar⟩
    rw [hREq] at hRecip hSome
    dsimp only at hRecip hSome
    have hAmtLeNat : amountSat.toNat ≤ totalCleanIn.toNat := UInt64.le_iff_toNat_le.mp hAmtLe
    by_cases hChgZero : totalCleanIn - amountSat == 0
    · simp only [hChgZero, ↓reduceIte, Option.some.injEq] at hSome
      subst hSome
      have hEqZero : totalCleanIn.toNat - amountSat.toNat = 0 := by
        have := eq_of_beq hChgZero
        rw [this] at hChgNat
        exact hChgNat.symm
      refine ⟨?_, hRecip.1, hRecip.2.2.1, ?_, ?_, ?_, ?_, by simp, ?_, fun _ => rfl⟩
      · simp only [List.map_nil, List.sum_nil, Option.map_none, Option.getD_none, UInt64.toNat_zero]
        have := hRecip.1; omega
      · intro _ hd; cases hd
      · intro q hq; exact hRecip.2.2.2 hAmtGe q hq
      · intro _ hq; cases hq
      · intro _; rfl
      · intro _; simp [hEqZero]
    · simp only [hChgZero, Bool.false_eq_true, ↓reduceIte] at hSome
      cases policy with
      | exactWithQuarantinedChange =>
        by_cases hSubDust : totalCleanIn - amountSat < P2TR_DUST_SAT
        · simp only [hSubDust, ↓reduceIte, Option.some.injEq] at hSome
          subst hSome
          have hBurnLt330 : (totalCleanIn - amountSat).toNat < 330 :=
            UInt64.lt_iff_toNat_lt.mp hSubDust
          refine ⟨?_, hRecip.1, hRecip.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [List.map_nil, List.sum_nil, Option.map_none, Option.getD_none]
            have := hRecip.1; omega
          · intro _ hd; cases hd
          · intro q hq; exact hRecip.2.2.2 hAmtGe q hq
          · intro _ hq; cases hq
          · intro hP; cases hP
          · dsimp only; omega
          · intro hP; cases hP
          · intro hADvd
            have hZeroMod : (totalCleanIn.toNat - amountSat.toNat) % 500 = 0 :=
              (ArkPrivacy.ArbitraryAmount.canonical_amount_zero_odd_zero_burn totalCleanIn.toNat amountSat.toNat hInDvd hADvd).2
            have hChgNe : (totalCleanIn - amountSat).toNat ≠ 0 := by
              intro hz
              apply hChgZero
              have : totalCleanIn - amountSat = 0 := UInt64.toNat_inj.mp (by simpa using hz)
              simp [this]
            omega
        · simp only [hSubDust, ↓reduceIte] at hSome
          have hChgGe : P2TR_DUST_SAT ≤ totalCleanIn - amountSat :=
            UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun h => hSubDust (UInt64.lt_iff_toNat_lt.mpr h)))
          have hChg := rust_pr1_stock_refresh_exact_conservation_and_bounds
            (totalCleanIn - amountSat) maxOutputsPerSide
          rcases hCEq : rustPlanPr1StockRefresh (totalCleanIn - amountSat) maxOutputsPerSide with ⟨cClean, cQuar⟩
          rw [hCEq] at hChg hSome
          dsimp only at hChg hSome
          cases hSome
          refine ⟨?_, hRecip.1, hRecip.2.2.1, hChg.2.2.1, ?_, ?_, ?_, by simp, ?_, fun _ => rfl⟩
          · simp only [UInt64.toNat_zero]
            have h1 := hRecip.1; have h2 := hChg.1; omega
          · intro q hq; exact hRecip.2.2.2 hAmtGe q hq
          · intro q hq; exact hChg.2.2.2 hChgGe q hq
          · intro hP; cases hP
          · intro hP; cases hP
      | phase2UnredeemedBurn =>
        have hChg := rust_canonical_denoms_exact_conservation (totalCleanIn - amountSat) maxOutputsPerSide
        rcases hCEq : rustPlanCanonicalDenoms (totalCleanIn - amountSat) maxOutputsPerSide with ⟨cClean, rem⟩
        rw [hCEq] at hChg hSome
        dsimp only at hChg hSome
        by_cases hRemBig : 500 ≤ rem
        · simp [hRemBig] at hSome
        · simp only [hRemBig, ↓reduceIte, Option.some.injEq] at hSome
          subst hSome
          have hRemLt : rem.toNat < 500 := by
            have hNotLe : ¬(500 ≤ rem.toNat) := fun h => hRemBig (UInt64.le_iff_toNat_le.mpr h)
            exact Nat.lt_of_not_le hNotLe
          have hCleanDvd : 500 ∣ (cClean.map UInt64.toNat).sum :=
            canonical_list_sum_dvd_500 cClean hChg.2.2
          have hRemEqMod : rem.toNat = (totalCleanIn.toNat - amountSat.toNat) % 500 := by
            rcases hCleanDvd with ⟨k, hk⟩
            have hSum : 500 * k + rem.toNat = totalCleanIn.toNat - amountSat.toNat := by
              have h1 := hChg.1; omega
            rw [← hSum, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
          refine ⟨?_, hRecip.1, hRecip.2.2.1, hChg.2.2, ?_, ?_, fun _ => rfl, hRemLt, fun _ => hRemEqMod, ?_⟩
          · simp only [Option.map_none, Option.getD_none]
            have h1 := hRecip.1; have h2 := hChg.1; omega
          · intro q hq; exact hRecip.2.2.2 hAmtGe q hq
          · intro _ hq; cases hq
          · intro hADvd
            have hZeroMod : (totalCleanIn.toNat - amountSat.toNat) % 500 = 0 :=
              (ArkPrivacy.ArbitraryAmount.canonical_amount_zero_odd_zero_burn totalCleanIn.toNat amountSat.toNat hInDvd hADvd).2
            exact UInt64.toNat_inj.mp (by rw [hRemEqMod, hZeroMod]; rfl)

/-! ### 2. Adaptive k-Anonymous Wakeup Buckets -/

/-- Adaptive wakeup prefix width (`6/8/10/12` bits) scaled to `activeUsers`. -/
def rustAdaptiveWakeupBits (activeUsers : UInt64) : UInt8 :=
  if activeUsers ≤ 1000 then 6
  else if activeUsers ≤ 4000 then 8
  else if activeUsers ≤ 16000 then 10
  else 12

/-- Adaptive wakeup bucket `(prefixBits, bucketId)` derived from top `prefixBits` of `idPrefix`. -/
def rustAdaptiveWakeupBucket (idPrefix : UInt16) (activeUsers : UInt64) : UInt8 × UInt16 :=
  let bits := rustAdaptiveWakeupBits activeUsers
  let shift : UInt16 := 16 - bits.toUInt16
  (bits, idPrefix >>> shift)

/-! ### 3. Wallet Taint Policy, Fresh Change-Key Check & MPP Anti-Hash-Link Guard -/

/-- Concrete mirror of `ark_shield_verified_core::VtxoTaint`. -/
inductive RustTaint where
  | preMix
  | clean
  | quarantined
deriving DecidableEq, Repr

/-- Concrete mirror of `ark_shield_verified_core::SpendPolicy`. -/
inductive RustSpendPolicy where
  | strictSingleClean
  | allowMultiClean
  | explicitUrgentOverride
deriving DecidableEq, Repr

/-- Check whether an outbound LN spend with input taint classes `taints` is permitted under `pol`. -/
def rustCheckLnSpendAllowed (taints : List RustTaint) (pol : RustSpendPolicy) : Bool :=
  if taints.isEmpty then
    false
  else
    match pol with
    | .strictSingleClean => taints == [.clean]
    | .allowMultiClean => taints.all (fun t => t == .clean)
    | .explicitUrgentOverride => true

/-- Enforce that no change key reuses `htlcKey` and all change keys are pairwise distinct. -/
def rustCheckFreshChangeKey (htlcKey : UInt64) (changeKeys : List UInt64) : Bool :=
  !(changeKeys.contains htlcKey) && !(hasDuplicateU64 changeKeys)

/-- MPP Anti-Hash-Link Guard: rejects duplicate `(gateway, payment_hash)` pairs. -/
def rustMppGuardRecord (used : List (UInt64 × UInt64)) (gw ph : UInt64) :
    Bool × List (UInt64 × UInt64) :=
  if used.contains (gw, ph) then
    (false, used)
  else
    (true, (gw, ph) :: used)

/-! ### 4. Crash-Safe WAL Nonce Persistence Refinement (`RustNonceWal`) -/

/-- Concrete mirror of `ark_shield_verified_core::NonceWal`. -/
structure RustNonceWal where
  walNextId : UInt64
  ramPending : List UInt64
  walSpent : List (UInt64 × UInt64)
deriving DecidableEq, Repr

/-- Clean initial concrete WAL nonce state. -/
def rustNonceInitial : RustNonceWal :=
  { walNextId := 0, ramPending := [], walSpent := [] }

/-- Allocate a fresh nonce ID, durably advancing `walNextId` and rejecting `UInt64` overflow. -/
def rustNonceAlloc (st : RustNonceWal) : Except String (UInt64 × RustNonceWal) :=
  if st.walNextId == UINT64_MAX then
    .error "nonce id overflow at UINT64_MAX"
  else
    let id := st.walNextId
    .ok (id,
      { walNextId := id + 1
        ramPending := id :: st.ramPending
        walSpent := st.walSpent })

/-- Durably consume pending nonce `id` for message `msg`, rejecting non-pending/already-spent/out-of-range IDs. -/
def rustNonceFsyncConsume (st : RustNonceWal) (id msg : UInt64) : Except String RustNonceWal :=
  if !st.ramPending.contains id then
    .error "nonce id is not pending in RAM"
  else if !(id < st.walNextId) then
    .error "nonce id out of WAL monotonic range"
  else if st.walSpent.any (fun p => p.1 == id) then
    .error "nonce id already spent in WAL"
  else
    .ok
      { walNextId := st.walNextId
        ramPending := st.ramPending.filter (fun x => x != id)
        walSpent := (id, msg) :: st.walSpent }

/-- Crash and reload from durable WAL: wipes volatile `ramPending`, preserves `walNextId` & `walSpent`. -/
def rustNonceCrashReload (st : RustNonceWal) : RustNonceWal :=
  { walNextId := st.walNextId
    ramPending := []
    walSpent := st.walSpent }

/-- Abstraction function mapping concrete `RustNonceWal` to abstract `Session.WalNonceState`. -/
def absNonceWal (st : RustNonceWal) : Session.WalNonceState :=
  { ramNextId := st.walNextId.toNat
    ramPending := st.ramPending.map UInt64.toNat
    walNextId := st.walNextId.toNat
    walSpent := st.walSpent.map (fun p => (p.1.toNat, p.2.toNat)) }

/-- Concrete single-step transition relation over `RustNonceWal`. -/
inductive RustNonceStep : RustNonceWal → RustNonceWal → Prop where
  | alloc {st st' : RustNonceWal} {id : UInt64}
      (h : rustNonceAlloc st = .ok (id, st')) : RustNonceStep st st'
  | fsyncConsume {st st' : RustNonceWal} {id msg : UInt64}
      (h : rustNonceFsyncConsume st id msg = .ok st') : RustNonceStep st st'
  | crashReload (st : RustNonceWal) :
      RustNonceStep st (rustNonceCrashReload st)

/-- Multi-step concrete execution trace closure over `RustNonceWal`. -/
inductive RustNonceTrace : RustNonceWal → RustNonceWal → Prop where
  | refl (st : RustNonceWal) : RustNonceTrace st st
  | trans {a b c : RustNonceWal} : RustNonceStep a b → RustNonceTrace b c → RustNonceTrace a c

/-- Every concrete `RustNonceStep` forward-simulates a valid `Session.WalStep` under `absNonceWal`. -/
theorem rust_nonce_step_simulates {st st' : RustNonceWal}
    (hStep : RustNonceStep st st') :
    Session.WalStep (absNonceWal st) (absNonceWal st') := by
  cases hStep with
  | alloc h =>
    rename_i id
    unfold rustNonceAlloc at h
    split at h
    · cases h
    · rename_i hNotMax
      cases h
      have hSize64 : UInt64.size = 18446744073709551616 := rfl
      have hLtMax : st.walNextId.toNat < UInt64.size - 1 := by
        have hLtSize : st.walNextId.toNat < UInt64.size := UInt64.toNat_lt_size st.walNextId
        have hNe : st.walNextId ≠ UINT64_MAX := by
          intro hEq
          apply hNotMax
          simp [hEq]
        have hNeNat : st.walNextId.toNat ≠ UINT64_MAX.toNat :=
          fun hEq => hNe (UInt64.toNat_inj.mp hEq)
        have hMaxVal : UINT64_MAX.toNat = UInt64.size - 1 := by decide
        omega
      have hSucc : (st.walNextId + 1).toNat = st.walNextId.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hMax : max st.walNextId.toNat (st.walNextId.toNat + 1) = st.walNextId.toNat + 1 := by
        omega
      have hAbsEq : absNonceWal
          { walNextId := st.walNextId + 1
            ramPending := st.walNextId :: st.ramPending
            walSpent := st.walSpent } =
          { ramNextId := (absNonceWal st).ramNextId + 1
            ramPending := (absNonceWal st).ramNextId :: (absNonceWal st).ramPending
            walNextId := max (absNonceWal st).walNextId ((absNonceWal st).ramNextId + 1)
            walSpent := (absNonceWal st).walSpent } := by
        unfold absNonceWal
        simp [hSucc, hMax]
      rw [hAbsEq]
      exact Session.WalStep.alloc (absNonceWal st)
  | fsyncConsume h =>
    rename_i id msg
    unfold rustNonceFsyncConsume at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hNotNotPend hNotNotLt _
          cases h
          have hPendBool : st.ramPending.contains id = true := by
            cases hc : st.ramPending.contains id
            · rw [hc] at hNotNotPend
              exact absurd rfl hNotNotPend
            · rfl
          have hMemU64 : id ∈ st.ramPending := List.contains_iff_mem.mp hPendBool
          have hMemNat : id.toNat ∈ (absNonceWal st).ramPending :=
            List.mem_map.mpr ⟨id, hMemU64, rfl⟩
          have hLtU64 : id < st.walNextId := by
            by_cases hlt : id < st.walNextId
            · exact hlt
            · exact absurd (by simp [hlt]) hNotNotLt
          have hLtNat : id.toNat < st.walNextId.toNat := UInt64.lt_iff_toNat_lt.mp hLtU64
          have hMaxEq : max st.walNextId.toNat (id.toNat + 1) = st.walNextId.toNat := by
            omega
          have hAbsEq : absNonceWal
              { walNextId := st.walNextId
                ramPending := st.ramPending.filter (fun x => x != id)
                walSpent := (id, msg) :: st.walSpent } =
              { ramNextId := (absNonceWal st).ramNextId
                ramPending := (absNonceWal st).ramPending.filter (fun x => x != id.toNat)
                walNextId := max (absNonceWal st).walNextId (id.toNat + 1)
                walSpent := (id.toNat, msg.toNat) :: (absNonceWal st).walSpent } := by
            unfold absNonceWal
            simp [map_filter_u64_bne, hMaxEq]
          rw [hAbsEq]
          exact Session.WalStep.fsyncAndSign (absNonceWal st) id.toNat msg.toNat hMemNat
  | crashReload =>
    exact Session.WalStep.crash (absNonceWal st)

private theorem rust_nonce_trace_simulates {s0 s1 : RustNonceWal}
    (hTrace : RustNonceTrace s0 s1) :
    Session.WalTrace (absNonceWal s0) (absNonceWal s1) := by
  induction hTrace with
  | refl => exact Session.WalTrace.refl _
  | trans hStep _ ih =>
    exact Session.WalTrace.trans (rust_nonce_step_simulates hStep) ih

/--
  **Refinement Theorem 1 (`RustNonceWal` Forward Simulation -> Crash-Safe Nonce Non-Reuse):**
  Every concrete `RustNonceTrace` starting from `rustNonceInitial` simulates a valid
  `Session.WalTrace` under `absNonceWal` and inherits `Session.wal_crash_trace_never_reuses_nonce`:
  no `UInt64` nonce ID ever appears more than once in `walSpent` or signs two distinct messages.
-/
theorem rust_nonce_wal_refines_abstract_safety {st : RustNonceWal}
    (hTrace : RustNonceTrace rustNonceInitial st) :
    Session.WalTrace Session.initialWalNonceState (absNonceWal st) ∧
    (∀ id : UInt64, (st.walSpent.map Prod.fst).count id ≤ 1) ∧
    (∀ id m1 m2 : UInt64, (id, m1) ∈ st.walSpent → (id, m2) ∈ st.walSpent → m1 = m2) := by
  have hAbsTrace : Session.WalTrace Session.initialWalNonceState (absNonceWal st) := by
    simpa [absNonceWal, rustNonceInitial, Session.initialWalNonceState] using
      rust_nonce_trace_simulates hTrace
  have hAbstract := Session.wal_crash_trace_never_reuses_nonce hAbsTrace
  refine ⟨hAbsTrace, ?_, ?_⟩
  · intro id
    have hMapEq : (absNonceWal st).walSpent.map Prod.fst =
        (st.walSpent.map Prod.fst).map UInt64.toNat := by
      unfold absNonceWal
      rw [List.map_map, List.map_map]
      rfl
    have hCnt := hAbstract.1 id.toNat
    rw [hMapEq, count_map_u64_toNat] at hCnt
    exact hCnt
  · intro id m1 m2 h1 h2
    have h1' : (id.toNat, m1.toNat) ∈ (absNonceWal st).walSpent :=
      List.mem_map.mpr ⟨(id, m1), h1, rfl⟩
    have h2' : (id.toNat, m2.toNat) ∈ (absNonceWal st).walSpent :=
      List.mem_map.mpr ⟨(id, m2), h2, rfl⟩
    exact UInt64.toNat_inj.mp (hAbstract.2 id.toNat m1.toNat m2.toNat h1' h2')

/-! ### 5. SHRINCS Durable WAL Stateful Leaf + One-Time FORS Refinement (`RustShrincsWal`) -/

/-- Concrete mirror of `ark_shield_verified_core::ShrincsWal`. -/
structure RustShrincsWal where
  walNextLeaf : UInt64
  maxLeaves : UInt64
  forsSpent : Bool
  statefulSigs : List (UInt64 × UInt64)
  statelessSigs : List UInt64
deriving DecidableEq, Repr

/-- Clean initial concrete SHRINCS WAL state with `maxLeaves` stateful leaves. -/
def rustShrincsInitial (maxLeaves : UInt64) : RustShrincsWal :=
  { walNextLeaf := 0
    maxLeaves := maxLeaves
    forsSpent := false
    statefulSigs := []
    statelessSigs := [] }

/-- Default concrete SHRINCS WAL state initialized with `DEFAULT_MAX_LEAVES = 2048`. -/
def rustShrincsDefault : RustShrincsWal :=
  rustShrincsInitial DEFAULT_MAX_LEAVES

/-- Durably consume the next stateful WOTS+C / XMSS leaf if `walNextLeaf < maxLeaves`. -/
def rustShrincsSignStateful (st : RustShrincsWal) (msg : UInt64) :
    Except String (UInt64 × RustShrincsWal) :=
  if st.walNextLeaf < st.maxLeaves then
    let leaf := st.walNextLeaf
    .ok (leaf,
      { walNextLeaf := leaf + 1
        maxLeaves := st.maxLeaves
        forsSpent := st.forsSpent
        statefulSigs := (leaf, msg) :: st.statefulSigs
        statelessSigs := st.statelessSigs })
  else
    .error "SHRINCS stateful leaves exhausted"

/-- Durably consume the strictly one-time-only emergency FORS fallback slot. -/
def rustShrincsSignOnetimeFors (st : RustShrincsWal) (msg : UInt64) :
    Except String RustShrincsWal :=
  if st.forsSpent then
    .error "SHRINCS one-time FORS emergency fallback already spent"
  else
    .ok
      { walNextLeaf := st.walNextLeaf
        maxLeaves := st.maxLeaves
        forsSpent := true
        statefulSigs := st.statefulSigs
        statelessSigs := msg :: st.statelessSigs }

/-- Crash and reload SHRINCS WAL from durable storage. -/
def rustShrincsCrashReload (st : RustShrincsWal) : RustShrincsWal :=
  { walNextLeaf := st.walNextLeaf
    maxLeaves := st.maxLeaves
    forsSpent := st.forsSpent
    statefulSigs := st.statefulSigs
    statelessSigs := st.statelessSigs }

/-- Abstraction function mapping concrete `RustShrincsWal` to `Session.ShrincsWalState`. -/
def absShrincsWal (st : RustShrincsWal) : Session.ShrincsWalState :=
  { maxLeaves := st.maxLeaves.toNat
    ramNextLeaf := st.walNextLeaf.toNat
    walNextLeaf := st.walNextLeaf.toNat
    usedLeaves := st.statefulSigs.map (fun p => (p.1.toNat, p.2.toNat))
    forsSpent := st.forsSpent
    statelessSigs := st.statelessSigs.map UInt64.toNat }

/-- Concrete single-step transition relation over `RustShrincsWal`. -/
inductive RustShrincsStep : RustShrincsWal → RustShrincsWal → Prop where
  | signStateful {st st' : RustShrincsWal} {msg leaf : UInt64}
      (h : rustShrincsSignStateful st msg = .ok (leaf, st')) : RustShrincsStep st st'
  | signOnetimeFors {st st' : RustShrincsWal} {msg : UInt64}
      (h : rustShrincsSignOnetimeFors st msg = .ok st') : RustShrincsStep st st'
  | crashReload (st : RustShrincsWal) :
      RustShrincsStep st (rustShrincsCrashReload st)

/-- Multi-step concrete execution trace closure over `RustShrincsWal`. -/
inductive RustShrincsTrace : RustShrincsWal → RustShrincsWal → Prop where
  | refl (st : RustShrincsWal) : RustShrincsTrace st st
  | trans {a b c : RustShrincsWal} : RustShrincsStep a b → RustShrincsTrace b c → RustShrincsTrace a c

/-- Every concrete `RustShrincsStep` forward-simulates a valid `Session.ShrincsWalStep`. -/
theorem rust_shrincs_step_simulates {st st' : RustShrincsWal}
    (hStep : RustShrincsStep st st') :
    Session.ShrincsWalStep (absShrincsWal st) (absShrincsWal st') := by
  cases hStep with
  | signStateful h =>
    rename_i msg leaf
    unfold rustShrincsSignStateful at h
    split at h
    · rename_i hLt
      cases h
      have hSize64 : UInt64.size = 18446744073709551616 := rfl
      have hLtNat : st.walNextLeaf.toNat < st.maxLeaves.toNat :=
        UInt64.lt_iff_toNat_lt.mp hLt
      have hMaxLtSize : st.maxLeaves.toNat < UInt64.size := UInt64.toNat_lt_size st.maxLeaves
      have hSucc : (st.walNextLeaf + 1).toNat = st.walNextLeaf.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hMax : max st.walNextLeaf.toNat (st.walNextLeaf.toNat + 1) = st.walNextLeaf.toNat + 1 := by
        omega
      have hAbsEq : absShrincsWal
          { walNextLeaf := st.walNextLeaf + 1
            maxLeaves := st.maxLeaves
            forsSpent := st.forsSpent
            statefulSigs := (st.walNextLeaf, msg) :: st.statefulSigs
            statelessSigs := st.statelessSigs } =
          { maxLeaves := (absShrincsWal st).maxLeaves
            ramNextLeaf := (absShrincsWal st).ramNextLeaf + 1
            walNextLeaf := max (absShrincsWal st).walNextLeaf ((absShrincsWal st).ramNextLeaf + 1)
            usedLeaves := ((absShrincsWal st).ramNextLeaf, msg.toNat) :: (absShrincsWal st).usedLeaves
            forsSpent := (absShrincsWal st).forsSpent
            statelessSigs := (absShrincsWal st).statelessSigs } := by
        unfold absShrincsWal
        simp [hSucc, hMax]
      rw [hAbsEq]
      exact Session.ShrincsWalStep.signStateful (absShrincsWal st) msg.toNat hLtNat
    · cases h
  | signOnetimeFors h =>
    rename_i msg
    unfold rustShrincsSignOnetimeFors at h
    split at h
    · cases h
    · rename_i hForsFalse
      cases h
      have hFalse : st.forsSpent = false := by
        cases hf : st.forsSpent
        · rfl
        · exact absurd hf hForsFalse
      exact Session.ShrincsWalStep.signStatelessFallback (absShrincsWal st) msg.toNat hFalse
  | crashReload =>
    exact Session.ShrincsWalStep.crash (absShrincsWal st)

private theorem rust_shrincs_trace_simulates {s0 s1 : RustShrincsWal}
    (hTrace : RustShrincsTrace s0 s1) :
    Session.ShrincsWalTrace (absShrincsWal s0) (absShrincsWal s1) := by
  induction hTrace with
  | refl => exact Session.ShrincsWalTrace.refl _
  | trans hStep _ ih =>
    exact Session.ShrincsWalTrace.trans (rust_shrincs_step_simulates hStep) ih

/--
  **Refinement Theorem 2 (`RustShrincsWal` Forward Simulation -> Leaf Uniqueness + One-Time FORS):**
  Every concrete `RustShrincsTrace` starting from `rustShrincsInitial maxLeaves` simulates a valid
  `Session.ShrincsWalTrace` under `absShrincsWal`, inheriting BOTH:
    - `Session.shrincs_wal_crash_never_reuses_leaf` (every stateful leaf `< maxLeaves`, count `≤ 1`,
      never signs two distinct messages), AND
    - `Session.shrincs_wal_fors_at_most_once` (at most 1 emergency FORS signature ever emitted!).
-/
theorem rust_shrincs_wal_refines_abstract_safety {maxLeaves : UInt64} {st : RustShrincsWal}
    (hTrace : RustShrincsTrace (rustShrincsInitial maxLeaves) st) :
    Session.ShrincsWalTrace (Session.initialShrincsWalState maxLeaves.toNat) (absShrincsWal st) ∧
    (∀ p ∈ st.statefulSigs, p.1 < st.maxLeaves) ∧
    (∀ idx : UInt64, (st.statefulSigs.map Prod.fst).count idx ≤ 1) ∧
    (∀ idx m1 m2 : UInt64, (idx, m1) ∈ st.statefulSigs → (idx, m2) ∈ st.statefulSigs → m1 = m2) ∧
    st.statelessSigs.length ≤ 1 ∧
    (st.forsSpent = false → st.statelessSigs = []) ∧
    (∀ m1 m2 : UInt64, m1 ∈ st.statelessSigs → m2 ∈ st.statelessSigs → m1 = m2) := by
  have hAbsTrace :
      Session.ShrincsWalTrace (Session.initialShrincsWalState maxLeaves.toNat) (absShrincsWal st) := by
    simpa [absShrincsWal, rustShrincsInitial, Session.initialShrincsWalState] using
      rust_shrincs_trace_simulates hTrace
  have hLeaf := Session.shrincs_wal_crash_never_reuses_leaf hAbsTrace
  have hFors := Session.shrincs_wal_fors_at_most_once hAbsTrace
  refine ⟨hAbsTrace, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpAbs : (p.1.toNat, p.2.toNat) ∈ (absShrincsWal st).usedLeaves :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    exact UInt64.lt_iff_toNat_lt.mpr (hLeaf.1 (p.1.toNat, p.2.toNat) hpAbs)
  · intro idx
    have hMapEq : (absShrincsWal st).usedLeaves.map Prod.fst =
        (st.statefulSigs.map Prod.fst).map UInt64.toNat := by
      unfold absShrincsWal
      rw [List.map_map, List.map_map]
      rfl
    have hCnt := hLeaf.2.1 idx.toNat
    rw [hMapEq, count_map_u64_toNat] at hCnt
    exact hCnt
  · intro idx m1 m2 h1 h2
    have h1' : (idx.toNat, m1.toNat) ∈ (absShrincsWal st).usedLeaves :=
      List.mem_map.mpr ⟨(idx, m1), h1, rfl⟩
    have h2' : (idx.toNat, m2.toNat) ∈ (absShrincsWal st).usedLeaves :=
      List.mem_map.mpr ⟨(idx, m2), h2, rfl⟩
    exact UInt64.toNat_inj.mp (hLeaf.2.2 idx.toNat m1.toNat m2.toNat h1' h2')
  · simpa [absShrincsWal] using hFors.1
  · intro hFalse
    have hEmptyMap := hFors.2.1 hFalse
    unfold absShrincsWal at hEmptyMap
    exact List.map_eq_nil_iff.mp hEmptyMap
  · intro m1 m2 h1 h2
    have h1' : m1.toNat ∈ (absShrincsWal st).statelessSigs := List.mem_map.mpr ⟨m1, h1, rfl⟩
    have h2' : m2.toNat ∈ (absShrincsWal st).statelessSigs := List.mem_map.mpr ⟨m2, h2, rfl⟩
    exact UInt64.toNat_inj.mp (hFors.2.2 m1.toNat m2.toNat h1' h2')

/-! ### 6. Interactive Pre-Broadcast Connector-Chain Forfeit Gate (`RustConnectorGate`) -/

/-- Concrete mirror of `ark_shield_verified_core::ConnectorGate`. -/
structure RustConnectorGate where
  registeredInputs : List UInt64
  forfeitedInputs : List UInt64
deriving DecidableEq, Repr

/-- Concrete mirror of `ark_shield_verified_core::GateOutcome`. -/
inductive RustGateOutcome where
  | broadcastAuthorized
  | preBroadcastBlameAbort (culprits : List UInt64)
deriving DecidableEq, Repr

/-- Validity invariant for a `RustConnectorGate` (non-empty registered inputs, all forfeits registered). -/
def RustConnectorValid (g : RustConnectorGate) : Prop :=
  g.registeredInputs ≠ [] ∧ (∀ f ∈ g.forfeitedInputs, f ∈ g.registeredInputs)

/-- Construct a fresh pre-broadcast connector gate, rejecting empty or duplicate registered inputs. -/
def rustConnectorNew (inputs : List UInt64) : Except String RustConnectorGate :=
  if inputs.isEmpty then
    .error "connector gate requires at least one registered input"
  else if hasDuplicateU64 inputs then
    .error "duplicate input in connector gate"
  else
    .ok { registeredInputs := inputs, forfeitedInputs := [] }

/-- Submit a verified pre-broadcast forfeit for `inputId`, rejecting unknown or duplicate submissions. -/
def rustConnectorSubmitForfeit (g : RustConnectorGate) (inputId : UInt64) :
    Except String RustConnectorGate :=
  if !g.registeredInputs.contains inputId then
    .error "unknown input id for connector forfeit"
  else if g.forfeitedInputs.contains inputId then
    .error "duplicate forfeit submission for input id"
  else
    .ok { g with forfeitedInputs := inputId :: g.forfeitedInputs }

/-- Evaluate the pre-broadcast forfeit gate BEFORE broadcasting `funding_tx`. -/
def rustConnectorEvaluatePreBroadcast (g : RustConnectorGate) : RustGateOutcome :=
  if g.registeredInputs.isEmpty then
    .preBroadcastBlameAbort []
  else
    let culprits := g.registeredInputs.filter (fun id => !g.forfeitedInputs.contains id)
    if culprits.isEmpty then
      .broadcastAuthorized
    else
      .preBroadcastBlameAbort culprits

/-- `rustConnectorNew` produces a valid `RustConnectorGate`. -/
theorem rust_connector_new_valid {inputs : List UInt64} {g : RustConnectorGate}
    (h : rustConnectorNew inputs = .ok g) : RustConnectorValid g := by
  unfold rustConnectorNew at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hNotEmpty _
      cases h
      refine ⟨?_, ?_⟩
      · intro hNil
        dsimp only at hNil
        rw [hNil] at hNotEmpty
        exact hNotEmpty rfl
      · intro _ hMem
        cases hMem

/-- `rustConnectorSubmitForfeit` preserves `RustConnectorValid`. -/
theorem rust_connector_submit_preserves_valid {g g' : RustConnectorGate} {inputId : UInt64}
    (hValid : RustConnectorValid g)
    (hSub : rustConnectorSubmitForfeit g inputId = .ok g') :
    RustConnectorValid g' := by
  unfold rustConnectorSubmitForfeit at hSub
  split at hSub
  · cases hSub
  · split at hSub
    · cases hSub
    · rename_i hNotNotReg _
      cases hSub
      have hRegBool : g.registeredInputs.contains inputId = true := by
        cases hc : g.registeredInputs.contains inputId
        · rw [hc] at hNotNotReg
          exact absurd rfl hNotNotReg
        · rfl
      have hRegMem : inputId ∈ g.registeredInputs := List.contains_iff_mem.mp hRegBool
      refine ⟨hValid.1, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hOld
      · exact hRegMem
      · exact hValid.2 f hOld

/-- Abstraction mapping a concrete `RustConnectorGate` to `Session.ConnectorChainRound`
    (all outputs confirm simultaneously in the single shared `funding_tx` at `confirmHeight`). -/
def absConnectorRound (g : RustConnectorGate) (confirmHeight : Nat) :
    Session.ConnectorChainRound g.registeredInputs.length where
  forfeited          := fun i => g.forfeitedInputs.contains (g.registeredInputs[i.val]'i.isLt)
  outputs            := fun i => (g.registeredInputs[i.val]'i.isLt).toNat
  outputUnlockHeight := fun _ => confirmHeight
  confirmHeight      := confirmHeight

/--
  **Refinement Theorem 3 (`RustConnectorGate` -> `Session.connector_forfeit_pre_broadcast_safe`):**
  For ANY valid `RustConnectorGate`, `confirmHeight`, and output permutation `π`:
    1. `rustConnectorEvaluatePreBroadcast g = .broadcastAuthorized` iff every registered input is forfeited,
    2. `.broadcastAuthorized` iff the abstract `ConnectorChain` broadcasts (`Session.fundingBroadcast`),
    3. `.preBroadcastBlameAbort culprits` implies `culprits ≠ []`, `culprits` contains the exact
       non-forfeited registered inputs, and `funding_tx` is NEVER broadcast,
    4. ALWAYS zero honest hostage AND zero server theft (`Session.connector_forfeit_pre_broadcast_safe`),
    5. When authorized, observed unlock is invariant under EVERY output permutation `π`.
-/
theorem rust_connector_gate_refines_abstract_safety
    (g : RustConnectorGate) (hValid : RustConnectorValid g)
    (confirmHeight : Nat) (π : Session.FinPerm g.registeredInputs.length) :
    let r := absConnectorRound g confirmHeight
    (rustConnectorEvaluatePreBroadcast g = .broadcastAuthorized ↔
      (∀ id ∈ g.registeredInputs, id ∈ g.forfeitedInputs)) ∧
    (rustConnectorEvaluatePreBroadcast g = .broadcastAuthorized ↔
      Session.fundingBroadcast (Session.runConnectorChain r)) ∧
    (∀ culprits : List UInt64,
      rustConnectorEvaluatePreBroadcast g = .preBroadcastBlameAbort culprits →
      culprits ≠ [] ∧
      (∀ c : UInt64, c ∈ culprits ↔ c ∈ g.registeredInputs ∧ c ∉ g.forfeitedInputs) ∧
      ¬ Session.fundingBroadcast (Session.runConnectorChain r)) ∧
    (¬ Session.connectorHonestHostage r (Session.runConnectorChain r) ∧
     ¬ Session.connectorServerTheft r (Session.runConnectorChain r)) ∧
    (rustConnectorEvaluatePreBroadcast g = .broadcastAuthorized →
      ∀ i j : Fin g.registeredInputs.length,
        Session.connectorObservedUnlockRel (Session.permuteConnectorOutputs r π) i j ↔
        Session.connectorObservedUnlockRel r i j) := by
  intro r
  have hSafe := Session.connector_forfeit_pre_broadcast_safe r π
  have hNotEmpty : g.registeredInputs.isEmpty = false := by
    cases hReg : g.registeredInputs with
    | nil => exact absurd hReg hValid.1
    | cons _ _ => rfl
  let culprits0 := g.registeredInputs.filter (fun id => !g.forfeitedInputs.contains id)
  have hAllForfIffFin :
      (∀ id ∈ g.registeredInputs, id ∈ g.forfeitedInputs) ↔
      (∀ i : Fin g.registeredInputs.length, r.forfeited i = true) := by
    constructor
    · intro hAll i
      have hMem : g.registeredInputs[i.val]'i.isLt ∈ g.registeredInputs :=
        List.getElem_mem i.isLt
      exact List.contains_iff_mem.mpr (hAll _ hMem)
    · intro hAllFin id hMem
      rcases List.getElem_of_mem hMem with ⟨idx, hLt, hEq⟩
      have hTrue := hAllFin ⟨idx, hLt⟩
      rw [← hEq]
      exact List.contains_iff_mem.mp hTrue
  have hCulpMem : ∀ c : UInt64, c ∈ culprits0 ↔ c ∈ g.registeredInputs ∧ c ∉ g.forfeitedInputs := by
    intro c
    simp [culprits0]
  have hAuthIffAll :
      rustConnectorEvaluatePreBroadcast g = .broadcastAuthorized ↔
      (∀ id ∈ g.registeredInputs, id ∈ g.forfeitedInputs) := by
    unfold rustConnectorEvaluatePreBroadcast
    rw [hNotEmpty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (if culprits0.isEmpty = true then RustGateOutcome.broadcastAuthorized
            else RustGateOutcome.preBroadcastBlameAbort culprits0) =
           RustGateOutcome.broadcastAuthorized ↔ _
    cases hEmpty : culprits0.isEmpty with
    | true =>
      have hNil : culprits0 = [] := by
        cases hC : culprits0 with
        | nil => rfl
        | cons _ _ => rw [hC] at hEmpty; cases hEmpty
      simp only [↓reduceIte, true_iff]
      intro id hReg
      by_cases hForf : id ∈ g.forfeitedInputs
      · exact hForf
      · have hIn := (hCulpMem id).mpr ⟨hReg, hForf⟩
        rw [hNil] at hIn
        cases hIn
    | false =>
      have hNotNil : culprits0 ≠ [] := by
        intro hNil
        rw [hNil] at hEmpty
        cases hEmpty
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro hAll
      apply hNotNil
      cases hList : culprits0 with
      | nil => rfl
      | cons c _ =>
        have hIn : c ∈ culprits0 := by rw [hList]; exact List.mem_cons_self ..
        have ⟨hReg, hNotForf⟩ := (hCulpMem c).mp hIn
        exact absurd (hAll c hReg) hNotForf
  have hAuthIffBcast :
      rustConnectorEvaluatePreBroadcast g = .broadcastAuthorized ↔
      Session.fundingBroadcast (Session.runConnectorChain r) := by
    constructor
    · intro hAuth
      have hAllFin := hAllForfIffFin.mp (hAuthIffAll.mp hAuth)
      exact ⟨r.confirmHeight, (hSafe.2.2.2 hAllFin (fun _ => rfl)).1⟩
    · intro hBcast
      apply hAuthIffAll.mpr
      apply hAllForfIffFin.mpr
      intro i
      cases hFi : r.forfeited i with
      | true => rfl
      | false =>
        rcases hSafe.2.2.1 ⟨i, hFi⟩ with ⟨_, _, _, hNoBcast⟩
        exact absurd hBcast hNoBcast
  refine ⟨hAuthIffAll, hAuthIffBcast, ?_, ⟨hSafe.1, hSafe.2.1⟩, ?_⟩
  · intro culprits hAbort
    unfold rustConnectorEvaluatePreBroadcast at hAbort
    rw [hNotEmpty] at hAbort
    simp only [Bool.false_eq_true, ↓reduceIte] at hAbort
    change (if culprits0.isEmpty = true then RustGateOutcome.broadcastAuthorized
            else RustGateOutcome.preBroadcastBlameAbort culprits0) =
           RustGateOutcome.preBroadcastBlameAbort culprits at hAbort
    cases hEmpty : culprits0.isEmpty with
    | true =>
      rw [hEmpty] at hAbort
      cases hAbort
    | false =>
      rw [hEmpty] at hAbort
      simp only [Bool.false_eq_true, ↓reduceIte] at hAbort
      cases hAbort
      have hNotNil : culprits0 ≠ [] := by
        intro hNil
        rw [hNil] at hEmpty
        cases hEmpty
      have hNoBcast : ¬ Session.fundingBroadcast (Session.runConnectorChain r) := by
        intro hBcast
        have hAuth := hAuthIffBcast.mpr hBcast
        have hAll := hAuthIffAll.mp hAuth
        cases hList : culprits0 with
        | nil => exact hNotNil hList
        | cons c _ =>
          have hIn : c ∈ culprits0 := by rw [hList]; exact List.mem_cons_self ..
          have ⟨hReg, hNotForf⟩ := (hCulpMem c).mp hIn
          exact hNotForf (hAll c hReg)
      exact ⟨hNotNil, hCulpMem, hNoBcast⟩
  · intro hAuth
    have hAllFin := hAllForfIffFin.mp (hAuthIffAll.mp hAuth)
    exact (hSafe.2.2.2 hAllFin (fun _ => rfl)).2.2.1

/-! ### 7. KoalaBear 51-Bit Two-Limb Exact Conservation (`rustKoala51BitLimbCheck`, 24-bit lo / 27-bit hi) -/

/-- Reconstruct exact `Nat` 51-bit values `lo + hi * 2^24` from paired concrete `(24-bit lo, 27-bit hi)` limb lists. -/
def combineLimbs51 (lo hi : List UInt64) : List Nat :=
  (lo.zip hi).map (fun p => p.1.toNat + p.2.toNat * LIMB_LO_BASE_U64.toNat)

/--
  Concrete mirror of `ark_shield_verified_core::koala_51bit_limb_check` and
  `voucher_circuit.rs:444-499` (`24`-bit low limb, `27`-bit high limb):
  enforces length equality & `≤ 8` bound, `carry < 16`, `lo < 2^24`, `hi < 2^27`,
  non-overflow below `KOALA_P`, and the exact two-limb biased-carry conservation equations mod `KOALA_P`.
-/
def rustKoala51BitLimbCheck (inLo inHi outLo outHi : List UInt64) (carry : UInt64) : Bool :=
  if inLo.length != inHi.length || outLo.length != outHi.length then
    false
  else if inLo.length > 8 || outLo.length > 8 then
    false
  else if !(carry < 16) then
    false
  else if !(inLo.all (· < LIMB_LO_BASE_U64)) || !(outLo.all (· < LIMB_LO_BASE_U64)) then
    false
  else if !(inHi.all (· < LIMB_HI_BASE_U64)) || !(outHi.all (· < LIMB_HI_BASE_U64)) then
    false
  else
    let sumInLo := sumU64 inLo
    let sumOutLo := sumU64 outLo
    let sumInHi := sumU64 inHi
    let sumOutHi := sumU64 outHi
    let lhsLo := sumInLo + 8 * LIMB_LO_BASE_U64
    let rhsLo := sumOutLo + carry * LIMB_LO_BASE_U64
    let lhsHi := sumInHi + carry
    let rhsHi := sumOutHi + 8
    lhsLo < KOALA_P_U64 &&
    rhsLo < KOALA_P_U64 &&
    lhsHi < KOALA_P_U64 &&
    rhsHi < KOALA_P_U64 &&
    (lhsLo % KOALA_P_U64 == rhsLo % KOALA_P_U64) &&
    (lhsHi % KOALA_P_U64 == rhsHi % KOALA_P_U64)

private theorem combineLimbs51_sum_eq (lo hi : List UInt64) (hLen : lo.length = hi.length) :
    listSum (combineLimbs51 lo hi) =
    listSum (lo.map UInt64.toNat) + LIMB_LO_BASE_U64.toNat * listSum (hi.map UInt64.toNat) := by
  induction lo generalizing hi with
  | nil =>
    cases hi with
    | nil => simp [combineLimbs51, listSum]
    | cons _ _ => cases hLen
  | cons l ls ih =>
    cases hi with
    | nil => cases hLen
    | cons h hs =>
      have hTailLen : ls.length = hs.length := by simpa using hLen
      simp only [combineLimbs51, List.zip_cons_cons, List.map_cons, listSum_cons_eq]
      have hRec := ih hs hTailLen
      unfold combineLimbs51 at hRec
      have hComm : h.toNat * LIMB_LO_BASE_U64.toNat = LIMB_LO_BASE_U64.toNat * h.toNat :=
        Nat.mul_comm _ _
      rw [hRec, Nat.mul_add]
      omega

private theorem combineLimbs51_bound (lo hi : List UInt64)
    (hLo : ∀ x ∈ lo, x.toNat < LIMB_LO_BASE_U64.toNat)
    (hHi : ∀ y ∈ hi, y.toNat < LIMB_HI_BASE_U64.toNat) :
    ∀ v ∈ combineLimbs51 lo hi, v < Pq.BOUND51 := by
  intro v hv
  unfold combineLimbs51 at hv
  rcases List.mem_map.mp hv with ⟨⟨l, h⟩, hZip, rfl⟩
  dsimp only
  have hl : l.toNat < LIMB_LO_BASE_U64.toNat := hLo l (List.of_mem_zip hZip).1
  have hh : h.toNat < LIMB_HI_BASE_U64.toNat := hHi h (List.of_mem_zip hZip).2
  have hBaseLo : LIMB_LO_BASE_U64.toNat = 16777216 := rfl
  have hBaseHi : LIMB_HI_BASE_U64.toNat = 134217728 := rfl
  rw [hBaseLo] at hl ⊢
  rw [hBaseHi] at hh
  unfold Pq.BOUND51
  omega

private theorem listSum_limb24_split (xs : List Nat) :
    listSum xs = listSum (xs.map (· % Pq.LIMB24)) + Pq.LIMB24 * listSum (xs.map (· / Pq.LIMB24)) := by
  induction xs with
  | nil => simp [listSum]
  | cons a t ih =>
    rw [List.map_cons, List.map_cons, listSum_cons_eq, listSum_cons_eq, listSum_cons_eq, ih]
    have hdiv : a = a % Pq.LIMB24 + Pq.LIMB24 * (a / Pq.LIMB24) := by
      have h := Nat.div_add_mod a Pq.LIMB24
      omega
    rw [Nat.mul_add]
    omega

/--
  **Refinement Theorem 5a (`rustKoala51BitLimbCheck` -> Exact `Nat` Conservation & `Pq.koala_51bit_limb_conservation_exact`):**
  With the exact `(24-bit lo, 27-bit hi)` limb split matching `voucher_circuit.rs:444-499`,
  whenever `rustKoala51BitLimbCheck inLo inHi outLo outHi carry = true`:
    1. every reconstructed 51-bit input & output amount lies strictly below `Pq.BOUND51` (`2^51`),
    2. exact integer conservation holds over `Nat` with ZERO modular wraparound (`listSum inVals = listSum outVals`),
    3. for every standard PQ voucher spend shape (`≤ 4` inputs, `pubOut`, `fee`, `≤ 4` hidden changes),
       the exact `c24 = carry.toNat < 16` satisfies both KoalaBear R1CS equations of
       `Pq.koala_51bit_limb_conservation_exact`, yielding the exact same `Nat` balance.
-/
theorem rust_koala_limb_refines_exact_conservation
    (inLo inHi outLo outHi : List UInt64) (carry : UInt64)
    (hOk : rustKoala51BitLimbCheck inLo inHi outLo outHi carry = true) :
    let inVals := combineLimbs51 inLo inHi
    let outVals := combineLimbs51 outLo outHi
    (∀ v ∈ inVals, v < Pq.BOUND51) ∧
    (∀ v ∈ outVals, v < Pq.BOUND51) ∧
    listSum inVals = listSum outVals ∧
    (∀ (pubOut fee : Nat) (chgAmts : List Nat),
      inVals.length ≤ 4 → chgAmts.length ≤ 4 →
      outVals = pubOut :: fee :: chgAmts →
      ∃ c24 < 16,
        (listSum (inVals.map (· % Pq.LIMB24)) + 8 * Pq.LIMB24) % Pq.KOALA_P =
          ((pubOut % Pq.LIMB24) + (fee % Pq.LIMB24) + listSum (chgAmts.map (· % Pq.LIMB24)) + c24 * Pq.LIMB24) % Pq.KOALA_P ∧
        (listSum (inVals.map (· / Pq.LIMB24)) + c24) % Pq.KOALA_P =
          ((pubOut / Pq.LIMB24) + (fee / Pq.LIMB24) + listSum (chgAmts.map (· / Pq.LIMB24)) + 8) % Pq.KOALA_P ∧
        listSum inVals = pubOut + fee + listSum chgAmts) := by
  unfold rustKoala51BitLimbCheck at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i hLenOk hBoundLen hCarryOk hLoOk hHiOk
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hLenOk
  have hInLenEq : inLo.length = inHi.length := Decidable.of_not_not hLenOk.1
  have hOutLenEq : outLo.length = outHi.length := Decidable.of_not_not hLenOk.2
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hBoundLen
  rcases hBoundLen with ⟨hInLenLe, hOutLenLe⟩
  have hCarryLtU64 : carry < 16 := by
    by_cases hc : carry < 16
    · exact hc
    · exact absurd (by simp [hc]) hCarryOk
  have hCarryLt : carry.toNat < 16 := UInt64.lt_iff_toNat_lt.mp hCarryLtU64
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hLoOk hHiOk
  have hInLoB : ∀ x ∈ inLo, x.toNat < LIMB_LO_BASE_U64.toNat := by
    intro x hx
    exact UInt64.lt_iff_toNat_lt.mp (by simpa using (List.all_eq_true.mp hLoOk.1 x hx))
  have hOutLoB : ∀ x ∈ outLo, x.toNat < LIMB_LO_BASE_U64.toNat := by
    intro x hx
    exact UInt64.lt_iff_toNat_lt.mp (by simpa using (List.all_eq_true.mp hLoOk.2 x hx))
  have hInHiB : ∀ y ∈ inHi, y.toNat < LIMB_HI_BASE_U64.toNat := by
    intro y hy
    exact UInt64.lt_iff_toNat_lt.mp (by simpa using (List.all_eq_true.mp hHiOk.1 y hy))
  have hOutHiB : ∀ y ∈ outHi, y.toNat < LIMB_HI_BASE_U64.toNat := by
    intro y hy
    exact UInt64.lt_iff_toNat_lt.mp (by simpa using (List.all_eq_true.mp hHiOk.2 y hy))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨hLhsLoP, hRhsLoP⟩, hLhsHiP⟩, hRhsHiP⟩, hLoModEq⟩, hHiModEq⟩
  have hBaseLo : LIMB_LO_BASE_U64.toNat = 16777216 := rfl
  have hBaseHi : LIMB_HI_BASE_U64.toNat = 134217728 := rfl
  have hKoalaP : KOALA_P_U64.toNat = 2130706433 := rfl
  have hSize64 : UInt64.size = 18446744073709551616 := rfl
  have hSumInLoLe : listSum (inLo.map UInt64.toNat) ≤ inLo.length * 16777216 := by
    have h := listSum_map_lt_of_bound (inLo.map UInt64.toNat) 16777216 (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hx' := hInLoB x hx
      omega)
    simpa [List.length_map] using h
  have hSumOutLoLe : listSum (outLo.map UInt64.toNat) ≤ outLo.length * 16777216 := by
    have h := listSum_map_lt_of_bound (outLo.map UInt64.toNat) 16777216 (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hx' := hOutLoB x hx
      omega)
    simpa [List.length_map] using h
  have hSumInHiLe : listSum (inHi.map UInt64.toNat) ≤ inHi.length * 134217728 := by
    have h := listSum_map_lt_of_bound (inHi.map UInt64.toNat) 134217728 (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hx' := hInHiB x hx
      omega)
    simpa [List.length_map] using h
  have hSumOutHiLe : listSum (outHi.map UInt64.toNat) ≤ outHi.length * 134217728 := by
    have h := listSum_map_lt_of_bound (outHi.map UInt64.toNat) 134217728 (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hx' := hOutHiB x hx
      omega)
    simpa [List.length_map] using h
  have hInLoSumNat : (sumU64 inLo).toNat = listSum (inLo.map UInt64.toNat) :=
    sumU64_toNat_eq inLo (by omega)
  have hOutLoSumNat : (sumU64 outLo).toNat = listSum (outLo.map UInt64.toNat) :=
    sumU64_toNat_eq outLo (by omega)
  have hInHiSumNat : (sumU64 inHi).toNat = listSum (inHi.map UInt64.toNat) :=
    sumU64_toNat_eq inHi (by omega)
  have hOutHiSumNat : (sumU64 outHi).toNat = listSum (outHi.map UInt64.toNat) :=
    sumU64_toNat_eq outHi (by omega)
  have h8MulLo : (8 * LIMB_LO_BASE_U64).toNat = 8 * 16777216 := by decide
  have hCarryMulLo : (carry * LIMB_LO_BASE_U64).toNat = carry.toNat * 16777216 := by
    rw [UInt64.toNat_mul, hBaseLo, Nat.mod_eq_of_lt (by omega)]
  have hLhsLoNat : (sumU64 inLo + 8 * LIMB_LO_BASE_U64).toNat =
      listSum (inLo.map UInt64.toNat) + 8 * 16777216 := by
    rw [UInt64.toNat_add, hInLoSumNat, h8MulLo, Nat.mod_eq_of_lt (by omega)]
  have hRhsLoNat : (sumU64 outLo + carry * LIMB_LO_BASE_U64).toNat =
      listSum (outLo.map UInt64.toNat) + carry.toNat * 16777216 := by
    rw [UInt64.toNat_add, hOutLoSumNat, hCarryMulLo, Nat.mod_eq_of_lt (by omega)]
  have hLhsHiNat : (sumU64 inHi + carry).toNat = listSum (inHi.map UInt64.toNat) + carry.toNat := by
    rw [UInt64.toNat_add, hInHiSumNat, Nat.mod_eq_of_lt (by omega)]
  have hRhsHiNat : (sumU64 outHi + 8).toNat = listSum (outHi.map UInt64.toNat) + 8 := by
    rw [UInt64.toNat_add, hOutHiSumNat]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hLoEqNat : listSum (inLo.map UInt64.toNat) + 8 * 16777216 =
      listSum (outLo.map UInt64.toNat) + carry.toNat * 16777216 := by
    have hModNat := congrArg UInt64.toNat hLoModEq
    rw [UInt64.toNat_mod, UInt64.toNat_mod] at hModNat
    have h1 := UInt64.lt_iff_toNat_lt.mp hLhsLoP
    have h2 := UInt64.lt_iff_toNat_lt.mp hRhsLoP
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hModNat
    omega
  have hHiEqNat : listSum (inHi.map UInt64.toNat) + carry.toNat =
      listSum (outHi.map UInt64.toNat) + 8 := by
    have hModNat := congrArg UInt64.toNat hHiModEq
    rw [UInt64.toNat_mod, UInt64.toNat_mod] at hModNat
    have h1 := UInt64.lt_iff_toNat_lt.mp hLhsHiP
    have h2 := UInt64.lt_iff_toNat_lt.mp hRhsHiP
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hModNat
    omega
  have hInB51 := combineLimbs51_bound inLo inHi hInLoB hInHiB
  have hOutB51 := combineLimbs51_bound outLo outHi hOutLoB hOutHiB
  have hExactBal : listSum (combineLimbs51 inLo inHi) = listSum (combineLimbs51 outLo outHi) := by
    rw [combineLimbs51_sum_eq inLo inHi hInLenEq, combineLimbs51_sum_eq outLo outHi hOutLenEq, hBaseLo]
    omega
  refine ⟨hInB51, hOutB51, hExactBal, ?_⟩
  intro pubOut fee chgAmts hInLen4 hChgLen4 hOutShape
  have hPubB : pubOut < Pq.BOUND51 := by
    apply hOutB51 pubOut
    rw [hOutShape]
    exact List.mem_cons_self ..
  have hFeeB : fee < Pq.BOUND51 := by
    apply hOutB51 fee
    rw [hOutShape]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hChgB : ∀ v ∈ chgAmts, v < Pq.BOUND51 := by
    intro v hv
    apply hOutB51 v
    rw [hOutShape]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)
  have hBalShape : listSum (combineLimbs51 inLo inHi) = pubOut + fee + listSum chgAmts := by
    rw [hExactBal, hOutShape, listSum_cons_eq, listSum_cons_eq]
    omega
  let aLo := listSum ((combineLimbs51 inLo inHi).map (· % Pq.LIMB24))
  let aHi := listSum ((combineLimbs51 inLo inHi).map (· / Pq.LIMB24))
  let bLo := pubOut % Pq.LIMB24 + fee % Pq.LIMB24 + listSum (chgAmts.map (· % Pq.LIMB24))
  let bHi := pubOut / Pq.LIMB24 + fee / Pq.LIMB24 + listSum (chgAmts.map (· / Pq.LIMB24))
  have hLimb24Val : Pq.LIMB24 = 16777216 := rfl
  have hDecompIn : listSum (combineLimbs51 inLo inHi) = aLo + 16777216 * aHi := by
    simpa [aLo, aHi, hLimb24Val] using listSum_limb24_split (combineLimbs51 inLo inHi)
  have hDecompChg : listSum chgAmts =
      listSum (chgAmts.map (· % Pq.LIMB24)) + 16777216 * listSum (chgAmts.map (· / Pq.LIMB24)) := by
    simpa [hLimb24Val] using listSum_limb24_split chgAmts
  have hDecompPub : pubOut = pubOut % Pq.LIMB24 + 16777216 * (pubOut / Pq.LIMB24) := by
    have h := Nat.div_add_mod pubOut Pq.LIMB24
    rw [hLimb24Val] at h ⊢; omega
  have hDecompFee : fee = fee % Pq.LIMB24 + 16777216 * (fee / Pq.LIMB24) := by
    have h := Nat.div_add_mod fee Pq.LIMB24
    rw [hLimb24Val] at h ⊢; omega
  have hDecompEq : aLo + 16777216 * aHi = bLo + 16777216 * bHi := by
    have hbLoDef : bLo = pubOut % Pq.LIMB24 + fee % Pq.LIMB24 + listSum (chgAmts.map (· % Pq.LIMB24)) := rfl
    have hbHiDef : bHi = pubOut / Pq.LIMB24 + fee / Pq.LIMB24 + listSum (chgAmts.map (· / Pq.LIMB24)) := rfl
    omega
  have hALoLe : aLo ≤ (combineLimbs51 inLo inHi).length * 16777216 := by
    have h := listSum_map_lt_of_bound ((combineLimbs51 inLo inHi).map (· % Pq.LIMB24)) 16777216 (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
      exact Nat.le_of_lt (Nat.mod_lt x (by decide)))
    simpa [aLo, List.length_map] using h
  have hChgLoLe : listSum (chgAmts.map (· % Pq.LIMB24)) ≤ chgAmts.length * 16777216 := by
    have h := listSum_map_lt_of_bound (chgAmts.map (· % Pq.LIMB24)) 16777216 (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
      exact Nat.le_of_lt (Nat.mod_lt x (by decide)))
    simpa [List.length_map] using h
  have hPubLoLt : pubOut % Pq.LIMB24 < 16777216 := Nat.mod_lt pubOut (by decide)
  have hFeeLoLt : fee % Pq.LIMB24 < 16777216 := Nat.mod_lt fee (by decide)
  have hBLoLt : bLo < 6 * 16777216 := by
    have hbLoDef : bLo = pubOut % Pq.LIMB24 + fee % Pq.LIMB24 + listSum (chgAmts.map (· % Pq.LIMB24)) := rfl
    omega
  let c24 := (aLo + 8 * 16777216 - bLo) / 16777216
  have hC24Eq : aLo + 8 * 16777216 = bLo + c24 * 16777216 ∧ aHi + c24 = bHi + 8 ∧ c24 < 16 := by
    have hShift : aLo + 8 * 16777216 + 16777216 * aHi = bLo + 16777216 * (bHi + 8) := by omega
    have hMod0 : (aLo + 8 * 16777216 - bLo) % 16777216 = 0 := by omega
    have hDiv : (aLo + 8 * 16777216 - bLo) = 16777216 * c24 := by
      have hdm := Nat.div_add_mod (aLo + 8 * 16777216 - bLo) 16777216
      omega
    refine ⟨by omega, by omega, by omega⟩
  have hLoMod24 :
      (listSum ((combineLimbs51 inLo inHi).map (· % Pq.LIMB24)) + 8 * Pq.LIMB24) % Pq.KOALA_P =
      ((pubOut % Pq.LIMB24) + (fee % Pq.LIMB24) + listSum (chgAmts.map (· % Pq.LIMB24)) + c24 * Pq.LIMB24) % Pq.KOALA_P := by
    have hEq : aLo + 8 * Pq.LIMB24 = bLo + c24 * Pq.LIMB24 := by
      have h1 := hC24Eq.1
      rw [← hLimb24Val] at h1
      exact h1
    exact congrArg (· % Pq.KOALA_P) hEq
  have hHiMod24 :
      (listSum ((combineLimbs51 inLo inHi).map (· / Pq.LIMB24)) + c24) % Pq.KOALA_P =
      ((pubOut / Pq.LIMB24) + (fee / Pq.LIMB24) + listSum (chgAmts.map (· / Pq.LIMB24)) + 8) % Pq.KOALA_P := by
    exact congrArg (· % Pq.KOALA_P) hC24Eq.2.1
  refine ⟨c24, hC24Eq.2.2, hLoMod24, hHiMod24, ?_⟩
  exact Pq.koala_51bit_limb_conservation_exact
    (combineLimbs51 inLo inHi) chgAmts pubOut fee c24
    hInLen4 hChgLen4 hInB51 hChgB hPubB hFeeB hC24Eq.2.2 hLoMod24 hHiMod24

/--
  **Refinement Theorem 5b (Zero Overflow & Zero False Rejections on ALL 8-In/8-Out 51-Bit Spends):**
  With the `(24-bit lo, 27-bit hi)` limb split (`LIMB_LO_BASE = 2^24`, `LIMB_HI_BASE = 2^27`):
    1. Exact worst-case 8-input / 8-output intermediate sums lie strictly below `KOALA_P = 2,130,706,433`:
       - `max lhs_lo = 16 * 2^24 - 8 = 268,435,448 < KOALA_P`
       - `max rhs_lo = 23 * 2^24 - 8 = 385,875,960 < KOALA_P`
       - `max lhs_hi = 8 * (2^27 - 1) + 15 = 1,073,741,831 < KOALA_P`
       - `max rhs_hi = 8 * (2^27 - 1) + 8 = 1,073,741,824 < KOALA_P`
    2. For EVERY concrete valid 8-in/8-out limb tuple (`lo < 2^24`, `hi < 2^27`, `carry < 16`),
       ALL four `UInt64` sums (`lhsLo, rhsLo, lhsHi, rhsHi`) are strictly `< KOALA_P_U64`
       with zero `UInt64` wraparound.
    3. **Completeness (ZERO false rejections!):** For ANY balanced 8-in/8-out 51-bit spend
       (`inVals.length ≤ 8`, `outVals.length ≤ 8`, all `< 2^51`, `listSum inVals = listSum outVals`),
       there exists `carry < 16` such that `rustKoala51BitLimbCheck` returns `true`!
-/
theorem rust_koala_limb_no_overflow_8in_8out :
    -- 1. Exact worst-case 8-in / 8-out ceilings strictly below KOALA_P
    (16 * 2 ^ 24 - 8 < KOALA_P_U64.toNat ∧
     23 * 2 ^ 24 - 8 < KOALA_P_U64.toNat ∧
     8 * (2 ^ 27 - 1) + 15 < KOALA_P_U64.toNat ∧
     8 * (2 ^ 27 - 1) + 8 < KOALA_P_U64.toNat) ∧
    -- 2. Every concrete 8-in / 8-out bounded limb vector stays strictly below KOALA_P_U64
    (∀ (inLo inHi outLo outHi : List UInt64) (carry : UInt64),
      inLo.length ≤ 8 → inHi.length ≤ 8 → outLo.length ≤ 8 → outHi.length ≤ 8 →
      carry < 16 →
      (∀ x ∈ inLo, x < LIMB_LO_BASE_U64) → (∀ x ∈ outLo, x < LIMB_LO_BASE_U64) →
      (∀ y ∈ inHi, y < LIMB_HI_BASE_U64) → (∀ y ∈ outHi, y < LIMB_HI_BASE_U64) →
      (sumU64 inLo + 8 * LIMB_LO_BASE_U64).toNat ≤ 16 * 2 ^ 24 - 8 ∧
      (sumU64 inLo + 8 * LIMB_LO_BASE_U64) < KOALA_P_U64 ∧
      (sumU64 outLo + carry * LIMB_LO_BASE_U64).toNat ≤ 23 * 2 ^ 24 - 8 ∧
      (sumU64 outLo + carry * LIMB_LO_BASE_U64) < KOALA_P_U64 ∧
      (sumU64 inHi + carry).toNat ≤ 8 * (2 ^ 27 - 1) + 15 ∧
      (sumU64 inHi + carry) < KOALA_P_U64 ∧
      (sumU64 outHi + 8).toNat ≤ 8 * (2 ^ 27 - 1) + 8 ∧
      (sumU64 outHi + 8) < KOALA_P_U64) ∧
    -- 3. Completeness: ZERO false rejections on any valid balanced 8-in / 8-out 51-bit spend
    (∀ (inVals outVals : List Nat),
      inVals.length ≤ 8 → outVals.length ≤ 8 →
      (∀ v ∈ inVals, v < Pq.BOUND51) → (∀ v ∈ outVals, v < Pq.BOUND51) →
      listSum inVals = listSum outVals →
      let inLo  := inVals.map (fun v => UInt64.ofNat (v % Pq.LIMB24))
      let inHi  := inVals.map (fun v => UInt64.ofNat (v / Pq.LIMB24))
      let outLo := outVals.map (fun v => UInt64.ofNat (v % Pq.LIMB24))
      let outHi := outVals.map (fun v => UInt64.ofNat (v / Pq.LIMB24))
      ∃ carry : UInt64, carry < 16 ∧ rustKoala51BitLimbCheck inLo inHi outLo outHi carry = true) := by
  have hBaseLo : LIMB_LO_BASE_U64.toNat = 16777216 := rfl
  have hBaseHi : LIMB_HI_BASE_U64.toNat = 134217728 := rfl
  have hKoalaP : KOALA_P_U64.toNat = 2130706433 := rfl
  have hSize64 : UInt64.size = 18446744073709551616 := rfl
  have h8MulLo : (8 * LIMB_LO_BASE_U64).toNat = 8 * 16777216 := by decide
  have hCeilings :
      16 * 2 ^ 24 - 8 < KOALA_P_U64.toNat ∧
      23 * 2 ^ 24 - 8 < KOALA_P_U64.toNat ∧
      8 * (2 ^ 27 - 1) + 15 < KOALA_P_U64.toNat ∧
      8 * (2 ^ 27 - 1) + 8 < KOALA_P_U64.toNat := by
    rw [hKoalaP]; omega
  have hBounds :
      ∀ (inLo inHi outLo outHi : List UInt64) (carry : UInt64),
        inLo.length ≤ 8 → inHi.length ≤ 8 → outLo.length ≤ 8 → outHi.length ≤ 8 →
        carry < 16 →
        (∀ x ∈ inLo, x < LIMB_LO_BASE_U64) → (∀ x ∈ outLo, x < LIMB_LO_BASE_U64) →
        (∀ y ∈ inHi, y < LIMB_HI_BASE_U64) → (∀ y ∈ outHi, y < LIMB_HI_BASE_U64) →
        (sumU64 inLo + 8 * LIMB_LO_BASE_U64).toNat ≤ 16 * 2 ^ 24 - 8 ∧
        (sumU64 inLo + 8 * LIMB_LO_BASE_U64) < KOALA_P_U64 ∧
        (sumU64 outLo + carry * LIMB_LO_BASE_U64).toNat ≤ 23 * 2 ^ 24 - 8 ∧
        (sumU64 outLo + carry * LIMB_LO_BASE_U64) < KOALA_P_U64 ∧
        (sumU64 inHi + carry).toNat ≤ 8 * (2 ^ 27 - 1) + 15 ∧
        (sumU64 inHi + carry) < KOALA_P_U64 ∧
        (sumU64 outHi + 8).toNat ≤ 8 * (2 ^ 27 - 1) + 8 ∧
        (sumU64 outHi + 8) < KOALA_P_U64 := by
    intro inLo inHi outLo outHi carry hInLoLen hInHiLen hOutLoLen hOutHiLen hCarry hInLo hOutLo hInHi hOutHi
    have hCarryNat : carry.toNat < 16 := UInt64.lt_iff_toNat_lt.mp hCarry
    have hSInLo : listSum (inLo.map UInt64.toNat) ≤ inLo.length * (16777216 - 1) := by
      have h := listSum_map_lt_of_bound (inLo.map UInt64.toNat) (16777216 - 1) (by
        intro z hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        have hxLt := UInt64.lt_iff_toNat_lt.mp (hInLo x hx)
        omega)
      simpa [List.length_map] using h
    have hSOutLo : listSum (outLo.map UInt64.toNat) ≤ outLo.length * (16777216 - 1) := by
      have h := listSum_map_lt_of_bound (outLo.map UInt64.toNat) (16777216 - 1) (by
        intro z hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        have hxLt := UInt64.lt_iff_toNat_lt.mp (hOutLo x hx)
        omega)
      simpa [List.length_map] using h
    have hSInHi : listSum (inHi.map UInt64.toNat) ≤ inHi.length * (134217728 - 1) := by
      have h := listSum_map_lt_of_bound (inHi.map UInt64.toNat) (134217728 - 1) (by
        intro z hz
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        have hyLt := UInt64.lt_iff_toNat_lt.mp (hInHi y hy)
        omega)
      simpa [List.length_map] using h
    have hSOutHi : listSum (outHi.map UInt64.toNat) ≤ outHi.length * (134217728 - 1) := by
      have h := listSum_map_lt_of_bound (outHi.map UInt64.toNat) (134217728 - 1) (by
        intro z hz
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        have hyLt := UInt64.lt_iff_toNat_lt.mp (hOutHi y hy)
        omega)
      simpa [List.length_map] using h
    have hInLoSum : (sumU64 inLo).toNat = listSum (inLo.map UInt64.toNat) :=
      sumU64_toNat_eq inLo (by omega)
    have hOutLoSum : (sumU64 outLo).toNat = listSum (outLo.map UInt64.toNat) :=
      sumU64_toNat_eq outLo (by omega)
    have hInHiSum : (sumU64 inHi).toNat = listSum (inHi.map UInt64.toNat) :=
      sumU64_toNat_eq inHi (by omega)
    have hOutHiSum : (sumU64 outHi).toNat = listSum (outHi.map UInt64.toNat) :=
      sumU64_toNat_eq outHi (by omega)
    have hCarryMul : (carry * LIMB_LO_BASE_U64).toNat = carry.toNat * 16777216 := by
      rw [UInt64.toNat_mul, hBaseLo, Nat.mod_eq_of_lt (by omega)]
    have hLhsLo : (sumU64 inLo + 8 * LIMB_LO_BASE_U64).toNat =
        listSum (inLo.map UInt64.toNat) + 8 * 16777216 := by
      rw [UInt64.toNat_add, hInLoSum, h8MulLo, Nat.mod_eq_of_lt (by omega)]
    have hRhsLo : (sumU64 outLo + carry * LIMB_LO_BASE_U64).toNat =
        listSum (outLo.map UInt64.toNat) + carry.toNat * 16777216 := by
      rw [UInt64.toNat_add, hOutLoSum, hCarryMul, Nat.mod_eq_of_lt (by omega)]
    have hLhsHi : (sumU64 inHi + carry).toNat = listSum (inHi.map UInt64.toNat) + carry.toNat := by
      rw [UInt64.toNat_add, hInHiSum, Nat.mod_eq_of_lt (by omega)]
    have hRhsHi : (sumU64 outHi + 8).toNat = listSum (outHi.map UInt64.toNat) + 8 := by
      rw [UInt64.toNat_add, hOutHiSum]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [h8, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, UInt64.lt_iff_toNat_lt.mpr (by omega),
            by omega, UInt64.lt_iff_toNat_lt.mpr (by omega),
            by omega, UInt64.lt_iff_toNat_lt.mpr (by omega),
            by omega, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
  refine ⟨hCeilings, hBounds, ?_⟩
  intro inVals outVals hInLen hOutLen hInB hOutB hBal
  dsimp only
  let inLo  := inVals.map (fun v => UInt64.ofNat (v % Pq.LIMB24))
  let inHi  := inVals.map (fun v => UInt64.ofNat (v / Pq.LIMB24))
  let outLo := outVals.map (fun v => UInt64.ofNat (v % Pq.LIMB24))
  let outHi := outVals.map (fun v => UInt64.ofNat (v / Pq.LIMB24))
  have hLimb24 : Pq.LIMB24 = 16777216 := rfl
  have hBound51 : Pq.BOUND51 = 2251799813685248 := rfl
  let aLo := listSum (inVals.map (· % Pq.LIMB24))
  let aHi := listSum (inVals.map (· / Pq.LIMB24))
  let bLo := listSum (outVals.map (· % Pq.LIMB24))
  let bHi := listSum (outVals.map (· / Pq.LIMB24))
  have hDecompIn : listSum inVals = aLo + 16777216 * aHi := by
    simpa [aLo, aHi, hLimb24] using listSum_limb24_split inVals
  have hDecompOut : listSum outVals = bLo + 16777216 * bHi := by
    simpa [bLo, bHi, hLimb24] using listSum_limb24_split outVals
  have hALoLe : aLo ≤ inVals.length * (16777216 - 1) := by
    have h := listSum_map_lt_of_bound (inVals.map (· % Pq.LIMB24)) (16777216 - 1) (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨v, _, rfl⟩
      have hMod : v % Pq.LIMB24 < 16777216 := Nat.mod_lt v (by decide)
      omega)
    simpa [aLo, List.length_map] using h
  have hBLoLe : bLo ≤ outVals.length * (16777216 - 1) := by
    have h := listSum_map_lt_of_bound (outVals.map (· % Pq.LIMB24)) (16777216 - 1) (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨v, _, rfl⟩
      have hMod : v % Pq.LIMB24 < 16777216 := Nat.mod_lt v (by decide)
      omega)
    simpa [bLo, List.length_map] using h
  let cNat := (aLo + 8 * 16777216 - bLo) / 16777216
  have hC : aLo + 8 * 16777216 = bLo + cNat * 16777216 ∧ aHi + cNat = bHi + 8 ∧ cNat < 16 := by
    have hEq : aLo + 8 * 16777216 + 16777216 * aHi = bLo + 16777216 * (bHi + 8) := by omega
    have hMod0 : (aLo + 8 * 16777216 - bLo) % 16777216 = 0 := by omega
    have hDiv : aLo + 8 * 16777216 - bLo = 16777216 * cNat := by
      have hdm := Nat.div_add_mod (aLo + 8 * 16777216 - bLo) 16777216
      omega
    refine ⟨by omega, by omega, by omega⟩
  let carry : UInt64 := UInt64.ofNat cNat
  have hCarryToNat : carry.toNat = cNat := UInt64.toNat_ofNat_of_lt' (by omega)
  have hCarryLt16 : carry < 16 := UInt64.lt_iff_toNat_lt.mpr (by rw [hCarryToNat]; exact hC.2.2)
  have hInLoMem : ∀ x ∈ inLo, x < LIMB_LO_BASE_U64 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    have hLt : v % Pq.LIMB24 < 16777216 := Nat.mod_lt v (by decide)
    exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat_of_lt' (by omega), hBaseLo]; exact hLt)
  have hOutLoMem : ∀ x ∈ outLo, x < LIMB_LO_BASE_U64 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    have hLt : v % Pq.LIMB24 < 16777216 := Nat.mod_lt v (by decide)
    exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat_of_lt' (by omega), hBaseLo]; exact hLt)
  have hInHiMem : ∀ y ∈ inHi, y < LIMB_HI_BASE_U64 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
    have hvB := hInB v hv
    have hLt : v / Pq.LIMB24 < 134217728 := by rw [hLimb24]; rw [hBound51] at hvB; omega
    exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat_of_lt' (by omega), hBaseHi]; exact hLt)
  have hOutHiMem : ∀ y ∈ outHi, y < LIMB_HI_BASE_U64 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
    have hvB := hOutB v hv
    have hLt : v / Pq.LIMB24 < 134217728 := by rw [hLimb24]; rw [hBound51] at hvB; omega
    exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat_of_lt' (by omega), hBaseHi]; exact hLt)
  have hInLoLen : inLo.length ≤ 8 := by simpa [inLo] using hInLen
  have hInHiLen : inHi.length ≤ 8 := by simpa [inHi] using hInLen
  have hOutLoLen : outLo.length ≤ 8 := by simpa [outLo] using hOutLen
  have hOutHiLen : outHi.length ≤ 8 := by simpa [outHi] using hOutLen
  have hLimbB := hBounds inLo inHi outLo outHi carry hInLoLen hInHiLen hOutLoLen hOutHiLen
    hCarryLt16 hInLoMem hOutLoMem hInHiMem hOutHiMem
  have hInLoMap : inLo.map UInt64.toNat = inVals.map (· % Pq.LIMB24) := by
    dsimp only [inLo]
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    have hLt : v % Pq.LIMB24 < 16777216 := Nat.mod_lt v (by decide)
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  have hOutLoMap : outLo.map UInt64.toNat = outVals.map (· % Pq.LIMB24) := by
    dsimp only [outLo]
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    have hLt : v % Pq.LIMB24 < 16777216 := Nat.mod_lt v (by decide)
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  have hInHiMap : inHi.map UInt64.toNat = inVals.map (· / Pq.LIMB24) := by
    dsimp only [inHi]
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    have hvB := hInB v hv
    exact UInt64.toNat_ofNat_of_lt' (by rw [hLimb24]; rw [hBound51] at hvB; omega)
  have hOutHiMap : outHi.map UInt64.toNat = outVals.map (· / Pq.LIMB24) := by
    dsimp only [outHi]
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    have hvB := hOutB v hv
    exact UInt64.toNat_ofNat_of_lt' (by rw [hLimb24]; rw [hBound51] at hvB; omega)
  have hInHiLe : aHi ≤ inVals.length * 134217728 := by
    have h := listSum_map_lt_of_bound (inVals.map (· / Pq.LIMB24)) 134217728 (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩
      have hvB := hInB v hv
      rw [hLimb24]; rw [hBound51] at hvB; omega)
    simpa [aHi, List.length_map] using h
  have hOutHiLe : bHi ≤ outVals.length * 134217728 := by
    have h := listSum_map_lt_of_bound (outVals.map (· / Pq.LIMB24)) 134217728 (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩
      have hvB := hOutB v hv
      rw [hLimb24]; rw [hBound51] at hvB; omega)
    simpa [bHi, List.length_map] using h
  have hInLoSum : (sumU64 inLo).toNat = aLo := by
    rw [sumU64_toNat_eq inLo (by rw [hInLoMap]; omega), hInLoMap]
  have hOutLoSum : (sumU64 outLo).toNat = bLo := by
    rw [sumU64_toNat_eq outLo (by rw [hOutLoMap]; omega), hOutLoMap]
  have hInHiSum : (sumU64 inHi).toNat = aHi := by
    rw [sumU64_toNat_eq inHi (by rw [hInHiMap]; omega), hInHiMap]
  have hOutHiSum : (sumU64 outHi).toNat = bHi := by
    rw [sumU64_toNat_eq outHi (by rw [hOutHiMap]; omega), hOutHiMap]
  have hCarryMul : (carry * LIMB_LO_BASE_U64).toNat = cNat * 16777216 := by
    rw [UInt64.toNat_mul, hCarryToNat, hBaseLo, Nat.mod_eq_of_lt (by omega)]
  have hLoU64Eq : sumU64 inLo + 8 * LIMB_LO_BASE_U64 = sumU64 outLo + carry * LIMB_LO_BASE_U64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_add, hInLoSum, hOutLoSum, h8MulLo, hCarryMul,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hC.1
  have hHiU64Eq : sumU64 inHi + carry = sumU64 outHi + 8 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_add, hInHiSum, hOutHiSum, hCarryToNat]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hC.2.1
  refine ⟨carry, hCarryLt16, ?_⟩
  unfold rustKoala51BitLimbCheck
  have hLen1 : (inLo.length != inHi.length) = false := by simp [inLo, inHi]
  have hLen2 : (outLo.length != outHi.length) = false := by simp [outLo, outHi]
  have hGt1 : decide (inLo.length > 8) = false := decide_eq_false (by omega)
  have hGt2 : decide (outLo.length > 8) = false := decide_eq_false (by omega)
  have hCarryDec : decide (carry < 16) = true := decide_eq_true hCarryLt16
  have hAllInLo : inLo.all (· < LIMB_LO_BASE_U64) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hInLoMem x hx))
  have hAllOutLo : outLo.all (· < LIMB_LO_BASE_U64) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hOutLoMem x hx))
  have hAllInHi : inHi.all (· < LIMB_HI_BASE_U64) = true :=
    List.all_eq_true.mpr (fun y hy => decide_eq_true (hInHiMem y hy))
  have hAllOutHi : outHi.all (· < LIMB_HI_BASE_U64) = true :=
    List.all_eq_true.mpr (fun y hy => decide_eq_true (hOutHiMem y hy))
  have hD1 : decide (sumU64 inLo + 8 * LIMB_LO_BASE_U64 < KOALA_P_U64) = true :=
    decide_eq_true hLimbB.2.1
  have hD2 : decide (sumU64 outLo + carry * LIMB_LO_BASE_U64 < KOALA_P_U64) = true :=
    decide_eq_true hLimbB.2.2.2.1
  have hD3 : decide (sumU64 inHi + carry < KOALA_P_U64) = true :=
    decide_eq_true hLimbB.2.2.2.2.2.1
  have hD4 : decide (sumU64 outHi + 8 < KOALA_P_U64) = true :=
    decide_eq_true hLimbB.2.2.2.2.2.2.2
  change (if (inLo.length != inHi.length || outLo.length != outHi.length) = true then false
    else if (decide (inLo.length > 8) || decide (outLo.length > 8)) = true then false
    else if (!decide (carry < 16)) = true then false
    else if (!inLo.all (· < LIMB_LO_BASE_U64) || !outLo.all (· < LIMB_LO_BASE_U64)) = true then false
    else if (!inHi.all (· < LIMB_HI_BASE_U64) || !outHi.all (· < LIMB_HI_BASE_U64)) = true then false
    else decide (sumU64 inLo + 8 * LIMB_LO_BASE_U64 < KOALA_P_U64) &&
         decide (sumU64 outLo + carry * LIMB_LO_BASE_U64 < KOALA_P_U64) &&
         decide (sumU64 inHi + carry < KOALA_P_U64) &&
         decide (sumU64 outHi + 8 < KOALA_P_U64) &&
         ((sumU64 inLo + 8 * LIMB_LO_BASE_U64) % KOALA_P_U64 ==
          (sumU64 outLo + carry * LIMB_LO_BASE_U64) % KOALA_P_U64) &&
         ((sumU64 inHi + carry) % KOALA_P_U64 == (sumU64 outHi + 8) % KOALA_P_U64)) = true
  rw [hLen1, hLen2, hGt1, hGt2, hCarryDec, hAllInLo, hAllOutLo, hAllInHi, hAllOutHi,
      hD1, hD2, hD3, hD4, hLoU64Eq, hHiU64Eq]
  simp

/-! ### 8. KoalaBear `Fp` Conditional Swap Refinement (`rustMerkleCondSwapFp`) -/

/--
  Concrete mirror of `ark_shield_verified_core::merkle_cond_swap_fp`:
  validates `cur < KOALA_P`, `sib < KOALA_P`, `isRight ≤ 1`, and computes the exact
  KoalaBear field conditional swap `(left, right)`.
-/
def rustMerkleCondSwapFp (cur sib isRight : UInt64) : Except String (UInt64 × UInt64) :=
  if !(cur < KOALA_P_U64) || !(sib < KOALA_P_U64) then
    .error "merkle cond swap input exceeds KOALA_P"
  else if !(isRight ≤ 1) then
    .error "merkle cond swap direction bit must be 0 or 1"
  else
    let left := (cur + isRight * (sib + KOALA_P_U64 - cur)) % KOALA_P_U64
    let right := (cur + sib + KOALA_P_U64 - left) % KOALA_P_U64
    .ok (left, right)

/--
  **Refinement Theorem 6 (`rustMerkleCondSwapFp` -> Exact Swap & `Pq.merkle_cond_swap_sound`):**
  Whenever `rustMerkleCondSwapFp cur sib isRight = .ok (left, right)`:
    1. `left < KOALA_P_U64` and `right < KOALA_P_U64`,
    2. `isRight = 0 → left = cur ∧ right = sib`,
    3. `isRight = 1 → left = sib ∧ right = cur`,
    4. for byte inputs `< 256`, directly invokes `Pq.merkle_cond_swap_sound` to guarantee
       `left.toNat < 256 ∧ right.toNat < 256`.
-/
theorem rust_merkle_cond_swap_refines_exact
    (cur sib isRight left right : UInt64)
    (hOk : rustMerkleCondSwapFp cur sib isRight = .ok (left, right)) :
    left < KOALA_P_U64 ∧ right < KOALA_P_U64 ∧
    (isRight = 0 → left = cur ∧ right = sib) ∧
    (isRight = 1 → left = sib ∧ right = cur) ∧
    (cur.toNat < 256 → sib.toNat < 256 → left.toNat < 256 ∧ right.toNat < 256) := by
  unfold rustMerkleCondSwapFp at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i hInBound hDirBound
  have hPair := Except.ok.inj hOk
  have hLeftDef : left = (cur + isRight * (sib + KOALA_P_U64 - cur)) % KOALA_P_U64 :=
    (Prod.mk.inj hPair).1.symm
  have hRightDef : right = (cur + sib + KOALA_P_U64 - left) % KOALA_P_U64 := by
    rw [hLeftDef]
    exact (Prod.mk.inj hPair).2.symm
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hInBound
  have hCurLt : cur < KOALA_P_U64 := by simpa using hInBound.1
  have hSibLt : sib < KOALA_P_U64 := by simpa using hInBound.2
  have hDirLe : isRight ≤ 1 := by
    by_cases hd : isRight ≤ 1
    · exact hd
    · exact absurd (by simp [hd]) hDirBound
  have hCurNat : cur.toNat < KOALA_P_U64.toNat := UInt64.lt_iff_toNat_lt.mp hCurLt
  have hSibNat : sib.toNat < KOALA_P_U64.toNat := UInt64.lt_iff_toNat_lt.mp hSibLt
  have hDirNat : isRight.toNat ≤ 1 := UInt64.le_iff_toNat_le.mp hDirLe
  have hKoalaP : KOALA_P_U64.toNat = 2130706433 := rfl
  have hKoalaEqPq : KOALA_P_U64.toNat = Pq.KOALA_P := rfl
  have hDirCases : isRight = 0 ∨ isRight = 1 := by
    have h01 : isRight.toNat = 0 ∨ isRight.toNat = 1 := by omega
    rcases h01 with h0 | h1
    · exact Or.inl (UInt64.toNat_inj.mp h0)
    · exact Or.inr (UInt64.toNat_inj.mp h1)
  have hSwap0 : isRight = 0 → left = cur ∧ right = sib := by
    intro hZero
    have hLeft : left = cur := by
      rw [hLeftDef, hZero]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mul]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
      have hLt64 : cur.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hLt64, Nat.mod_eq_of_lt hCurNat]
    have hRight : right = sib := by
      rw [hRightDef, hLeft]
      apply UInt64.toNat_inj.mp
      have hCS : (cur + sib).toNat = cur.toNat + sib.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : cur.toNat + sib.toNat < 2 ^ 64)]
      have hCSP : (cur + sib + KOALA_P_U64).toNat = cur.toNat + sib.toNat + KOALA_P_U64.toNat := by
        rw [UInt64.toNat_add, hCS,
            Nat.mod_eq_of_lt (by omega : cur.toNat + sib.toNat + KOALA_P_U64.toNat < 2 ^ 64)]
      have hGe : cur ≤ cur + sib + KOALA_P_U64 := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hGe, hCSP]
      have hSimp : cur.toNat + sib.toNat + KOALA_P_U64.toNat - cur.toNat =
          sib.toNat + KOALA_P_U64.toNat := by omega
      rw [hSimp, Nat.add_mod_right, Nat.mod_eq_of_lt hSibNat]
    exact ⟨hLeft, hRight⟩
  have hSwap1 : isRight = 1 → left = sib ∧ right = cur := by
    intro hOne
    have hLeft : left = sib := by
      rw [hLeftDef, hOne]
      apply UInt64.toNat_inj.mp
      have hSP : (sib + KOALA_P_U64).toNat = sib.toNat + KOALA_P_U64.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : sib.toNat + KOALA_P_U64.toNat < 2 ^ 64)]
      have hGe : cur ≤ sib + KOALA_P_U64 := UInt64.le_iff_toNat_le.mpr (by omega)
      have hSub : (sib + KOALA_P_U64 - cur).toNat = sib.toNat + KOALA_P_U64.toNat - cur.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ hGe, hSP]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hMul : (1 * (sib + KOALA_P_U64 - cur)).toNat = sib.toNat + KOALA_P_U64.toNat - cur.toNat := by
        rw [UInt64.toNat_mul, h1, hSub, Nat.one_mul,
            Nat.mod_eq_of_lt (by omega : sib.toNat + KOALA_P_U64.toNat - cur.toNat < 2 ^ 64)]
      rw [UInt64.toNat_mod, UInt64.toNat_add, hMul]
      have hSimp : cur.toNat + (sib.toNat + KOALA_P_U64.toNat - cur.toNat) =
          sib.toNat + KOALA_P_U64.toNat := by omega
      rw [hSimp, Nat.mod_eq_of_lt (by omega : sib.toNat + KOALA_P_U64.toNat < 2 ^ 64),
          Nat.add_mod_right, Nat.mod_eq_of_lt hSibNat]
    have hRight : right = cur := by
      rw [hRightDef, hLeft]
      apply UInt64.toNat_inj.mp
      have hCS : (cur + sib).toNat = cur.toNat + sib.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : cur.toNat + sib.toNat < 2 ^ 64)]
      have hCSP : (cur + sib + KOALA_P_U64).toNat = cur.toNat + sib.toNat + KOALA_P_U64.toNat := by
        rw [UInt64.toNat_add, hCS,
            Nat.mod_eq_of_lt (by omega : cur.toNat + sib.toNat + KOALA_P_U64.toNat < 2 ^ 64)]
      have hGe : sib ≤ cur + sib + KOALA_P_U64 := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hGe, hCSP]
      have hSimp : cur.toNat + sib.toNat + KOALA_P_U64.toNat - sib.toNat =
          cur.toNat + KOALA_P_U64.toNat := by omega
      rw [hSimp, Nat.add_mod_right, Nat.mod_eq_of_lt hCurNat]
    exact ⟨hLeft, hRight⟩
  have hLP : left < KOALA_P_U64 := by
    rcases hDirCases with h0 | h1
    · rw [(hSwap0 h0).1]; exact hCurLt
    · rw [(hSwap1 h1).1]; exact hSibLt
  have hRP : right < KOALA_P_U64 := by
    rcases hDirCases with h0 | h1
    · rw [(hSwap0 h0).2]; exact hSibLt
    · rw [(hSwap1 h1).2]; exact hCurLt
  refine ⟨hLP, hRP, hSwap0, hSwap1, ?_⟩
  intro hCurByte hSibByte
  have hBoolNat : isRight.toNat = 0 ∨ isRight.toNat = 1 := by omega
  have hLPNat : left.toNat < Pq.KOALA_P := hKoalaEqPq ▸ UInt64.lt_iff_toNat_lt.mp hLP
  have hRPNat : right.toNat < Pq.KOALA_P := hKoalaEqPq ▸ UInt64.lt_iff_toNat_lt.mp hRP
  have hEq1 : (left.toNat + isRight.toNat * cur.toNat) % Pq.KOALA_P =
      (cur.toNat + isRight.toNat * sib.toNat) % Pq.KOALA_P := by
    rcases hDirCases with h0 | h1
    · rw [(hSwap0 h0).1, h0]
      simp
    · rw [(hSwap1 h1).1, h1]
      have h1n : (1 : UInt64).toNat = 1 := rfl
      rw [h1n, Nat.one_mul, Nat.one_mul, Nat.add_comm]
  have hEq2 : (left.toNat + right.toNat) % Pq.KOALA_P = (cur.toNat + sib.toNat) % Pq.KOALA_P := by
    rcases hDirCases with h0 | h1
    · have ⟨hl, hr⟩ := hSwap0 h0
      rw [hl, hr]
    · have ⟨hl, hr⟩ := hSwap1 h1
      rw [hl, hr, Nat.add_comm]
  have hSound := Pq.merkle_cond_swap_sound
    isRight.toNat cur.toNat sib.toNat left.toNat right.toNat
    hBoolNat hCurByte hSibByte hLPNat hRPNat hEq1 hEq2
  exact ⟨hSound.2.2.1, hSound.2.2.2⟩

/-! ### 9. Canonical Wire Header (`BSHW`, `BSPQ`) & Checked Vector Length (`rustCheckedVecLen`) -/

/-- Validate canonical `BSHW` v1 framing header (`"BSHW" || 0x01`) and `MAX_WIRE_BYTES` ceiling. -/
def rustCheckBshwHeader (bytes : List UInt8) : Except String Nat :=
  if bytes.length > MAX_WIRE_BYTES_U64.toNat then
    .error "wire payload exceeds MAX_WIRE_BYTES"
  else
    match bytes with
    | b0 :: b1 :: b2 :: b3 :: ver :: _ =>
      if b0 == 0x42 && b1 == 0x53 && b2 == 0x48 && b3 == 0x57 && ver == 0x01 then
        .ok 5
      else
        .error "invalid BSHW header magic or version"
    | _ => .error "wire payload too short for BSHW header"

/-- Validate canonical `BSPQ` v1 PQ WHIR-STARK header (`"BSPQ" || 0x01 || profile || depth || body(>=1B)`). -/
def rustCheckBspqHeader (bytes : List UInt8) : Except String (UInt8 × UInt8) :=
  if bytes.length > MAX_WIRE_BYTES_U64.toNat then
    .error "PQ proof payload exceeds MAX_WIRE_BYTES"
  else
    match bytes with
    | b0 :: b1 :: b2 :: b3 :: ver :: prof :: depth :: _ :: _ =>
      if b0 == 0x42 && b1 == 0x53 && b2 == 0x50 && b3 == 0x51 && ver == 0x01 then
        if 1 ≤ prof && prof ≤ 3 then
          if 1 ≤ depth && depth ≤ 16 then
            .ok (prof, depth)
          else
            .error "BSPQ merkle depth out of range (1..=16)"
        else
          .error "BSPQ unknown security profile (expected 1..=3)"
      else
        .error "invalid BSPQ header magic or version"
    | _ => .error "PQ proof payload too short for BSPQ header"

/-- Overflow-checked wire vector length guard enforcing `count ≤ 4096`, `elemMinBytes > 0`, and `count * elemMinBytes ≤ remaining`. -/
def rustCheckedVecLen (count : UInt32) (elemMinBytes remaining : UInt64) : Except String Nat :=
  if count > MAX_WIRE_VEC_LEN_U32 then
    .error "wire vector length exceeds MAX_WIRE_VEC_LEN"
  else if elemMinBytes == 0 then
    .error "wire vector element minimum size must be positive"
  else
    match checkedMulU64 count.toUInt64 elemMinBytes with
    | none => .error "wire vector byte size overflow"
    | some needed =>
      if needed > remaining then
        .error "truncated wire vector (exceeds remaining bytes)"
      else
        .ok count.toNat

/--
  **Refinement Theorem 7 (Wire Header & Overflow-Checked Vector Length Bounds Safety):**
  `rustCheckBshwHeader`, `rustCheckBspqHeader`, and `rustCheckedVecLen` accept ONLY valid
  magic, version, security profile (`1..=3`), Merkle depth (`1..=16`), and length bounds,
  and guarantee `count.toNat * elemMinBytes.toNat ≤ remaining.toNat` with ZERO `UInt64` overflow.
-/
theorem rust_wire_header_bounds_safe :
    (∀ (bytes : List UInt8) (off : Nat),
      rustCheckBshwHeader bytes = .ok off →
      off = 5 ∧ 5 ≤ bytes.length ∧ bytes.length ≤ MAX_WIRE_BYTES_U64.toNat ∧
      bytes.take 5 = [0x42, 0x53, 0x48, 0x57, 0x01]) ∧
    (∀ (bytes : List UInt8) (prof depth : UInt8),
      rustCheckBspqHeader bytes = .ok (prof, depth) →
      8 ≤ bytes.length ∧ bytes.length ≤ MAX_WIRE_BYTES_U64.toNat ∧
      bytes.take 5 = [0x42, 0x53, 0x50, 0x51, 0x01] ∧
      (1 ≤ prof.toNat ∧ prof.toNat ≤ 3) ∧
      (1 ≤ depth.toNat ∧ depth.toNat ≤ 16)) ∧
    (∀ (count : UInt32) (elemMinBytes remaining : UInt64) (n : Nat),
      rustCheckedVecLen count elemMinBytes remaining = .ok n →
      n = count.toNat ∧
      count ≤ MAX_WIRE_VEC_LEN_U32 ∧
      0 < elemMinBytes.toNat ∧
      count.toNat * elemMinBytes.toNat < UInt64.size ∧
      count.toNat * elemMinBytes.toNat ≤ remaining.toNat) := by
  refine ⟨?_, ?_, ?_⟩
  · intro bytes off hOk
    unfold rustCheckBshwHeader at hOk
    split at hOk
    · cases hOk
    · rename_i hLenNotGt
      have hLenLe : bytes.length ≤ MAX_WIRE_BYTES_U64.toNat := Nat.le_of_not_lt hLenNotGt
      match bytes with
      | b0 :: b1 :: b2 :: b3 :: ver :: rest =>
        dsimp only at hOk
        split at hOk
        · rename_i hHdr
          cases hOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
          rcases hHdr with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          refine ⟨rfl, by simp, hLenLe, rfl⟩
        · cases hOk
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
        cases hOk
  · intro bytes prof depth hOk
    unfold rustCheckBspqHeader at hOk
    split at hOk
    · cases hOk
    · rename_i hLenNotGt
      have hLenLe : bytes.length ≤ MAX_WIRE_BYTES_U64.toNat := Nat.le_of_not_lt hLenNotGt
      match bytes with
      | b0 :: b1 :: b2 :: b3 :: ver :: p :: d :: _ :: rest =>
        dsimp only at hOk
        split at hOk
        · rename_i hHdr
          split at hOk
          · rename_i hProf
            split at hOk
            · rename_i hDepth
              cases hOk
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdr hProf hDepth
              rcases hHdr with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              have hp1 : 1 ≤ prof.toNat := UInt8.le_iff_toNat_le.mp hProf.1
              have hp3 : prof.toNat ≤ 3 := UInt8.le_iff_toNat_le.mp hProf.2
              have hd1 : 1 ≤ depth.toNat := UInt8.le_iff_toNat_le.mp hDepth.1
              have hd16 : depth.toNat ≤ 16 := UInt8.le_iff_toNat_le.mp hDepth.2
              refine ⟨by simp, hLenLe, rfl, ⟨hp1, hp3⟩, ⟨hd1, hd16⟩⟩
            · cases hOk
          · cases hOk
        · cases hOk
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
        cases hOk
  · intro count elemMinBytes remaining n hOk
    unfold rustCheckedVecLen at hOk
    split at hOk
    · cases hOk
    · rename_i hNotGt
      split at hOk
      · cases hOk
      · rename_i hElemNz
        have hElemPos : 0 < elemMinBytes.toNat := by
          have hNe : elemMinBytes ≠ 0 := by simpa [beq_iff_eq] using hElemNz
          have hToNatNe : elemMinBytes.toNat ≠ 0 := fun hz => hNe (UInt64.toNat_inj.mp hz)
          omega
        have hCntLe : count ≤ MAX_WIRE_VEC_LEN_U32 := by
          exact UInt32.le_iff_toNat_le.mpr (Nat.le_of_not_lt (by
            intro hLt
            exact hNotGt (UInt32.lt_iff_toNat_lt.mpr hLt)))
        cases hMul : checkedMulU64 count.toUInt64 elemMinBytes with
        | none =>
          rw [hMul] at hOk
          cases hOk
        | some needed =>
          rw [hMul] at hOk
          dsimp only at hOk
          split at hOk
          · cases hOk
          · rename_i hNotRemGt
            cases hOk
            unfold checkedMulU64 at hMul
            split at hMul
            · rename_i hNoOvf
              have hNeededEq : needed = UInt64.ofNat (count.toUInt64.toNat * elemMinBytes.toNat) :=
                (Option.some.inj hMul).symm
              have hToU64 : count.toUInt64.toNat = count.toNat := UInt32.toNat_toUInt64 count
              rw [hToU64] at hNoOvf
              have hProdNat : needed.toNat = count.toNat * elemMinBytes.toNat := by
                rw [hNeededEq, hToU64, UInt64.toNat_ofNat_of_lt' hNoOvf]
              have hNeedLe : count.toNat * elemMinBytes.toNat ≤ remaining.toNat := by
                have hLeU64 : needed ≤ remaining :=
                  UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hLt =>
                    hNotRemGt (UInt64.lt_iff_toNat_lt.mpr hLt)))
                have hLeNat := UInt64.le_iff_toNat_le.mp hLeU64
                omega
              exact ⟨rfl, hCntLe, hElemPos, hNoOvf, hNeedLe⟩
            · cases hMul

end ArkPrivacy.RustRefinement
