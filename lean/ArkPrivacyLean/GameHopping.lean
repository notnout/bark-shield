/-
  ArkPrivacyLean.GameHopping
  ==========================
  Exact finite discrete probability, game-hopping framework, and constructive
  ElGamal IND-CPA ≤ DDH computational security reduction over any prime-order
  cyclic group `[PrimeOrder q]` and `[PrimeGroup G q]`.

  What IS formally proved here (pure Lean 4, zero Mathlib, zero `sorry`, zero `native_decide`):
    1. Exact finite-list counting (`countTrue`) and exact scaled distinguishing
       advantage (`advNum`), with triangle inequality (`advNum_triangle`) and exact
       bijection invariance over `List.finRange q` (`countTrue_bijection`).
    2. Explicit finite DDH sample space `Fin q × Fin q × Fin q` and IND-CPA sample
       space `Bool × Fin q × Fin q`, explicit ElGamal encryption (`elgamalEncrypt`),
       explicit DDH real/random games, IND-CPA game, and constructive DDH reduction
       adversary `ddhReduction`.
    3. Exact game-hop equalities & reduction theorem:
       - `indcpa_real_eq_ddh_real`: exact equality between IND-CPA win count and
         the DDH-real game count of `ddhReduction` (per challenge bit and summed
         over `bit ∈ {false, true}`).
       - `elgamal_otp_mask_uniform`: in the DDH-random game, shifting `c ↦ c + (d1 - d0)`
         via `countTrue_bijection` proves identical output distributions for `m0` and `m1`,
         so the combined random-game win count over `bit ∈ {false, true}` equals
         EXACTLY `q ^ 3` (half of the `2 * q ^ 3` space, zero advantage).
       - `elgamal_indcpa_le_ddh`: exact concrete IND-CPA ≤ DDH reduction bound
         (both exact randomized-bit equality and deterministic-bit `≤ 2 * max` bound).
-/

import ArkPrivacyLean.Group

namespace ArkPrivacy.Games

open PrimeGroup

/-! ### 1. Exact Discrete Probability & Game-Hopping Framework -/

/-- Exact count of sample points in `space` satisfying Boolean event `ev`. -/
def countTrue {α : Type} (space : List α) (ev : α → Bool) : Nat :=
  (space.filter ev).length

/--
  Exact scaled distinguishing advantage numerator between two Boolean games `g0`, `g1`
  over a finite sample space `space`:
    `advNum space g0 g1 = |countTrue space g0 - countTrue space g1|`.
  Dividing by `space.length` (when `space.length > 0`) recovers `|Pr[g0 = 1] - Pr[g1 = 1]|`.
-/
def advNum {α : Type} (space : List α) (g0 g1 : α → Bool) : Nat :=
  Int.natAbs ((countTrue space g0 : Int) - (countTrue space g1 : Int))

theorem countTrue_nil {α : Type} (ev : α → Bool) :
    countTrue [] ev = 0 := rfl

theorem countTrue_cons {α : Type} (a : α) (xs : List α) (ev : α → Bool) :
    countTrue (a :: xs) ev = (if ev a then 1 else 0) + countTrue xs ev := by
  unfold countTrue
  cases h : ev a <;> simp [h, Nat.add_comm]

theorem countTrue_append {α : Type} (xs ys : List α) (ev : α → Bool) :
    countTrue (xs ++ ys) ev = countTrue xs ev + countTrue ys ev := by
  unfold countTrue
  rw [List.filter_append, List.length_append]

theorem countTrue_le_length {α : Type} (space : List α) (ev : α → Bool) :
    countTrue space ev ≤ space.length := by
  unfold countTrue
  exact List.length_filter_le ev space

theorem countTrue_congr {α : Type} (space : List α) (ev1 ev2 : α → Bool)
    (h : ∀ x ∈ space, ev1 x = ev2 x) :
    countTrue space ev1 = countTrue space ev2 := by
  induction space with
  | nil => rfl
  | cons a t ih =>
    rw [countTrue_cons, countTrue_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem countTrue_const_true {α : Type} (space : List α) :
    countTrue space (fun _ => true) = space.length := by
  induction space with
  | nil => rfl
  | cons a t ih =>
    rw [countTrue_cons, ih]
    simp [Nat.add_comm]

theorem countTrue_const_false {α : Type} (space : List α) :
    countTrue space (fun _ => false) = 0 := by
  induction space with
  | nil => rfl
  | cons a t ih =>
    rw [countTrue_cons, ih]
    simp

theorem countTrue_const {α : Type} (space : List α) (b : Bool) :
    countTrue space (fun _ => b) = if b then space.length else 0 := by
  cases b
  · exact countTrue_const_false space
  · exact countTrue_const_true space

theorem countTrue_not {α : Type} (space : List α) (ev : α → Bool) :
    countTrue space (fun x => !ev x) + countTrue space ev = space.length := by
  induction space with
  | nil => rfl
  | cons a t ih =>
    rw [countTrue_cons, countTrue_cons, List.length_cons]
    cases ev a <;> simp <;> omega

theorem countTrue_map {α β : Type} (xs : List α) (f : α → β) (ev : β → Bool) :
    countTrue (xs.map f) ev = countTrue xs (ev ∘ f) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, countTrue_cons, Function.comp_apply]
    rw [ih]

/-- Cartesian product of two finite sample lists. -/
def prodSpace {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

theorem prodSpace_length {α β : Type} (xs : List α) (ys : List β) :
    (prodSpace xs ys).length = xs.length * ys.length := by
  unfold prodSpace
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    rw [Nat.succ_mul, Nat.add_comm]

theorem countTrue_prodSpace {α β : Type} (xs : List α) (ys : List β) (ev : α × β → Bool) :
    countTrue (prodSpace xs ys) ev = (xs.map (fun a => countTrue ys (fun b => ev (a, b)))).sum := by
  unfold prodSpace
  induction xs with
  | nil => simp [countTrue]
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [countTrue_append, countTrue_map, ih]
    rfl

theorem sum_map_const {α : Type} (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm]

theorem sum_map_mul_left {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem advNum_self {α : Type} (S : List α) (g : α → Bool) :
    advNum S g g = 0 := by
  unfold advNum
  omega

theorem advNum_symm {α : Type} (S : List α) (g0 g1 : α → Bool) :
    advNum S g0 g1 = advNum S g1 g0 := by
  unfold advNum
  omega

/--
  **Theorem 1 (Game-Hopping Triangle Inequality):**
  For any finite sample space `S` and three games `g0, g1, g2`,
    `advNum S g0 g2 ≤ advNum S g0 g1 + advNum S g1 g2`.
-/
theorem advNum_triangle {α : Type} (S : List α) (g0 g1 g2 : α → Bool) :
    advNum S g0 g2 ≤ advNum S g0 g1 + advNum S g1 g2 := by
  unfold advNum
  omega

/-! ### 2. Exact Bijection Invariance on `List.finRange q` -/

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have haNotIn : a ∉ t := (List.nodup_cons.mp hnd).1
    have htNd : t.Nodup := (List.nodup_cons.mp hnd).2
    have haIn : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsubErase : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun hEq => haNotIn (hEq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hRec : t.length ≤ (l2.erase a).length := ih htNd hsubErase
    have hEraseLen : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem haIn
    have hPos : 0 < l2.length := List.length_pos_of_mem haIn
    simp only [List.length_cons]
    omega

private theorem countTrue_finRange_le_of_inj {q : Nat} (f : Fin q → Fin q)
    (hinj : ∀ x y : Fin q, f x = f y → x = y) (ev : Fin q → Bool) :
    countTrue (List.finRange q) (ev ∘ f) ≤ countTrue (List.finRange q) ev := by
  unfold countTrue
  let l1 := ((List.finRange q).filter (ev ∘ f)).map f
  let l2 := (List.finRange q).filter ev
  have hndFin : (List.finRange q).Nodup := List.nodup_finRange q
  have hndFilt : ((List.finRange q).filter (ev ∘ f)).Nodup := hndFin.filter _
  have hndL1 : l1.Nodup :=
    List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) hndFilt
  have hsub : ∀ y ∈ l1, y ∈ l2 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hxEv : ev (f x) = true := (List.mem_filter.mp hx).2
    exact List.mem_filter.mpr ⟨List.mem_finRange (f x), hxEv⟩
  have hLen : l1.length ≤ l2.length := nodup_length_le_of_subset hndL1 hsub
  simpa [l1, l2] using hLen

/--
  **Theorem 2 (Exact Bijection Invariance over `List.finRange q`):**
  If `f : Fin q → Fin q` has a two-sided inverse `g : Fin q → Fin q`, then composing
  any Boolean event `ev` with `f` preserves its exact count over `List.finRange q`.
-/
theorem countTrue_bijection {q : Nat} (f g : Fin q → Fin q)
    (hfg : ∀ x : Fin q, g (f x) = x)
    (hgf : ∀ y : Fin q, f (g y) = y)
    (ev : Fin q → Bool) :
    countTrue (List.finRange q) (ev ∘ f) = countTrue (List.finRange q) ev := by
  have hfInj : ∀ x y : Fin q, f x = f y → x = y := by
    intro x y h
    have h1 := congrArg g h
    rwa [hfg x, hfg y] at h1
  have hgInj : ∀ x y : Fin q, g x = g y → x = y := by
    intro x y h
    have h1 := congrArg f h
    rwa [hgf x, hgf y] at h1
  have hLe1 : countTrue (List.finRange q) (ev ∘ f) ≤ countTrue (List.finRange q) ev :=
    countTrue_finRange_le_of_inj f hfInj ev
  have hLe2 : countTrue (List.finRange q) ((ev ∘ f) ∘ g) ≤ countTrue (List.finRange q) (ev ∘ f) :=
    countTrue_finRange_le_of_inj g hgInj (ev ∘ f)
  have hEq : countTrue (List.finRange q) ((ev ∘ f) ∘ g) = countTrue (List.finRange q) ev := by
    apply countTrue_congr
    intro y _
    simp only [Function.comp_apply, hgf y]
  rw [hEq] at hLe2
  exact Nat.le_antisymm hLe1 hLe2

/-! ### 3. ElGamal IND-CPA ≤ DDH Exact Concrete Reduction -/

/-- Exact canonical bijection from `Fin q` to `Scalar q`. -/
def finToScalar {q : Nat} (x : Fin q) : Scalar q :=
  ⟨x.val, x.isLt⟩

/-- Exact canonical bijection from `Scalar q` to `Fin q`. -/
def scalarToFin {q : Nat} (x : Scalar q) : Fin q :=
  ⟨x.val, x.isLt⟩

theorem finToScalar_scalarToFin {q : Nat} (x : Scalar q) :
    finToScalar (scalarToFin x) = x := by
  cases x; rfl

theorem scalarToFin_finToScalar {q : Nat} (x : Fin q) :
    scalarToFin (finToScalar x) = x := by
  cases x; rfl

/-- Additive shift permutation `c ↦ c + delta` on `Fin q`. -/
def shiftFin {q : Nat} [ValidGroupOrder q] (delta : Scalar q) (c : Fin q) : Fin q :=
  scalarToFin (finToScalar c + delta)

theorem shiftFin_left_inv {q : Nat} [ValidGroupOrder q] (delta : Scalar q) (c : Fin q) :
    shiftFin (-delta) (shiftFin delta c) = c := by
  unfold shiftFin
  rw [finToScalar_scalarToFin, Scalar.add_assoc, Scalar.add_right_neg, Scalar.add_zero,
      scalarToFin_finToScalar]

theorem shiftFin_right_inv {q : Nat} [ValidGroupOrder q] (delta : Scalar q) (c : Fin q) :
    shiftFin delta (shiftFin (-delta) c) = c := by
  unfold shiftFin
  rw [finToScalar_scalarToFin, Scalar.add_assoc, Scalar.add_left_neg, Scalar.add_zero,
      scalarToFin_finToScalar]

/-- Finite sample space `Fin q × Fin q` for `(a, b)`. -/
def abSpace (q : Nat) : List (Fin q × Fin q) :=
  prodSpace (List.finRange q) (List.finRange q)

/-- Finite DDH sample space `Fin q × Fin q × Fin q` for `(a, b, c)`, of size `q ^ 3`. -/
def ddhSpace (q : Nat) : List (Fin q × Fin q × Fin q) :=
  prodSpace (List.finRange q) (prodSpace (List.finRange q) (List.finRange q))

/-- Finite IND-CPA sample space `Bool × Fin q × Fin q` for `(bit, a, b)`, of size `2 * q ^ 2`. -/
def indcpaSpace (q : Nat) : List (Bool × Fin q × Fin q) :=
  prodSpace [false, true] (abSpace q)

/-- Finite randomized-bit DDH sample space `Bool × (Fin q × Fin q × Fin q)`, of size `2 * q ^ 3`. -/
def ddhBitSpace (q : Nat) : List (Bool × (Fin q × Fin q × Fin q)) :=
  prodSpace [false, true] (ddhSpace q)

theorem abSpace_length (q : Nat) : (abSpace q).length = q * q := by
  unfold abSpace
  rw [prodSpace_length, List.length_finRange]

theorem ddhSpace_length (q : Nat) : (ddhSpace q).length = q ^ 3 := by
  unfold ddhSpace
  rw [prodSpace_length, prodSpace_length, List.length_finRange]
  simp [Nat.pow_succ, Nat.mul_comm]

theorem indcpaSpace_length (q : Nat) : (indcpaSpace q).length = 2 * (q * q) := by
  unfold indcpaSpace
  rw [prodSpace_length, abSpace_length]
  rfl

theorem ddhBitSpace_length (q : Nat) : (ddhBitSpace q).length = 2 * q ^ 3 := by
  unfold ddhBitSpace
  rw [prodSpace_length, ddhSpace_length]
  rfl

section ElGamalDDH

variable {q : Nat} [PrimeOrder q] {G : Type} [PrimeGroup G q]

/-- ElGamal encryption of group element `m` under public key `pk` with randomness `b`. -/
def elgamalEncrypt (pk m : G) (b : Scalar q) : G × G :=
  (smul b gen, add m (smul b pk))

/-- DDH real-tuple event `(aG, bG, (a*b)G)` for a distinguisher `D : G × G × G → Bool`. -/
def ddhRealGame (D : G × G × G → Bool) (sample : Fin q × Fin q × Fin q) : Bool :=
  let a := finToScalar sample.1
  let b := finToScalar sample.2.1
  D (smul a gen, smul b gen, smul (a * b) gen)

/-- DDH random-tuple event `(aG, bG, cG)` for a distinguisher `D : G × G × G → Bool`. -/
def ddhRandGame (D : G × G × G → Bool) (sample : Fin q × Fin q × Fin q) : Bool :=
  let a := finToScalar sample.1
  let b := finToScalar sample.2.1
  let c := finToScalar sample.2.2
  D (smul a gen, smul b gen, smul c gen)

/-- Exact scaled DDH advantage numerator of distinguisher `D` over `ddhSpace q` (size `q ^ 3`). -/
def ddhAdv (D : G × G × G → Bool) : Nat :=
  advNum (ddhSpace q) (ddhRealGame D) (ddhRandGame D)

/-- IND-CPA game on `Bool × Fin q × Fin q`: adversary `A pk ct` guesses challenge bit `bit`. -/
def indcpaGame (A : G → G × G → Bool) (m0 m1 : G) (sample : Bool × Fin q × Fin q) : Bool :=
  let bit := sample.1
  let a := finToScalar sample.2.1
  let b := finToScalar sample.2.2
  let pk : G := smul a gen
  let m : G := if bit then m1 else m0
  A pk (elgamalEncrypt pk m b) == bit

/--
  Exact scaled IND-CPA advantage numerator over `indcpaSpace q` (size `2 * q ^ 2`):
    `indcpaAdv A m0 m1 = |countTrue (indcpaSpace q) (indcpaGame A m0 m1) - q ^ 2|`.
  Dividing by `2 * q ^ 2` gives `|Pr[IND-CPA(A) = 1] - 1/2|`.
-/
def indcpaAdv (A : G → G × G → Bool) (m0 m1 : G) : Nat :=
  Int.natAbs ((countTrue (indcpaSpace q) (indcpaGame A m0 m1) : Int) - ((q * q : Nat) : Int))

/--
  Explicit constructive DDH reduction adversary `ddhReduction A m0 m1 bit`:
  embeds a DDH challenge `(X, Y, Z)` into an ElGamal ciphertext `(Y, m_bit + Z)` under
  public key `X`, runs `A`, and outputs `true` iff `A`'s guess equals `bit`.
-/
def ddhReduction (A : G → G × G → Bool) (m0 m1 : G) (bit : Bool) (t : G × G × G) : Bool :=
  let (X, Y, Z) := t
  A X (Y, add (if bit then m1 else m0) Z) == bit

/-- Randomized-bit DDH real game over `ddhBitSpace q` (size `2 * q ^ 3`). -/
def ddhBitRealGame (A : G → G × G → Bool) (m0 m1 : G)
    (s : Bool × (Fin q × Fin q × Fin q)) : Bool :=
  ddhRealGame (ddhReduction A m0 m1 s.1) s.2

/-- Randomized-bit DDH random game over `ddhBitSpace q` (size `2 * q ^ 3`). -/
def ddhBitRandGame (A : G → G × G → Bool) (m0 m1 : G)
    (s : Bool × (Fin q × Fin q × Fin q)) : Bool :=
  ddhRandGame (ddhReduction A m0 m1 s.1) s.2

/-- Exact scaled DDH advantage of the randomized-bit reduction over `ddhBitSpace q` (size `2 * q ^ 3`). -/
def ddhBitAdv (A : G → G × G → Bool) (m0 m1 : G) : Nat :=
  advNum (ddhBitSpace q) (ddhBitRealGame A m0 m1) (ddhBitRandGame A m0 m1)

theorem countTrue_eq_sum_ite {α : Type} (xs : List α) (ev : α → Bool) :
    countTrue xs ev = (xs.map (fun x => if ev x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [countTrue_cons, List.map_cons, List.sum_cons, ih]

/-- Single-bit IND-CPA win count matches the DDH-real count of `ddhReduction` scaled by `q`. -/
theorem indcpa_real_bit_eq_ddh_real
    (A : G → G × G → Bool) (m0 m1 : G) (bit : Bool) :
    countTrue (ddhSpace q) (ddhRealGame (ddhReduction A m0 m1 bit)) =
    q * countTrue (abSpace q) (fun ab => indcpaGame A m0 m1 (bit, ab)) := by
  unfold ddhSpace abSpace
  rw [countTrue_prodSpace, countTrue_prodSpace, ← sum_map_mul_left]
  apply sum_map_congr
  intro a _
  rw [countTrue_prodSpace, countTrue_eq_sum_ite, ← sum_map_mul_left]
  apply sum_map_congr
  intro b _
  have hPoint : ∀ c : Fin q,
      ddhRealGame (ddhReduction A m0 m1 bit) (a, b, c) =
      indcpaGame A m0 m1 (bit, a, b) := by
    intro c
    simp only [ddhRealGame, ddhReduction, indcpaGame, elgamalEncrypt]
    have hMul : smul (finToScalar a * finToScalar b) (gen : G) =
        smul (finToScalar b) (smul (finToScalar a) (gen : G)) := by
      rw [← smul_mul, Scalar.mul_comm]
    rw [hMul]
  rw [countTrue_congr (List.finRange q) _ (fun _ => indcpaGame A m0 m1 (bit, a, b))
        (fun c _ => hPoint c)]
  rw [countTrue_const, List.length_finRange]
  cases indcpaGame A m0 m1 (bit, a, b) <;> simp

/--
  **Theorem 3 (Exact IND-CPA Real = DDH Real Game Hop):**
  For both individual challenge bits `bit ∈ {false, true}` and averaged over
  `bit ∈ [false, true]`, the IND-CPA game win count equals the DDH-real count of
  `ddhReduction` (up to the exact redundant-`c` factor `q`).
-/
theorem indcpa_real_eq_ddh_real (A : G → G × G → Bool) (m0 m1 : G) :
    (∀ bit : Bool,
      countTrue (ddhSpace q) (ddhRealGame (ddhReduction A m0 m1 bit)) =
      q * countTrue (abSpace q) (fun ab => indcpaGame A m0 m1 (bit, ab))) ∧
    countTrue (ddhBitSpace q) (ddhBitRealGame A m0 m1) =
    q * countTrue (indcpaSpace q) (indcpaGame A m0 m1) := by
  refine ⟨fun bit => indcpa_real_bit_eq_ddh_real A m0 m1 bit, ?_⟩
  unfold ddhBitSpace indcpaSpace
  rw [countTrue_prodSpace, countTrue_prodSpace]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  change countTrue (ddhSpace q) (ddhRealGame (ddhReduction A m0 m1 false)) +
         countTrue (ddhSpace q) (ddhRealGame (ddhReduction A m0 m1 true)) =
         q * (countTrue (abSpace q) (fun ab => indcpaGame A m0 m1 (false, ab)) +
              countTrue (abSpace q) (fun ab => indcpaGame A m0 m1 (true, ab)))
  rw [indcpa_real_bit_eq_ddh_real A m0 m1 false,
      indcpa_real_bit_eq_ddh_real A m0 m1 true,
      Nat.mul_add]

/--
  **Theorem 4 (Information-Theoretic One-Time-Pad Masking in Random DDH Game):**
  For any two group messages `m0 = d0 * G` and `m1 = d1 * G`:
    1. In the DDH-random game, the bijection `c ↦ c + (d1 - d0)` proves the exact
       same count of `A(aG, (bG, m_bit + cG)) = true` for `m0` and `m1`.
    2. Consequently, the combined random-game win count of `ddhReduction` over
       `bit ∈ {false, true}` is EXACTLY `q ^ 3` (half of `2 * q ^ 3`, zero advantage).
-/
theorem elgamal_otp_mask_uniform
    (A : G → G × G → Bool) (m0 m1 : G) (d0 d1 : Scalar q)
    (hm0 : m0 = smul d0 gen) (hm1 : m1 = smul d1 gen) :
    (countTrue (ddhSpace q)
        (fun s => A (smul (finToScalar s.1) gen)
                    (smul (finToScalar s.2.1) gen, add m0 (smul (finToScalar s.2.2) gen))) =
     countTrue (ddhSpace q)
        (fun s => A (smul (finToScalar s.1) gen)
                    (smul (finToScalar s.2.1) gen, add m1 (smul (finToScalar s.2.2) gen)))) ∧
    (countTrue (ddhSpace q) (ddhRandGame (ddhReduction A m0 m1 false)) +
     countTrue (ddhSpace q) (ddhRandGame (ddhReduction A m0 m1 true)) = q ^ 3) := by
  have hShiftEq : ∀ c : Fin q,
      add m0 (smul (finToScalar (shiftFin (d1 - d0) c)) (gen : G)) =
      add m1 (smul (finToScalar c) (gen : G)) := by
    intro c
    rw [hm0, hm1]
    unfold shiftFin
    rw [finToScalar_scalarToFin, ← smul_add_scalar, ← smul_add_scalar]
    congr 1
    calc d0 + (finToScalar c + (d1 - d0))
        = (d0 + (d1 - d0)) + finToScalar c := by
            rw [Scalar.add_comm (finToScalar c) (d1 - d0), Scalar.add_assoc]
      _ = ((d1 - d0) + d0) + finToScalar c := by
            rw [Scalar.add_comm d0 (d1 - d0)]
      _ = d1 + finToScalar c := by
            rw [Scalar.sub_add_cancel]
  have hSameTrue :
      countTrue (ddhSpace q)
        (fun s => A (smul (finToScalar s.1) gen)
                    (smul (finToScalar s.2.1) gen, add m0 (smul (finToScalar s.2.2) gen))) =
      countTrue (ddhSpace q)
        (fun s => A (smul (finToScalar s.1) gen)
                    (smul (finToScalar s.2.1) gen, add m1 (smul (finToScalar s.2.2) gen))) := by
    unfold ddhSpace
    rw [countTrue_prodSpace, countTrue_prodSpace]
    apply sum_map_congr
    intro a _
    rw [countTrue_prodSpace, countTrue_prodSpace]
    apply sum_map_congr
    intro b _
    let ev0 : Fin q → Bool := fun c =>
      A (smul (finToScalar a) gen)
        (smul (finToScalar b) gen, add m0 (smul (finToScalar c) gen))
    let ev1 : Fin q → Bool := fun c =>
      A (smul (finToScalar a) gen)
        (smul (finToScalar b) gen, add m1 (smul (finToScalar c) gen))
    have hBij := countTrue_bijection (shiftFin (d1 - d0)) (shiftFin (-(d1 - d0)))
      (shiftFin_left_inv (d1 - d0)) (shiftFin_right_inv (d1 - d0)) ev0
    have hComp : countTrue (List.finRange q) (ev0 ∘ shiftFin (d1 - d0)) =
                 countTrue (List.finRange q) ev1 := by
      apply countTrue_congr
      intro c _
      simp only [Function.comp_apply, ev0, ev1]
      rw [hShiftEq c]
    exact hBij.symm.trans hComp
  refine ⟨hSameTrue, ?_⟩
  have hFalseEq :
      countTrue (ddhSpace q) (ddhRandGame (ddhReduction A m0 m1 false)) =
      countTrue (ddhSpace q) (fun s =>
        !(A (smul (finToScalar s.1) gen)
            (smul (finToScalar s.2.1) gen, add m0 (smul (finToScalar s.2.2) gen)))) := by
    apply countTrue_congr
    intro s _
    simp only [ddhRandGame, ddhReduction, Bool.false_eq_true, ↓reduceIte]
    cases A (smul (finToScalar s.1) gen)
            (smul (finToScalar s.2.1) gen, add m0 (smul (finToScalar s.2.2) gen)) <;> rfl
  have hTrueEq :
      countTrue (ddhSpace q) (ddhRandGame (ddhReduction A m0 m1 true)) =
      countTrue (ddhSpace q) (fun s =>
        A (smul (finToScalar s.1) gen)
          (smul (finToScalar s.2.1) gen, add m1 (smul (finToScalar s.2.2) gen))) := by
    apply countTrue_congr
    intro s _
    simp only [ddhRandGame, ddhReduction, ↓reduceIte]
    cases A (smul (finToScalar s.1) gen)
            (smul (finToScalar s.2.1) gen, add m1 (smul (finToScalar s.2.2) gen)) <;> rfl
  rw [hFalseEq, hTrueEq, ← hSameTrue, countTrue_not, ddhSpace_length]

/--
  **Theorem 5 (Exact Concrete ElGamal IND-CPA ≤ DDH Reduction):**
  For any IND-CPA adversary `A` and messages `m0 = d0 * G`, `m1 = d1 * G`:
    1. Exact randomized-bit equality:
         `q * indcpaAdv A m0 m1 = ddhBitAdv A m0 m1`
       (dividing by `2 * q ^ 3` gives `Adv_INDCPA(A) = Adv_DDH(ddhReduction_rand)`).
    2. Deterministic-bit triangle inequality:
         `q * indcpaAdv A m0 m1 ≤ ddhAdv (ddhReduction A m0 m1 false) + ddhAdv (ddhReduction A m0 m1 true)`
    3. Concrete factor-2 bound against the stronger of the two fixed-bit DDH reductions:
         `q * indcpaAdv A m0 m1 ≤ 2 * max (ddhAdv (ddhReduction A m0 m1 false)) (ddhAdv (ddhReduction A m0 m1 true))`.
-/
theorem elgamal_indcpa_le_ddh
    (A : G → G × G → Bool) (m0 m1 : G) (d0 d1 : Scalar q)
    (hm0 : m0 = smul d0 gen) (hm1 : m1 = smul d1 gen) :
    (q * indcpaAdv A m0 m1 = ddhBitAdv A m0 m1) ∧
    (q * indcpaAdv A m0 m1 ≤
      ddhAdv (ddhReduction A m0 m1 false) + ddhAdv (ddhReduction A m0 m1 true)) ∧
    (q * indcpaAdv A m0 m1 ≤
      2 * max (ddhAdv (ddhReduction A m0 m1 false)) (ddhAdv (ddhReduction A m0 m1 true))) := by
  have hReal := indcpa_real_eq_ddh_real A m0 m1
  have hRand := (elgamal_otp_mask_uniform A m0 m1 d0 d1 hm0 hm1).2
  have hRandBit : countTrue (ddhBitSpace q) (ddhBitRandGame A m0 m1) = q ^ 3 := by
    unfold ddhBitSpace
    rw [countTrue_prodSpace]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact hRand
  have hRealBitSum :
      countTrue (ddhBitSpace q) (ddhBitRealGame A m0 m1) =
      countTrue (ddhSpace q) (ddhRealGame (ddhReduction A m0 m1 false)) +
      countTrue (ddhSpace q) (ddhRealGame (ddhReduction A m0 m1 true)) := by
    unfold ddhBitSpace
    rw [countTrue_prodSpace]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl
  have hCube : q ^ 3 = q * (q * q) := by
    simp [Nat.pow_succ, Nat.mul_comm]
  have hExact : q * indcpaAdv A m0 m1 = ddhBitAdv A m0 m1 := by
    unfold indcpaAdv ddhBitAdv advNum
    rw [hReal.2, hRandBit, hCube]
    have hMulInt :
        ((q * countTrue (indcpaSpace q) (indcpaGame A m0 m1) : Nat) : Int) -
        ((q * (q * q) : Nat) : Int) =
        (q : Int) * ((countTrue (indcpaSpace q) (indcpaGame A m0 m1) : Int) - ((q * q : Nat) : Int)) := by
      push_cast
      rw [Int.mul_sub]
    rw [hMulInt, Int.natAbs_mul, Int.natAbs_natCast]
  have hSumBound :
      ddhBitAdv A m0 m1 ≤
      ddhAdv (ddhReduction A m0 m1 false) + ddhAdv (ddhReduction A m0 m1 true) := by
    unfold ddhBitAdv ddhAdv advNum
    rw [hRealBitSum, hRandBit, ← hRand]
    omega
  have hMaxBound :
      ddhAdv (ddhReduction A m0 m1 false) + ddhAdv (ddhReduction A m0 m1 true) ≤
      2 * max (ddhAdv (ddhReduction A m0 m1 false)) (ddhAdv (ddhReduction A m0 m1 true)) := by
    omega
  refine ⟨hExact, ?_, ?_⟩
  · rw [hExact]; exact hSumBound
  · rw [hExact]; exact Nat.le_trans hSumBound hMaxBound

end ElGamalDDH

end ArkPrivacy.Games
