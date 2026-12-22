/-
  ArkPrivacyLean.ForkingLemma
  ===========================
  Exact finite Cauchy–Schwarz inequality, fixed-statement Bellare–Neven /
  Pointcheval–Stern single- and multi-query Random Oracle Model (ROM) Forking
  Lemmas, computable prime-field modular inversion, and end-to-end Sigma
  special-soundness witness extraction for both Schnorr proofs and the 9-equation
  `HonestIssue` Sigma protocol from `ArkPrivacyLean.KvacSoundness`.

  Scope (honest modeling boundary):
    - Formalizes the **fixed-statement Bellare–Neven forking table** over a finite
      acceptance matrix `acc : Fin R → Fin H → Bool` / `accQ : Fin Q → Fin R → Fin H → Bool`
      for a fixed public statement (`P.Y` or `(P.pp, P.ct1, P.ct2, P.stmt)`).
    - Does NOT model full adaptive multi-query Random Oracle reprogramming in which an
      interactive prover adaptively selects fresh statements or cross-query dependencies.

  Pure Lean 4 (zero Mathlib dependency, zero `sorry`, zero `native_decide`, zero axioms).
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.KvacSoundness

namespace ArkPrivacy.Forking

open PrimeGroup

/-! ### 1. Exact Finite Cauchy–Schwarz Inequality over `Nat` -/

private theorem two_mul_le_sq_add_sq (a x : Nat) :
    2 * a * x ≤ a * a + x * x := by
  rcases Nat.le_or_le a x with h | h
  · rcases Nat.exists_eq_add_of_le h with ⟨d, rfl⟩
    have h1 : 2 * a * (a + d) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    have h2 : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]
      omega
    omega
  · rcases Nat.exists_eq_add_of_le h with ⟨d, rfl⟩
    have h1 : 2 * (x + d) * x = 2 * (x * x) + 2 * (d * x) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    have h2 : (x + d) * (x + d) = x * x + 2 * (d * x) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm x d]
      omega
    omega

private theorem two_mul_sum_le (a : Nat) (xs : List Nat) :
    2 * a * xs.sum ≤ xs.length * (a * a) + (xs.map (fun x => x * x)).sum := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hPair := two_mul_le_sq_add_sq a x
    have hDist : 2 * a * (x + t.sum) = 2 * a * x + 2 * a * t.sum := Nat.mul_add (2 * a) x t.sum
    have hLen : (t.length + 1) * (a * a) = t.length * (a * a) + a * a := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/--
  **Theorem 1 (Exact Finite Cauchy–Schwarz over `Nat`):**
  For any finite list `xs : List Nat`,
    `(xs.sum)^2 ≤ xs.length * ∑_{x ∈ xs} x^2`.
-/
theorem cauchy_schwarz_nat (xs : List Nat) :
    xs.sum * xs.sum ≤ xs.length * (xs.map (fun x => x * x)).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hCross := two_mul_sum_le a t
    have hLhs : (a + t.sum) * (a + t.sum) = a * a + 2 * a * t.sum + t.sum * t.sum := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm t.sum a]
      have h2 : 2 * a * t.sum = a * t.sum + a * t.sum := by
        rw [Nat.succ_mul, Nat.one_mul, Nat.add_mul]
      omega
    have hRhs : (t.length + 1) * (a * a + (t.map (fun x => x * x)).sum) =
        a * a + (t.length * (a * a) + (t.map (fun x => x * x)).sum) +
        t.length * (t.map (fun x => x * x)).sum := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    omega

/-! ### 2. Exact Finite Bellare–Neven / Pointcheval–Stern Forking Lemmas -/

/-- Exact count of sample points in `space` satisfying Boolean event `ev`. -/
def countTrue {α : Type} (space : List α) (ev : α → Bool) : Nat :=
  (space.filter ev).length

/-- Cartesian product of two finite sample lists. -/
def prodSpace {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

private theorem countTrue_cons {α : Type} (a : α) (xs : List α) (ev : α → Bool) :
    countTrue (a :: xs) ev = (if ev a then 1 else 0) + countTrue xs ev := by
  unfold countTrue
  cases h : ev a <;> simp [h, Nat.add_comm]

private theorem countTrue_append {α : Type} (xs ys : List α) (ev : α → Bool) :
    countTrue (xs ++ ys) ev = countTrue xs ev + countTrue ys ev := by
  unfold countTrue
  rw [List.filter_append, List.length_append]

private theorem countTrue_map {α β : Type} (xs : List α) (f : α → β) (ev : β → Bool) :
    countTrue (xs.map f) ev = countTrue xs (ev ∘ f) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, countTrue_cons, Function.comp_apply]
    rw [ih]

private theorem countTrue_congr {α : Type} (xs : List α) (ev1 ev2 : α → Bool)
    (h : ∀ x ∈ xs, ev1 x = ev2 x) :
    countTrue xs ev1 = countTrue xs ev2 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [countTrue_cons, countTrue_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem countTrue_const_false {α : Type} (xs : List α) :
    countTrue xs (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [countTrue_cons, ih]; simp

private theorem countTrue_prodSpace {α β : Type} (xs : List α) (ys : List β) (ev : α × β → Bool) :
    countTrue (prodSpace xs ys) ev = (xs.map (fun a => countTrue ys (fun b => ev (a, b)))).sum := by
  unfold prodSpace
  induction xs with
  | nil => simp [countTrue]
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [countTrue_append, countTrue_map, ih]
    rfl

private theorem countTrue_pos_of_mem {α : Type} {xs : List α} {a : α} {p : α → Bool}
    (ha : a ∈ xs) (hp : p a = true) : 1 ≤ countTrue xs p := by
  induction xs with
  | nil => cases ha
  | cons x t ih =>
    rw [countTrue_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · simp [hp]
    · have h := ih ht; omega

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_mul_left {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sum_map_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem countTrue_ne_of_mem {α : Type} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) (p : α → Bool) {a : α} (ha : a ∈ l) (hpa : p a = true) :
    countTrue l (fun b => decide (a ≠ b) && p b) = countTrue l p - 1 := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    have hxNotIn : x ∉ t := (List.nodup_cons.mp hnd).1
    have htNd : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [countTrue_cons, countTrue_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · have hNeT : countTrue t (fun b => decide (a ≠ b) && p b) = countTrue t p := by
        apply countTrue_congr
        intro b hb
        have hne : a ≠ b := fun hEq => hxNotIn (hEq ▸ hb)
        simp [hne]
      rw [hNeT]
      simp [hpa]
    · have hne : a ≠ x := fun hEq => hxNotIn (hEq ▸ ht)
      have hRec := ih htNd ht
      have hPos : 1 ≤ countTrue t p := countTrue_pos_of_mem ht hpa
      simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      rw [hRec]
      cases p x <;> simp <;> omega

private theorem sum_ite_const {α : Type} (xs : List α) (p : α → Bool) (k : Nat) :
    (xs.map (fun x => if p x then k else 0)).sum = countTrue xs p * k := by
  induction xs with
  | nil => simp [countTrue]
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, countTrue_cons, ih]
    cases p a <;> simp [Nat.add_mul]

/-- Number of accepting challenges `h ∈ Fin H` for a fixed random tape `r ∈ Fin R`. -/
def rowAcc {R H : Nat} (acc : Fin R → Fin H → Bool) (r : Fin R) : Nat :=
  countTrue (List.finRange H) (acc r)

/-- Total number of accepting `(r, h)` pairs over `Fin R × Fin H`. -/
def totalAcc {R H : Nat} (acc : Fin R → Fin H → Bool) : Nat :=
  ((List.finRange R).map (rowAcc acc)).sum

/-- Total number of ordered distinct accepting pairs `(r, h1, h2)` with `h1 ≠ h2`. -/
def totalForks {R H : Nat} (acc : Fin R → Fin H → Bool) : Nat :=
  ((List.finRange R).map (fun r => rowAcc acc r * (rowAcc acc r - 1))).sum

/-- Explicit ordered-pair sample space `Fin R × (Fin H × Fin H)` for fork events. -/
def forkPairSpace (R H : Nat) : List (Fin R × (Fin H × Fin H)) :=
  prodSpace (List.finRange R) (prodSpace (List.finRange H) (List.finRange H))

/--
  **Theorem 2 (Exact Combinatorial Identity for Ordered Fork Pairs):**
  `totalForks acc` equals the EXACT number of triples `(r, h1, h2) ∈ Fin R × Fin H × Fin H`
  such that `h1 ≠ h2`, `acc r h1 = true`, and `acc r h2 = true`.
-/
theorem totalForks_eq_ordered_distinct_pairs {R H : Nat} (acc : Fin R → Fin H → Bool) :
    totalForks acc =
    countTrue (forkPairSpace R H) (fun t => decide (t.2.1 ≠ t.2.2) && acc t.1 t.2.1 && acc t.1 t.2.2) := by
  unfold totalForks forkPairSpace
  rw [countTrue_prodSpace]
  apply sum_map_congr
  intro r _
  rw [countTrue_prodSpace]
  have hRow :
      ((List.finRange H).map (fun h1 =>
        countTrue (List.finRange H) (fun h2 => decide (h1 ≠ h2) && acc r h1 && acc r h2))).sum =
      ((List.finRange H).map (fun h1 => if acc r h1 then rowAcc acc r - 1 else 0)).sum := by
    apply sum_map_congr
    intro h1 _
    cases hAcc : acc r h1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hZero :
          countTrue (List.finRange H) (fun h2 => decide (h1 ≠ h2) && false && acc r h2) =
          countTrue (List.finRange H) (fun _ => false) := by
        apply countTrue_congr
        intro h2 _
        simp
      rw [hZero, countTrue_const_false]
    · simp only [↓reduceIte]
      have hSimp :
          countTrue (List.finRange H) (fun h2 => decide (h1 ≠ h2) && true && acc r h2) =
          countTrue (List.finRange H) (fun h2 => decide (h1 ≠ h2) && acc r h2) := by
        apply countTrue_congr
        intro h2 _
        simp
      rw [hSimp]
      exact countTrue_ne_of_mem (List.nodup_finRange H) (acc r) (List.mem_finRange h1) hAcc
  rw [hRow, sum_ite_const]
  rfl

private theorem mul_pred_add_self (n : Nat) : n * (n - 1) + n = n * n := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ]

/--
  **Theorem 3 (Exact Single-Query Fixed-Statement Bellare–Neven Forking Table Lemma):**
  For any finite random-tape size `R`, challenge space size `H`, and fixed-statement
  acceptance table `acc : Fin R → Fin H → Bool`:
    `R * totalForks acc + R * totalAcc acc ≥ totalAcc acc * totalAcc acc`.
  Dividing by `R^2 * H^2` (for `R, H ≥ 1`) gives `Pr[fork] ≥ acc^2 - acc / H`.
  (Scope: fixed-statement Bellare–Neven forking table, not adaptive RO reprogramming.)
-/
theorem general_forking_lemma_exact {R H : Nat} (acc : Fin R → Fin H → Bool) :
    R * totalForks acc + R * totalAcc acc ≥ totalAcc acc * totalAcc acc := by
  let xs : List Nat := (List.finRange R).map (rowAcc acc)
  have hCS : xs.sum * xs.sum ≤ xs.length * (xs.map (fun x => x * x)).sum :=
    cauchy_schwarz_nat xs
  have hLen : xs.length = R := by
    simp [xs]
  have hSum : xs.sum = totalAcc acc := rfl
  have hSq : (xs.map (fun x => x * x)).sum = totalForks acc + totalAcc acc := by
    unfold totalForks totalAcc
    rw [← sum_map_add]
    have hComp : xs.map (fun x => x * x) = (List.finRange R).map (fun r => rowAcc acc r * rowAcc acc r) := by
      simp [xs, List.map_map, Function.comp_def]
    rw [hComp]
    apply sum_map_congr
    intro r _
    exact (mul_pred_add_self (rowAcc acc r)).symm
  rw [hLen, hSum, hSq, Nat.mul_add] at hCS
  exact hCS

/-- Total accepting runs summed across `Q` random-oracle query indices `i ∈ Fin Q`. -/
def totalAccQ {Q R H : Nat} (accQ : Fin Q → Fin R → Fin H → Bool) : Nat :=
  ((List.finRange Q).map (fun i => totalAcc (accQ i))).sum

/-- Total ordered distinct accepting forks summed across `Q` query indices `i ∈ Fin Q`. -/
def totalForksQ {Q R H : Nat} (accQ : Fin Q → Fin R → Fin H → Bool) : Nat :=
  ((List.finRange Q).map (fun i => totalForks (accQ i))).sum

/--
  **Theorem 4 (Exact Multi-Query Fixed-Statement Bellare–Neven Forking Table Lemma):**
  For `Q` oracle-query slots, tape space `R`, and challenge space `H` over a fixed-statement
  acceptance table `accQ : Fin Q → Fin R → Fin H → Bool`:
    `Q * R * totalForksQ accQ + Q * R * totalAccQ accQ ≥ totalAccQ accQ * totalAccQ accQ`.
  Dividing by `Q * R^2 * H^2` gives `Pr[fork] ≥ acc^2 / Q - acc / H`.
  (Scope: fixed-statement Bellare–Neven forking table, not full adaptive multi-query RO reprogramming.)
-/
theorem multi_query_forking_lemma_exact {Q R H : Nat} (accQ : Fin Q → Fin R → Fin H → Bool) :
    Q * R * totalForksQ accQ + Q * R * totalAccQ accQ ≥ totalAccQ accQ * totalAccQ accQ := by
  let ys : List Nat := (List.finRange Q).map (fun i => totalAcc (accQ i))
  have hCS : ys.sum * ys.sum ≤ ys.length * (ys.map (fun x => x * x)).sum :=
    cauchy_schwarz_nat ys
  have hLen : ys.length = Q := by simp [ys]
  have hSum : ys.sum = totalAccQ accQ := rfl
  have hSqMap : ys.map (fun x => x * x) =
      (List.finRange Q).map (fun i => totalAcc (accQ i) * totalAcc (accQ i)) := by
    simp [ys, List.map_map, Function.comp_def]
  have hRowBound :
      ((List.finRange Q).map (fun i => totalAcc (accQ i) * totalAcc (accQ i))).sum ≤
      ((List.finRange Q).map (fun i => R * totalForks (accQ i) + R * totalAcc (accQ i))).sum := by
    apply sum_map_le
    intro i _
    exact general_forking_lemma_exact (accQ i)
  have hSplit :
      ((List.finRange Q).map (fun i => R * totalForks (accQ i) + R * totalAcc (accQ i))).sum =
      R * totalForksQ accQ + R * totalAccQ accQ := by
    rw [sum_map_add, sum_map_mul_left, sum_map_mul_left]
    rfl
  rw [hLen, hSum, hSqMap] at hCS
  have hStep : totalAccQ accQ * totalAccQ accQ ≤ Q * (R * totalForksQ accQ + R * totalAccQ accQ) :=
    Nat.le_trans hCS (Nat.mul_le_mul_left Q (hSplit ▸ hRowBound))
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at hStep
  exact hStep

/-! ### 3. Computable Prime-Field Modular Inversion over `[PrimeOrder q]` -/

private def egcd (a b : Nat) : Int × Int :=
  if _hb : b = 0 then
    (1, 0)
  else
    let res := egcd b (a % b)
    (res.2, res.1 - ((a / b : Nat) : Int) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

private theorem egcd_spec (a b : Nat) :
    (egcd a b).1 * (a : Int) + (egcd a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  by_cases hb : b = 0
  · subst hb
    unfold egcd
    simp
  · unfold egcd
    simp only [hb, ↓reduceDIte]
    have hRec := egcd_spec b (a % b)
    have hGcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
    have hDivMod : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
    have hAlg : ∀ (x y qI rI : Int),
        y * ((b : Int) * qI + rI) + (x - qI * y) * (b : Int) = x * (b : Int) + y * rI := by
      intro x y qI rI
      rw [Int.mul_add, Int.sub_mul]
      have hCancel : y * ((b : Int) * qI) = qI * y * (b : Int) := by
        rw [Int.mul_comm (b : Int) qI, ← Int.mul_assoc, Int.mul_comm y qI]
      omega
    rw [hGcd, ← hRec]
    have h := hAlg (egcd b (a % b)).1 (egcd b (a % b)).2 ((a / b : Nat) : Int) ((a % b : Nat) : Int)
    rw [← hDivMod] at h
    exact h
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

private theorem prime_gcd_eq_one {q : Nat} [hP : PrimeOrder q] {a : Nat}
    (haPos : 0 < a) (haLt : a < q) : Nat.gcd a q = 1 := by
  let d := Nat.gcd a q
  have hdDvdQ : d ∣ q := Nat.gcd_dvd_right a q
  have hdDvdA : d ∣ a := Nat.gcd_dvd_left a q
  rcases hdDvdQ with ⟨k, hk⟩
  have hqDvd : q ∣ d * k := ⟨1, by rw [Nat.mul_one]; exact hk.symm⟩
  rcases hP.prime_dvd d k hqDvd with hqDvdD | hqDvdK
  · have hqDvdA : q ∣ a := Nat.dvd_trans hqDvdD hdDvdA
    have hqLeA : q ≤ a := Nat.le_of_dvd haPos hqDvdA
    omega
  · have hqPos : 0 < q := ValidGroupOrder.pos q
    have hkPos : 0 < k := by
      cases k with
      | zero => rw [Nat.mul_zero] at hk; omega
      | succ _ => exact Nat.succ_pos _
    have hqLeK : q ≤ k := Nat.le_of_dvd hkPos hqDvdK
    have hdPos : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd0
      rw [hd0, Nat.zero_mul] at hk
      omega
    have hdLe1 : d ≤ 1 := by
      rcases Nat.lt_or_ge d 2 with hLt | hGe
      · omega
      · have hMul : 2 * k ≤ d * k := Nat.mul_le_mul_right k hGe
        omega
    change d = 1
    omega

/-- Computable modular multiplicative inverse in `Scalar q` via extended Euclidean algorithm. -/
def scalarInv {q : Nat} [ValidGroupOrder q] (a : Scalar q) : Scalar q :=
  let coeff := (egcd a.val q).1
  Scalar.ofNat (coeff % (q : Int)).toNat

/--
  **Theorem 5 (Computable Prime-Field Multiplicative Inverse):**
  Under `[PrimeOrder q]`, every nonzero scalar `a : Scalar q` satisfies
  `a * scalarInv a = 1`.
-/
theorem mul_scalarInv {q : Nat} [hP : PrimeOrder q] {a : Scalar q} (ha : a ≠ 0) :
    a * scalarInv a = 1 := by
  have haValNe : a.val ≠ 0 := by
    intro h0
    apply ha
    exact Scalar.ext (by rw [Scalar.zero_val]; exact h0)
  have haPos : 0 < a.val := Nat.pos_of_ne_zero haValNe
  have hGcd : Nat.gcd a.val q = 1 := prime_gcd_eq_one haPos a.isLt
  have hBez := egcd_spec a.val q
  rw [hGcd] at hBez
  have hqPos : 0 < q := ValidGroupOrder.pos q
  have hqIntPos : (0 : Int) < (q : Int) := by omega
  let x := (egcd a.val q).1
  let y := (egcd a.val q).2
  have hxModNonNeg : 0 ≤ x % (q : Int) := Int.emod_nonneg x (by omega)
  have hxModLt : x % (q : Int) < (q : Int) := Int.emod_lt_of_pos x hqIntPos
  let invNat := (x % (q : Int)).toNat
  have hInvCast : (invNat : Int) = x % (q : Int) := Int.toNat_of_nonneg hxModNonNeg
  have hInvLt : invNat < q := by omega
  have hModInt : ((a.val * invNat : Nat) : Int) % (q : Int) = (1 : Int) := by
    have h1 : ((a.val * invNat : Nat) : Int) % (q : Int) =
              ((a.val : Int) * (x % (q : Int))) % (q : Int) := by
      rw [Int.natCast_mul, hInvCast]
    rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_comm (a.val : Int) x]
    have hEq : x * (a.val : Int) = 1 + (q : Int) * (-y) := by
      have : x * (a.val : Int) + y * (q : Int) = 1 := hBez
      rw [Int.mul_neg, Int.mul_comm (q : Int) y]
      omega
    rw [hEq, Int.add_mul_emod_self_left]
    have hqGt1 : (1 : Int) < (q : Int) := by
      have := hP.q_gt_one; omega
    exact Int.emod_eq_of_lt (by omega) hqGt1
  have hModNat : (a.val * invNat) % q = 1 := by
    have hCast : (((a.val * invNat) % q : Nat) : Int) = ((a.val * invNat : Nat) : Int) % (q : Int) :=
      (Int.natCast_emod (a.val * invNat) q).symm
    omega
  apply Scalar.ext
  rw [Scalar.mul_val, Scalar.one_val]
  unfold scalarInv
  rw [Scalar.ofNat_val]
  change (a.val * (invNat % q)) % q = 1
  rw [Nat.mod_eq_of_lt hInvLt, hModNat]

/-! ### 4. Sigma-Protocol Special Soundness & 9-Equation Honest-Issuance Extraction -/

section SigmaExtractors

variable {q : Nat} [PrimeOrder q] {G : Type} [PrimeGroup G q]

private theorem sub_eq_sub_iff_add {a b c d : G}
    (h : sub a b = sub c d) : sub a c = sub b d := by
  have h1 : add (sub a b) b = add (sub c d) b := congrArg (fun p => add p b) h
  rw [sub_add_cancel] at h1
  have h2 : add a d = add c b := by
    have h3 : add a d = add (add (sub c d) b) d := congrArg (fun p => add p d) h1
    rw [add_assoc, add_comm b d, ← add_assoc, sub_add_cancel] at h3
    exact h3
  have h4 : sub (add a d) c = sub (add c b) c := congrArg (fun p => sub p c) h2
  have hL : sub (add a d) c = add (sub a c) d := by
    unfold sub
    rw [add_assoc, add_comm d (neg c), ← add_assoc]
  have hR : sub (add c b) c = b := by
    rw [add_comm c b, add_sub_cancel]
  rw [hL, hR] at h4
  have h5 : sub (add (sub a c) d) d = sub b d := congrArg (fun p => sub p d) h4
  rwa [add_sub_cancel] at h5

private theorem sigma_1_extract {P Y : G} {c1 c2 s1 s2 invDiff : Scalar q}
    (hInv : (c1 - c2) * invDiff = 1)
    (hEq : sub (smul s1 P) (smul c1 Y) = sub (smul s2 P) (smul c2 Y)) :
    Y = smul ((s1 - s2) * invDiff) P := by
  have hSub := sub_eq_sub_iff_add hEq
  rw [← smul_sub_scalar, ← smul_sub_scalar] at hSub
  have hMul := congrArg (smul invDiff) hSub
  rw [← smul_mul, ← smul_mul, Scalar.mul_comm invDiff (c1 - c2), hInv, smul_one,
      Scalar.mul_comm invDiff (s1 - s2)] at hMul
  exact hMul.symm

private theorem sigma_2_extract {P1 P2 Y : G} {c1 c2 s1a s1b s2a s2b invDiff : Scalar q}
    (hInv : (c1 - c2) * invDiff = 1)
    (hEq : sub (add (smul s1a P1) (smul s1b P2)) (smul c1 Y) =
           sub (add (smul s2a P1) (smul s2b P2)) (smul c2 Y)) :
    Y = add (smul ((s1a - s2a) * invDiff) P1) (smul ((s1b - s2b) * invDiff) P2) := by
  have hSub := sub_eq_sub_iff_add hEq
  have hAddSub :
      sub (add (smul s1a P1) (smul s1b P2)) (add (smul s2a P1) (smul s2b P2)) =
      add (smul (s1a - s2a) P1) (smul (s1b - s2b) P2) := by
    apply add_right_cancel (z := add (smul s2a P1) (smul s2b P2))
    rw [sub_add_cancel]
    have hSwap :
        add (add (smul (s1a - s2a) P1) (smul (s1b - s2b) P2))
            (add (smul s2a P1) (smul s2b P2)) =
        add (add (smul (s1a - s2a) P1) (smul s2a P1))
            (add (smul (s1b - s2b) P2) (smul s2b P2)) := by
      rw [add_assoc, ← add_assoc (smul (s1b - s2b) P2) (smul s2a P1) (smul s2b P2),
          add_comm (smul (s1b - s2b) P2) (smul s2a P1),
          add_assoc (smul s2a P1) (smul (s1b - s2b) P2) (smul s2b P2), ← add_assoc]
    rw [hSwap, ← smul_add_scalar, ← smul_add_scalar, Scalar.sub_add_cancel, Scalar.sub_add_cancel]
  rw [hAddSub, ← smul_sub_scalar] at hSub
  have hMul := congrArg (smul invDiff) hSub
  rw [smul_add_point, ← smul_mul, ← smul_mul, ← smul_mul,
      Scalar.mul_comm invDiff (c1 - c2), hInv, smul_one,
      Scalar.mul_comm invDiff (s1a - s2a), Scalar.mul_comm invDiff (s1b - s2b)] at hMul
  exact hMul.symm

private theorem sigma_3_extract {P0 P1 P2 Y : G}
    {c1 c2 s1a s1b s1c s2a s2b s2c invDiff : Scalar q}
    (hInv : (c1 - c2) * invDiff = 1)
    (hEq : sub (add (smul s1a P0) (add (smul s1b P1) (smul s1c P2))) (smul c1 Y) =
           sub (add (smul s2a P0) (add (smul s2b P1) (smul s2c P2))) (smul c2 Y)) :
    Y = add (smul ((s1a - s2a) * invDiff) P0)
            (add (smul ((s1b - s2b) * invDiff) P1) (smul ((s1c - s2c) * invDiff) P2)) := by
  have hSub := sub_eq_sub_iff_add hEq
  have hAddSub :
      sub (add (smul s1a P0) (add (smul s1b P1) (smul s1c P2)))
          (add (smul s2a P0) (add (smul s2b P1) (smul s2c P2))) =
      add (smul (s1a - s2a) P0)
          (add (smul (s1b - s2b) P1) (smul (s1c - s2c) P2)) := by
    apply add_right_cancel (z := add (smul s2a P0) (add (smul s2b P1) (smul s2c P2)))
    rw [sub_add_cancel]
    let A0 := smul (s1a - s2a) P0
    let A1 := smul (s1b - s2b) P1
    let A2 := smul (s1c - s2c) P2
    let B0 := smul s2a P0
    let B1 := smul s2b P1
    let B2 := smul s2c P2
    have hSwap2 : add (add A1 A2) (add B1 B2) = add (add A1 B1) (add A2 B2) := by
      rw [add_assoc, ← add_assoc A2 B1 B2, add_comm A2 B1, add_assoc B1 A2 B2, ← add_assoc]
    have hSwap3 : add (add A0 (add A1 A2)) (add B0 (add B1 B2)) =
        add (add A0 B0) (add (add A1 B1) (add A2 B2)) := by
      rw [add_assoc, ← add_assoc (add A1 A2) B0 (add B1 B2), add_comm (add A1 A2) B0,
          add_assoc B0 (add A1 A2) (add B1 B2), ← add_assoc, hSwap2]
    change add (smul s1a P0) (add (smul s1b P1) (smul s1c P2)) =
      add (add A0 (add A1 A2)) (add B0 (add B1 B2))
    rw [hSwap3]
    dsimp only [A0, A1, A2, B0, B1, B2]
    rw [← smul_add_scalar, ← smul_add_scalar, ← smul_add_scalar,
        Scalar.sub_add_cancel, Scalar.sub_add_cancel, Scalar.sub_add_cancel]
  rw [hAddSub, ← smul_sub_scalar] at hSub
  have hMul := congrArg (smul invDiff) hSub
  rw [smul_add_point, smul_add_point, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul,
      Scalar.mul_comm invDiff (c1 - c2), hInv, smul_one,
      Scalar.mul_comm invDiff (s1a - s2a), Scalar.mul_comm invDiff (s1b - s2b),
      Scalar.mul_comm invDiff (s1c - s2c)] at hMul
  exact hMul.symm

private theorem sigma_4_extract {PR P0 P1 P2 Y : G}
    {c1 c2 s1r s1a s1b s1c s2r s2a s2b s2c invDiff : Scalar q}
    (hInv : (c1 - c2) * invDiff = 1)
    (hEq : sub (add (smul s1r PR) (add (smul s1a P0) (add (smul s1b P1) (smul s1c P2)))) (smul c1 Y) =
           sub (add (smul s2r PR) (add (smul s2a P0) (add (smul s2b P1) (smul s2c P2)))) (smul c2 Y)) :
    Y = add (smul ((s1r - s2r) * invDiff) PR)
            (add (smul ((s1a - s2a) * invDiff) P0)
                 (add (smul ((s1b - s2b) * invDiff) P1) (smul ((s1c - s2c) * invDiff) P2))) := by
  have hSub := sub_eq_sub_iff_add hEq
  have hAddSub :
      sub (add (smul s1r PR) (add (smul s1a P0) (add (smul s1b P1) (smul s1c P2))))
          (add (smul s2r PR) (add (smul s2a P0) (add (smul s2b P1) (smul s2c P2)))) =
      add (smul (s1r - s2r) PR)
          (add (smul (s1a - s2a) P0)
               (add (smul (s1b - s2b) P1) (smul (s1c - s2c) P2))) := by
    apply add_right_cancel
      (z := add (smul s2r PR) (add (smul s2a P0) (add (smul s2b P1) (smul s2c P2))))
    rw [sub_add_cancel]
    let AR := smul (s1r - s2r) PR; let BR := smul s2r PR
    let A0 := smul (s1a - s2a) P0; let B0 := smul s2a P0
    let A1 := smul (s1b - s2b) P1; let B1 := smul s2b P1
    let A2 := smul (s1c - s2c) P2; let B2 := smul s2c P2
    have hSwap2 : add (add A1 A2) (add B1 B2) = add (add A1 B1) (add A2 B2) := by
      rw [add_assoc, ← add_assoc A2 B1 B2, add_comm A2 B1, add_assoc B1 A2 B2, ← add_assoc]
    have hSwap3 : add (add A0 (add A1 A2)) (add B0 (add B1 B2)) =
        add (add A0 B0) (add (add A1 B1) (add A2 B2)) := by
      rw [add_assoc, ← add_assoc (add A1 A2) B0 (add B1 B2), add_comm (add A1 A2) B0,
          add_assoc B0 (add A1 A2) (add B1 B2), ← add_assoc, hSwap2]
    have hSwap4 : add (add AR (add A0 (add A1 A2))) (add BR (add B0 (add B1 B2))) =
        add (add AR BR) (add (add A0 B0) (add (add A1 B1) (add A2 B2))) := by
      rw [add_assoc, ← add_assoc (add A0 (add A1 A2)) BR (add B0 (add B1 B2)),
          add_comm (add A0 (add A1 A2)) BR,
          add_assoc BR (add A0 (add A1 A2)) (add B0 (add B1 B2)), ← add_assoc, hSwap3]
    change add (smul s1r PR) (add (smul s1a P0) (add (smul s1b P1) (smul s1c P2))) =
      add (add AR (add A0 (add A1 A2))) (add BR (add B0 (add B1 B2)))
    rw [hSwap4]
    dsimp only [AR, A0, A1, A2, BR, B0, B1, B2]
    rw [← smul_add_scalar, ← smul_add_scalar, ← smul_add_scalar, ← smul_add_scalar,
        Scalar.sub_add_cancel, Scalar.sub_add_cancel, Scalar.sub_add_cancel, Scalar.sub_add_cancel]
  rw [hAddSub, ← smul_sub_scalar] at hSub
  have hMul := congrArg (smul invDiff) hSub
  rw [smul_add_point, smul_add_point, smul_add_point,
      ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul,
      Scalar.mul_comm invDiff (c1 - c2), hInv, smul_one,
      Scalar.mul_comm invDiff (s1r - s2r), Scalar.mul_comm invDiff (s1a - s2a),
      Scalar.mul_comm invDiff (s1b - s2b), Scalar.mul_comm invDiff (s1c - s2c)] at hMul
  exact hMul.symm

/-- Schnorr Sigma-protocol verifier equation: `s * G - c * Y = T`. -/
def schnorrVerify (Y T : G) (c s : Scalar q) : Prop :=
  sub (smul s gen) (smul c Y) = T

/--
  **Theorem 6 (Schnorr Special-Soundness Extractor):**
  Given two accepting Schnorr transcripts `(T, c1, s1)` and `(T, c2, s2)` for statement
  `Y` with `c1 ≠ c2` and `(c1 - c2) * invDiff = 1`, the extracted witness
  `x := (s1 - s2) * invDiff` satisfies `smul x gen = Y`.
-/
theorem schnorr_special_soundness_extract
    (Y T : G) (c1 c2 s1 s2 invDiff : Scalar q)
    (_hne : c1 ≠ c2)
    (hInv : (c1 - c2) * invDiff = 1)
    (h1 : schnorrVerify Y T c1 s1)
    (h2 : schnorrVerify Y T c2 s2) :
    let x : Scalar q := (s1 - s2) * invDiff
    smul x gen = Y := by
  dsimp only
  exact (sigma_1_extract hInv (h1.trans h2.symm)).symm

/--
  **Theorem 7 (9-Equation `HonestIssue` Sigma Fork Extracts Issuer Secret Keys):**
  Given a valid fork `(c1 ≠ c2)` with `(c1 - c2) * invDiff = 1` on the 9-equation
  `HonestIssue` Sigma protocol from `KvacSoundness.lean`, together with `bInv` inverting
  the extracted nonce `b = (resp1.sB - resp2.sB) * invDiff` (`b * bInv = 1`),
  the constructively extracted issuer secret key `sk = (x0, x1, x2, x0Blind)` satisfies:
    1. `Kvac.derivePublicParams gens sk = pp`, AND
    2. `⟨stmt.u, stmt.e1Tilde, stmt.e2Tilde⟩ = Kvac.issuerBlindIssue sk b ct1 ct2`.
-/
theorem honest_issue_fork_extracts_issuer_keys
    (gens : Kvac.KvacGens q G) (pp : Kvac.IssuerPublicParams G)
    (userPk : G) (ct1 ct2 : Kvac.ElGamalCt G)
    (stmt : Kvac.HonestIssueStatement G)
    (ann : Kvac.HonestIssueAnnouncements G)
    (c1 c2 invDiff : Scalar q)
    (resp1 resp2 : Kvac.HonestIssueResponses q)
    (_hne : c1 ≠ c2)
    (hInv : (c1 - c2) * invDiff = 1)
    (hAcc1 : Kvac.verifyHonestIssueAnnouncements gens pp userPk ct1 ct2 stmt c1 resp1 = ann)
    (hAcc2 : Kvac.verifyHonestIssueAnnouncements gens pp userPk ct1 ct2 stmt c2 resp2 = ann)
    (bInv : Scalar q)
    (hbInv : ((resp1.sB - resp2.sB) * invDiff) * bInv = 1) :
    let b := (resp1.sB - resp2.sB) * invDiff
    let rIss := (resp1.sRIss - resp2.sRIss) * invDiff
    let bx0 := (resp1.sBx0 - resp2.sBx0) * invDiff
    let bx1 := (resp1.sBx1 - resp2.sBx1) * invDiff
    let bx2 := (resp1.sBx2 - resp2.sBx2) * invDiff
    let bx0Blind := (resp1.sBx0Blind - resp2.sBx0Blind) * invDiff
    let sk : Kvac.IssuerSecretKey q := ⟨bx0 * bInv, bx1 * bInv, bx2 * bInv, bx0Blind * bInv⟩
    Kvac.derivePublicParams gens sk = pp ∧
    ({ u := stmt.u, e1Tilde := stmt.e1Tilde, e2Tilde := stmt.e2Tilde } : Kvac.BlindIssueResp G) =
      Kvac.issuerBlindIssue sk userPk b rIss ct1 ct2 := by
  have hAnnEq := hAcc1.trans hAcc2.symm
  have hTU : sub (smul resp1.sB (gen : G)) (smul c1 stmt.u) =
             sub (smul resp2.sB gen) (smul c2 stmt.u) :=
    congrArg Kvac.HonestIssueAnnouncements.tU hAnnEq
  have hTBCx0 : sub (smul resp1.sB pp.cX0) (smul c1 stmt.pCx0) =
                sub (smul resp2.sB pp.cX0) (smul c2 stmt.pCx0) :=
    congrArg Kvac.HonestIssueAnnouncements.tBCx0 hAnnEq
  have hTBX1 : sub (smul resp1.sB pp.x1Pub) (smul c1 stmt.pX1) =
               sub (smul resp2.sB pp.x1Pub) (smul c2 stmt.pX1) :=
    congrArg Kvac.HonestIssueAnnouncements.tBX1 hAnnEq
  have hTBX2 : sub (smul resp1.sB pp.x2Pub) (smul c1 stmt.pX2) =
               sub (smul resp2.sB pp.x2Pub) (smul c2 stmt.pX2) :=
    congrArg Kvac.HonestIssueAnnouncements.tBX2 hAnnEq
  have hTCx0 : sub (add (smul resp1.sBx0 (gen : G)) (smul resp1.sBx0Blind gens.h)) (smul c1 stmt.pCx0) =
               sub (add (smul resp2.sBx0 gen) (smul resp2.sBx0Blind gens.h)) (smul c2 stmt.pCx0) :=
    congrArg Kvac.HonestIssueAnnouncements.tCx0 hAnnEq
  have hTX1 : sub (smul resp1.sBx1 gens.h) (smul c1 stmt.pX1) =
              sub (smul resp2.sBx1 gens.h) (smul c2 stmt.pX1) :=
    congrArg Kvac.HonestIssueAnnouncements.tX1 hAnnEq
  have hTX2 : sub (smul resp1.sBx2 gens.h) (smul c1 stmt.pX2) =
              sub (smul resp2.sBx2 gens.h) (smul c2 stmt.pX2) :=
    congrArg Kvac.HonestIssueAnnouncements.tX2 hAnnEq
  have hTE1 : sub (add (smul resp1.sRIss (gen : G))
                       (add (smul resp1.sBx1 ct1.c1) (smul resp1.sBx2 ct2.c1))) (smul c1 stmt.e1Tilde) =
              sub (add (smul resp2.sRIss gen)
                       (add (smul resp2.sBx1 ct1.c1) (smul resp2.sBx2 ct2.c1))) (smul c2 stmt.e1Tilde) :=
    congrArg Kvac.HonestIssueAnnouncements.tE1 hAnnEq
  have hTE2 : sub (add (smul resp1.sRIss userPk)
                       (add (smul resp1.sBx0 (gen : G))
                            (add (smul resp1.sBx1 ct1.c2) (smul resp1.sBx2 ct2.c2)))) (smul c1 stmt.e2Tilde) =
              sub (add (smul resp2.sRIss userPk)
                       (add (smul resp2.sBx0 gen)
                            (add (smul resp2.sBx1 ct1.c2) (smul resp2.sBx2 ct2.c2)))) (smul c2 stmt.e2Tilde) :=
    congrArg Kvac.HonestIssueAnnouncements.tE2 hAnnEq
  have hU := sigma_1_extract hInv hTU
  have hBCx0 := sigma_1_extract hInv hTBCx0
  have hBX1 := sigma_1_extract hInv hTBX1
  have hBX2 := sigma_1_extract hInv hTBX2
  have hCx0 := sigma_2_extract hInv hTCx0
  have hX1 := sigma_1_extract hInv hTX1
  have hX2 := sigma_1_extract hInv hTX2
  have hE1 := sigma_3_extract hInv hTE1
  have hE2 := sigma_4_extract hInv hTE2
  have hRelCx0 := hBCx0.symm.trans hCx0
  have hRelX1 := hBX1.symm.trans hX1
  have hRelX2 := hBX2.symm.trans hX2
  have hMain := Kvac.honest_issue_extracted_mac_exact gens pp userPk ct1 ct2
    ((resp1.sB - resp2.sB) * invDiff) bInv
    ((resp1.sRIss - resp2.sRIss) * invDiff)
    ((resp1.sBx0 - resp2.sBx0) * invDiff)
    ((resp1.sBx1 - resp2.sBx1) * invDiff)
    ((resp1.sBx2 - resp2.sBx2) * invDiff)
    ((resp1.sBx0Blind - resp2.sBx0Blind) * invDiff)
    hbInv hRelCx0 hRelX1 hRelX2
  dsimp only at hMain ⊢
  refine ⟨hMain.1, ?_⟩
  rw [hU, hE1, hE2]
  exact hMain.2

/-! ### 5. End-to-End ROM Forking Extraction Bounds -/

/--
  A finite Random Oracle Model (ROM) Schnorr prover with `Q` oracle queries,
  tape space `Fin R`, and challenge space `Fin H` mapped injectively into `Scalar q`.
  Because the prover's commitment `ann i r` is fixed before query `i` returns its
  challenge `chalOf h`, any two accepting runs `(i, r, h1)` and `(i, r, h2)` with
  `h1 ≠ h2` share the same commitment `ann i r`.
-/
structure RomSchnorrProver (Q R H : Nat) (q : Nat) [PrimeOrder q] (G : Type) [PrimeGroup G q] where
  Y : G
  chalOf : Fin H → Scalar q
  chalOf_inj : ∀ h1 h2 : Fin H, chalOf h1 = chalOf h2 → h1 = h2
  accQ : Fin Q → Fin R → Fin H → Bool
  ann : Fin Q → Fin R → G
  resp : Fin Q → Fin R → Fin H → Scalar q
  sound_on_acc : ∀ (i : Fin Q) (r : Fin R) (h : Fin H),
    accQ i r h = true → schnorrVerify Y (ann i r) (chalOf h) (resp i r h)

/-- Explicit constructive Schnorr witness extractor on a ROM fork `(i, r, h1, h2)`. -/
def romSchnorrExtract {Q R H : Nat} (P : RomSchnorrProver Q R H q G)
    (i : Fin Q) (r : Fin R) (h1 h2 : Fin H) : Scalar q :=
  let c1 := P.chalOf h1
  let c2 := P.chalOf h2
  (P.resp i r h1 - P.resp i r h2) * scalarInv (c1 - c2)

theorem romSchnorrExtract_valid {Q R H : Nat} (P : RomSchnorrProver Q R H q G)
    (i : Fin Q) (r : Fin R) (h1 h2 : Fin H)
    (hne : h1 ≠ h2) (hAcc1 : P.accQ i r h1 = true) (hAcc2 : P.accQ i r h2 = true) :
    smul (romSchnorrExtract P i r h1 h2) gen = P.Y := by
  have hcNe : P.chalOf h1 ≠ P.chalOf h2 := fun hEq => hne (P.chalOf_inj h1 h2 hEq)
  have hDiffNe : P.chalOf h1 - P.chalOf h2 ≠ 0 := fun h0 => hcNe (Scalar.sub_eq_zero h0)
  have hInv : (P.chalOf h1 - P.chalOf h2) * scalarInv (P.chalOf h1 - P.chalOf h2) = 1 :=
    mul_scalarInv hDiffNe
  exact schnorr_special_soundness_extract P.Y (P.ann i r)
    (P.chalOf h1) (P.chalOf h2) (P.resp i r h1) (P.resp i r h2)
    (scalarInv (P.chalOf h1 - P.chalOf h2)) hcNe hInv
    (P.sound_on_acc i r h1 hAcc1) (P.sound_on_acc i r h2 hAcc2)

/-- Exact count of ROM fork events that constructively extract a valid discrete log `x * G = Y`. -/
def extractedForksCount {Q R H : Nat} [DecidableEq G] (P : RomSchnorrProver Q R H q G) : Nat :=
  ((List.finRange Q).map (fun i =>
    countTrue (forkPairSpace R H) (fun t =>
      decide (t.2.1 ≠ t.2.2) &&
      P.accQ i t.1 t.2.1 &&
      P.accQ i t.1 t.2.2 &&
      decide (smul (romSchnorrExtract P i t.1 t.2.1 t.2.2) gen = P.Y)))).sum

/--
  **Theorem 8 (End-to-End Fixed-Statement Sigma ROM Forking-Table Extraction Bound):**
  Combines `multi_query_forking_lemma_exact`, computable `scalarInv`, and
  `schnorr_special_soundness_extract`: EVERY ordered accepting fork in the fixed-statement
  Bellare–Neven table constructively extracts `x` with `smul x gen = P.Y`, yielding:
    `Q * R * extractedForks + Q * R * totalAcc ≥ totalAcc * totalAcc`.
  (Scope: fixed-statement Bellare–Neven forking table; not full adaptive multi-query RO reprogramming.)
-/
theorem sigma_rom_extraction_bound {Q R H : Nat} [DecidableEq G]
    (P : RomSchnorrProver Q R H q G) :
    let extractedForks := extractedForksCount P
    let totalAcc := totalAccQ P.accQ
    Q * R * extractedForks + Q * R * totalAcc ≥ totalAcc * totalAcc := by
  dsimp only
  have hEq : extractedForksCount P = totalForksQ P.accQ := by
    unfold extractedForksCount totalForksQ
    apply sum_map_congr
    intro i _
    rw [totalForks_eq_ordered_distinct_pairs (P.accQ i)]
    apply countTrue_congr
    intro t _
    cases hNe : decide (t.2.1 ≠ t.2.2)
    · simp
    · cases h1 : P.accQ i t.1 t.2.1
      · simp
      · cases h2 : P.accQ i t.1 t.2.2
        · simp
        · have hNeProp : t.2.1 ≠ t.2.2 := of_decide_eq_true hNe
          have hValid := romSchnorrExtract_valid P i t.1 t.2.1 t.2.2 hNeProp h1 h2
          simp [hValid]
  rw [hEq]
  exact multi_query_forking_lemma_exact P.accQ

/--
  A finite ROM prover for the 9-equation `HonestIssue` Sigma protocol from
  `KvacSoundness.lean` (with non-degenerate `stmt.u ≠ zero` enforced by the verifier).
-/
structure RomHonestIssueProver (Q R H : Nat) (q : Nat) [PrimeOrder q] (G : Type) [PrimeGroup G q] where
  gens : Kvac.KvacGens q G
  pp : Kvac.IssuerPublicParams G
  userPk : G
  ct1 : Kvac.ElGamalCt G
  ct2 : Kvac.ElGamalCt G
  stmt : Kvac.HonestIssueStatement G
  u_ne_zero : stmt.u ≠ zero
  chalOf : Fin H → Scalar q
  chalOf_inj : ∀ h1 h2 : Fin H, chalOf h1 = chalOf h2 → h1 = h2
  accQ : Fin Q → Fin R → Fin H → Bool
  ann : Fin Q → Fin R → Kvac.HonestIssueAnnouncements G
  resp : Fin Q → Fin R → Fin H → Kvac.HonestIssueResponses q
  sound_on_acc : ∀ (i : Fin Q) (r : Fin R) (h : Fin H),
    accQ i r h = true →
    Kvac.verifyHonestIssueAnnouncements gens pp userPk ct1 ct2 stmt (chalOf h) (resp i r h) = ann i r

/-- Explicit constructive `HonestIssue` extractor producing `(b, rIss, sk)` from a ROM fork. -/
def romHonestIssueExtract {Q R H : Nat} (P : RomHonestIssueProver Q R H q G)
    (i : Fin Q) (r : Fin R) (h1 h2 : Fin H) : Scalar q × Scalar q × Kvac.IssuerSecretKey q :=
  let invDiff := scalarInv (P.chalOf h1 - P.chalOf h2)
  let r1 := P.resp i r h1
  let r2 := P.resp i r h2
  let b := (r1.sB - r2.sB) * invDiff
  let rIss := (r1.sRIss - r2.sRIss) * invDiff
  let bInv := scalarInv b
  let bx0 := (r1.sBx0 - r2.sBx0) * invDiff
  let bx1 := (r1.sBx1 - r2.sBx1) * invDiff
  let bx2 := (r1.sBx2 - r2.sBx2) * invDiff
  let bx0Blind := (r1.sBx0Blind - r2.sBx0Blind) * invDiff
  (b, rIss, ⟨bx0 * bInv, bx1 * bInv, bx2 * bInv, bx0Blind * bInv⟩)

theorem romHonestIssueExtract_valid {Q R H : Nat} (P : RomHonestIssueProver Q R H q G)
    (i : Fin Q) (r : Fin R) (h1 h2 : Fin H)
    (hne : h1 ≠ h2) (hAcc1 : P.accQ i r h1 = true) (hAcc2 : P.accQ i r h2 = true) :
    let (b, rIss, sk) := romHonestIssueExtract P i r h1 h2
    Kvac.derivePublicParams P.gens sk = P.pp ∧
    ({ u := P.stmt.u, e1Tilde := P.stmt.e1Tilde, e2Tilde := P.stmt.e2Tilde } : Kvac.BlindIssueResp G) =
      Kvac.issuerBlindIssue sk P.userPk b rIss P.ct1 P.ct2 := by
  have hcNe : P.chalOf h1 ≠ P.chalOf h2 := fun hEq => hne (P.chalOf_inj h1 h2 hEq)
  have hDiffNe : P.chalOf h1 - P.chalOf h2 ≠ 0 := fun h0 => hcNe (Scalar.sub_eq_zero h0)
  let invDiff := scalarInv (P.chalOf h1 - P.chalOf h2)
  have hInv : (P.chalOf h1 - P.chalOf h2) * invDiff = 1 := mul_scalarInv hDiffNe
  have hAnnEq := (P.sound_on_acc i r h1 hAcc1).trans (P.sound_on_acc i r h2 hAcc2).symm
  have hTU : sub (smul (P.resp i r h1).sB (gen : G)) (smul (P.chalOf h1) P.stmt.u) =
             sub (smul (P.resp i r h2).sB gen) (smul (P.chalOf h2) P.stmt.u) :=
    congrArg Kvac.HonestIssueAnnouncements.tU hAnnEq
  have hU := sigma_1_extract hInv hTU
  let b := ((P.resp i r h1).sB - (P.resp i r h2).sB) * invDiff
  have hbNe : b ≠ 0 := by
    intro hb0
    apply P.u_ne_zero
    rw [hU]
    change smul b gen = zero
    rw [hb0, smul_zero]
  have hbInv : b * scalarInv b = 1 := mul_scalarInv hbNe
  exact honest_issue_fork_extracts_issuer_keys P.gens P.pp P.userPk P.ct1 P.ct2 P.stmt (P.ann i r)
    (P.chalOf h1) (P.chalOf h2) invDiff (P.resp i r h1) (P.resp i r h2)
    hcNe hInv (P.sound_on_acc i r h1 hAcc1) (P.sound_on_acc i r h2 hAcc2)
    (scalarInv b) hbInv

/-- Exact count of ROM forks that constructively extract `(b, rIss, sk)` binding `P.pp` and the blind MAC. -/
def extractedHonestIssueForksCount {Q R H : Nat} [DecidableEq G]
    (P : RomHonestIssueProver Q R H q G) : Nat :=
  ((List.finRange Q).map (fun i =>
    countTrue (forkPairSpace R H) (fun t =>
      let res := romHonestIssueExtract P i t.1 t.2.1 t.2.2
      let pp' := Kvac.derivePublicParams P.gens res.2.2
      let resp' := Kvac.issuerBlindIssue res.2.2 P.userPk res.1 res.2.1 P.ct1 P.ct2
      decide (t.2.1 ≠ t.2.2) &&
      P.accQ i t.1 t.2.1 &&
      P.accQ i t.1 t.2.2 &&
      decide (pp'.cX0 = P.pp.cX0 ∧ pp'.x1Pub = P.pp.x1Pub ∧ pp'.x2Pub = P.pp.x2Pub ∧
              resp'.u = P.stmt.u ∧ resp'.e1Tilde = P.stmt.e1Tilde ∧
              resp'.e2Tilde = P.stmt.e2Tilde)))).sum

/--
  **Theorem 9 (End-to-End 9-Equation `HonestIssue` Fixed-Statement ROM Forking-Table Extraction Bound):**
  Combines `multi_query_forking_lemma_exact` with `honest_issue_fork_extracts_issuer_keys`:
  for any fixed-statement Bellare–Neven forking-table prover on the 9-equation `HonestIssue`
  Sigma protocol with `stmt.u ≠ zero`:
    `Q * R * extractedForks + Q * R * totalAcc ≥ totalAcc * totalAcc`.
  (Scope: fixed-statement Bellare–Neven forking table; not full adaptive multi-query RO reprogramming.)
-/
theorem honest_issue_rom_extraction_bound {Q R H : Nat} [DecidableEq G]
    (P : RomHonestIssueProver Q R H q G) :
    let extractedForks := extractedHonestIssueForksCount P
    let totalAcc := totalAccQ P.accQ
    Q * R * extractedForks + Q * R * totalAcc ≥ totalAcc * totalAcc := by
  dsimp only
  have hEq : extractedHonestIssueForksCount P = totalForksQ P.accQ := by
    unfold extractedHonestIssueForksCount totalForksQ
    apply sum_map_congr
    intro i _
    rw [totalForks_eq_ordered_distinct_pairs (P.accQ i)]
    apply countTrue_congr
    intro t _
    cases hNe : decide (t.2.1 ≠ t.2.2)
    · simp
    · cases h1 : P.accQ i t.1 t.2.1
      · simp
      · cases h2 : P.accQ i t.1 t.2.2
        · simp
        · have hNeProp : t.2.1 ≠ t.2.2 := of_decide_eq_true hNe
          have hValid := romHonestIssueExtract_valid P i t.1 t.2.1 t.2.2 hNeProp h1 h2
          rcases hValid with ⟨hPp, hResp⟩
          have h1' : (Kvac.derivePublicParams P.gens (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.2).cX0 = P.pp.cX0 :=
            congrArg Kvac.IssuerPublicParams.cX0 hPp
          have h2' : (Kvac.derivePublicParams P.gens (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.2).x1Pub = P.pp.x1Pub :=
            congrArg Kvac.IssuerPublicParams.x1Pub hPp
          have h3' : (Kvac.derivePublicParams P.gens (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.2).x2Pub = P.pp.x2Pub :=
            congrArg Kvac.IssuerPublicParams.x2Pub hPp
          have h4' : (Kvac.issuerBlindIssue (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.2 P.userPk
                        (romHonestIssueExtract P i t.1 t.2.1 t.2.2).1
                        (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.1 P.ct1 P.ct2).u = P.stmt.u :=
            (congrArg Kvac.BlindIssueResp.u hResp).symm
          have h5' : (Kvac.issuerBlindIssue (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.2 P.userPk
                        (romHonestIssueExtract P i t.1 t.2.1 t.2.2).1
                        (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.1 P.ct1 P.ct2).e1Tilde = P.stmt.e1Tilde :=
            (congrArg Kvac.BlindIssueResp.e1Tilde hResp).symm
          have h6' : (Kvac.issuerBlindIssue (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.2 P.userPk
                        (romHonestIssueExtract P i t.1 t.2.1 t.2.2).1
                        (romHonestIssueExtract P i t.1 t.2.1 t.2.2).2.1 P.ct1 P.ct2).e2Tilde = P.stmt.e2Tilde :=
            (congrArg Kvac.BlindIssueResp.e2Tilde hResp).symm
          simp [h1', h2', h3', h4', h5', h6']
  rw [hEq]
  exact multi_query_forking_lemma_exact P.accQ

end SigmaExtractors

end ArkPrivacy.Forking
