import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Supported
import VCVio.Foundations
import VCVio.CryptoFoundations.GroupModel.MasterBound
import VCVio.CryptoFoundations.GroupModel.GenericHardness
import BarkShieldVcv.AdaptiveSigmaProtocols

/-!
  BarkShieldVcv.AdaptiveKvacAgmRom
  ================================
  Static known-message Generic Group Model (`GroupModel.MasterBound` T8) unforgeability
  for Pedersen-committed `HA-KVAC` & unlocked `CMZ14`, plus a fixed-statement `ShowHidden`
  Σ-protocol witness extraction bridge.

  **Honest scope boundary (`O_CMZ` remains OPEN):**
  - The issued credential table `issued : Fin qIss → F × F × F` is **statically pre-fixed**
    before the adversary runs (no adaptive issuance or `Show` oracle).
  - Models the 7-entry Pedersen-committed base table
    `[G, H, C_x0 = x0·G + x0_blind·H, X1_pub = x1·H, X2_pub = x2·H, X3_pub = x3·H, X3_G = x3·G]`
    plus `[U_k, V_k, R_k]` per issued credential (`7 + 3 * qIss`, all degree `≤ 2`).
    Extra `kvac.rs` issuance transcript points (`P_cx0, P_x1, P_x2, E1_tilde, E2_tilde, s_asp`,
    adaptive `T'_comb`) remain open as `O_CMZ`.
  - `haKvac_show_presentation_extraction_bound` extracts a fixed-statement `ShowHidden`
    linear-matrix witness (not an end-to-end ROM+GGM credential forgery reduction).

  Key theorems:
  1. `haKvac_fresh_forgery_poly_nonzero`: 12-step non-circular monomial elimination proves
     `W = P_V - (X0 + m1*·X1 + m2*·X2)*P_U - lock*·X3` is nonzero of degree `≤ 3`.
  2. `haKvac_static_ggm_unforgeability_bound`: bounds ANY `q_G`-op generic group adversary's
     fresh forgery probability by `((7 + 3*qIss + q_G + 1).choose 2) * (2 / |F|) + 3 / |F|`.
  3. Unlocked `CMZ14` (`lock* = 0`) + concrete `ZMod SECP_N` and `ZMod P521_N` corollaries.
  4. `haKvac_show_presentation_extraction_bound`: fixed-statement `ShowHidden` FS extraction.
-/

namespace BarkShieldVcv.AdaptiveKvacAgmRom

open OracleComp OracleSpec GroupModel MvPolynomial
open scoped ENNReal BigOperators

/-! ### 1. Symbolic `HA-KVAC` / `CMZ14` Variables & Pedersen-Committed Initial Table -/

/-- Hidden discrete-log variables for Pedersen-committed `HA-KVAC` (`qIss` issued credentials). -/
inductive KvacVar (qIss : ℕ) where
  | x0 | x0b | x1 | x2 | x3 | hg
  | b (k : Fin qIss)
  | r (k : Fin qIss)
  deriving DecidableEq

/-- Explicit finite equivalence showing `KvacVar qIss` is finite (`6 + 2*qIss` vars). -/
def kvacVarEquiv (qIss : ℕ) : KvacVar qIss ≃ Fin 6 ⊕ Fin qIss ⊕ Fin qIss where
  toFun
    | .x0 => .inl 0
    | .x0b => .inl 1
    | .x1 => .inl 2
    | .x2 => .inl 3
    | .x3 => .inl 4
    | .hg => .inl 5
    | .b k => .inr (.inl k)
    | .r k => .inr (.inr k)
  invFun
    | .inl 0 => .x0
    | .inl 1 => .x0b
    | .inl 2 => .x1
    | .inl 3 => .x2
    | .inl 4 => .x3
    | .inl 5 => .hg
    | .inr (.inl k) => .b k
    | .inr (.inr k) => .r k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | k | k
    · fin_cases i <;> rfl
    · rfl
    · rfl

instance instFintypeKvacVar (qIss : ℕ) : Fintype (KvacVar qIss) :=
  Fintype.ofEquiv _ (kvacVarEquiv qIss).symm

/-- Real Pedersen-committed `HA-KVAC` public parameters (7 entries, all totalDegree ≤ 2):
    `[G, H, C_x0 = x0·G + x0b·H, X1_pub = x1·H, X2_pub = x2·H, X3_pub = x3·H, X3_G = x3·G]`. -/
noncomputable def basePolys {F : Type} [CommRing F] (qIss : ℕ) :
    List (MvPolynomial (KvacVar qIss) F) :=
  [1,
   X .hg,
   X .x0 + X .x0b * X .hg,
   X .x1 * X .hg,
   X .x2 * X .hg,
   X .x3 * X .hg,
   X .x3]

/-- Symbolic credential `k` tuple: `[U_k, V_k, R_k]`. -/
noncomputable def credPolys {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (k : Fin qIss) :
    List (MvPolynomial (KvacVar qIss) F) :=
  let (m1, m2, lk) := issued k
  [X (.b k),
   (X .x0 + C m1 * X .x1 + C m2 * X .x2) * X (.b k) + C lk * X .x3,
   X (.r k)]

/-- Full initial symbolic table for `qIss` issued `HA-KVAC` credentials (`7 + 3 * qIss` entries). -/
noncomputable def haKvacInitList {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) : List (MvPolynomial (KvacVar qIss) F) :=
  basePolys qIss ++ (List.finRange qIss).flatMap (credPolys issued)

/-- Table wrapper for `GroupModel.runGen`. -/
noncomputable def haKvacInitTbl {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) : Tbl (fun _ : Unit => MvPolynomial (KvacVar qIss) F) :=
  fun _ => haKvacInitList issued

theorem haKvacInitList_length {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) :
    (haKvacInitList issued).length = 7 + 3 * qIss := by
  have hFlat : ((List.finRange qIss).flatMap (credPolys issued)).length = 3 * qIss := by
    rw [List.length_flatMap]
    have hMap : (List.finRange qIss).map (fun k => (credPolys issued k).length) =
        List.replicate qIss 3 := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [credPolys]
    rw [hMap, List.sum_replicate, smul_eq_mul, mul_comm]
  simp [haKvacInitList, basePolys, hFlat]; omega

private theorem totalDegree_X_le {R : Type} [CommSemiring R] {ι : Type} (v : ι) :
    (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
  classical
  by_cases hnt : Nontrivial R
  · rw [totalDegree_X]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : (X v : MvPolynomial ι R) = 0 := Subsingleton.elim _ _
    simp [this]

private abbrev mc {R : Type} [CommSemiring R] {ι : Type}
    (d : ι →₀ ℕ) (p : MvPolynomial ι R) : R := p.coeff d

private theorem mc_add {R : Type} [CommSemiring R] {ι : Type}
    (d : ι →₀ ℕ) (p q : MvPolynomial ι R) : mc d (p + q) = mc d p + mc d q := by
  simp [mc]

private theorem mc_neg {R : Type} [CommRing R] {ι : Type}
    (d : ι →₀ ℕ) (p : MvPolynomial ι R) : mc d (-p) = -mc d p := by
  simp [mc]

private theorem mc_sub {R : Type} [CommRing R] {ι : Type}
    (d : ι →₀ ℕ) (p q : MvPolynomial ι R) : mc d (p - q) = mc d p - mc d q := by
  simp [mc]

private theorem mc_zero {R : Type} [CommSemiring R] {ι : Type}
    (d : ι →₀ ℕ) : mc d (0 : MvPolynomial ι R) = 0 := by
  simp [mc]

private theorem mc_sum {R : Type} [CommSemiring R] {ι α : Type}
    (d : ι →₀ ℕ) (s : Finset α) (f : α → MvPolynomial ι R) :
    mc d (∑ k ∈ s, f k) = ∑ k ∈ s, mc d (f k) := coeff_sum s f d

private theorem mc_C_mul {R : Type} [CommSemiring R] {ι : Type}
    (d : ι →₀ ℕ) (a : R) (p : MvPolynomial ι R) :
    mc d (C a * p) = a * mc d p := coeff_C_mul d a p

private theorem coeff_X_mul_zero {R : Type} [CommSemiring R] {ι : Type}
    (w : ι) (d : ι →₀ ℕ) (p : MvPolynomial ι R) (hw : d w = 0) :
    mc d (X w * p) = 0 := by
  classical
  rw [mc, coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hSum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  have h0 : x.1 w = 0 := by
    have := congrArg (fun f => f w) hSum
    simp only [Finsupp.add_apply, hw] at this
    omega
  have hNe : Finsupp.single w 1 ≠ x.1 := fun hEq => by
    have := congrArg (fun f => f w) hEq
    simp [h0] at this
  rw [coeff_X, ite_eq_right hNe, zero_mul]

private theorem totalDegree_X_mul_X_le {F : Type} [CommRing F] {ι : Type}
    (v₁ v₂ : ι) : (X v₁ * X v₂ : MvPolynomial ι F).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by
    have h1 : (X v₁ : MvPolynomial ι F).totalDegree ≤ 1 := totalDegree_X_le v₁
    have h2 : (X v₂ : MvPolynomial ι F).totalDegree ≤ 1 := totalDegree_X_le v₂
    omega)

theorem haKvacInitTbl_degreeLE {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) :
    DegreeLE (fun _ : Unit => 2) (haKvacInitTbl issued) := by
  intro _ p hp
  have hX1 : ∀ v : KvacVar qIss, (X v : MvPolynomial (KvacVar qIss) F).totalDegree ≤ 1 :=
    fun v => totalDegree_X_le v
  have hCX : ∀ (a : F) (v : KvacVar qIss),
      (C a * X v : MvPolynomial (KvacVar qIss) F).totalDegree ≤ 1 := fun a v => by
    have h1 := totalDegree_mul (C a : MvPolynomial (KvacVar qIss) F) (X v)
    have h2 : (C a : MvPolynomial (KvacVar qIss) F).totalDegree = 0 := totalDegree_C a
    have h3 := hX1 v
    omega
  simp only [haKvacInitTbl, haKvacInitList, basePolys, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatMap, List.mem_finRange, true_and] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, hk⟩
  · simp
  · exact (hX1 _).trans (Nat.le_succ 1)
  · exact (totalDegree_add _ _).trans (max_le ((hX1 _).trans (Nat.le_succ 1))
      (totalDegree_X_mul_X_le _ _))
  · exact totalDegree_X_mul_X_le _ _
  · exact totalDegree_X_mul_X_le _ _
  · exact totalDegree_X_mul_X_le _ _
  · exact (hX1 _).trans (Nat.le_succ 1)
  · simp only [credPolys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (hX1 _).trans (Nat.le_succ 1)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have hLin : (X (.x0 : KvacVar qIss) + C (issued k).1 * X .x1 +
            C (issued k).2.1 * X .x2 : MvPolynomial (KvacVar qIss) F).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le
            ((totalDegree_add _ _).trans (max_le (hX1 _) (hCX _ _)))
            (hCX _ _))
        have hB := hX1 (.b k)
        exact Nat.add_le_add hLin hB
      · exact (hCX _ _).trans (Nat.le_succ 1)
    · exact (hX1 _).trans (Nat.le_succ 1)

/-! ### 2. Linear-Span Preservation Under Generic Group Operations -/

/-- Every entry in the symbolic table lies in the `F`-linear span of `S`. -/
def TableInSpan {F ι : Type} [CommSemiring F]
    (S : Set (MvPolynomial ι F)) (tbl : Tbl (fun _ : Unit => MvPolynomial ι F)) : Prop :=
  ∀ p, p ∈ tbl () → p ∈ Submodule.span F S

theorem tableInSpan_lookup {F ι : Type} [CommSemiring F]
    {S : Set (MvPolynomial ι F)} {tbl : Tbl (fun _ : Unit => MvPolynomial ι F)}
    (h : TableInSpan S tbl) (a : Handle) :
    lookup tbl () a ∈ Submodule.span F S := by
  by_cases ha : a < (tbl ()).length
  · rw [lookup, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    exact h _ (List.getElem_mem ha)
  · rw [lookup, List.getD_eq_default _ _ (Nat.le_of_not_gt ha)]
    exact Submodule.zero_mem _

theorem runGen_tableInSpan {F ι α : Type} [CommSemiring F] [DecidableEq F] [DecidableEq ι]
    (S : Set (MvPolynomial ι F))
    {U : Unit → Type} [∀ u, DecidableEq (U u)]
    (obs : (u : Unit) → MvPolynomial ι F → U u)
    (oa : OracleComp (genSpec F groupSig) α)
    (tbl : Tbl (fun _ : Unit => MvPolynomial ι F)) (htbl : TableInSpan S tbl)
    (z : α × Tbl (fun _ : Unit => MvPolynomial ι F))
    (hz : z ∈ support (runGen (symbolic F groupSig ι) obs oa tbl)) :
    TableInSpan S z.2 := by
  induction oa using OracleComp.inductionOn generalizing tbl with
  | pure a =>
    simp only [runGen, run, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact htbl
  | query_bind t k ih =>
    simp only [runGen, run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    apply ih w.1 w.2 _ hz
    cases t with
    | inl t =>
      cases t with
      | add s a b =>
        cases s
        simp only [QueryImpl.add_apply_inl, impl, push, StateT.run] at hw
        subst w
        intro p hp
        simp only [GroupModel.append, Function.update_self, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact htbl p hp
        · exact Submodule.add_mem _ (tableInSpan_lookup htbl a) (tableInSpan_lookup htbl b)
      | smul s c a =>
        cases s
        simp only [QueryImpl.add_apply_inl, impl, push, StateT.run] at hw
        subst w
        intro p hp
        simp only [GroupModel.append, Function.update_self, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact htbl p hp
        · exact Submodule.smul_mem _ c (tableInSpan_lookup htbl a)
      | eq s a b =>
        have he := impl_table_step (symbolic F groupSig ι) obs (.eq s a b) tbl w hw
        have he' : w.2 = tbl := he
        simpa only [he'] using htbl
      | lin o _ => exact o.elim
      | bil o _ _ => exact o.elim
    | inr t =>
      simpa only [preservesTbl_coins t tbl w hw] using htbl

/-! ### 3. Core 12-Step Non-Circular Algebraic Impossibility Theorem -/

/-- Exact basis decomposition of any polynomial in the `F`-span of `haKvacInitList issued`. -/
structure KvacSpanCoords (F : Type) (qIss : ℕ) where
  c1 : F
  ch : F
  c0 : F
  c1x : F
  c2x : F
  c3h : F
  c3g : F
  cb : Fin qIss → F
  cv : Fin qIss → F
  cr : Fin qIss → F

/-- Reconstruct a polynomial from its `KvacSpanCoords`. -/
noncomputable def KvacSpanCoords.evalPoly {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    MvPolynomial (KvacVar qIss) F :=
  C c.c1 +
    C c.ch * X .hg +
    C c.c0 * (X .x0 + X .x0b * X .hg) +
    C c.c1x * (X .x1 * X .hg) +
    C c.c2x * (X .x2 * X .hg) +
    C c.c3h * (X .x3 * X .hg) +
    C c.c3g * X .x3 +
    (∑ k : Fin qIss, C (c.cb k) * X (.b k)) +
    (∑ k : Fin qIss, C (c.cv k) *
      ((X .x0 + C (issued k).1 * X .x1 + C (issued k).2.1 * X .x2) * X (.b k) +
        C (issued k).2.2 * X .x3)) +
    (∑ k : Fin qIss, C (c.cr k) * X (.r k))

private noncomputable def mon {qIss : ℕ} (v : KvacVar qIss) : KvacVar qIss →₀ ℕ :=
  Finsupp.single v 1

/-- Every element in `Submodule.span F {p | p ∈ haKvacInitList issued}` has explicit
    `KvacSpanCoords`. -/
theorem exists_coords_of_mem_span {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) {p : MvPolynomial (KvacVar qIss) F}
    (hp : p ∈ Submodule.span F {q | q ∈ haKvacInitList issued}) :
    ∃ c : KvacSpanCoords F qIss, p = c.evalPoly issued := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro q hq
    simp only [Set.mem_ofPred_eq, haKvacInitList, basePolys, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatMap, List.mem_finRange, true_and] at hq
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, hk⟩
    · exact ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, by simp [KvacSpanCoords.evalPoly]⟩
    · exact ⟨⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩, by simp [KvacSpanCoords.evalPoly]⟩
    · exact ⟨⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩, by simp [KvacSpanCoords.evalPoly]⟩
    · exact ⟨⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩, by simp [KvacSpanCoords.evalPoly]⟩
    · exact ⟨⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩, by simp [KvacSpanCoords.evalPoly]⟩
    · exact ⟨⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩, by simp [KvacSpanCoords.evalPoly]⟩
    · exact ⟨⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩, by simp [KvacSpanCoords.evalPoly]⟩
    · simp only [credPolys, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, Pi.single k 1, 0, 0⟩, by
          simp [KvacSpanCoords.evalPoly, Pi.single_apply]⟩
      · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, Pi.single k 1, 0⟩, by
          simp [KvacSpanCoords.evalPoly, Pi.single_apply]⟩
      · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, Pi.single k 1⟩, by
          simp [KvacSpanCoords.evalPoly, Pi.single_apply]⟩
  · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, by simp [KvacSpanCoords.evalPoly]⟩
  · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨⟨cx.c1 + cy.c1, cx.ch + cy.ch, cx.c0 + cy.c0, cx.c1x + cy.c1x,
      cx.c2x + cy.c2x, cx.c3h + cy.c3h, cx.c3g + cy.c3g,
      cx.cb + cy.cb, cx.cv + cy.cv, cx.cr + cy.cr⟩, ?_⟩
    simp only [KvacSpanCoords.evalPoly, map_add, add_mul, Pi.add_apply, Finset.sum_add_distrib]
    abel
  · rintro a x _ ⟨cx, rfl⟩
    refine ⟨⟨a * cx.c1, a * cx.ch, a * cx.c0, a * cx.c1x,
      a * cx.c2x, a * cx.c3h, a * cx.c3g,
      a • cx.cb, a • cx.cv, a • cx.cr⟩, ?_⟩
    simp only [KvacSpanCoords.evalPoly, Algebra.smul_def, algebraMap_eq,
      Pi.smul_apply, map_mul, Finset.mul_sum, mul_add, add_mul, mul_assoc]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]

private theorem coeff_X_mul_eq {F : Type} [CommRing F] {qIss : ℕ}
    (w : KvacVar qIss) (d : KvacVar qIss →₀ ℕ) (p : MvPolynomial (KvacVar qIss) F) :
    mc d (X w * p) = if d w ≠ 0 then mc (d - mon w) p else 0 := by
  by_cases hw : d w ≠ 0
  · rw [ite_eq_left hw]
    have hPos : 0 < d w := Nat.pos_of_ne_zero hw
    have hAdd : d = Finsupp.single w 1 + (d - mon w) := by
      ext v
      by_cases hvw : v = w
      · subst hvw
        simp only [mon, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
        omega
      · simp [mon, hvw]
    conv_lhs => rw [mc, hAdd, coeff_X_mul]
  · rw [ite_eq_right hw]
    exact coeff_X_mul_zero w d p (not_not.mp hw)

private theorem coeff_evalPoly_eq {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) (d : KvacVar qIss →₀ ℕ) :
    mc d (c.evalPoly issued) =
      (if d = 0 then c.c1 else 0) +
      (if d = mon .hg then c.ch else 0) +
      (if d = mon .x0 then c.c0 else 0) +
      (if d = mon .x0b + mon .hg then c.c0 else 0) +
      (if d = mon .x1 + mon .hg then c.c1x else 0) +
      (if d = mon .x2 + mon .hg then c.c2x else 0) +
      (if d = mon .x3 + mon .hg then c.c3h else 0) +
      (if d = mon .x3 then c.c3g + ∑ k : Fin qIss, c.cv k * (issued k).2.2 else 0) +
      (∑ k : Fin qIss, if d = mon (.b k) then c.cb k else 0) +
      (∑ k : Fin qIss, if d = mon .x0 + mon (.b k) then c.cv k else 0) +
      (∑ k : Fin qIss, if d = mon .x1 + mon (.b k) then c.cv k * (issued k).1 else 0) +
      (∑ k : Fin qIss, if d = mon .x2 + mon (.b k) then c.cv k * (issued k).2.1 else 0) +
      (∑ k : Fin qIss, if d = mon (.r k) then c.cr k else 0) := by
  have hS : ∀ (a : F) (m : KvacVar qIss →₀ ℕ),
      mc d (C a * monomial m (1 : F)) = if d = m then a else 0 := by
    intro a m
    rw [mc_C_mul, mc, coeff_monomial]
    by_cases h : d = m
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  have h1 : mc d (C c.c1 : MvPolynomial (KvacVar qIss) F) = if d = 0 then c.c1 else 0 := by
    rw [mc, coeff_C]
    by_cases h : d = 0
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  have hX : ∀ (a : F) (v : KvacVar qIss),
      mc d (C a * X v : MvPolynomial (KvacVar qIss) F) = if d = mon v then a else 0 := by
    intro a v
    exact hS a (mon v)
  have hXX : ∀ (a : F) (v1 v2 : KvacVar qIss),
      mc d (C a * (X v1 * X v2) : MvPolynomial (KvacVar qIss) F) =
        if d = mon v1 + mon v2 then a else 0 := by
    intro a v1 v2
    have hEq : (X v1 * X v2 : MvPolynomial (KvacVar qIss) F) = monomial (mon v1 + mon v2) 1 := by
      change monomial (Finsupp.single v1 1) (1 : F) * monomial (Finsupp.single v2 1) 1 = _
      simp [mon, monomial_mul_monomial]
    rw [hEq]
    exact hS a (mon v1 + mon v2)
  have hEval : c.evalPoly issued =
      C c.c1 +
      C c.ch * X .hg +
      (C c.c0 * X .x0 + C c.c0 * (X .x0b * X .hg)) +
      C c.c1x * (X .x1 * X .hg) +
      C c.c2x * (X .x2 * X .hg) +
      C c.c3h * (X .x3 * X .hg) +
      C c.c3g * X .x3 +
      (∑ k : Fin qIss, C (c.cb k) * X (.b k)) +
      (∑ k : Fin qIss,
        (C (c.cv k) * (X .x0 * X (.b k)) +
         C (c.cv k * (issued k).1) * (X .x1 * X (.b k)) +
         C (c.cv k * (issued k).2.1) * (X .x2 * X (.b k)) +
         C (c.cv k * (issued k).2.2) * X .x3)) +
      (∑ k : Fin qIss, C (c.cr k) * X (.r k)) := by
    unfold KvacSpanCoords.evalPoly
    have hV : ∀ k : Fin qIss,
        C (c.cv k) *
          ((X KvacVar.x0 + C (issued k).1 * X KvacVar.x1 + C (issued k).2.1 * X KvacVar.x2) *
              X (KvacVar.b k) +
            C (issued k).2.2 * X KvacVar.x3) =
        C (c.cv k) * (X KvacVar.x0 * X (KvacVar.b k)) +
          C (c.cv k * (issued k).1) * (X KvacVar.x1 * X (KvacVar.b k)) +
          C (c.cv k * (issued k).2.1) * (X KvacVar.x2 * X (KvacVar.b k)) +
          C (c.cv k * (issued k).2.2) * X KvacVar.x3 := by
      intro k; simp only [map_mul]; ring
    simp_rw [hV]
    ring
  rw [hEval]
  simp only [mc_add, mc_sum, h1, hX, hXX, Finset.sum_add_distrib]
  have hX3Sum :
      (∑ k : Fin qIss, if d = mon .x3 then c.cv k * (issued k).2.2 else 0) =
      if d = mon .x3 then ∑ k : Fin qIss, c.cv k * (issued k).2.2 else 0 := by
    by_cases hd : d = mon .x3
    · rw [ite_eq_left hd]; simp [hd]
    · rw [ite_eq_right hd]; simp [hd]
  rw [hX3Sum]
  by_cases hd3 : d = mon .x3
  · simp only [hd3, ↓reduceIte]; ring
  · simp only [hd3, ↓reduceIte]; ring

private theorem mon_ne_of_apply {qIss : ℕ} {d₁ d₂ : KvacVar qIss →₀ ℕ} (w : KvacVar qIss)
    (h : d₁ w ≠ d₂ w) : d₁ ≠ d₂ :=
  fun hEq => h (congrArg (fun f => f w) hEq)

private theorem sum_if_eq_zero {qIss : ℕ} {α F : Type} [Fintype α] [AddCommMonoid F]
    {d : KvacVar qIss →₀ ℕ} {f : α → KvacVar qIss →₀ ℕ} {g : α → F}
    (h : ∀ k, d ≠ f k) : (∑ k : α, if d = f k then g k else 0) = 0 :=
  Finset.sum_eq_zero fun k _ => ite_eq_right (h k)

private theorem sum_if_eq_single {qIss : ℕ} {F : Type} [AddCommMonoid F]
    (k₀ : Fin qIss) {d : KvacVar qIss →₀ ℕ}
    {f : Fin qIss → KvacVar qIss →₀ ℕ} {g : Fin qIss → F}
    (hHit : d = f k₀) (hMiss : ∀ k : Fin qIss, k ≠ k₀ → d ≠ f k) :
    (∑ k : Fin qIss, if d = f k then g k else 0) = g k₀ := by
  rw [Finset.sum_eq_single k₀]
  · exact ite_eq_left hHit
  · intro k _ hk; exact ite_eq_right (hMiss k hk)
  · intro hk; exact False.elim (hk (Finset.mem_univ k₀))

private theorem mc_evalPoly_zero_of_miss {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) (d : KvacVar qIss →₀ ℕ)
    (h1 : d ≠ 0) (h2 : d ≠ mon .hg) (h3 : d ≠ mon .x0) (h4 : d ≠ mon .x0b + mon .hg)
    (h5 : d ≠ mon .x1 + mon .hg) (h6 : d ≠ mon .x2 + mon .hg) (h7 : d ≠ mon .x3 + mon .hg)
    (h8 : d ≠ mon .x3) (h9 : ∀ k, d ≠ mon (.b k)) (h10 : ∀ k, d ≠ mon .x0 + mon (.b k))
    (h11 : ∀ k, d ≠ mon .x1 + mon (.b k)) (h12 : ∀ k, d ≠ mon .x2 + mon (.b k))
    (h13 : ∀ k, d ≠ mon (.r k)) :
    mc d (c.evalPoly issued) = 0 := by
  rw [coeff_evalPoly_eq, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8,
    sum_if_eq_zero h9, sum_if_eq_zero h10, sum_if_eq_zero h11,
    sum_if_eq_zero h12, sum_if_eq_zero h13]
  simp

private theorem mc_evalPoly_x0_bk {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) (k : Fin qIss) :
    mc (mon .x0 + mon (.b k)) (c.evalPoly issued) = c.cv k := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_single (f := fun j => mon .x0 + mon (.b j)) k rfl (fun j hj => mon_ne_of_apply (.b k) (by simp [mon, hj])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon]))]
  simp

private theorem mc_evalPoly_x1_bk {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) (k : Fin qIss) :
    mc (mon .x1 + mon (.b k)) (c.evalPoly issued) = c.cv k * (issued k).1 := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_single (f := fun j => mon .x1 + mon (.b j)) k rfl (fun j hj => mon_ne_of_apply (.b k) (by simp [mon, hj])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon]))]
  simp

private theorem mc_evalPoly_x2_bk {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) (k : Fin qIss) :
    mc (mon .x2 + mon (.b k)) (c.evalPoly issued) = c.cv k * (issued k).2.1 := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_single (f := fun j => mon .x2 + mon (.b j)) k rfl (fun j hj => mon_ne_of_apply (.b k) (by simp [mon, hj])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon]))]
  simp

private theorem mc_evalPoly_x0b_hg {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc (mon .x0b + mon .hg) (c.evalPoly issued) = c.c0 := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    ite_eq_left rfl,
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0b (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0b (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0b (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0b (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0b (by simp [mon]))]
  simp

private theorem mc_evalPoly_x1_hg {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc (mon .x1 + mon .hg) (c.evalPoly issued) = c.c1x := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_left rfl,
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .hg (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon]))]
  simp

private theorem mc_evalPoly_x2_hg {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc (mon .x2 + mon .hg) (c.evalPoly issued) = c.c2x := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_left rfl,
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .hg (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon]))]
  simp

private theorem mc_evalPoly_x3_hg {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc (mon .x3 + mon .hg) (c.evalPoly issued) = c.c3h := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_left rfl,
    ite_eq_right (mon_ne_of_apply .hg (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon]))]
  simp

private theorem mc_evalPoly_x3 {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc (mon .x3) (c.evalPoly issued) = c.c3g + ∑ k : Fin qIss, c.cv k * (issued k).2.2 := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .hg (by simp [mon])),
    ite_eq_left rfl,
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x3 (by simp [mon]))]
  simp

private theorem mc_evalPoly_hg {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc (mon .hg) (c.evalPoly issued) = c.ch := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .hg (by simp [mon])),
    ite_eq_left rfl,
    ite_eq_right (mon_ne_of_apply .hg (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .hg (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .hg (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .hg (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .hg (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .hg (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .hg (by simp [mon]))]
  simp

private theorem mc_evalPoly_rk {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) (k : Fin qIss) :
    mc (mon (.r k)) (c.evalPoly issued) = c.cr k := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply (.r k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.r k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.r k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.r k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.r k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.r k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.r k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.r k) (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply (.r k) (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply (.r k) (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply (.r k) (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply (.r k) (by simp [mon])),
    sum_if_eq_single (f := fun j => mon (.r j)) k rfl (fun j hj => mon_ne_of_apply (.r k) (by simp [mon, hj]))]
  simp

private theorem mc_evalPoly_x0 {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc (mon .x0) (c.evalPoly issued) = c.c0 := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_left rfl,
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply (.b j) (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon]))]
  simp

private theorem mc_evalPoly_zero {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc 0 (c.evalPoly issued) = c.c1 := by
  rw [coeff_evalPoly_eq,
    ite_eq_left rfl,
    ite_eq_right (mon_ne_of_apply .hg (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x0b (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x1 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x2 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    ite_eq_right (mon_ne_of_apply .x3 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply (.b j) (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply (.r j) (by simp [mon]))]
  simp

private theorem mc_evalPoly_bk {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) (k : Fin qIss) :
    mc (mon (.b k)) (c.evalPoly issued) = c.cb k := by
  rw [coeff_evalPoly_eq,
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    ite_eq_right (mon_ne_of_apply (.b k) (by simp [mon])),
    sum_if_eq_single (f := fun j => mon (.b j)) k rfl (fun j hj => mon_ne_of_apply (.b k) (by simp [mon, hj])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x0 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x1 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply .x2 (by simp [mon])),
    sum_if_eq_zero (fun j => mon_ne_of_apply (.r j) (by simp [mon]))]
  simp

private theorem mc_evalPoly_x0_hg {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (c : KvacSpanCoords F qIss) :
    mc (mon .x0 + mon .hg) (c.evalPoly issued) = 0 :=
  mc_evalPoly_zero_of_miss issued c (mon .x0 + mon .hg)
    (mon_ne_of_apply .x0 (by simp [mon])) (mon_ne_of_apply .x0 (by simp [mon]))
    (mon_ne_of_apply .hg (by simp [mon])) (mon_ne_of_apply .x0 (by simp [mon]))
    (mon_ne_of_apply .x0 (by simp [mon])) (mon_ne_of_apply .x0 (by simp [mon]))
    (mon_ne_of_apply .x0 (by simp [mon])) (mon_ne_of_apply .x0 (by simp [mon]))
    (fun j => mon_ne_of_apply .x0 (by simp [mon]))
    (fun j => mon_ne_of_apply .hg (by simp [mon]))
    (fun j => mon_ne_of_apply .x0 (by simp [mon]))
    (fun j => mon_ne_of_apply .x0 (by simp [mon]))
    (fun j => mon_ne_of_apply .x0 (by simp [mon]))

/-- **12-Step Non-Circular Monomial Elimination for Pedersen-Committed `HA-KVAC`:**
    If `W = v.evalPoly - (X0 + m1·X1 + m2·X2) * u.evalPoly - lk·X3 = 0`, then every
    coordinate of `u` except `u.cb` vanishes identically, `v.cv = u.cb`, and every active
    `k` with `u.cb k ≠ 0` must match `(m1, m2) = ((issued k).1, (issued k).2.1)`. -/
private theorem coeff_evalPoly_add_lin {F : Type} [CommRing F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F) (u v : KvacSpanCoords F qIss) (m1 m2 lk : F) :
    let W := v.evalPoly issued - (X .x0 + C m1 * X .x1 + C m2 * X .x2) * u.evalPoly issued -
      C lk * X .x3
    (W = 0 →
      u.c1 = 0 ∧ u.ch = 0 ∧ u.c0 = 0 ∧ u.c1x = 0 ∧ u.c2x = 0 ∧ u.c3h = 0 ∧ u.c3g = 0 ∧
      (∀ k, u.cv k = 0) ∧ (∀ k, u.cr k = 0) ∧
      (∀ k, v.cv k = u.cb k) ∧
      (∀ k, u.cb k * (issued k).1 = u.cb k * m1) ∧
      (∀ k, u.cb k * (issued k).2.1 = u.cb k * m2)) := by
  intro W hW
  have hExpand : ∀ d : KvacVar qIss →₀ ℕ,
      mc d (v.evalPoly issued) -
        (mc d (X .x0 * u.evalPoly issued) +
         m1 * mc d (X .x1 * u.evalPoly issued) +
         m2 * mc d (X .x2 * u.evalPoly issued)) -
        (if d = mon .x3 then lk else 0) = 0 := by
    intro d
    have h : mc d W = 0 := by rw [hW, mc_zero]
    have hLk : mc d (C lk * X .x3 : MvPolynomial (KvacVar qIss) F) =
        if d = mon .x3 then lk else 0 := by
      rw [mc_C_mul, mc, coeff_X]
      by_cases hd : d = mon .x3
      · rw [ite_eq_left (by simpa [mon] using hd.symm), ite_eq_left hd, mul_one]
      · rw [ite_eq_right (by simpa [mon] using Ne.symm hd), ite_eq_right hd, mul_zero]
    have hW_eq : mc d W =
        mc d (v.evalPoly issued) -
          (mc d (X .x0 * u.evalPoly issued) +
           m1 * mc d (X .x1 * u.evalPoly issued) +
           m2 * mc d (X .x2 * u.evalPoly issued)) -
          mc d (C lk * X .x3) := by
      simp only [W, add_mul, mul_assoc, mc_sub, mc_add, mc_C_mul]
    rw [hW_eq, hLk] at h
    exact h
  -- Step 1: `d = x0 + x0 + b k` ⇒ `u.cv k = 0`
  have huCv : ∀ k : Fin qIss, u.cv k = 0 := by
    intro k
    let d := mon (.x0 : KvacVar qIss) + mon .x0 + mon (.b k)
    have h := hExpand d
    have hVd : mc d (v.evalPoly issued) = 0 :=
      mc_evalPoly_zero_of_miss issued v d
        (mon_ne_of_apply .x0 (by simp [d, mon])) (mon_ne_of_apply .x0 (by simp [d, mon]))
        (mon_ne_of_apply .x0 (by simp [d, mon])) (mon_ne_of_apply .x0 (by simp [d, mon]))
        (mon_ne_of_apply .x0 (by simp [d, mon])) (mon_ne_of_apply .x0 (by simp [d, mon]))
        (mon_ne_of_apply .x0 (by simp [d, mon])) (mon_ne_of_apply .x0 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0 (by simp [d, mon]))
    have hSub : d - mon .x0 = mon .x0 + mon (.b k) := by
      ext w; simp [d, mon]; omega
    rw [hVd, ite_eq_right (mon_ne_of_apply .x0 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub, mc_evalPoly_x0_bk] at h
    simpa using h
  -- Step 2: `d = x0 + x0b + hg` ⇒ `u.c0 = 0`
  have huC0 : u.c0 = 0 := by
    let d := mon (.x0 : KvacVar qIss) + mon .x0b + mon .hg
    have h := hExpand d
    have hVd : mc d (v.evalPoly issued) = 0 :=
      mc_evalPoly_zero_of_miss issued v d
        (mon_ne_of_apply .x0b (by simp [d, mon])) (mon_ne_of_apply .x0b (by simp [d, mon]))
        (mon_ne_of_apply .x0b (by simp [d, mon])) (mon_ne_of_apply .x0 (by simp [d, mon]))
        (mon_ne_of_apply .x0b (by simp [d, mon])) (mon_ne_of_apply .x0b (by simp [d, mon]))
        (mon_ne_of_apply .x0b (by simp [d, mon])) (mon_ne_of_apply .x0b (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0b (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0b (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0b (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0b (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0b (by simp [d, mon]))
    have hSub : d - mon .x0 = mon .x0b + mon .hg := by
      ext w; simp [d, mon]; omega
    rw [hVd, ite_eq_right (mon_ne_of_apply .x0b (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub, mc_evalPoly_x0b_hg] at h
    simpa using h
  -- Step 3: `d = x0 + x1 + hg` ⇒ `u.c1x = 0`
  have huC1x : u.c1x = 0 := by
    let d := mon (.x0 : KvacVar qIss) + mon .x1 + mon .hg
    have h := hExpand d
    have hVd : mc d (v.evalPoly issued) = 0 :=
      mc_evalPoly_zero_of_miss issued v d
        (mon_ne_of_apply .x1 (by simp [d, mon])) (mon_ne_of_apply .x1 (by simp [d, mon]))
        (mon_ne_of_apply .x1 (by simp [d, mon])) (mon_ne_of_apply .x1 (by simp [d, mon]))
        (mon_ne_of_apply .x0 (by simp [d, mon])) (mon_ne_of_apply .x1 (by simp [d, mon]))
        (mon_ne_of_apply .x1 (by simp [d, mon])) (mon_ne_of_apply .x1 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x1 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x1 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .hg (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x1 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x1 (by simp [d, mon]))
    have hSub0 : d - mon .x0 = mon .x1 + mon .hg := by
      ext w; simp [d, mon]; omega
    have hSub1 : d - mon .x1 = mon .x0 + mon .hg := by
      ext w; simp [d, mon]; omega
    rw [hVd, ite_eq_right (mon_ne_of_apply .x1 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub0, hSub1, mc_evalPoly_x1_hg, mc_evalPoly_x0_hg] at h
    simpa using h
  -- Step 4: `d = x0 + x2 + hg` ⇒ `u.c2x = 0`
  have huC2x : u.c2x = 0 := by
    let d := mon (.x0 : KvacVar qIss) + mon .x2 + mon .hg
    have h := hExpand d
    have hVd : mc d (v.evalPoly issued) = 0 :=
      mc_evalPoly_zero_of_miss issued v d
        (mon_ne_of_apply .x2 (by simp [d, mon])) (mon_ne_of_apply .x2 (by simp [d, mon]))
        (mon_ne_of_apply .x2 (by simp [d, mon])) (mon_ne_of_apply .x2 (by simp [d, mon]))
        (mon_ne_of_apply .x2 (by simp [d, mon])) (mon_ne_of_apply .x0 (by simp [d, mon]))
        (mon_ne_of_apply .x2 (by simp [d, mon])) (mon_ne_of_apply .x2 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x2 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x2 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x2 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .hg (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x2 (by simp [d, mon]))
    have hSub0 : d - mon .x0 = mon .x2 + mon .hg := by
      ext w; simp [d, mon]; omega
    have hSub2 : d - mon .x2 = mon .x0 + mon .hg := by
      ext w; simp [d, mon]; omega
    rw [hVd, ite_eq_right (mon_ne_of_apply .x2 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_left (by simp [d, mon]),
      hSub0, hSub2, mc_evalPoly_x2_hg, mc_evalPoly_x0_hg] at h
    simpa using h
  -- Step 5: `d = x0 + x3 + hg` ⇒ `u.c3h = 0`
  have huC3h : u.c3h = 0 := by
    let d := mon (.x0 : KvacVar qIss) + mon .x3 + mon .hg
    have h := hExpand d
    have hVd : mc d (v.evalPoly issued) = 0 :=
      mc_evalPoly_zero_of_miss issued v d
        (mon_ne_of_apply .x3 (by simp [d, mon])) (mon_ne_of_apply .x3 (by simp [d, mon]))
        (mon_ne_of_apply .x3 (by simp [d, mon])) (mon_ne_of_apply .x3 (by simp [d, mon]))
        (mon_ne_of_apply .x3 (by simp [d, mon])) (mon_ne_of_apply .x3 (by simp [d, mon]))
        (mon_ne_of_apply .x0 (by simp [d, mon])) (mon_ne_of_apply .x0 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
    have hSub0 : d - mon .x0 = mon .x3 + mon .hg := by
      ext w; simp [d, mon]; omega
    rw [hVd, ite_eq_right (mon_ne_of_apply .x0 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub0, mc_evalPoly_x3_hg] at h
    simpa using h
  -- Step 6: `d = x0 + x3` ⇒ `u.c3g = 0` (uses `u.cv = 0`)
  have huC3g : u.c3g = 0 := by
    let d := mon (.x0 : KvacVar qIss) + mon .x3
    have h := hExpand d
    have hVd : mc d (v.evalPoly issued) = 0 :=
      mc_evalPoly_zero_of_miss issued v d
        (mon_ne_of_apply .x3 (by simp [d, mon])) (mon_ne_of_apply .x3 (by simp [d, mon]))
        (mon_ne_of_apply .x3 (by simp [d, mon])) (mon_ne_of_apply .x3 (by simp [d, mon]))
        (mon_ne_of_apply .x3 (by simp [d, mon])) (mon_ne_of_apply .x3 (by simp [d, mon]))
        (mon_ne_of_apply .hg (by simp [d, mon])) (mon_ne_of_apply .x0 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x3 (by simp [d, mon]))
    have hSub0 : d - mon .x0 = mon .x3 := by
      ext w; simp [d, mon]
    rw [hVd, ite_eq_right (mon_ne_of_apply .x0 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub0, mc_evalPoly_x3] at h
    simp [huCv] at h
    exact h
  -- Step 7: `d = x0 + hg` ⇒ `u.ch = 0`
  have huCh : u.ch = 0 := by
    let d := mon (.x0 : KvacVar qIss) + mon .hg
    have h := hExpand d
    have hSub0 : d - mon .x0 = mon .hg := by
      ext w; simp [d, mon]
    rw [mc_evalPoly_x0_hg, ite_eq_right (mon_ne_of_apply .x0 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub0, mc_evalPoly_hg] at h
    simpa using h
  -- Step 8: `d = x0 + r k` ⇒ `u.cr k = 0`
  have huCr : ∀ k : Fin qIss, u.cr k = 0 := by
    intro k
    let d := mon (.x0 : KvacVar qIss) + mon (.r k)
    have h := hExpand d
    have hVd : mc d (v.evalPoly issued) = 0 :=
      mc_evalPoly_zero_of_miss issued v d
        (mon_ne_of_apply (.r k) (by simp [d, mon])) (mon_ne_of_apply (.r k) (by simp [d, mon]))
        (mon_ne_of_apply (.r k) (by simp [d, mon])) (mon_ne_of_apply (.r k) (by simp [d, mon]))
        (mon_ne_of_apply (.r k) (by simp [d, mon])) (mon_ne_of_apply (.r k) (by simp [d, mon]))
        (mon_ne_of_apply (.r k) (by simp [d, mon])) (mon_ne_of_apply (.r k) (by simp [d, mon]))
        (fun j => mon_ne_of_apply (.r k) (by simp [d, mon]))
        (fun j => mon_ne_of_apply (.r k) (by simp [d, mon]))
        (fun j => mon_ne_of_apply (.r k) (by simp [d, mon]))
        (fun j => mon_ne_of_apply (.r k) (by simp [d, mon]))
        (fun j => mon_ne_of_apply .x0 (by simp [d, mon]))
    have hSub0 : d - mon .x0 = mon (.r k) := by
      ext w; simp [d, mon]
    rw [hVd, ite_eq_right (mon_ne_of_apply (.r k) (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub0, mc_evalPoly_rk] at h
    simpa using h
  -- Step 9: `d = x0b + hg` ⇒ `v.c0 = 0`
  have hvC0 : v.c0 = 0 := by
    let d := mon (.x0b : KvacVar qIss) + mon .hg
    have h := hExpand d
    rw [mc_evalPoly_x0b_hg, ite_eq_right (mon_ne_of_apply .x0b (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon])] at h
    simpa using h
  -- Step 10: `d = x0` ⇒ `u.c1 = 0` (uses `v.c0 = 0`)
  have huC1 : u.c1 = 0 := by
    let d := mon (.x0 : KvacVar qIss)
    have h := hExpand d
    have hSub0 : d - mon .x0 = 0 := by simp [d]
    rw [mc_evalPoly_x0, hvC0, ite_eq_right (mon_ne_of_apply .x0 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub0, mc_evalPoly_zero] at h
    simpa using h
  -- Step 11: `d = x0 + b k` ⇒ `v.cv k = u.cb k`
  have hvCv : ∀ k : Fin qIss, v.cv k = u.cb k := by
    intro k
    let d := mon (.x0 : KvacVar qIss) + mon (.b k)
    have h := hExpand d
    have hSub0 : d - mon .x0 = mon (.b k) := by
      ext w; simp [d, mon]
    rw [mc_evalPoly_x0_bk, ite_eq_right (mon_ne_of_apply .x0 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub0, mc_evalPoly_bk] at h
    exact sub_eq_zero.mp (by simpa using h)
  -- Step 12a: `d = x1 + b k` ⇒ `u.cb k * (issued k).1 = u.cb k * m1`
  have hM1 : ∀ k : Fin qIss, u.cb k * (issued k).1 = u.cb k * m1 := by
    intro k
    let d := mon (.x1 : KvacVar qIss) + mon (.b k)
    have h := hExpand d
    have hSub1 : d - mon .x1 = mon (.b k) := by
      ext w; simp [d, mon]
    rw [mc_evalPoly_x1_bk, hvCv k, ite_eq_right (mon_ne_of_apply .x1 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_right (by simp [d, mon]),
      ite_eq_left (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      hSub1, mc_evalPoly_bk] at h
    have hEq : u.cb k * (issued k).1 = m1 * u.cb k := sub_eq_zero.mp (by simpa using h)
    rw [hEq, mul_comm]
  -- Step 12b: `d = x2 + b k` ⇒ `u.cb k * (issued k).2.1 = u.cb k * m2`
  have hM2 : ∀ k : Fin qIss, u.cb k * (issued k).2.1 = u.cb k * m2 := by
    intro k
    let d := mon (.x2 : KvacVar qIss) + mon (.b k)
    have h := hExpand d
    have hSub2 : d - mon .x2 = mon (.b k) := by
      ext w; simp [d, mon]
    rw [mc_evalPoly_x2_bk, hvCv k, ite_eq_right (mon_ne_of_apply .x2 (by simp [d, mon])),
      coeff_X_mul_eq, coeff_X_mul_eq, coeff_X_mul_eq,
      ite_eq_right (by simp [d, mon]),
      ite_eq_right (by simp [d, mon]),
      ite_eq_left (by simp [d, mon]),
      hSub2, mc_evalPoly_bk] at h
    have hEq : u.cb k * (issued k).2.1 = m2 * u.cb k := sub_eq_zero.mp (by simpa using h)
    rw [hEq, mul_comm]
  exact ⟨huC1, huCh, huC0, huC1x, huC2x, huC3h, huC3g, huCv, huCr, hvCv, hM1, hM2⟩

/-- **Core Algebraic Impossibility Theorem (`HA-KVAC` & `CMZ14`):**
    For any `pU, pV` in the linear span of the Pedersen-committed `haKvacInitList issued`
    with `pU ≠ 0` and any fresh `(m1*, m2*)` (`∀ k, (m1*, m2*) ≠ (m1_k, m2_k)`),
    `W = pV - (X0 + m1*·X1 + m2*·X2) * pU - lock*·X3` is nonzero of degree `≤ 3`. -/
theorem haKvac_fresh_forgery_poly_nonzero {F : Type} [Field F] {qIss : ℕ}
    (issued : Fin qIss → F × F × F)
    {pU pV : MvPolynomial (KvacVar qIss) F}
    (hU : pU ∈ Submodule.span F {q | q ∈ haKvacInitList issued})
    (hV : pV ∈ Submodule.span F {q | q ∈ haKvacInitList issued})
    (hUNe : pU ≠ 0) (m1 m2 lk : F)
    (hFresh : ∀ k : Fin qIss, (m1, m2) ≠ ((issued k).1, (issued k).2.1)) :
    let W := pV - (X .x0 + C m1 * X .x1 + C m2 * X .x2) * pU - C lk * X .x3
    W ≠ 0 ∧ W.totalDegree ≤ 3 := by
  intro W
  refine ⟨?_, ?_⟩
  · intro hW
    obtain ⟨u, rfl⟩ := exists_coords_of_mem_span issued hU
    obtain ⟨v, rfl⟩ := exists_coords_of_mem_span issued hV
    have ⟨hc1, hch, hc0, hc1x, hc2x, hc3h, hc3g, hcv, hcr, _hvcb, hm1, hm2⟩ :=
      coeff_evalPoly_add_lin issued u v m1 m2 lk hW
    have hExistsB : ∃ k : Fin qIss, u.cb k ≠ 0 := by
      by_contra hAll
      push Not at hAll
      apply hUNe
      simp [KvacSpanCoords.evalPoly, hc1, hch, hc0, hc1x, hc2x, hc3h, hc3g, hcv, hcr, hAll]
    obtain ⟨k, hk⟩ := hExistsB
    have h1 : m1 = (issued k).1 := (mul_left_cancel₀ hk (hm1 k)).symm
    have h2 : m2 = (issued k).2.1 := (mul_left_cancel₀ hk (hm2 k)).symm
    exact hFresh k (Prod.ext h1 h2)
  · have hDegU : pU.totalDegree ≤ 2 :=
      Submodule.span_induction (fun q hq => haKvacInitTbl_degreeLE issued () q hq)
        (by simp) (fun _ _ _ _ hx hy => (totalDegree_add _ _).trans (max_le hx hy))
        (fun a _ _ hx => (totalDegree_smul_le a _).trans hx) hU
    have hDegV : pV.totalDegree ≤ 2 :=
      Submodule.span_induction (fun q hq => haKvacInitTbl_degreeLE issued () q hq)
        (by simp) (fun _ _ _ _ hx hy => (totalDegree_add _ _).trans (max_le hx hy))
        (fun a _ _ hx => (totalDegree_smul_le a _).trans hx) hV
    have hLin : (X .x0 + C m1 * X .x1 + C m2 * X .x2 : MvPolynomial (KvacVar qIss) F).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) ?_)
        exact (totalDegree_mul _ _).trans (by
          have := totalDegree_X_le (R := F) (.x1 : KvacVar qIss)
          have : (C m1 : MvPolynomial (KvacVar qIss) F).totalDegree = 0 := totalDegree_C _
          omega)
      · exact (totalDegree_mul _ _).trans (by
          have := totalDegree_X_le (R := F) (.x2 : KvacVar qIss)
          have : (C m2 : MvPolynomial (KvacVar qIss) F).totalDegree = 0 := totalDegree_C _
          omega)
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub _ _).trans (max_le (hDegV.trans (Nat.le_succ 2)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      omega
    · exact (totalDegree_mul _ _).trans (by
        have := totalDegree_X_le (R := F) (.x3 : KvacVar qIss)
        have : (C lk : MvPolynomial (KvacVar qIss) F).totalDegree = 0 := totalDegree_C _
        omega)

/-! ### 4. Generic Group Model EUF-CMA Bound (`GroupModel.MasterBound` T8) -/

/-- A generic `HA-KVAC` forgery adversary outputs `(hU, hV, m1*, m2*, lock*)`. -/
abbrev HaKvacGenericAdversary (F : Type) :=
  OracleComp (genSpec F groupSig) (Handle × Handle × F × F × F)

/-- **Theorem (`haKvac_static_ggm_unforgeability_bound` — Static KMA GGM T8):**
    For ANY `q_G`-op generic group adversary given the 7-entry Pedersen-committed `HA-KVAC`
    public parameters and a statically pre-fixed table of `qIss` issued credentials `[U_k, V_k, R_k]`,
    the probability of forging a fresh credential `(hU, hV, m1*, m2*, lock*)` with `U ≠ 0` and
    `(m1*, m2*) ≠ (m1_k, m2_k)` is at most
    `((7 + 3*qIss + q_G + 1).choose 2) * (2 / |F|) + 3 / |F|`.
    (Does not include an interactive issuance oracle or `P_cx0/P_x1/P_x2/E1_tilde/E2_tilde/s_asp`.) -/
theorem haKvac_static_ggm_unforgeability_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F]
    {qIss : ℕ} (issued : Fin qIss → F × F × F)
    (A : HaKvacGenericAdversary F) (qG : ℕ)
    (hqG : IsQueryBoundP A (fun i => isGroupOp i = true) qG) :
    let tbl := haKvacInitTbl issued
    let E := fun (x : KvacVar qIss → F)
        (z : (Handle × Handle × F × F × F) × Tbl (fun _ : Unit => MvPolynomial (KvacVar qIss) F)) =>
      let (hU, hV, m1, m2, lk) := z.1
      let pU := lookup z.2 () hU
      let pV := lookup z.2 () hV
      eval x pU ≠ 0 ∧
      (∀ k : Fin qIss, (m1, m2) ≠ ((issued k).1, (issued k).2.1)) ∧
      eval x pV = (x .x0 + m1 * x .x1 + m2 * x .x2) * eval x pU + lk * x .x3
    let : SampleableType (KvacVar qIss → F) := SampleableType.ofFintype (KvacVar qIss → F)
    Pr{let x ← $ᵗ (KvacVar qIss → F)
       let z ← runGen (symbolic F groupSig (KvacVar qIss))
         (fun _ p => MvPolynomial.eval x p) A tbl}[E x z] ≤
      (((7 + 3 * qIss + qG + 1).choose 2 : ℕ) : ℝ≥0∞) * (2 / Fintype.card F) +
        3 / Fintype.card F := by
  intro tbl E
  let : SampleableType (KvacVar qIss → F) := SampleableType.ofFintype (KvacVar qIss → F)
  have hInitSpan : TableInSpan {q | q ∈ haKvacInitList issued} tbl :=
    fun p hp => Submodule.subset_span hp
  let W := fun (z : (Handle × Handle × F × F × F) ×
      Tbl (fun _ : Unit => MvPolynomial (KvacVar qIss) F)) =>
    let (hU, hV, m1, m2, lk) := z.1
    lookup z.2 () hV - (X KvacVar.x0 + C m1 * X KvacVar.x1 + C m2 * X KvacVar.x2) * lookup z.2 () hU - C lk * X KvacVar.x3
  have hDegW : ∀ z ∈ support (runGen (symbolic F groupSig (KvacVar qIss)) (fun _ => id) A tbl),
      (W z).totalDegree ≤ 3 := by
    intro z hz
    have hSp := runGen_tableInSpan _ _ A tbl hInitSpan z hz
    have hU := tableInSpan_lookup hSp z.1.1
    have hV := tableInSpan_lookup hSp z.1.2.1
    have hDegU : (lookup z.2 () z.1.1).totalDegree ≤ 2 :=
      Submodule.span_induction (fun q hq => haKvacInitTbl_degreeLE issued () q hq)
        (by simp) (fun _ _ _ _ hx hy => (totalDegree_add _ _).trans (max_le hx hy))
        (fun a _ _ hx => (totalDegree_smul_le a _).trans hx) hU
    have hDegV : (lookup z.2 () z.1.2.1).totalDegree ≤ 2 :=
      Submodule.span_induction (fun q hq => haKvacInitTbl_degreeLE issued () q hq)
        (by simp) (fun _ _ _ _ hx hy => (totalDegree_add _ _).trans (max_le hx hy))
        (fun a _ _ hx => (totalDegree_smul_le a _).trans hx) hV
    have hLin : (X .x0 + C z.1.2.2.1 * X .x1 + C z.1.2.2.2.1 * X .x2 :
        MvPolynomial (KvacVar qIss) F).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) ?_)
        exact (totalDegree_mul _ _).trans (by
          have hX1 := totalDegree_X_le (R := F) (.x1 : KvacVar qIss)
          have hC1 : (C z.1.2.2.1 : MvPolynomial (KvacVar qIss) F).totalDegree = 0 := totalDegree_C _
          omega)
      · exact (totalDegree_mul _ _).trans (by
          have hX2 := totalDegree_X_le (R := F) (.x2 : KvacVar qIss)
          have hC2 : (C z.1.2.2.2.1 : MvPolynomial (KvacVar qIss) F).totalDegree = 0 := totalDegree_C _
          omega)
    dsimp [W]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub _ _).trans (max_le (hDegV.trans (Nat.le_succ 2)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      exact Nat.add_le_add hLin hDegU
    · exact (totalDegree_mul _ _).trans (by
        have hX3 := totalDegree_X_le (R := F) (.x3 : KvacVar qIss)
        have hC3 : (C z.1.2.2.2.2 : MvPolynomial (KvacVar qIss) F).totalDegree = 0 := totalDegree_C _
        exact (Nat.add_le_add_left hX3 _).trans (by simp [hC3]))
  have hE : ∀ x z, z ∈ support (runGen (symbolic F groupSig (KvacVar qIss)) (fun _ => id) A tbl) →
      E x z → W z ≠ 0 ∧ MvPolynomial.eval x (W z) = 0 := by
    intro x z hz ⟨hUNeEval, hFresh, hEq⟩
    have hSp := runGen_tableInSpan _ _ A tbl hInitSpan z hz
    have hUNe : lookup z.2 () z.1.1 ≠ 0 := fun h0 => hUNeEval (by simp [h0])
    have hNz := (haKvac_fresh_forgery_poly_nonzero issued
      (tableInSpan_lookup hSp z.1.1) (tableInSpan_lookup hSp z.1.2.1)
      hUNe z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 hFresh).1
    refine ⟨by simpa [W] using hNz, ?_⟩
    dsimp [W]
    simp only [map_sub, map_mul, map_add, eval_X, eval_C]
    rw [hEq]
    ring
  have hMain := prEvent_runGen_symbolic_le_add_of_polynomial ($ᵗ (KvacVar qIss → F))
    (degreeClosed_discreteSig (fun _ : Unit => 2))
    (fun _ f hf hd => prEvent_eval_eq_zero_univ_le_div f hf hd)
    A (fun s => hqG.appendsTo s) tbl (haKvacInitTbl_degreeLE issued) W 3 hDegW E hE
    (fun f hf hd => prEvent_eval_eq_zero_univ_le_div f hf hd)
  refine hMain.trans_eq ?_
  simp [tbl, haKvacInitTbl, haKvacInitList_length]

/-- **Unlocked `CMZ14` (`lock* = 0`) Static KMA GGM Unforgeability Corollary:**
    Direct specialization to unlocked anti-DoS credentials (`V = (x0 + m1*·x1 + m2*·x2)·U`). -/
theorem cmz14_unlocked_static_ggm_unforgeability_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F]
    {qIss : ℕ} (issued : Fin qIss → F × F × F)
    (A : HaKvacGenericAdversary F) (qG : ℕ)
    (hqG : IsQueryBoundP A (fun i => isGroupOp i = true) qG) :
    let tbl := haKvacInitTbl issued
    let E := fun (x : KvacVar qIss → F)
        (z : (Handle × Handle × F × F × F) × Tbl (fun _ : Unit => MvPolynomial (KvacVar qIss) F)) =>
      let (hU, hV, m1, m2, lk) := z.1
      let pU := lookup z.2 () hU
      let pV := lookup z.2 () hV
      lk = 0 ∧
      eval x pU ≠ 0 ∧
      (∀ k : Fin qIss, (m1, m2) ≠ ((issued k).1, (issued k).2.1)) ∧
      eval x pV = (x .x0 + m1 * x .x1 + m2 * x .x2) * eval x pU
    let : SampleableType (KvacVar qIss → F) := SampleableType.ofFintype (KvacVar qIss → F)
    Pr{let x ← $ᵗ (KvacVar qIss → F)
       let z ← runGen (symbolic F groupSig (KvacVar qIss))
         (fun _ p => MvPolynomial.eval x p) A tbl}[E x z] ≤
      (((7 + 3 * qIss + qG + 1).choose 2 : ℕ) : ℝ≥0∞) * (2 / Fintype.card F) +
        3 / Fintype.card F := by
  intro tbl E
  let : SampleableType (KvacVar qIss → F) := SampleableType.ofFintype (KvacVar qIss → F)
  have hMono :
      Pr{let x ← $ᵗ (KvacVar qIss → F)
         let z ← runGen (symbolic F groupSig (KvacVar qIss))
           (fun _ p => MvPolynomial.eval x p) A tbl}[E x z] ≤
      Pr{let x ← $ᵗ (KvacVar qIss → F)
         let z ← runGen (symbolic F groupSig (KvacVar qIss))
           (fun _ p => MvPolynomial.eval x p) A tbl}[
           let (hU, hV, m1, m2, lk) := z.1
           eval x (lookup z.2 () hU) ≠ 0 ∧
           (∀ k : Fin qIss, (m1, m2) ≠ ((issued k).1, (issued k).2.1)) ∧
           eval x (lookup z.2 () hV) = (x .x0 + m1 * x .x1 + m2 * x .x2) * eval x (lookup z.2 () hU) + lk * x .x3] := by
    have key := prEvent_bind_mono_of_forall_le ($ᵗ (KvacVar qIss → F))
      (fun x => do let z ← runGen (symbolic F groupSig (KvacVar qIss))
                     (fun _ p => MvPolynomial.eval x p) A tbl
                   return E x z)
      (fun x => do let z ← runGen (symbolic F groupSig (KvacVar qIss))
                     (fun _ p => MvPolynomial.eval x p) A tbl
                   return match z.1 with
                     | (hU, hV, m1, m2, lk) =>
                       eval x (lookup z.2 () hU) ≠ 0 ∧
                       (∀ k : Fin qIss, (m1, m2) ≠ ((issued k).1, (issued k).2.1)) ∧
                       eval x (lookup z.2 () hV) =
                         (x .x0 + m1 * x .x1 + m2 * x .x2) * eval x (lookup z.2 () hU) + lk * x .x3)
      id id fun x => by
        simp only [prEvent_norm, id]
        refine prEvent_mono _ _ _ fun z => ?_
        rintro ⟨hlk, hU, hF, hEq⟩
        exact ⟨hU, hF, by simp [hlk, hEq]⟩
    simpa only [prEvent_norm, id] using key
  exact hMono.trans (haKvac_static_ggm_unforgeability_bound issued A qG hqG)

/-- Concrete `secp256k1` (`ZMod SECP_N`) static `HA-KVAC` GGM unforgeability bound. -/
theorem secp256k1_haKvac_static_ggm_unforgeability_bound {qIss : ℕ}
    (issued : Fin qIss → ZMod ArkPrivacy.SECP_N × ZMod ArkPrivacy.SECP_N × ZMod ArkPrivacy.SECP_N)
    (A : HaKvacGenericAdversary (ZMod ArkPrivacy.SECP_N)) (qG : ℕ)
    (hqG : IsQueryBoundP A (fun i => isGroupOp i = true) qG) :
    let tbl := haKvacInitTbl issued
    let E := fun (x : KvacVar qIss → ZMod ArkPrivacy.SECP_N)
        (z : (Handle × Handle × ZMod ArkPrivacy.SECP_N × ZMod ArkPrivacy.SECP_N × ZMod ArkPrivacy.SECP_N) ×
          Tbl (fun _ : Unit => MvPolynomial (KvacVar qIss) (ZMod ArkPrivacy.SECP_N))) =>
      let (hU, hV, m1, m2, lk) := z.1
      let pU := lookup z.2 () hU
      let pV := lookup z.2 () hV
      eval x pU ≠ 0 ∧
      (∀ k : Fin qIss, (m1, m2) ≠ ((issued k).1, (issued k).2.1)) ∧
      eval x pV = (x .x0 + m1 * x .x1 + m2 * x .x2) * eval x pU + lk * x .x3
    let : SampleableType (KvacVar qIss → ZMod ArkPrivacy.SECP_N) :=
      SampleableType.ofFintype (KvacVar qIss → ZMod ArkPrivacy.SECP_N)
    Pr{let x ← $ᵗ (KvacVar qIss → ZMod ArkPrivacy.SECP_N)
       let z ← runGen (symbolic (ZMod ArkPrivacy.SECP_N) groupSig (KvacVar qIss))
         (fun _ p => MvPolynomial.eval x p) A tbl}[E x z] ≤
      (((7 + 3 * qIss + qG + 1).choose 2 : ℕ) : ℝ≥0∞) * (2 / ArkPrivacy.SECP_N) +
        3 / ArkPrivacy.SECP_N := by
  have h := haKvac_static_ggm_unforgeability_bound issued A qG hqG
  rw [ZMod.card] at h
  exact h

/-- Concrete NIST `P-521` (`ZMod P521_N`) static `HA-KVAC` GGM unforgeability bound. -/
theorem p521_haKvac_static_ggm_unforgeability_bound {qIss : ℕ}
    (issued : Fin qIss → ZMod ArkPrivacy.P521_N × ZMod ArkPrivacy.P521_N × ZMod ArkPrivacy.P521_N)
    (A : HaKvacGenericAdversary (ZMod ArkPrivacy.P521_N)) (qG : ℕ)
    (hqG : IsQueryBoundP A (fun i => isGroupOp i = true) qG) :
    let tbl := haKvacInitTbl issued
    let E := fun (x : KvacVar qIss → ZMod ArkPrivacy.P521_N)
        (z : (Handle × Handle × ZMod ArkPrivacy.P521_N × ZMod ArkPrivacy.P521_N × ZMod ArkPrivacy.P521_N) ×
          Tbl (fun _ : Unit => MvPolynomial (KvacVar qIss) (ZMod ArkPrivacy.P521_N))) =>
      let (hU, hV, m1, m2, lk) := z.1
      let pU := lookup z.2 () hU
      let pV := lookup z.2 () hV
      eval x pU ≠ 0 ∧
      (∀ k : Fin qIss, (m1, m2) ≠ ((issued k).1, (issued k).2.1)) ∧
      eval x pV = (x .x0 + m1 * x .x1 + m2 * x .x2) * eval x pU + lk * x .x3
    let : SampleableType (KvacVar qIss → ZMod ArkPrivacy.P521_N) :=
      SampleableType.ofFintype (KvacVar qIss → ZMod ArkPrivacy.P521_N)
    Pr{let x ← $ᵗ (KvacVar qIss → ZMod ArkPrivacy.P521_N)
       let z ← runGen (symbolic (ZMod ArkPrivacy.P521_N) groupSig (KvacVar qIss))
         (fun _ p => MvPolynomial.eval x p) A tbl}[E x z] ≤
      (((7 + 3 * qIss + qG + 1).choose 2 : ℕ) : ℝ≥0∞) * (2 / ArkPrivacy.P521_N) +
        3 / ArkPrivacy.P521_N := by
  have h := haKvac_static_ggm_unforgeability_bound issued A qG hqG
  rw [ZMod.card] at h
  exact h

/-! ### 5. Fixed-Statement `ShowHidden` Σ-Protocol ROM Extraction Bridge -/

/-- **Theorem (`haKvac_show_presentation_extraction_bound`):**
    Composes `AdaptiveSigmaProtocols.showHiddenMatrix` with `FiatShamir.knowledgeExtractor_success`:
    for a **fixed statement** `(y, uP)`, any `Q`-query ROM prover outputting an accepting
    `ShowHidden` linear proof yields a preimage `x` satisfying `linearMapG A x = y` with
    probability `≥ acc * (acc / (Q + 1) - 1/|F|)`.
    (Does not compose with `haKvac_static_ggm_unforgeability_bound` to extract a forged MAC.) -/
theorem haKvac_show_presentation_extraction_bound
    {F G M : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [Inhabited F]
    [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M]
    (g h hNf x1Pub x2Pub x3G uP : G)
    (hr : GenerableRelation (Fin 5 → G) (Fin 7 → F)
      (fun y x => decide (AdaptiveSigmaProtocols.linearMapG
        (AdaptiveSigmaProtocols.showHiddenMatrix g h hNf x1Pub x2Pub x3G uP) x = y)))
    (prover : FiatShamir.KnowledgeProver (Fin 5 → G) (Fin 5 → G) F (Fin 7 → F) M)
    (y : Fin 5 → G) (msg : M) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover y msg) Q) :
    let : SampleableType (Fin 7 → F) := SampleableType.ofFintype (Fin 7 → F)
    let A := AdaptiveSigmaProtocols.showHiddenMatrix g h hNf x1Pub x2Pub x3G uP
    let acc := FiatShamir.knowledgeAcceptance (AdaptiveSigmaProtocols.linearEqSigma A (F := F))
      hr M prover y msg
    let ext := FiatShamir.knowledgeExtractor (AdaptiveSigmaProtocols.linearEqSigma A (F := F))
      hr M prover msg Q y
    acc * (acc / (Q + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← ext}[decide (AdaptiveSigmaProtocols.linearMapG A x = y) = true] :=
  AdaptiveSigmaProtocols.linearEqSigma_knowledge_extraction
    (AdaptiveSigmaProtocols.showHiddenMatrix g h hNf x1Pub x2Pub x3G uP) hr prover y msg Q hQ

end BarkShieldVcv.AdaptiveKvacAgmRom
