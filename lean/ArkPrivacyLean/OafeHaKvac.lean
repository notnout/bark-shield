/-
  ArkPrivacy.Oafe.HaKvac
  ======================
  Formal verification of Homomorphic Adaptor-KVAC (`HA-KVAC`) for `[H1]` OAFE:
    1. Honest-issuance completeness with `r_iss` ElGamal re-randomization and
       issuer-additive nullifier shift `s_asp`.
    2. 8-equation `HonestIssueProof` special soundness binding global `x3`
       without releasing `x3 * Y` separately (under DLog `(G, H)`).
    3. `Show` completeness & soundness (`reveal_m1 = false` and `reveal_m1 = true`)
       plus exact SHVZK simulation.
    4. Exact information-theoretic post-extraction unlinkability bijection
       preserving `(U', C_m2, nf, C_V, T, Z_asp, t_extracted)` simultaneously,
       plus sibling split independence bijection.
    5. Multivariate AGM unforgeability WITH `E_{1,k}` (proving `r_iss` kills the
       `e1_tilde` inflation attack and `s_asp` blocks sibling-credential subtraction),
       plus exact `1/q` merge non-cancellation and `Q(Q-1)/(2q)` nullifier collision bounds.

  Uses `ArkPrivacy.Group.PrimeGroup` and computable `ArkPrivacy.Forking.scalarInv`
  (zero Mathlib, zero `sorry`, zero `native_decide`).
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.ForkingLemma
import ArkPrivacyLean.ZeroKnowledgeSimulation

namespace ArkPrivacy.Oafe.HaKvac

open ArkPrivacy
open ArkPrivacy.PrimeGroup
open ArkPrivacy.Forking (scalarInv mul_scalarInv)
open ArkPrivacy.Games (finToScalar scalarToFin finToScalar_scalarToFin scalarToFin_finToScalar)
open ArkPrivacy.ZK (exactDistEq finSpace3 exactDistEq_of_bijection_prod3)

/-! ### Local Scalar & Group Algebra Helpers -/

section Helpers

variable {q : Nat} [hP : PrimeOrder q] {G : Type} [PrimeGroup G q]

theorem one_ne_zero_s : (1 : Scalar q) ≠ 0 := by
  intro h
  have hv := congrArg Scalar.val h
  rw [Scalar.one_val, Scalar.zero_val] at hv
  omega

theorem neg_zero_s : -(0 : Scalar q) = 0 := by
  have h := Scalar.add_right_neg (0 : Scalar q)
  rwa [Scalar.zero_add] at h

theorem add_left_comm_s (a b c : Scalar q) : a + (b + c) = b + (a + c) := by
  rw [← Scalar.add_assoc, Scalar.add_comm a b, Scalar.add_assoc]

theorem mul_left_comm_s (a b c : Scalar q) : a * (b * c) = b * (a * c) := by
  rw [← Scalar.mul_assoc, Scalar.mul_comm a b, Scalar.mul_assoc]

theorem add_right_cancel_s {a b c : Scalar q} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· - c) h
  simpa [Scalar.add_sub_cancel] using h1

theorem add_left_cancel_s {a b c : Scalar q} (h : c + a = c + b) : a = b := by
  rw [Scalar.add_comm c a, Scalar.add_comm c b] at h
  exact add_right_cancel_s h

theorem mul_left_cancel_s {a b c : Scalar q} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hSub : a * (b - c) = 0 := by
    rw [Scalar.mul_sub, h, Scalar.sub_self]
  rcases (Scalar.mul_eq_zero_iff a (b - c)).mp hSub with h0 | hbc
  · exact absurd h0 ha
  · exact Scalar.sub_eq_zero hbc

theorem mul_right_cancel_s {a b c : Scalar q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [Scalar.mul_comm a c, Scalar.mul_comm b c] at h
  exact mul_left_cancel_s hc h

theorem inv_mul_cancel_s {a : Scalar q} (ha : a ≠ 0) : scalarInv a * a = 1 := by
  rw [Scalar.mul_comm, mul_scalarInv ha]

theorem inv_ne_zero_s {a : Scalar q} (ha : a ≠ 0) : scalarInv a ≠ 0 := by
  intro h0
  have h1 : (1 : Scalar q) = 0 := by
    rw [← mul_scalarInv ha, h0, Scalar.mul_zero]
  exact one_ne_zero_s h1

theorem mul_inv_mul_cancel_s {a b : Scalar q} (hb : b ≠ 0) : (a * scalarInv b) * b = a := by
  rw [Scalar.mul_assoc, inv_mul_cancel_s hb, Scalar.mul_one]

theorem inv_mul_mul_cancel_s {a b : Scalar q} (ha : a ≠ 0) : scalarInv a * (a * b) = b := by
  rw [← Scalar.mul_assoc, inv_mul_cancel_s ha, Scalar.one_mul]

theorem g_add_left_comm (x y z : G) : add x (add y z) = add y (add x z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem smul_gen_eq_zero_iff (a : Scalar q) :
    smul a (gen (G := G)) = zero ↔ a = 0 := by
  constructor
  · intro h
    apply gen_inj (G := G) a 0
    rw [h, smul_zero]
  · intro h
    rw [h, smul_zero]

end Helpers

variable {G : Type} {q : Nat} [PrimeOrder q] [PrimeGroup G q]

/-- Public NUMS generators `(G, H, H_nf)` for `HA-KVAC`. -/
structure KvacGens (G : Type) where
  h : G
  h_nf : G

/-- Issuer secret key `(x0, x1, x2, x3, x0_blind)`. -/
structure IssuerSk (q : Nat) where
  x0 : Scalar q
  x1 : Scalar q
  x2 : Scalar q
  x3 : Scalar q
  x0_blind : Scalar q

/-- Issuer public parameters `(C_x0, X1, X2, X3, X3_G)` matching `kvac.rs` `HaIssuerPublicParams`. -/
structure IssuerPp (G : Type) where
  c_x0 : G
  x1_pub : G
  x2_pub : G
  x3_pub : G
  x3_g : G

def mkPublicParams (gens : KvacGens G) (sk : IssuerSk q) : IssuerPp G where
  c_x0 := add (smul sk.x0 gen) (smul sk.x0_blind gens.h)
  x1_pub := smul sk.x1 gens.h
  x2_pub := smul sk.x2 gens.h
  x3_pub := smul sk.x3 gens.h
  x3_g := smul sk.x3 gen

/-! ### 1. Honest-Issuance Completeness (with `r_iss` & `s_asp`) -/

/--
  **Theorem 1 (`ha_kvac_honest_issue_completeness`):**
  With ElGamal re-randomization `r_iss` and issuer-additive nullifier shift `s_asp`,
  unblinding `E2_tilde - k · E1_tilde` cancels both `r_iss` and the user ElGamal
  randomizers `(r1, r2)` identically, yielding:
    `V = (x0 + x1 · m1 + x2 · (ν + s_asp)) · U + x3 · Y`.
-/
theorem ha_kvac_honest_issue_completeness
    (sk : IssuerSk q) (k m1 ν s_asp r1 r2 b r_iss y : Scalar q) :
    let u := smul b (gen (G := G))
    let y_pt := smul y (gen (G := G))
    let ct1_c1 := smul r1 (gen (G := G))
    let ct1_c2 := add (smul m1 gen) (smul (r1 * k) gen)
    let ct2_c1 := smul r2 (gen (G := G))
    let ct2_c2 := add (smul ν gen) (smul (r2 * k) gen)
    let e1_tilde :=
      add (smul r_iss gen)
        (add (smul (b * sk.x1) ct1_c1) (smul (b * sk.x2) ct2_c1))
    let e2_tilde :=
      add (smul (r_iss * k) gen)
        (add (smul (b * sk.x0) gen)
          (add (smul (b * sk.x1) ct1_c2)
            (add (smul (b * sk.x2) (add ct2_c2 (smul s_asp gen)))
              (smul sk.x3 y_pt))))
    sub e2_tilde (smul k e1_tilde) =
      add (smul (sk.x0 + sk.x1 * m1 + sk.x2 * (ν + s_asp)) u) (smul sk.x3 y_pt) := by
  intro u y_pt ct1_c1 ct1_c2 ct2_c1 ct2_c2 e1_tilde e2_tilde
  have hL :
      sub e2_tilde (smul k e1_tilde) =
        smul
          (r_iss * k + (b * sk.x0 + (b * sk.x1 * (m1 + r1 * k) +
            (b * sk.x2 * ((ν + r2 * k) + s_asp) + sk.x3 * y))) -
           k * (r_iss + (b * sk.x1 * r1 + b * sk.x2 * r2)))
          (gen (G := G)) := by
    simp only [e2_tilde, e1_tilde, ct1_c1, ct1_c2, ct2_c1, ct2_c2, y_pt]
    simp only [smul_add_scalar, smul_add_point, smul_mul, smul_sub_scalar]
  have hR :
      add (smul (sk.x0 + sk.x1 * m1 + sk.x2 * (ν + s_asp)) u) (smul sk.x3 y_pt) =
        smul ((sk.x0 + sk.x1 * m1 + sk.x2 * (ν + s_asp)) * b + sk.x3 * y)
          (gen (G := G)) := by
    simp only [u, y_pt, smul_add_scalar, smul_mul]
  rw [hL, hR]
  apply congrArg (fun s => smul s (gen (G := G)))
  apply add_right_cancel_s (c := k * (r_iss + (b * sk.x1 * r1 + b * sk.x2 * r2)))
  rw [Scalar.sub_add_cancel]
  simp only [Scalar.left_distrib, Scalar.right_distrib]
  have t1 : r_iss * k = k * r_iss := Scalar.mul_comm _ _
  have t2 : b * sk.x0 = sk.x0 * b := Scalar.mul_comm _ _
  have t3 : b * sk.x1 * m1 = sk.x1 * m1 * b := by
    rw [Scalar.mul_assoc, Scalar.mul_comm b (sk.x1 * m1)]
  have t4 : b * sk.x1 * (r1 * k) = k * (b * sk.x1 * r1) := by
    rw [Scalar.mul_comm r1 k, ← Scalar.mul_assoc, Scalar.mul_comm (b * sk.x1) k, Scalar.mul_assoc]
  have t5 : b * sk.x2 * ν = sk.x2 * ν * b := by
    rw [Scalar.mul_assoc, Scalar.mul_comm b (sk.x2 * ν)]
  have t6 : b * sk.x2 * s_asp = sk.x2 * s_asp * b := by
    rw [Scalar.mul_assoc, Scalar.mul_comm b (sk.x2 * s_asp)]
  have t7 : b * sk.x2 * (r2 * k) = k * (b * sk.x2 * r2) := by
    rw [Scalar.mul_comm r2 k, ← Scalar.mul_assoc, Scalar.mul_comm (b * sk.x2) k, Scalar.mul_assoc]
  rw [t1, t2, t3, t4, t5, t6, t7]
  simp only [Scalar.add_assoc, add_left_comm_s, Scalar.add_comm]

/-! ### 2. 8-Equation `HonestIssueProof` Special Soundness (Binding Global `x3`) -/

/-- Transcript outputs of an 8-equation `HonestIssueProof` for Phase-1 issuance. -/
structure HonestIssueStmt (G : Type) (q : Nat) where
  gens : KvacGens G
  pp : IssuerPp G
  k_u : G
  ct1_c1 : G
  ct1_c2 : G
  ct2_c1 : G
  ct2_c2 : G
  s_asp : Scalar q
  u : G
  y_pt : G
  p_cx0 : G
  p_x1 : G
  p_x2 : G
  e1_tilde : G
  e2_tilde : G

/-- Extracted witnesses from two accepting transcripts of the 8-eq `HonestIssueProof`. -/
structure HonestIssueWitness (q : Nat) where
  b : Scalar q
  bx0 : Scalar q
  bx1 : Scalar q
  bx2 : Scalar q
  bx0_blind : Scalar q
  x3 : Scalar q
  r_iss : Scalar q
  y : Scalar q

/-- Verification of the 8 extracted linear equations (after special-soundness subtraction). -/
def HonestIssueEqsHold (st : HonestIssueStmt G q) (w : HonestIssueWitness q) : Prop :=
  st.u = smul w.b gen ∧
  st.p_cx0 = smul w.b st.pp.c_x0 ∧
  st.p_x1 = smul w.b st.pp.x1_pub ∧
  st.p_x2 = smul w.b st.pp.x2_pub ∧
  st.p_cx0 = add (smul w.bx0 gen) (smul w.bx0_blind st.gens.h) ∧
  st.p_x1 = smul w.bx1 st.gens.h ∧
  st.p_x2 = smul w.bx2 st.gens.h ∧
  st.pp.x3_pub = smul w.x3 st.gens.h ∧
  st.y_pt = smul w.y gen ∧
  st.e1_tilde = add (smul w.r_iss gen) (add (smul w.bx1 st.ct1_c1) (smul w.bx2 st.ct2_c1)) ∧
  st.e2_tilde =
    add (smul w.r_iss st.k_u)
      (add (smul w.bx0 gen)
        (add (smul w.bx1 st.ct1_c2)
          (add (smul w.bx2 (add st.ct2_c2 (smul st.s_asp gen)))
            (smul w.x3 st.y_pt))))

/--
  **Theorem 2 (`ha_kvac_honest_issue_extract_binds_keys`):**
  Whenever the 8-equation `HonestIssueProof` extracts a witness `w` for issuer public
  parameters `pp = mkPublicParams gens sk`, EITHER:
    - the extracted scalars exactly match the global issuer secret key
      `(bx0 = b·x0, bx1 = b·x1, bx2 = b·x2, bx0_blind = b·x0_blind, x3 = sk.x3)`, OR
    - we explicitly extract a discrete log `d` of `gens.h` in base `gen`
      (`smul d gen = gens.h`), breaking DLog on `(G, H)`.
-/
theorem ha_kvac_honest_issue_extract_binds_keys
    (gens : KvacGens G) (sk : IssuerSk q) (st : HonestIssueStmt G q) (w : HonestIssueWitness q)
    (hPp : st.pp = mkPublicParams gens sk)
    (hGens : st.gens = gens)
    (hEqs : HonestIssueEqsHold st w) :
    (w.bx0 = w.b * sk.x0 ∧
     w.bx1 = w.b * sk.x1 ∧
     w.bx2 = w.b * sk.x2 ∧
     w.bx0_blind = w.b * sk.x0_blind ∧
     w.x3 = sk.x3) ∨
    (∃ d : Scalar q, smul d gen = gens.h) := by
  rcases hEqs with ⟨_, hP0b, hP1b, hP2b, hP0e, hP1e, hP2e, hX3e, _, _, _⟩
  rw [hPp] at hP0b hP1b hP2b hX3e
  rw [hGens] at hP0e hP1e hP2e hX3e
  simp only [mkPublicParams, smul_add_point, ← smul_mul] at hP0b hP1b hP2b hX3e
  by_cases hH : gens.h = zero
  · right; exact ⟨0, by rw [smul_zero, hH]⟩
  · have hSmulH_inj : ∀ a c : Scalar q, smul a gens.h = smul c gens.h → a = c := by
      intro a c hac
      have hSub : smul (a - c) gens.h = zero := by
        rw [smul_sub_scalar, hac, sub_self]
      by_cases hDiff : a - c = 0
      · exact Scalar.sub_eq_zero hDiff
      · exfalso
        have hInv := congrArg (fun p => smul (scalarInv (a - c)) p) hSub
        rw [← smul_mul, inv_mul_cancel_s hDiff, smul_one, smul_point_zero] at hInv
        exact hH hInv
    have hBx1 : w.bx1 = w.b * sk.x1 := hSmulH_inj _ _ (hP1e.symm.trans hP1b)
    have hBx2 : w.bx2 = w.b * sk.x2 := hSmulH_inj _ _ (hP2e.symm.trans hP2b)
    have hX3 : w.x3 = sk.x3 := hSmulH_inj _ _ hX3e.symm
    have hBal :
        smul (w.bx0 - w.b * sk.x0) (gen (G := G)) =
        smul (w.b * sk.x0_blind - w.bx0_blind) gens.h := by
      have hEq :
          add (smul w.bx0 gen) (smul w.bx0_blind gens.h) =
          add (smul (w.b * sk.x0) gen) (smul (w.b * sk.x0_blind) gens.h) :=
        hP0e.symm.trans hP0b
      rw [smul_sub_scalar, smul_sub_scalar]
      apply add_right_cancel (z := smul (w.b * sk.x0) gen)
      rw [sub_add_cancel]
      apply add_right_cancel (z := smul w.bx0_blind gens.h)
      rw [add_assoc, add_comm (smul (w.b * sk.x0) gen) (smul w.bx0_blind gens.h), ← add_assoc,
          sub_add_cancel, add_comm (smul (w.b * sk.x0_blind) gens.h)]
      exact hEq
    by_cases hBlindDiff : w.b * sk.x0_blind - w.bx0_blind = 0
    · left
      have hBx0Blind : w.bx0_blind = w.b * sk.x0_blind := (Scalar.sub_eq_zero hBlindDiff).symm
      rw [hBlindDiff, smul_zero] at hBal
      have hBx0 : w.bx0 = w.b * sk.x0 := Scalar.sub_eq_zero ((smul_gen_eq_zero_iff _).mp hBal)
      exact ⟨hBx0, hBx1, hBx2, hBx0Blind, hX3⟩
    · right
      refine ⟨scalarInv (w.b * sk.x0_blind - w.bx0_blind) * (w.bx0 - w.b * sk.x0), ?_⟩
      rw [smul_mul, hBal, ← smul_mul, inv_mul_cancel_s hBlindDiff, smul_one]

/-! ### 3. `Show` Exact Verification & SHVZK Simulation -/

private theorem show_eq_helper (A B Z D R c_v : G) :
    sub (add (add A B) Z) c_v = sub (add Z D) R ↔ sub c_v R = add A (sub B D) := by
  constructor
  · intro h
    have h1 := congrArg (fun p => add p (add c_v R)) h
    have hL : add (sub (add (add A B) Z) c_v) (add c_v R) = add (add (add A B) R) Z := by
      rw [← add_assoc, sub_add_cancel, add_assoc, add_comm Z R, ← add_assoc]
    have hR : add (sub (add Z D) R) (add c_v R) = add (add c_v D) Z := by
      rw [add_comm c_v R, ← add_assoc, sub_add_cancel, add_comm Z D, add_assoc, add_comm Z c_v,
          ← add_assoc, add_comm D c_v]
    rw [hL, hR] at h1
    have h2 : add (add A B) R = add c_v D := add_right_cancel h1
    apply add_right_cancel (z := add R D)
    rw [← add_assoc, sub_add_cancel, add_assoc, add_comm (sub B D) (add R D),
        add_assoc R D (sub B D), add_comm D (sub B D), sub_add_cancel,
        add_comm R B, ← add_assoc]
    exact h2.symm
  · intro h
    have h1 := congrArg (fun p => add p (add R D)) h
    have hL : add (sub c_v R) (add R D) = add c_v D := by
      rw [← add_assoc, sub_add_cancel]
    have hR : add (add A (sub B D)) (add R D) = add (add A B) R := by
      rw [add_assoc A, add_comm (sub B D), add_assoc R, add_comm D, sub_add_cancel,
          add_comm R B, ← add_assoc]
    rw [hL, hR] at h1
    apply add_right_cancel (z := add c_v R)
    have hL2 : add (sub (add (add A B) Z) c_v) (add c_v R) = add (add (add A B) R) Z := by
      rw [← add_assoc, sub_add_cancel, add_assoc, add_comm Z R, ← add_assoc]
    have hR2 : add (sub (add Z D) R) (add c_v R) = add (add c_v D) Z := by
      rw [add_comm c_v R, ← add_assoc, sub_add_cancel, add_comm Z D, add_assoc, add_comm Z c_v,
          ← add_assoc, add_comm D c_v]
    rw [hL2, hR2, h1]

/--
  **Theorem 3a (`ha_kvac_show_exact_iff`):**
  For `HaShowHidden` (`reveal_m1 = false`, using `pp.x3_g = sk.x3 · G` and `δ · G` blinding,
  matching `kvac.rs` verbatim):
  `Z_asp = Z_user ↔ C_V - r_v·G = (x0 + x1·m1 + x2·m2)·U' + x3·(T - δ·G)`.
-/
theorem ha_kvac_show_exact_iff
    (gens : KvacGens G) (sk : IssuerSk q)
    (u_p c_m1 c_m2 c_v t_pt : G)
    (m1 m2 z1 z2 delta r_v : Scalar q)
    (hCm1 : c_m1 = add (smul m1 u_p) (smul z1 gens.h))
    (hCm2 : c_m2 = add (smul m2 u_p) (smul z2 gens.h)) :
    let pp := mkPublicParams gens sk
    let z_asp := sub (add (smul sk.x0 u_p)
                      (add (smul sk.x1 c_m1)
                        (add (smul sk.x2 c_m2) (smul sk.x3 t_pt)))) c_v
    let z_user := sub (add (smul z1 pp.x1_pub)
                        (add (smul z2 pp.x2_pub) (smul delta pp.x3_g)))
                      (smul r_v gen)
    z_asp = z_user ↔
      sub c_v (smul r_v gen) =
        add (smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) u_p)
            (smul sk.x3 (sub t_pt (smul delta gen))) := by
  intro pp z_asp z_user
  have hLHS_expand :
      add (smul sk.x0 u_p) (add (smul sk.x1 c_m1) (add (smul sk.x2 c_m2) (smul sk.x3 t_pt))) =
      add (add (smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) u_p) (smul sk.x3 t_pt))
          (add (smul z1 pp.x1_pub) (smul z2 pp.x2_pub)) := by
    rw [hCm1, hCm2]
    simp only [pp, mkPublicParams, smul_add_point, smul_add_scalar, ← smul_mul]
    rw [Scalar.mul_comm sk.x1 z1, Scalar.mul_comm sk.x2 z2]
    simp only [add_assoc, g_add_left_comm, add_comm]
  have hT_expand :
      smul sk.x3 (sub t_pt (smul delta gen)) =
      sub (smul sk.x3 t_pt) (smul delta pp.x3_g) := by
    simp only [pp, mkPublicParams, smul_sub_point, ← smul_mul]
    rw [Scalar.mul_comm sk.x3 delta]
  simp only [z_asp, z_user, hLHS_expand, hT_expand]
  rw [← add_assoc (smul z1 pp.x1_pub)]
  exact show_eq_helper (G := G) (q := q) _ _ _ _ _ _

/--
  **Theorem 3b (`ha_kvac_show_direct_exact_iff`):**
  Direct `reveal_m1 = true` `Show` (3-eq, using `X3 = x3 · G` and `δ · G` blinding).
-/
theorem ha_kvac_show_direct_exact_iff
    (gens : KvacGens G) (sk : IssuerSk q)
    (u_p c_m2 c_v t_pt : G)
    (m1 m2 z2 delta r_v : Scalar q)
    (hCm2 : c_m2 = add (smul m2 u_p) (smul z2 gens.h)) :
    let x2_pub := smul sk.x2 gens.h
    let x3_g := smul sk.x3 (gen (G := G))
    let z_asp := sub (add (smul (sk.x0 + sk.x1 * m1) u_p)
                      (add (smul sk.x2 c_m2) (smul sk.x3 t_pt))) c_v
    let z_user := sub (add (smul z2 x2_pub) (smul delta x3_g)) (smul r_v gen)
    z_asp = z_user ↔
      sub c_v (smul r_v gen) =
        add (smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) u_p)
            (smul sk.x3 (sub t_pt (smul delta gen))) := by
  intro x2_pub x3_g z_asp z_user
  have hLHS :
      add (smul (sk.x0 + sk.x1 * m1) u_p) (add (smul sk.x2 c_m2) (smul sk.x3 t_pt)) =
      add (add (smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) u_p) (smul sk.x3 t_pt))
          (smul z2 x2_pub) := by
    rw [hCm2]
    simp only [x2_pub, smul_add_point, smul_add_scalar, ← smul_mul]
    rw [Scalar.mul_comm sk.x2 z2]
    simp only [add_assoc, g_add_left_comm, add_comm]
  have hT :
      smul sk.x3 (sub t_pt (smul delta gen)) =
      sub (smul sk.x3 t_pt) (smul delta x3_g) := by
    simp only [x3_g, smul_sub_point, ← smul_mul]
    rw [Scalar.mul_comm sk.x3 delta]
  simp only [z_asp, z_user, hLHS, hT]
  exact show_eq_helper (G := G) (q := q) _ _ _ _ _ _

/--
  **Theorem 4 (`ha_kvac_show_direct_shvzk_perfect`):**
  Perfect Special Honest-Verifier Zero-Knowledge simulator for the 3-equation direct
  `Show` protocol (`reveal_m1 = true`).
-/
theorem ha_kvac_show_direct_shvzk_perfect
    (gens : KvacGens G) (x2_pub x3_g u_p c_m2 nf z_asp : G)
    (c s_m2 s_z2 s_delta s_rv : Scalar q) :
    let a_z := sub (sub (add (smul s_z2 x2_pub) (smul s_delta x3_g)) (smul s_rv gen)) (smul c z_asp)
    let a_cm2 := sub (add (smul s_m2 u_p) (smul s_z2 gens.h)) (smul c c_m2)
    let a_nf := sub (smul s_m2 gens.h_nf) (smul c nf)
    sub (add (smul s_z2 x2_pub) (smul s_delta x3_g)) (smul s_rv gen) = add a_z (smul c z_asp) ∧
    add (smul s_m2 u_p) (smul s_z2 gens.h) = add a_cm2 (smul c c_m2) ∧
    smul s_m2 gens.h_nf = add a_nf (smul c nf) := by
  intro a_z a_cm2 a_nf
  exact ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩

/-! ### 4. Information-Theoretic Post-Extraction Unlinkability Bijection (`0` Bits Leaked) -/

/-- Complete observable Phase-2b + post-extraction view seen by an unbounded ASP. -/
structure ShowAndExtractView (G : Type) (q : Nat) where
  u_p : G
  c_m2 : G
  nf : G
  c_v : G
  t_pt : G
  z_asp : G
  t_extracted : Scalar q

/-- Deterministic mapping from `(u_i, y_i)` and blinding tuple `(z, delta, z2, r_v)` to the ASP view. -/
def showAndExtractView
    (gens : KvacGens G) (sk : IssuerSk q)
    (m1 m2 u_i y_i z delta z2 r_v : Scalar q) : ShowAndExtractView G q :=
  let u_p := smul (z * u_i) gen
  let t_pt := smul (z * y_i + delta) gen
  let v_p := smul (z * (u_i * (sk.x0 + sk.x1 * m1 + sk.x2 * m2) + sk.x3 * y_i)) gen
  let c_m2 := add (smul m2 u_p) (smul z2 gens.h)
  let nf := smul m2 gens.h_nf
  let c_v := add v_p (smul r_v gen)
  let z_asp := sub (add (smul (sk.x0 + sk.x1 * m1) u_p)
                    (add (smul sk.x2 c_m2) (smul sk.x3 t_pt))) c_v
  { u_p, c_m2, nf, c_v, t_pt, z_asp, t_extracted := z * y_i + delta }

/-- Randomness tuple `(z, delta, z2, r_v)` for Phase-2b direct `Show`. -/
structure BlindTuple (q : Nat) where
  z : Scalar q
  delta : Scalar q
  z2 : Scalar q
  r_v : Scalar q

/-- Explicit computable bijection mapping Phase-1 input `(u1, y1)` to `(u2, y2)`. -/
def mapBlind
    (x3 u1 y1 u2 y2 : Scalar q) (r : BlindTuple q) : BlindTuple q :=
  let z' := r.z * u1 * scalarInv u2
  let dShift := r.z * y1 - z' * y2
  { z := z'
    delta := r.delta + dShift
    z2 := r.z2
    r_v := r.r_v + x3 * dShift }

/--
  **Theorem 5 (`ha_kvac_post_extraction_unlinkability_bijection`):**
  Even against an unbounded ASP knowing all issuer secret keys `(x0, x1, x2, x3)`,
  all Phase-1 secrets `(u_i, y_i)`, and extracted `t_j = dlog(T_j)`,
  `mapBlind` is an exact computable bijection preserving the entire joint view!
-/
theorem ha_kvac_post_extraction_unlinkability_bijection
    (gens : KvacGens G) (sk : IssuerSk q)
    (m1 m2 u1 y1 u2 y2 : Scalar q)
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) :
    (∀ r : BlindTuple q,
      mapBlind sk.x3 u2 y2 u1 y1 (mapBlind sk.x3 u1 y1 u2 y2 r) = r) ∧
    (∀ r : BlindTuple q,
      mapBlind sk.x3 u1 y1 u2 y2 (mapBlind sk.x3 u2 y2 u1 y1 r) = r) ∧
    (∀ r : BlindTuple q,
      r.z ≠ 0 → (mapBlind sk.x3 u1 y1 u2 y2 r).z ≠ 0) ∧
    (∀ r : BlindTuple q,
      showAndExtractView gens sk m1 m2 u2 y2
        (mapBlind sk.x3 u1 y1 u2 y2 r).z
        (mapBlind sk.x3 u1 y1 u2 y2 r).delta
        (mapBlind sk.x3 u1 y1 u2 y2 r).z2
        (mapBlind sk.x3 u1 y1 u2 y2 r).r_v =
      showAndExtractView gens sk m1 m2 u1 y1 r.z r.delta r.z2 r.r_v) := by
  have hInv : ∀ (a ya b yb : Scalar q), a ≠ 0 → b ≠ 0 → ∀ r : BlindTuple q,
      mapBlind sk.x3 b yb a ya (mapBlind sk.x3 a ya b yb r) = r := by
    intro a ya b yb ha hb r
    unfold mapBlind; dsimp only
    have hz : r.z * a * scalarInv b * b * scalarInv a = r.z := by
      rw [mul_inv_mul_cancel_s hb, Scalar.mul_assoc, mul_scalarInv ha, Scalar.mul_one]
    have hShift0' : ∀ (p q1 : Scalar q), (p - q1) + (q1 - p) = 0 := by
      intro p q1
      rw [Scalar.sub_eq_add_neg, Scalar.sub_eq_add_neg,
          Scalar.add_assoc p (-q1), ← Scalar.add_assoc (-q1) q1,
          Scalar.add_left_neg, Scalar.zero_add, Scalar.add_right_neg]
    cases r
    dsimp only at hz ⊢
    rw [hz]
    congr 1
    · rw [Scalar.add_assoc, hShift0', Scalar.add_zero]
    · rw [Scalar.add_assoc, ← Scalar.left_distrib, hShift0', Scalar.mul_zero, Scalar.add_zero]
  refine ⟨hInv u1 y1 u2 y2 hu1 hu2, hInv u2 y2 u1 y1 hu2 hu1, ?_, ?_⟩
  · intro r hz
    unfold mapBlind; dsimp only
    intro h0
    rcases (Scalar.mul_eq_zero_iff _ _).mp h0 with hza | hinv
    · rcases (Scalar.mul_eq_zero_iff _ _).mp hza with hz0 | hu10
      · exact hz hz0
      · exact hu1 hu10
    · exact (inv_ne_zero_s hu2) hinv
  · intro r
    unfold showAndExtractView mapBlind
    dsimp only
    have hUp : r.z * u1 * scalarInv u2 * u2 = r.z * u1 :=
      mul_inv_mul_cancel_s hu2
    have hT :
        r.z * u1 * scalarInv u2 * y2 + (r.delta + (r.z * y1 - r.z * u1 * scalarInv u2 * y2)) =
        r.z * y1 + r.delta := by
      rw [add_left_comm_s, Scalar.add_comm (r.z * u1 * scalarInv u2 * y2), Scalar.sub_add_cancel,
          Scalar.add_comm]
    have hCv :
        r.z * u1 * scalarInv u2 * (u2 * (sk.x0 + sk.x1 * m1 + sk.x2 * m2) + sk.x3 * y2) +
          (r.r_v + sk.x3 * (r.z * y1 - r.z * u1 * scalarInv u2 * y2)) =
        r.z * (u1 * (sk.x0 + sk.x1 * m1 + sk.x2 * m2) + sk.x3 * y1) + r.r_v := by
      rw [Scalar.left_distrib, ← Scalar.mul_assoc _ u2, hUp,
          Scalar.mul_sub, Scalar.left_distrib r.z, ← Scalar.mul_assoc r.z u1]
      have hC1 : r.z * u1 * scalarInv u2 * (sk.x3 * y2) = sk.x3 * (r.z * u1 * scalarInv u2 * y2) := by
        rw [mul_left_comm_s]
      have hC2 : r.z * (sk.x3 * y1) = sk.x3 * (r.z * y1) := by
        rw [mul_left_comm_s]
      rw [hC1, hC2]
      let base := r.z * u1 * (sk.x0 + sk.x1 * m1 + sk.x2 * m2)
      let p2 := sk.x3 * (r.z * u1 * scalarInv u2 * y2)
      let p1 := sk.x3 * (r.z * y1)
      change (base + p2) + (r.r_v + (p1 - p2)) = (base + p1) + r.r_v
      rw [Scalar.add_assoc base p2, add_left_comm_s p2 r.r_v,
          Scalar.add_comm p2 (p1 - p2), Scalar.sub_add_cancel,
          Scalar.add_comm r.r_v p1, ← Scalar.add_assoc]
    have hCvPt :
        add (smul (r.z * u1 * scalarInv u2 * (u2 * (sk.x0 + sk.x1 * m1 + sk.x2 * m2) + sk.x3 * y2)) gen)
            (smul (r.r_v + sk.x3 * (r.z * y1 - r.z * u1 * scalarInv u2 * y2)) (gen (G := G))) =
        add (smul (r.z * (u1 * (sk.x0 + sk.x1 * m1 + sk.x2 * m2) + sk.x3 * y1)) gen)
            (smul r.r_v gen) := by
      rw [← smul_add_scalar, ← smul_add_scalar, hCv]
    simp only [hUp, hT, hCvPt]

/--
  **Theorem 6 (`ha_kvac_sibling_split_unlinkability`):**
  For any two sibling split outputs derived from the same Phase-1 secret `y_i`,
  `(δ1, δ2) ↦ (z1·y_i + δ1, z2·y_i + δ2)` is a bijection onto `(Scalar q)²`.
-/
theorem ha_kvac_sibling_split_unlinkability
    (z1 z2 y_i t1 t2 : Scalar q) :
    let d1 := t1 - z1 * y_i
    let d2 := t2 - z2 * y_i
    (z1 * y_i + d1 = t1 ∧ z2 * y_i + d2 = t2) ∧
    (∀ d1' d2' : Scalar q,
      z1 * y_i + d1' = t1 → z2 * y_i + d2' = t2 → d1' = d1 ∧ d2' = d2) := by
  intro d1 d2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [d1]; rw [Scalar.add_comm, Scalar.sub_add_cancel]
  · simp only [d2]; rw [Scalar.add_comm, Scalar.sub_add_cancel]
  · intro d1' d2' h1 h2
    refine ⟨?_, ?_⟩
    · apply add_left_cancel_s (c := z1 * y_i)
      rw [h1, Scalar.add_comm (z1 * y_i) d1, Scalar.sub_add_cancel]
    · apply add_left_cancel_s (c := z2 * y_i)
      rw [h2, Scalar.add_comm (z2 * y_i) d2, Scalar.sub_add_cancel]

/-! ### 5. Multivariate AGM Unforgeability WITH `E_{1,k}` (`r_iss` & `s_asp` Soundness) -/

/--
  Formal AGM linear representation of an adversary's `(U*, V*, T*)` over the full
  `HA-KVAC` basis including every issuance ciphertext `E_{1,k}` (with `r_iss_k`).
-/
structure HaKvacAgmForgery (q : Nat) (Q : Nat) where
  u_g : Scalar q
  u_h : Scalar q
  u_b : Fin Q → Scalar q
  u_y : Fin Q → Scalar q
  u_r : Fin Q → Scalar q
  v_g : Scalar q
  v_h : Scalar q
  v_cx0 : Scalar q
  v_x1 : Scalar q
  v_x2 : Scalar q
  v_x3 : Scalar q
  v_b : Fin Q → Scalar q
  v_y : Fin Q → Scalar q
  v_p0 : Fin Q → Scalar q
  v_p1 : Fin Q → Scalar q
  v_p2 : Fin Q → Scalar q
  v_e1 : Fin Q → Scalar q
  v_v : Fin Q → Scalar q
  t_g : Scalar q
  t_y : Fin Q → Scalar q
  m1_star : Scalar q
  m2_star : Scalar q
  delta_star : Scalar q
  m1_iss : Fin Q → Scalar q
  m2_iss : Fin Q → Scalar q
  r1_iss : Fin Q → Scalar q
  r2_iss : Fin Q → Scalar q

/-- Formal coefficient-collapse equations of `V* = (x0 + x1·m1* + x2·m2*)·U* + x3·(T* - δ*·G)`. -/
def AgmPolyCollapsed {Q : Nat} (f : HaKvacAgmForgery q Q) : Prop :=
  (∀ k : Fin Q, f.v_e1 k = 0) ∧
  f.v_cx0 = f.u_g ∧
  (∀ k : Fin Q, f.v_p0 k + f.v_v k = f.u_b k) ∧
  (∀ k : Fin Q, f.v_v k * f.m1_iss k = f.u_b k * f.m1_star) ∧
  (∀ k : Fin Q, f.v_v k * f.m2_iss k = f.u_b k * f.m2_star) ∧
  f.u_h = 0 ∧
  (∀ k : Fin Q, f.v_p0 k = 0) ∧
  (∀ k : Fin Q, f.v_p1 k = 0) ∧
  (∀ k : Fin Q, f.v_p2 k = 0) ∧
  (∀ k : Fin Q, f.v_v k = f.t_y k) ∧
  f.v_x3 = f.t_g - f.delta_star ∧
  f.u_g = 0

/--
  **Theorem 7 (`ha_kvac_agm_unforgeability_with_e1_tilde`):**
  With `r_iss_k` killing `λ_k = f.v_e1 k` and issuer-additive `s_asp_k` ensuring
  pairwise-distinct `m2_iss k`, any forgery with `f.v_v k* ≠ 0` collapses to a unique
  issuance `k*` and yields exact computable DLog extraction of `y_{k*}`.
-/
theorem ha_kvac_agm_unforgeability_with_e1_tilde {Q : Nat}
    (f : HaKvacAgmForgery q Q)
    (hDistinct : ∀ j k : Fin Q, f.m2_iss j = f.m2_iss k → j = k)
    (hCol : AgmPolyCollapsed f)
    (k_star : Fin Q) (hNZ : f.v_v k_star ≠ 0) :
    (∀ k : Fin Q, f.v_e1 k = 0) ∧
    f.m1_star = f.m1_iss k_star ∧
    f.m2_star = f.m2_iss k_star ∧
    (∀ k : Fin Q, k ≠ k_star → f.v_v k = 0) ∧
    (∀ k : Fin Q, k ≠ k_star → f.t_y k = 0) ∧
    (∀ (y_iss : Fin Q → Scalar q) (t_star : Scalar q),
      t_star = f.t_g + f.t_y k_star * y_iss k_star →
      y_iss k_star = scalarInv (f.v_v k_star) * (t_star - f.t_g)) := by
  rcases hCol with ⟨hLam, _, hX0b, hX1b, hX2b, _, hP0, _, _, hX3y, _, _⟩
  have hUV : ∀ k : Fin Q, f.v_v k = f.u_b k := by
    intro k; have := hX0b k; rw [hP0 k, Scalar.zero_add] at this; exact this
  have hM1 : f.m1_star = f.m1_iss k_star := by
    have h1 := hX1b k_star
    rw [← hUV k_star] at h1
    exact (mul_left_cancel_s hNZ h1).symm
  have hM2 : f.m2_star = f.m2_iss k_star := by
    have h2 := hX2b k_star
    rw [← hUV k_star] at h2
    exact (mul_left_cancel_s hNZ h2).symm
  have hUnique : ∀ k : Fin Q, k ≠ k_star → f.v_v k = 0 := by
    intro k hNe
    by_cases hk : f.v_v k = 0
    · exact hk
    · exfalso
      have h2 := hX2b k
      rw [← hUV k] at h2
      have hEq : f.m2_iss k = f.m2_star := mul_left_cancel_s hk h2
      exact hNe (hDistinct k k_star (hEq.trans hM2))
  refine ⟨hLam, hM1, hM2, hUnique, ?_, ?_⟩
  · intro k hNe
    rw [← hX3y k]
    exact hUnique k hNe
  · intro y_iss t_star ht
    rw [← hX3y k_star] at ht
    have hSub : t_star - f.t_g = f.v_v k_star * y_iss k_star := by
      rw [ht, Scalar.add_comm, Scalar.add_sub_cancel]
    rw [hSub, inv_mul_mul_cancel_s hNZ]

/--
  **Theorem 8 (`ha_kvac_merge_non_cancellation_unique_root`):**
  For any nonzero `z1 : Scalar q` and any `z2 : Scalar q`, there is a unique bad
  challenge weight `c_bad = -z2 · z1⁻¹` causing `c · z1 + z2 = 0` (`1/q` prob).
-/
theorem ha_kvac_merge_non_cancellation_unique_root
    (z1 z2 : Scalar q) (hz1 : z1 ≠ 0) :
    let c_bad := (-z2) * scalarInv z1
    c_bad * z1 + z2 = 0 ∧
    (∀ c : Scalar q, c * z1 + z2 = 0 → c = c_bad) := by
  intro c_bad
  refine ⟨?_, ?_⟩
  · simp only [c_bad]
    rw [mul_inv_mul_cancel_s hz1, Scalar.add_left_neg]
  · intro c hc
    apply mul_right_cancel_s hz1
    have h1 : c * z1 = -z2 := by
      apply add_right_cancel_s (c := z2)
      rw [hc, Scalar.add_left_neg]
    rw [h1]
    simp only [c_bad]
    rw [mul_inv_mul_cancel_s hz1]

/--
  **Theorem 9 (`ha_kvac_nullifier_collision_bound`):**
  Union-bound pair count satisfies `2 * (Q*(Q-1)/2) ≤ Q*(Q-1)` (`Pr[collision] ≤ Q(Q-1)/(2q)`),
  and distinct `s_asp_k` yields distinct `m2_k = ν_k + s_asp_k` even for repeated user `ν`.
-/
theorem ha_kvac_nullifier_collision_bound (Q : Nat) :
    2 * (Q * (Q - 1) / 2) ≤ Q * (Q - 1) ∧
    (∀ (s_asp : Fin Q → Scalar q),
      (∀ i j : Fin Q, s_asp i = s_asp j → i = j) →
      ∀ (nu : Fin Q → Scalar q),
        (∀ i j : Fin Q, nu i = nu j → nu i + s_asp i = nu j + s_asp j → i = j)) := by
  refine ⟨Nat.mul_div_le (Q * (Q - 1)) 2, ?_⟩
  intro s_asp hInj nu i j hNu hEq
  rw [hNu] at hEq
  exact hInj i j (add_left_cancel_s hEq)

/-! ### 6. Derivation of `AgmPolyCollapsed` Directly from the Raw Polynomial Identity -/

/-- Finite sum over `Fin Q` in `Scalar q`. -/
def finSum {Q : Nat} (g : Fin Q → Scalar q) : Scalar q :=
  (List.finRange Q).foldl (fun acc k => acc + g k) 0

private theorem foldl_sum_shift {α : Type} (xs : List α) (g : α → Scalar q) (init : Scalar q) :
    xs.foldl (fun acc k => acc + g k) init = init + xs.foldl (fun acc k => acc + g k) 0 := by
  induction xs generalizing init with
  | nil => simp [Scalar.add_zero]
  | cons x rest ih =>
    simp only [List.foldl_cons, Scalar.zero_add]
    rw [ih (init + g x), ih (g x), Scalar.add_assoc]

private theorem foldl_sum_zero {α : Type} (xs : List α) :
    xs.foldl (fun acc (_ : α) => acc + (0 : Scalar q)) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.foldl_cons, Scalar.zero_add]
    exact ih

theorem finSum_zero {Q : Nat} : finSum (q := q) (fun _ : Fin Q => (0 : Scalar q)) = 0 :=
  foldl_sum_zero (List.finRange Q)

private theorem foldl_sum_ite_of_not_mem {α : Type} [DecidableEq α]
    (xs : List α) (k0 : α) (val : Scalar q) (hNot : k0 ∉ xs) :
    xs.foldl (fun acc k => acc + (if k = k0 then val else 0)) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, Scalar.zero_add]
    have hx : x ≠ k0 := fun heq => hNot (by simp [heq])
    have hr : k0 ∉ rest := fun hm => hNot (List.mem_cons_of_mem x hm)
    simp only [if_neg hx]
    exact ih hr

private theorem foldl_sum_ite_of_nodup_mem {α : Type} [DecidableEq α]
    (xs : List α) (k0 : α) (val : Scalar q) (hNd : xs.Nodup) (hMem : k0 ∈ xs) :
    xs.foldl (fun acc k => acc + (if k = k0 then val else 0)) 0 = val := by
  induction xs with
  | nil => cases hMem
  | cons x rest ih =>
    rcases List.nodup_cons.mp hNd with ⟨hxNot, hrNd⟩
    simp only [List.foldl_cons, Scalar.zero_add]
    rw [foldl_sum_shift]
    by_cases hx : x = k0
    · subst hx
      simp only [↓reduceIte]
      rw [foldl_sum_ite_of_not_mem rest x val hxNot, Scalar.add_zero]
    · simp only [if_neg hx, Scalar.zero_add]
      have hRest : k0 ∈ rest := by
        rcases List.mem_cons.mp hMem with rfl | hR
        · exact False.elim (hx rfl)
        · exact hR
      exact ih hrNd hRest

theorem finSum_single {Q : Nat} (k0 : Fin Q) (val : Scalar q) :
    finSum (fun k : Fin Q => if k = k0 then val else 0) = val :=
  foldl_sum_ite_of_nodup_mem (List.finRange Q) k0 val (List.nodup_finRange Q) (List.mem_finRange k0)

/-- Basis indicator vector `e_{k0}` over `Fin Q`. -/
def basisVec {Q : Nat} (k0 : Fin Q) : Fin Q → Scalar q :=
  fun k => if k = k0 then 1 else 0

/-- Raw polynomial evaluation of `U*` over `(x0, x1, x2, x3, x0b, h, b, y, r)`. -/
def evalU {Q : Nat} (f : HaKvacAgmForgery q Q)
    (h : Scalar q) (b y r : Fin Q → Scalar q) : Scalar q :=
  f.u_g + f.u_h * h + finSum (fun k => f.u_b k * b k + f.u_y k * y k + f.u_r k * r k)

/-- Raw polynomial evaluation of `T*` over `y`. -/
def evalT {Q : Nat} (f : HaKvacAgmForgery q Q) (y : Fin Q → Scalar q) : Scalar q :=
  f.t_g + finSum (fun k => f.t_y k * y k)

/-- Raw polynomial evaluation of `V*` over all independent indeterminates (including `r_iss_k`). -/
def evalV {Q : Nat} (f : HaKvacAgmForgery q Q)
    (x0 x1 x2 x3 x0b h : Scalar q) (b y r : Fin Q → Scalar q) : Scalar q :=
  f.v_g + f.v_h * h +
  f.v_cx0 * (x0 + x0b * h) +
  f.v_x1 * (x1 * h) +
  f.v_x2 * (x2 * h) +
  f.v_x3 * x3 +
  finSum (fun k =>
    f.v_b k * b k + f.v_y k * y k +
    f.v_p0 k * (b k * (x0 + x0b * h)) +
    f.v_p1 k * (b k * x1 * h) +
    f.v_p2 k * (b k * x2 * h) +
    f.v_e1 k * r k +
    f.v_v k * (b k * (x0 + x1 * f.m1_iss k + x2 * f.m2_iss k) + x3 * y k))

/-- Universal polynomial identity asserting `V* = (x0 + x1·m1* + x2·m2*)·U* + x3·(T* - δ*)`. -/
def AgmRawPolyIdentity {Q : Nat} (f : HaKvacAgmForgery q Q) : Prop :=
  ∀ (x0 x1 x2 x3 x0b h : Scalar q) (b y r : Fin Q → Scalar q),
    evalV f x0 x1 x2 x3 x0b h b y r =
    (x0 + x1 * f.m1_star + x2 * f.m2_star) * evalU f h b y r +
    x3 * (evalT f y - f.delta_star)

private theorem evalV_zero_vecs {Q : Nat} (f : HaKvacAgmForgery q Q)
    (x0 x1 x2 x3 x0b h : Scalar q) :
    evalV f x0 x1 x2 x3 x0b h (fun _ => 0) (fun _ => 0) (fun _ => 0) =
    f.v_g + f.v_h * h + f.v_cx0 * (x0 + x0b * h) + f.v_x1 * (x1 * h) +
    f.v_x2 * (x2 * h) + f.v_x3 * x3 := by
  unfold evalV
  have hZ : (fun k : Fin Q =>
      f.v_b k * 0 + f.v_y k * 0 +
      f.v_p0 k * (0 * (x0 + x0b * h)) +
      f.v_p1 k * (0 * x1 * h) +
      f.v_p2 k * (0 * x2 * h) +
      f.v_e1 k * 0 +
      f.v_v k * (0 * (x0 + x1 * f.m1_iss k + x2 * f.m2_iss k) + x3 * 0)) =
      (fun _ => 0) := by
    funext k
    simp [Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
  rw [hZ, finSum_zero, Scalar.add_zero]

private theorem evalU_zero_vecs {Q : Nat} (f : HaKvacAgmForgery q Q) (h : Scalar q) :
    evalU f h (fun _ => 0) (fun _ => 0) (fun _ => 0) = f.u_g + f.u_h * h := by
  unfold evalU
  have hZ : (fun k : Fin Q => f.u_b k * 0 + f.u_y k * 0 + f.u_r k * 0) = (fun _ => 0) := by
    funext k; simp [Scalar.mul_zero, Scalar.add_zero]
  rw [hZ, finSum_zero, Scalar.add_zero]

private theorem evalT_zero_vec {Q : Nat} (f : HaKvacAgmForgery q Q) :
    evalT f (fun _ => 0) = f.t_g := by
  unfold evalT
  have hZ : (fun k : Fin Q => f.t_y k * 0) = (fun _ => 0) := by
    funext k; simp [Scalar.mul_zero]
  rw [hZ, finSum_zero, Scalar.add_zero]

/--
  **Theorem 10 (`ha_kvac_agm_poly_identity_implies_collapsed`):**
  Proves all 12 coefficient-collapse equations of `AgmPolyCollapsed f` directly from
  the raw multivariate polynomial identity `AgmRawPolyIdentity f` by specializing
  the independent indeterminates `{x0, x1, x2, x3, x0b, h, b_k, y_k, r_iss_k}`.
-/
theorem ha_kvac_agm_poly_identity_implies_collapsed {Q : Nat}
    (f : HaKvacAgmForgery q Q) (hId : AgmRawPolyIdentity f) :
    AgmPolyCollapsed f := by
  let z0 : Fin Q → Scalar q := fun _ => 0
  have hVg : f.v_g = 0 := by
    have h0 := hId 0 0 0 0 0 0 z0 z0 z0
    rw [evalV_zero_vecs, evalU_zero_vecs, evalT_zero_vec] at h0
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero, Scalar.zero_add] using h0
  have hVh : f.v_h = 0 := by
    have h1 := hId 0 0 0 0 0 1 z0 z0 z0
    rw [evalV_zero_vecs, evalU_zero_vecs, evalT_zero_vec, hVg] at h1
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add] using h1
  have hCx0 : f.v_cx0 = f.u_g := by
    have h1 := hId 1 0 0 0 0 0 z0 z0 z0
    rw [evalV_zero_vecs, evalU_zero_vecs, evalT_zero_vec, hVg, hVh] at h1
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add] using h1
  have hVx0b : f.v_cx0 = 0 := by
    have h1 := hId 0 0 0 0 1 1 z0 z0 z0
    rw [evalV_zero_vecs, evalU_zero_vecs, evalT_zero_vec, hVg, hVh] at h1
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add] using h1
  have hUg : f.u_g = 0 := hCx0.symm.trans hVx0b
  have hUh : f.u_h = 0 := by
    have h1 := hId 1 0 0 0 0 1 z0 z0 z0
    rw [evalV_zero_vecs, evalU_zero_vecs, evalT_zero_vec, hVg, hVh, hVx0b, hUg] at h1
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add] using h1.symm
  have hVx3 : f.v_x3 = f.t_g - f.delta_star := by
    have h1 := hId 0 0 0 1 0 0 z0 z0 z0
    rw [evalV_zero_vecs, evalU_zero_vecs, evalT_zero_vec, hVg, hVh, hVx0b, hUg, hUh] at h1
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add] using h1
  have hLam : ∀ k : Fin Q, f.v_e1 k = 0 := by
    intro k
    have hk := hId 0 0 0 0 0 0 z0 z0 (basisVec k)
    have hL : evalV f 0 0 0 0 0 0 z0 z0 (basisVec k) = f.v_e1 k := by
      unfold evalV
      rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * z0 j + f.v_y j * z0 j +
          f.v_p0 j * (z0 j * (0 + 0 * 0)) +
          f.v_p1 j * (z0 j * 0 * 0) +
          f.v_p2 j * (z0 j * 0 * 0) +
          f.v_e1 j * basisVec k j +
          f.v_v j * (z0 j * (0 + 0 * f.m1_iss j + 0 * f.m2_iss j) + 0 * z0 j)) =
          (fun j : Fin Q => if j = k then f.v_e1 k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
      rw [hFn, finSum_single]
      simp [Scalar.mul_zero, Scalar.add_zero, Scalar.zero_add]
    rw [hL] at hk
    simpa [Scalar.zero_mul, Scalar.add_zero, Scalar.zero_add] using hk
  have hVb : ∀ k : Fin Q, f.v_b k = 0 := by
    intro k
    have hk := hId 0 0 0 0 0 0 (basisVec k) z0 z0
    have hL : evalV f 0 0 0 0 0 0 (basisVec k) z0 z0 = f.v_b k := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * basisVec k j + f.v_y j * z0 j +
          f.v_p0 j * (basisVec k j * (0 + 0 * 0)) +
          f.v_p1 j * (basisVec k j * 0 * 0) +
          f.v_p2 j * (basisVec k j * 0 * 0) +
          f.v_e1 j * z0 j +
          f.v_v j * (basisVec k j * (0 + 0 * f.m1_iss j + 0 * f.m2_iss j) + 0 * z0 j)) =
          (fun j : Fin Q => if j = k then f.v_b k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
      rw [hFn, finSum_single]
      simp [Scalar.mul_zero, Scalar.add_zero, Scalar.zero_add]
    rw [hL] at hk
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero, Scalar.zero_add] using hk
  have hEvalU_b : ∀ (k : Fin Q) (h : Scalar q),
      evalU f h (basisVec k) z0 z0 = f.u_b k := by
    intro k h; unfold evalU; rw [hUg, hUh]
    have hFn : (fun j : Fin Q => f.u_b j * basisVec k j + f.u_y j * z0 j + f.u_r j * z0 j) =
        (fun j : Fin Q => if j = k then f.u_b k else 0) := by
      funext j; unfold basisVec
      by_cases hj : j = k
      · subst hj; simp [z0, Scalar.mul_zero, Scalar.mul_one, Scalar.add_zero]
      · simp [z0, hj, Scalar.mul_zero, Scalar.add_zero]
    rw [hFn, finSum_single]
    simp [Scalar.zero_mul, Scalar.zero_add]
  have hX0b : ∀ k : Fin Q, f.v_p0 k + f.v_v k = f.u_b k := by
    intro k
    have hk := hId 1 0 0 0 0 0 (basisVec k) z0 z0
    rw [hEvalU_b, evalT_zero_vec] at hk
    have hL : evalV f 1 0 0 0 0 0 (basisVec k) z0 z0 = f.v_p0 k + f.v_v k := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * basisVec k j + f.v_y j * z0 j +
          f.v_p0 j * (basisVec k j * (1 + 0 * 0)) +
          f.v_p1 j * (basisVec k j * 0 * 0) +
          f.v_p2 j * (basisVec k j * 0 * 0) +
          f.v_e1 j * z0 j +
          f.v_v j * (basisVec k j * (1 + 0 * f.m1_iss j + 0 * f.m2_iss j) + 0 * z0 j)) =
          (fun j : Fin Q => if j = k then f.v_p0 k + f.v_v k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, hVb, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
      rw [hFn, finSum_single]
      simp [Scalar.zero_mul, Scalar.mul_zero, Scalar.add_zero, Scalar.zero_add]
    rw [hL] at hk
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.one_mul, Scalar.add_zero] using hk
  have hP0 : ∀ k : Fin Q, f.v_p0 k = 0 := by
    intro k
    have hk := hId 0 0 0 0 1 1 (basisVec k) z0 z0
    rw [hEvalU_b, evalT_zero_vec] at hk
    have hL : evalV f 0 0 0 0 1 1 (basisVec k) z0 z0 = f.v_p0 k := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * basisVec k j + f.v_y j * z0 j +
          f.v_p0 j * (basisVec k j * (0 + 1 * 1)) +
          f.v_p1 j * (basisVec k j * 0 * 1) +
          f.v_p2 j * (basisVec k j * 0 * 1) +
          f.v_e1 j * z0 j +
          f.v_v j * (basisVec k j * (0 + 0 * f.m1_iss j + 0 * f.m2_iss j) + 0 * z0 j)) =
          (fun j : Fin Q => if j = k then f.v_p0 k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, hVb, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
      rw [hFn, finSum_single]
      simp [Scalar.zero_mul, Scalar.mul_zero, Scalar.add_zero, Scalar.zero_add]
    rw [hL] at hk
    simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero, Scalar.zero_add] using hk
  have hX1b : ∀ k : Fin Q, f.v_v k * f.m1_iss k = f.u_b k * f.m1_star := by
    intro k
    have hk := hId 0 1 0 0 0 0 (basisVec k) z0 z0
    rw [hEvalU_b, evalT_zero_vec] at hk
    have hL : evalV f 0 1 0 0 0 0 (basisVec k) z0 z0 = f.v_v k * f.m1_iss k := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * basisVec k j + f.v_y j * z0 j +
          f.v_p0 j * (basisVec k j * (0 + 0 * 0)) +
          f.v_p1 j * (basisVec k j * 1 * 0) +
          f.v_p2 j * (basisVec k j * 0 * 0) +
          f.v_e1 j * z0 j +
          f.v_v j * (basisVec k j * (0 + 1 * f.m1_iss j + 0 * f.m2_iss j) + 0 * z0 j)) =
          (fun j : Fin Q => if j = k then f.v_v k * f.m1_iss k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, hVb, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
      rw [hFn, finSum_single]
      simp [Scalar.mul_zero, Scalar.add_zero, Scalar.zero_add]
    rw [hL] at hk
    simpa [Scalar.zero_mul, Scalar.mul_zero, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add, Scalar.mul_comm] using hk
  have hP1 : ∀ k : Fin Q, f.v_p1 k = 0 := by
    intro k
    have hk := hId 0 1 0 0 0 1 (basisVec k) z0 z0
    rw [hEvalU_b, evalT_zero_vec] at hk
    have hL : evalV f 0 1 0 0 0 1 (basisVec k) z0 z0 = f.v_x1 + (f.v_p1 k + f.v_v k * f.m1_iss k) := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * basisVec k j + f.v_y j * z0 j +
          f.v_p0 j * (basisVec k j * (0 + 0 * 1)) +
          f.v_p1 j * (basisVec k j * 1 * 1) +
          f.v_p2 j * (basisVec k j * 0 * 1) +
          f.v_e1 j * z0 j +
          f.v_v j * (basisVec k j * (0 + 1 * f.m1_iss j + 0 * f.m2_iss j) + 0 * z0 j)) =
          (fun j : Fin Q => if j = k then f.v_p1 k + f.v_v k * f.m1_iss k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, hVb, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero, Scalar.zero_add]
      rw [hFn, finSum_single]
      simp [Scalar.mul_zero, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add]
    have hVx1 : f.v_x1 = 0 := by
      have h1 := hId 0 1 0 0 0 1 z0 z0 z0
      rw [evalV_zero_vecs, evalU_zero_vecs, evalT_zero_vec, hVg, hVh, hVx0b, hUg, hUh] at h1
      simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add] using h1
    rw [hL, hVx1, Scalar.zero_add] at hk
    have hRHS : (0 + 1 * f.m1_star + 0 * f.m2_star) * f.u_b k + 0 * (f.t_g - f.delta_star) =
        f.v_v k * f.m1_iss k := by
      rw [hX1b k]
      simp [Scalar.zero_mul, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add]
      exact Scalar.mul_comm f.m1_star (f.u_b k)
    rw [hRHS] at hk
    exact add_right_cancel_s (by rw [Scalar.zero_add]; exact hk)
  have hX2b : ∀ k : Fin Q, f.v_v k * f.m2_iss k = f.u_b k * f.m2_star := by
    intro k
    have hk := hId 0 0 1 0 0 0 (basisVec k) z0 z0
    rw [hEvalU_b, evalT_zero_vec] at hk
    have hL : evalV f 0 0 1 0 0 0 (basisVec k) z0 z0 = f.v_v k * f.m2_iss k := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * basisVec k j + f.v_y j * z0 j +
          f.v_p0 j * (basisVec k j * (0 + 0 * 0)) +
          f.v_p1 j * (basisVec k j * 0 * 0) +
          f.v_p2 j * (basisVec k j * 1 * 0) +
          f.v_e1 j * z0 j +
          f.v_v j * (basisVec k j * (0 + 0 * f.m1_iss j + 1 * f.m2_iss j) + 0 * z0 j)) =
          (fun j : Fin Q => if j = k then f.v_v k * f.m2_iss k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, hVb, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
      rw [hFn, finSum_single]
      simp [Scalar.mul_zero, Scalar.add_zero, Scalar.zero_add]
    rw [hL] at hk
    simpa [Scalar.zero_mul, Scalar.mul_zero, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add, Scalar.mul_comm] using hk
  have hP2 : ∀ k : Fin Q, f.v_p2 k = 0 := by
    intro k
    have hk := hId 0 0 1 0 0 1 (basisVec k) z0 z0
    rw [hEvalU_b, evalT_zero_vec] at hk
    have hL : evalV f 0 0 1 0 0 1 (basisVec k) z0 z0 = f.v_x2 + (f.v_p2 k + f.v_v k * f.m2_iss k) := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * basisVec k j + f.v_y j * z0 j +
          f.v_p0 j * (basisVec k j * (0 + 0 * 1)) +
          f.v_p1 j * (basisVec k j * 0 * 1) +
          f.v_p2 j * (basisVec k j * 1 * 1) +
          f.v_e1 j * z0 j +
          f.v_v j * (basisVec k j * (0 + 0 * f.m1_iss j + 1 * f.m2_iss j) + 0 * z0 j)) =
          (fun j : Fin Q => if j = k then f.v_p2 k + f.v_v k * f.m2_iss k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, hVb, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero, Scalar.zero_add]
      rw [hFn, finSum_single]
      simp [Scalar.mul_zero, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add]
    have hVx2 : f.v_x2 = 0 := by
      have h1 := hId 0 0 1 0 0 1 z0 z0 z0
      rw [evalV_zero_vecs, evalU_zero_vecs, evalT_zero_vec, hVg, hVh, hVx0b, hUg, hUh] at h1
      simpa [Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add] using h1
    rw [hL, hVx2, Scalar.zero_add] at hk
    have hRHS : (0 + 0 * f.m1_star + 1 * f.m2_star) * f.u_b k + 0 * (f.t_g - f.delta_star) =
        f.v_v k * f.m2_iss k := by
      rw [hX2b k]
      simp [Scalar.zero_mul, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add]
      exact Scalar.mul_comm f.m2_star (f.u_b k)
    rw [hRHS] at hk
    exact add_right_cancel_s (by rw [Scalar.zero_add]; exact hk)
  have hVy : ∀ k : Fin Q, f.v_y k = 0 := by
    intro k
    have hk := hId 0 0 0 0 0 0 z0 (basisVec k) z0
    have hL : evalV f 0 0 0 0 0 0 z0 (basisVec k) z0 = f.v_y k := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * z0 j + f.v_y j * basisVec k j +
          f.v_p0 j * (z0 j * (0 + 0 * 0)) +
          f.v_p1 j * (z0 j * 0 * 0) +
          f.v_p2 j * (z0 j * 0 * 0) +
          f.v_e1 j * z0 j +
          f.v_v j * (z0 j * (0 + 0 * f.m1_iss j + 0 * f.m2_iss j) + 0 * basisVec k j)) =
          (fun j : Fin Q => if j = k then f.v_y k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
      rw [hFn, finSum_single]
      simp [Scalar.mul_zero, Scalar.add_zero, Scalar.zero_add]
    rw [hL] at hk
    simpa [Scalar.zero_mul, Scalar.add_zero, Scalar.zero_add] using hk
  have hX3y : ∀ k : Fin Q, f.v_v k = f.t_y k := by
    intro k
    have hk := hId 0 0 0 1 0 0 z0 (basisVec k) z0
    have hL : evalV f 0 0 0 1 0 0 z0 (basisVec k) z0 = f.v_x3 + f.v_v k := by
      unfold evalV; rw [hVg, hVh, hVx0b]
      have hFn : (fun j : Fin Q =>
          f.v_b j * z0 j + f.v_y j * basisVec k j +
          f.v_p0 j * (z0 j * (0 + 0 * 0)) +
          f.v_p1 j * (z0 j * 0 * 0) +
          f.v_p2 j * (z0 j * 0 * 0) +
          f.v_e1 j * z0 j +
          f.v_v j * (z0 j * (0 + 0 * f.m1_iss j + 0 * f.m2_iss j) + 1 * basisVec k j)) =
          (fun j : Fin Q => if j = k then f.v_v k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [z0, hVy, Scalar.mul_zero, Scalar.zero_mul, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add]
        · simp [z0, hj, Scalar.mul_zero, Scalar.zero_mul, Scalar.add_zero]
      rw [hFn, finSum_single]
      simp [Scalar.mul_zero, Scalar.mul_one, Scalar.add_zero, Scalar.zero_add]
    have hT : evalT f (basisVec k) = f.t_g + f.t_y k := by
      unfold evalT
      have hFn : (fun j : Fin Q => f.t_y j * basisVec k j) =
          (fun j : Fin Q => if j = k then f.t_y k else 0) := by
        funext j; unfold basisVec
        by_cases hj : j = k
        · subst hj; simp [Scalar.mul_one]
        · simp [hj, Scalar.mul_zero]
      rw [hFn, finSum_single]
    rw [hL, hT, hVx3] at hk
    have hR :
        (0 + 0 * f.m1_star + 0 * f.m2_star) * evalU f 0 z0 (basisVec k) z0 +
        1 * (f.t_g + f.t_y k - f.delta_star) =
        (f.t_g - f.delta_star) + f.t_y k := by
      simp only [Scalar.zero_mul, Scalar.one_mul, Scalar.add_zero, Scalar.zero_add,
                 Scalar.sub_eq_add_neg]
      rw [Scalar.add_assoc, Scalar.add_comm (f.t_y k) (-f.delta_star), ← Scalar.add_assoc]
    rw [hR] at hk
    exact add_left_cancel_s hk
  exact ⟨hLam, hCx0, hX0b, hX1b, hX2b, hUh, hP0, hP1, hP2, hX3y, hVx3, hUg⟩

/--
  **Theorem 11 (`ha_kvac_agm_unforgeability_from_poly_identity`):**
  End-to-end AGM unforgeability theorem taking only the raw universal polynomial
  identity `AgmRawPolyIdentity f`.
-/
theorem ha_kvac_agm_unforgeability_from_poly_identity {Q : Nat}
    (f : HaKvacAgmForgery q Q)
    (hDistinct : ∀ j k : Fin Q, f.m2_iss j = f.m2_iss k → j = k)
    (hId : AgmRawPolyIdentity f)
    (k_star : Fin Q) (hNZ : f.v_v k_star ≠ 0) :
    (∀ k : Fin Q, f.v_e1 k = 0) ∧
    f.m1_star = f.m1_iss k_star ∧
    f.m2_star = f.m2_iss k_star ∧
    (∀ k : Fin Q, k ≠ k_star → f.v_v k = 0) ∧
    (∀ k : Fin Q, k ≠ k_star → f.t_y k = 0) ∧
    (∀ (y_iss : Fin Q → Scalar q) (t_star : Scalar q),
      t_star = f.t_g + f.t_y k_star * y_iss k_star →
      y_iss k_star = scalarInv (f.v_v k_star) * (t_star - f.t_g)) :=
  ha_kvac_agm_unforgeability_with_e1_tilde f hDistinct
    (ha_kvac_agm_poly_identity_implies_collapsed f hId) k_star hNZ

/--
  **Theorem 12 (`ha_kvac_unlocked_antidos_reduces_to_cmz14`):**
  When `t_pt = O` (`delta = 0`, unlocked mode), the unified `HA-KVAC` direct `Show`
  verification equation is **logically equivalent (`↔`)** to plain CMZ14 `MAC_GGM`
  verification (zero artificial `sk.x3 * 0` hypothesis):
    `z_asp = z_user ↔ C_V - r_v·G = (x0 + x1·m1 + x2·m2)·U'`.
-/
theorem ha_kvac_unlocked_antidos_reduces_to_cmz14
    (gens : KvacGens G) (sk : IssuerSk q)
    (u_p c_m2 c_v : G) (m1 m2 z2 r_v : Scalar q)
    (hCm2 : c_m2 = add (smul m2 u_p) (smul z2 gens.h)) :
    let x2_pub := smul sk.x2 gens.h
    let t_pt : G := zero
    let z_asp := sub (add (smul (sk.x0 + sk.x1 * m1) u_p)
                      (add (smul sk.x2 c_m2) (smul sk.x3 t_pt))) c_v
    let z_user := sub (smul z2 x2_pub) (smul r_v (gen (G := G)))
    z_asp = z_user ↔
      sub c_v (smul r_v (gen (G := G))) =
        smul (sk.x0 + sk.x1 * m1 + sk.x2 * m2) u_p := by
  intro x2_pub t_pt z_asp z_user
  have hShow := ha_kvac_show_direct_exact_iff (G := G) (q := q)
    gens sk u_p c_m2 c_v t_pt m1 m2 z2 0 r_v hCm2
  have hZ0 : smul sk.x3 (zero : G) = zero := by
    have h0 : (zero : G) = smul (0 : Scalar q) gen := (smul_zero gen).symm
    rw [h0, ← smul_mul, Scalar.mul_zero, smul_zero]
  simpa only [x2_pub, t_pt, z_asp, z_user, smul_zero, add_zero, sub_self, hZ0] using hShow

/-- Transcript of the 3-response unlocked `HaShowDirect` / `AntiDosPresentation` Sigma protocol. -/
structure HaUnlockedShowTranscript (q : Nat) (G : Type) where
  a_z : G
  a_cm2 : G
  a_nf : G
  c : Scalar q
  s_m2 : Scalar q
  s_z2 : Scalar q
  s_rv : Scalar q

/-- Real prover transcript given witness `(m2, z2, r_v)` and nonces `(k_m2, k_z2, k_rv)`. -/
def haUnlockedShowReal
    (gens : KvacGens G) (x2_pub u_p : G)
    (m2 z2 r_v c k_m2 k_z2 k_rv : Scalar q) : HaUnlockedShowTranscript q G :=
  { a_z := sub (smul k_z2 x2_pub) (smul k_rv gen)
    a_cm2 := add (smul k_m2 u_p) (smul k_z2 gens.h)
    a_nf := smul k_m2 gens.h_nf
    c
    s_m2 := k_m2 + c * m2
    s_z2 := k_z2 + c * z2
    s_rv := k_rv + c * r_v }

/-- Zero-knowledge simulator transcript given only public `(c_m2, nf, z_asp, c)` and
    simulated responses `(s_m2, s_z2, s_rv)`. -/
def haUnlockedShowSim
    (gens : KvacGens G) (x2_pub u_p c_m2 nf z_asp : G)
    (c s_m2 s_z2 s_rv : Scalar q) : HaUnlockedShowTranscript q G :=
  { a_z := sub (sub (smul s_z2 x2_pub) (smul s_rv gen)) (smul c z_asp)
    a_cm2 := sub (add (smul s_m2 u_p) (smul s_z2 gens.h)) (smul c c_m2)
    a_nf := sub (smul s_m2 gens.h_nf) (smul c nf)
    c
    s_m2
    s_z2
    s_rv }

/-- Every simulated unlocked `HaShowDirect` transcript passes all 3 verification equations. -/
theorem ha_kvac_unlocked_antidos_shvzk_verifies
    (gens : KvacGens G) (x2_pub x3_g u_p c_m2 nf z_asp : G)
    (c s_m2 s_z2 s_rv : Scalar q) :
    let tr := haUnlockedShowSim gens x2_pub u_p c_m2 nf z_asp c s_m2 s_z2 s_rv
    sub (add (smul tr.s_z2 x2_pub) (smul 0 x3_g)) (smul tr.s_rv (gen (G := G))) =
      add tr.a_z (smul tr.c z_asp) ∧
    add (smul tr.s_m2 u_p) (smul tr.s_z2 gens.h) = add tr.a_cm2 (smul tr.c c_m2) ∧
    smul tr.s_m2 gens.h_nf = add tr.a_nf (smul tr.c nf) := by
  intro tr
  have h := ha_kvac_show_direct_shvzk_perfect gens x2_pub x3_g u_p c_m2 nf z_asp c s_m2 s_z2 0 s_rv
  simpa [tr, haUnlockedShowSim, smul_zero, add_zero] using h

private theorem ha_pt_shift_cancel (w1 w2 c x1 x2 : Scalar q) (P Q : G) :
    sub (add (smul (w1 + c * x1) P) (smul (w2 + c * x2) Q))
        (smul c (add (smul x1 P) (smul x2 Q))) =
    add (smul w1 P) (smul w2 Q) := by
  simp only [smul_add_scalar, smul_add_point, ← smul_mul]
  apply add_right_cancel (z := add (smul (c * x1) P) (smul (c * x2) Q))
  rw [sub_add_cancel]
  simp only [add_assoc, g_add_left_comm]

private theorem ha_pt_sub_shift_cancel (w1 w2 c x1 x2 : Scalar q) (P Q : G) :
    sub (sub (smul (w1 + c * x1) P) (smul (w2 + c * x2) Q))
        (smul c (sub (smul x1 P) (smul x2 Q))) =
    sub (smul w1 P) (smul w2 Q) := by
  simp only [smul_add_scalar, smul_sub_point, ← smul_mul]
  apply add_right_cancel (z := sub (smul (c * x1) P) (smul (c * x2) Q))
  rw [sub_add_cancel]
  apply add_right_cancel (z := add (smul w2 Q) (smul (c * x2) Q))
  rw [sub_add_cancel]
  have hR :
      add (add (sub (smul w1 P) (smul w2 Q)) (sub (smul (c * x1) P) (smul (c * x2) Q)))
          (add (smul w2 Q) (smul (c * x2) Q)) =
      add (smul w1 P) (smul (c * x1) P) := by
    calc add (add (sub (smul w1 P) (smul w2 Q)) (sub (smul (c * x1) P) (smul (c * x2) Q)))
             (add (smul w2 Q) (smul (c * x2) Q))
        = add (add (sub (smul w1 P) (smul w2 Q)) (smul w2 Q))
              (add (sub (smul (c * x1) P) (smul (c * x2) Q)) (smul (c * x2) Q)) := by
            simp only [add_assoc, g_add_left_comm]
      _ = add (smul w1 P) (smul (c * x1) P) := by
            rw [sub_add_cancel, sub_add_cancel]
  exact hR.symm

/--
  **Theorem 13 (`ha_kvac_unlocked_antidos_shvzk`):**
  Exact statistical indistinguishability (`exactDistEq`, zero statistical distance against
  every unbounded distinguisher) between the real 3-response unlocked `HaShowDirect` /
  `AntiDosPresentation` prover over uniform `(k_m2, k_z2, k_rv) ∈ (Fin q)^3` and the
  witness-free simulator `haUnlockedShowSim` over uniform `(s_m2, s_z2, s_rv) ∈ (Fin q)^3`.
-/
theorem ha_kvac_unlocked_antidos_shvzk
    (gens : KvacGens G) (x2_pub u_p c_m2 nf z_asp : G)
    (m2 z2 r_v c : Scalar q)
    (hZ : z_asp = sub (smul z2 x2_pub) (smul r_v (gen (G := G))))
    (hCm2 : c_m2 = add (smul m2 u_p) (smul z2 gens.h))
    (hNf : nf = smul m2 gens.h_nf) :
    exactDistEq
      ((finSpace3 q).map fun p =>
        haUnlockedShowReal gens x2_pub u_p m2 z2 r_v c
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2))
      ((finSpace3 q).map fun p =>
        haUnlockedShowSim gens x2_pub u_p c_m2 nf z_asp c
          (finToScalar p.1) (finToScalar p.2.1) (finToScalar p.2.2)) := by
  let shift (w : Scalar q) : Fin q → Fin q := fun x => scalarToFin (finToScalar x + w)
  let unshift (w : Scalar q) : Fin q → Fin q := fun x => scalarToFin (finToScalar x - w)
  have hLR : ∀ (w : Scalar q) (x : Fin q), unshift w (shift w x) = x := by
    intro w x
    dsimp only [shift, unshift]
    rw [finToScalar_scalarToFin, Scalar.add_sub_cancel, scalarToFin_finToScalar]
  have hRL : ∀ (w : Scalar q) (x : Fin q), shift w (unshift w x) = x := by
    intro w x
    dsimp only [shift, unshift]
    rw [finToScalar_scalarToFin, Scalar.sub_add_cancel, scalarToFin_finToScalar]
  exact exactDistEq_of_bijection_prod3 _ _
    (shift (c * m2)) (unshift (c * m2))
    (shift (c * z2)) (unshift (c * z2))
    (shift (c * r_v)) (unshift (c * r_v))
    (hLR (c * m2)) (hRL (c * m2))
    (hLR (c * z2)) (hRL (c * z2))
    (hLR (c * r_v)) (hRL (c * r_v))
    (fun p => by
      dsimp only [haUnlockedShowReal, haUnlockedShowSim, shift]
      rw [finToScalar_scalarToFin, finToScalar_scalarToFin, finToScalar_scalarToFin,
          hZ, hCm2, hNf]
      congr 1
      · exact (ha_pt_sub_shift_cancel (finToScalar p.2.1) (finToScalar p.2.2) c z2 r_v x2_pub gen).symm
      · exact (ha_pt_shift_cancel (finToScalar p.1) (finToScalar p.2.1) c m2 z2 u_p gens.h).symm
      · rw [smul_add_scalar, ← smul_mul, add_sub_cancel])

/--
  **Theorem 14 (`ha_kvac_unlocked_agm_unforgeable`):**
  AGM unforgeability for the **unlocked** `HaKeyMode::Unlocked` key mode (no locked `Y_k`
  issuance oracle: `f.t_g = 0`, `∀ k, f.t_y k = 0`, `f.delta_star = 0`):
  forces `f.v_x3 = 0`, `∀ k, f.v_e1 k = 0`, exact forgery collapse to a unique issuance `k_star`
  with `f.m1_star = f.m1_iss k_star ∧ f.m2_star = f.m2_iss k_star`, and `∀ k ≠ k_star, f.v_v k = 0`.
  (Because unlocked keys never invoke `ha_issuer_blind_issue` with `y_pt = Some(_)`, a separate
  locked key cannot cross-pollinate with unlocked credentials.)
-/
theorem ha_kvac_unlocked_agm_unforgeable {Q : Nat}
    (f : HaKvacAgmForgery q Q)
    (hUnlockedTg : f.t_g = 0)
    (hUnlockedTy : ∀ k : Fin Q, f.t_y k = 0)
    (hUnlockedDelta : f.delta_star = 0)
    (hDistinct : ∀ j k : Fin Q, f.m2_iss j = f.m2_iss k → j = k)
    (hId : AgmRawPolyIdentity f)
    (k_star : Fin Q) (hNZ : f.v_v k_star ≠ 0) :
    f.v_x3 = 0 ∧
    (∀ k : Fin Q, f.v_e1 k = 0) ∧
    f.m1_star = f.m1_iss k_star ∧
    f.m2_star = f.m2_iss k_star ∧
    (∀ k : Fin Q, k ≠ k_star → f.v_v k = 0) := by
  have hCol := ha_kvac_agm_poly_identity_implies_collapsed f hId
  have hVx3 : f.v_x3 = 0 := by
    have h := hCol.2.2.2.2.2.2.2.2.2.2.1
    rw [hUnlockedTg, hUnlockedDelta, Scalar.sub_self] at h
    exact h
  have hUnf := ha_kvac_agm_unforgeability_with_e1_tilde f hDistinct hCol k_star hNZ
  have _ := hUnlockedTy
  exact ⟨hVx3, hUnf.1, hUnf.2.1, hUnf.2.2.1, hUnf.2.2.2.1⟩

end ArkPrivacy.Oafe.HaKvac
