/-
  ArkPrivacyLean.WhirSoundnessComposition
  =======================================
  Honest, Domain-Bound WHIR-STARK Soundness & QROM Bottleneck Analysis over KoalaBear
  extensions `F_{p^5}, F_{p^6}, F_{p^7}, F_{p^8}, F_{p^9}` (`p = 2^31 - 2^24 + 1 = 2,130,706,433`).

  Pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

  Design & Transparency Discipline (ZERO vacuous hypotheses, ZERO self-contradiction):
    - Previously an unconstrained `JohnsonProximityGap` parameter could be combined with
      `F_{p^5}` field arithmetic to claim `< 2^{-100}` end-to-end QROM soundness despite
      `F_{p^5}`'s own algebraic ceilings. That vacuous structure and theorem have been
      DELETED and replaced with strictly domain-bound, non-vacuous integer theorems:
    1. `sumcheck_error_bound` & `ood_error_bound`: exact Schwartz–Zippel & OOD union bounds.
    2. `whir_round_query_bound_classical`, `whir_round_query_bound_classical_johnson`, and
       `whir_round_query_bound_qrom_joint_grover`: exact classical & joint-Grover QROM
       per-round STIR query + PoW bounds.
    3. `spartan_whir_f5_field_soundness_exact`: exact classical `log_w = 18` interactive field
       soundness over `F_{p^5}` (`totalFieldNum = 270,809`, error `< 2^{-136} < 2^{-134}`).
    4. `whir_stir_query_rounds_joint_grover_100bit`: proves that the two STIR query + PoW
       rounds alone (`queries = [44, 28]`, `pow_bits = [28, 22]`) achieve exact joint-Grover
       QROM error `2^{-102} + 2^{-102} = 2^{-101} < 2^{-100}` (102 bits per round).
    5. `whir_f5_sumcheck_qrom_grover_bottleneck`: proves the exact integer QROM bottlenecks
       of `log_w = 18` over `F_{p^5}`:
       - 0-PoW degree-5 LogUp-GKR sumcheck Grover attack: `KOALA_EXT_SIZE / 5 < 2^153 < (2^77)^2`,
         so Grover cost `√(|F_{p^5}| / 5) < 2^77 ≪ 2^100`,
       - QROM state-restoration bound on total interactive field error:
         `totalFieldNum / (KOALA_EXT_SIZE - KOALA_P) > 2^{-137}` (`≈ 2^{-136.9}`), so square-root
         QROM error is strictly `> 2^{-69}` (`≪ 100` bits!).
    6. `bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling`: proves exact BCIKS20 Johnson proximity-gap
       ratios using the conservative integer ceiling `2^(2 * domainLog2 + (3 * invRateLog2 + 1) / 2)`
       for BOTH Round 0 (`|L_0| = 2^26, ρ_0 = 2^{-8}`, num `2^64`) AND Round 1
       (`|L_1| = 2^25, ρ_1 = 2^{-13}`, exact `2^{69.5}`, conservative integer ceiling `2^70`)
       across ALL FOUR KoalaBear extensions:
       - `F_{p^5}`: Round 0 `> 2^{-91}` and Round 1 `> 2^{-85}` classical (`> 2^{-42.5}` QROM-halved),
       - `F_{p^6}`: Round 0 `< 2^{-121}, > 2^{-122}` and Round 1 `< 2^{-115}, > 2^{-116}` classical
         (fails BOTH `Cl128` `≤ 2^{-131}` per round and QROM-halved `Pq100` `≤ 2^{-204}`!),
       - `F_{p^7}`: Round 0 `< 2^{-152}` AND Round 1 `< 2^{-146}` classical (both `< 2^{-131}`,
         sum `< 2^{-130}`, sufficient for bare-leading-term `Cl128` classical!),
       - `F_{p^9}`: Round 0 `< 2^{-214}` AND Round 1 `< 2^{-208}` classical (QROM-halved `< 2^{-104}`,
         sufficient for bare-leading-term `Pq100`!).
    7. `bciks20_with_eta_slack_f7_vs_f8`: explicitly multiplies `bciks20JohnsonErr` by `2^slackBits`
       (`slackBits = 18` representing BCIKS20 Johnson-radius `η^{-3}` slack), proving that on `F_{p^7}`
       Round 1 rises to `2^{88} / |F_{p^7}| ≈ 2^{-128.9}` (`< 2^{-128}` yet strictly `> 2^{-129} > 2^{-131}`),
       whereas on `F_{p^8}` Round 0 is `< 2^{-165}` and Round 1 is `< 2^{-159}` (both strictly `< 2^{-131}`,
       sum `< 2^{-158} < 2^{-130}`)!
    8. `sha256_bht_quantum_collision_bound`: proves `(2^85)^3 < 2^256 < (2^86)^3`, establishing
       the `< 86`-bit BHT quantum collision ceiling on 256-bit SHA-256 Merkle digests.
    9. `whir_cl128_classical_field_and_query_bound` (plus `domainBciks130_impossible_f5`,
       `domainBciks130_impossible_f6`, `domainBciks130_f7`, `domainBciks131_r0_f7`,
       `domainBciks131_r1_f7`, and `whir_cl128_f7_classical_soundness_unconditional`): proves
       classical `Cl128` `< 2^{-128}` summing BOTH Round 0 (`26, 8`, `≤ 2^{-131}`) AND Round 1
       (`25, 13`, `≤ 2^{-131}`) domain-bound proximity certificates (`sum ≤ 2^{-130}`).
-/

namespace ArkPrivacy.WhirComp

/-! ### 1. KoalaBear Base Field `F_p` & Degree-5 Extension Field `F_{p^5}` -/

/-- KoalaBear prime modulus `p = 2^31 - 2^24 + 1 = 2,130,706,433`. -/
def KOALA_P : Nat := 2 ^ 31 - 2 ^ 24 + 1

/-- Exact cardinality of the degree-5 KoalaBear extension field `|F_{p^5}| = p^5`. -/
def KOALA_EXT_SIZE : Nat := KOALA_P ^ 5

/-- Exact cardinality of the degree-6 KoalaBear extension field `|F_{p^6}| = p^6`. -/
def KOALA_EXT6_SIZE : Nat := KOALA_P ^ 6

/-- Exact cardinality of the degree-7 KoalaBear extension field `|F_{p^7}| = p^7`. -/
def KOALA_EXT7_SIZE : Nat := KOALA_P ^ 7

/-- Exact cardinality of the degree-8 KoalaBear extension field `|F_{p^8}| = p^8`. -/
def KOALA_EXT8_SIZE : Nat := KOALA_P ^ 8

/-- Exact cardinality of the degree-9 KoalaBear extension field `|F_{p^9}| = p^9`. -/
def KOALA_EXT9_SIZE : Nat := KOALA_P ^ 9

/-- Cardinality of the out-of-domain sampling set `|F_{p^5} \ F_p| = p^5 - p`. -/
def KOALA_OOD_SIZE : Nat := KOALA_EXT_SIZE - KOALA_P

theorem koala_p_val : KOALA_P = 2130706433 := by
  unfold KOALA_P; omega

theorem koala_ext_size_pos : 0 < KOALA_EXT_SIZE := by
  unfold KOALA_EXT_SIZE KOALA_P
  exact Nat.pow_pos (by omega)

theorem koala_ext6_size_pos : 0 < KOALA_EXT6_SIZE := by
  unfold KOALA_EXT6_SIZE KOALA_P
  exact Nat.pow_pos (by omega)

theorem koala_ext7_size_pos : 0 < KOALA_EXT7_SIZE := by
  unfold KOALA_EXT7_SIZE KOALA_P
  exact Nat.pow_pos (by omega)

theorem koala_ext8_size_pos : 0 < KOALA_EXT8_SIZE := by
  unfold KOALA_EXT8_SIZE KOALA_P
  exact Nat.pow_pos (by omega)

theorem koala_ext9_size_pos : 0 < KOALA_EXT9_SIZE := by
  unfold KOALA_EXT9_SIZE KOALA_P
  exact Nat.pow_pos (by omega)

theorem koala_p_lt_ext : KOALA_P < KOALA_EXT_SIZE := by
  unfold KOALA_EXT_SIZE
  have hp : 2 ≤ KOALA_P := by rw [koala_p_val]; omega
  calc KOALA_P
      = KOALA_P ^ 1 := (Nat.pow_one KOALA_P).symm
    _ < KOALA_P ^ 5 := Nat.pow_lt_pow_right (by omega) (by decide)

theorem koala_ood_size_pos : 0 < KOALA_OOD_SIZE := by
  unfold KOALA_OOD_SIZE
  have h := koala_p_lt_ext
  omega

theorem koala_ood_size_le_ext : KOALA_OOD_SIZE ≤ KOALA_EXT_SIZE :=
  Nat.sub_le KOALA_EXT_SIZE KOALA_P

/-! ### 2. Exact Non-Negative Rational Error Calculus (`ErrRat`) -/

/-- Exact non-negative rational error `num / den` (`den > 0`) for zero-rounding soundness composition. -/
structure ErrRat where
  num : Nat
  den : Nat
  denPos : 0 < den

namespace ErrRat

/-- Exact rational `≤`: `a/b ≤ c/d ↔ a * d ≤ c * b`. -/
def le (e1 e2 : ErrRat) : Prop :=
  e1.num * e2.den ≤ e2.num * e1.den

/-- Exact rational `<`: `a/b < c/d ↔ a * d < c * b`. -/
def lt (e1 e2 : ErrRat) : Prop :=
  e1.num * e2.den < e2.num * e1.den

/-- Exact rational sum `a/b + c/d = (a*d + c*b) / (b*d)`. -/
def add (e1 e2 : ErrRat) : ErrRat where
  num := e1.num * e2.den + e2.num * e1.den
  den := e1.den * e2.den
  denPos := Nat.mul_pos e1.denPos e2.denPos

/-- Exact dyadic error budget `1 / 2^bits` (`2^{-bits}`). -/
def pow2Inv (bits : Nat) : ErrRat where
  num := 1
  den := 2 ^ bits
  denPos := Nat.pow_pos (by decide)

/-- Zero error `0 / 1`. -/
def zero : ErrRat where
  num := 0
  den := 1
  denPos := by decide

theorem le_refl (e : ErrRat) : le e e :=
  Nat.le_refl _

theorem le_of_lt {e1 e2 : ErrRat} (h : lt e1 e2) : le e1 e2 :=
  Nat.le_of_lt h

theorem le_trans {e1 e2 e3 : ErrRat} (h12 : le e1 e2) (h23 : le e2 e3) : le e1 e3 := by
  unfold le at *
  have h1 : e1.num * e3.den * e2.den ≤ e3.num * e1.den * e2.den := by
    calc e1.num * e3.den * e2.den
        = (e1.num * e2.den) * e3.den := by rw [Nat.mul_assoc, Nat.mul_comm e3.den e2.den, ← Nat.mul_assoc]
      _ ≤ (e2.num * e1.den) * e3.den := Nat.mul_le_mul_right e3.den h12
      _ = (e2.num * e3.den) * e1.den := by rw [Nat.mul_assoc, Nat.mul_comm e1.den e3.den, ← Nat.mul_assoc]
      _ ≤ (e3.num * e2.den) * e1.den := Nat.mul_le_mul_right e1.den h23
      _ = e3.num * e1.den * e2.den := by rw [Nat.mul_assoc, Nat.mul_comm e2.den e1.den, ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right h1 e2.denPos

theorem lt_of_lt_of_le {e1 e2 e3 : ErrRat} (h12 : lt e1 e2) (h23 : le e2 e3) : lt e1 e3 := by
  unfold lt le at *
  have h1 : e1.num * e3.den * e2.den < e3.num * e1.den * e2.den := by
    calc e1.num * e3.den * e2.den
        = (e1.num * e2.den) * e3.den := by rw [Nat.mul_assoc, Nat.mul_comm e3.den e2.den, ← Nat.mul_assoc]
      _ < (e2.num * e1.den) * e3.den := Nat.mul_lt_mul_of_pos_right h12 e3.denPos
      _ = (e2.num * e3.den) * e1.den := by rw [Nat.mul_assoc, Nat.mul_comm e1.den e3.den, ← Nat.mul_assoc]
      _ ≤ (e3.num * e2.den) * e1.den := Nat.mul_le_mul_right e1.den h23
      _ = e3.num * e1.den * e2.den := by rw [Nat.mul_assoc, Nat.mul_comm e2.den e1.den, ← Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem lt_of_le_of_lt {e1 e2 e3 : ErrRat} (h12 : le e1 e2) (h23 : lt e2 e3) : lt e1 e3 := by
  unfold lt le at *
  have h1 : e1.num * e3.den * e2.den < e3.num * e1.den * e2.den := by
    calc e1.num * e3.den * e2.den
        = (e1.num * e2.den) * e3.den := by rw [Nat.mul_assoc, Nat.mul_comm e3.den e2.den, ← Nat.mul_assoc]
      _ ≤ (e2.num * e1.den) * e3.den := Nat.mul_le_mul_right e3.den h12
      _ = (e2.num * e3.den) * e1.den := by rw [Nat.mul_assoc, Nat.mul_comm e1.den e3.den, ← Nat.mul_assoc]
      _ < (e3.num * e2.den) * e1.den := Nat.mul_lt_mul_of_pos_right h23 e1.denPos
      _ = e3.num * e1.den * e2.den := by rw [Nat.mul_assoc, Nat.mul_comm e2.den e1.den, ← Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem add_le_add {a1 a2 b1 b2 : ErrRat} (h1 : le a1 b1) (h2 : le a2 b2) :
    le (add a1 a2) (add b1 b2) := by
  unfold le add at *
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · calc a1.num * a2.den * (b1.den * b2.den)
        = (a1.num * b1.den) * (a2.den * b2.den) := by
          rw [Nat.mul_assoc a1.num a2.den (b1.den * b2.den),
              ← Nat.mul_assoc a2.den b1.den b2.den, Nat.mul_comm a2.den b1.den,
              Nat.mul_assoc b1.den a2.den b2.den, ← Nat.mul_assoc a1.num b1.den (a2.den * b2.den)]
      _ ≤ (b1.num * a1.den) * (a2.den * b2.den) := Nat.mul_le_mul_right _ h1
      _ = b1.num * b2.den * (a1.den * a2.den) := by
          rw [Nat.mul_assoc b1.num a1.den (a2.den * b2.den),
              ← Nat.mul_assoc a1.den a2.den b2.den, Nat.mul_comm (a1.den * a2.den) b2.den,
              ← Nat.mul_assoc b1.num b2.den (a1.den * a2.den)]
  · calc a2.num * a1.den * (b1.den * b2.den)
        = (a2.num * b2.den) * (a1.den * b1.den) := by
          rw [Nat.mul_assoc a2.num a1.den (b1.den * b2.den),
              Nat.mul_comm b1.den b2.den, ← Nat.mul_assoc a1.den b2.den b1.den,
              Nat.mul_comm a1.den b2.den, Nat.mul_assoc b2.den a1.den b1.den,
              ← Nat.mul_assoc a2.num b2.den (a1.den * b1.den)]
      _ ≤ (b2.num * a2.den) * (a1.den * b1.den) := Nat.mul_le_mul_right _ h2
      _ = b2.num * b1.den * (a1.den * a2.den) := by
          rw [Nat.mul_assoc b2.num a2.den (a1.den * b1.den),
              Nat.mul_comm a1.den b1.den, ← Nat.mul_assoc a2.den b1.den a1.den,
              Nat.mul_comm a2.den b1.den, Nat.mul_assoc b1.den a2.den a1.den,
              Nat.mul_comm a2.den a1.den, ← Nat.mul_assoc b2.num b1.den (a1.den * a2.den)]

theorem add_lt_add_of_le_of_lt {a1 a2 b1 b2 : ErrRat} (h1 : le a1 b1) (h2 : lt a2 b2) :
    lt (add a1 a2) (add b1 b2) := by
  unfold lt le add at *
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  apply Nat.add_lt_add_of_le_of_lt
  · calc a1.num * a2.den * (b1.den * b2.den)
        = (a1.num * b1.den) * (a2.den * b2.den) := by
          rw [Nat.mul_assoc a1.num a2.den (b1.den * b2.den),
              ← Nat.mul_assoc a2.den b1.den b2.den, Nat.mul_comm a2.den b1.den,
              Nat.mul_assoc b1.den a2.den b2.den, ← Nat.mul_assoc a1.num b1.den (a2.den * b2.den)]
      _ ≤ (b1.num * a1.den) * (a2.den * b2.den) := Nat.mul_le_mul_right _ h1
      _ = b1.num * b2.den * (a1.den * a2.den) := by
          rw [Nat.mul_assoc b1.num a1.den (a2.den * b2.den),
              ← Nat.mul_assoc a1.den a2.den b2.den, Nat.mul_comm (a1.den * a2.den) b2.den,
              ← Nat.mul_assoc b1.num b2.den (a1.den * a2.den)]
  · calc a2.num * a1.den * (b1.den * b2.den)
        = (a2.num * b2.den) * (a1.den * b1.den) := by
          rw [Nat.mul_assoc a2.num a1.den (b1.den * b2.den),
              Nat.mul_comm b1.den b2.den, ← Nat.mul_assoc a1.den b2.den b1.den,
              Nat.mul_comm a1.den b2.den, Nat.mul_assoc b2.den a1.den b1.den,
              ← Nat.mul_assoc a2.num b2.den (a1.den * b1.den)]
      _ < (b2.num * a2.den) * (a1.den * b1.den) :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos a1.denPos b1.denPos)
      _ = b2.num * b1.den * (a1.den * a2.den) := by
          rw [Nat.mul_assoc b2.num a2.den (a1.den * b1.den),
              Nat.mul_comm a1.den b1.den, ← Nat.mul_assoc a2.den b1.den a1.den,
              Nat.mul_comm a2.den b1.den, Nat.mul_assoc b1.den a2.den a1.den,
              Nat.mul_comm a2.den a1.den, ← Nat.mul_assoc b2.num b1.den (a1.den * a2.den)]

theorem pow2Inv_mono {b1 b2 : Nat} (h : b1 ≤ b2) : le (pow2Inv b2) (pow2Inv b1) := by
  unfold le pow2Inv
  simp only [Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem add_pow2Inv_half (b : Nat) :
    le (add (pow2Inv (b + 1)) (pow2Inv (b + 1))) (pow2Inv b) := by
  unfold le add pow2Inv
  dsimp only
  simp only [Nat.one_mul, Nat.pow_succ]
  rw [← Nat.two_mul (2 ^ b * 2), Nat.mul_comm 2 (2 ^ b * 2),
      Nat.mul_assoc (2 ^ b * 2) 2 (2 ^ b), Nat.mul_comm 2 (2 ^ b)]
  exact Nat.le_refl _

/-- Exact 4-component union bound: if 3 error terms are `≤ 2^{-(b+2)}` and 1 is `< 2^{-(b+2)}`,
    their exact rational sum is strictly `< 2^{-b}` (strictly `> b` bits of soundness!). -/
theorem union4_lt_pow2Inv {b : Nat} {e1 e2 e3 e4 : ErrRat}
    (h1 : le e1 (pow2Inv (b + 2)))
    (h2 : le e2 (pow2Inv (b + 2)))
    (h3 : le e3 (pow2Inv (b + 2)))
    (h4 : lt e4 (pow2Inv (b + 2))) :
    lt (add (add (add e1 e2) e3) e4) (pow2Inv b) := by
  have h12 : le (add e1 e2) (pow2Inv (b + 1)) :=
    le_trans (add_le_add h1 h2) (add_pow2Inv_half (b + 1))
  have h34 : lt (add e3 e4) (pow2Inv (b + 1)) :=
    lt_of_lt_of_le (add_lt_add_of_le_of_lt h3 h4) (add_pow2Inv_half (b + 1))
  have hAssoc : le (add (add (add e1 e2) e3) e4) (add (add e1 e2) (add e3 e4)) := by
    unfold le add
    dsimp only
    have hEq :
        ((e1.num * e2.den + e2.num * e1.den) * e3.den + e3.num * (e1.den * e2.den)) * e4.den +
          e4.num * (e1.den * e2.den * e3.den) =
        (e1.num * e2.den + e2.num * e1.den) * (e3.den * e4.den) +
          (e3.num * e4.den + e4.num * e3.den) * (e1.den * e2.den) := by
      simp only [Nat.add_mul, Nat.mul_assoc]
      have s1 : e4.num * (e1.den * (e2.den * e3.den)) = e4.num * (e3.den * (e1.den * e2.den)) := by
        rw [← Nat.mul_assoc e1.den e2.den e3.den, Nat.mul_comm (e1.den * e2.den) e3.den]
      have s2 : e3.num * (e1.den * (e2.den * e4.den)) = e3.num * (e4.den * (e1.den * e2.den)) := by
        rw [← Nat.mul_assoc e1.den e2.den e4.den, Nat.mul_comm (e1.den * e2.den) e4.den]
      rw [s1, s2]
      omega
    have hDen : (e1.den * e2.den * e3.den * e4.den) = (e1.den * e2.den) * (e3.den * e4.den) := by
      rw [Nat.mul_assoc (e1.den * e2.den) e3.den e4.den]
    rw [hEq, hDen]
    exact Nat.le_refl _
  exact lt_of_le_of_lt hAssoc (lt_of_lt_of_le (add_lt_add_of_le_of_lt h12 h34) (add_pow2Inv_half b))

/-- Exact sum of a list of `ErrRat` terms. -/
def sumList : List ErrRat → ErrRat
  | [] => zero
  | e :: es => add e (sumList es)

/-- Any sum of `n` equal terms `d / D` equals `n * d / D` (common-denominator exact union bound). -/
theorem sumList_replicate_eq (n d D : Nat) (hD : 0 < D) :
    le (sumList (List.replicate n ⟨d, D, hD⟩)) ⟨n * d, D, hD⟩ := by
  induction n with
  | zero =>
    unfold sumList le zero
    simp
  | succ k ih =>
    simp only [List.replicate_succ, sumList]
    have hStep : le (add ⟨d, D, hD⟩ (sumList (List.replicate k ⟨d, D, hD⟩)))
                    (add ⟨d, D, hD⟩ ⟨k * d, D, hD⟩) :=
      add_le_add (le_refl _) ih
    have hMerge : le (add ⟨d, D, hD⟩ ⟨k * d, D, hD⟩) ⟨(k + 1) * d, D, hD⟩ := by
      unfold le add
      dsimp only
      have hL : (d * D + k * d * D) * D = (k + 1) * d * (D * D) := by
        rw [Nat.add_mul, Nat.mul_assoc d D D, Nat.mul_assoc (k * d) D D,
            ← Nat.add_mul d (k * d) (D * D), Nat.add_comm d (k * d),
            Nat.add_mul k 1 d, Nat.one_mul]
      rw [hL]
      exact Nat.le_refl _
    exact le_trans hStep hMerge

/-- Converting a fraction `a / KOALA_EXT_SIZE` into a fraction over the smaller denominator
    `KOALA_OOD_SIZE = KOALA_EXT_SIZE - KOALA_P` is a valid upper bound. -/
theorem over_ext_le_over_ood (a : Nat) :
    le ⟨a, KOALA_EXT_SIZE, koala_ext_size_pos⟩ ⟨a, KOALA_OOD_SIZE, koala_ood_size_pos⟩ := by
  unfold le
  exact Nat.mul_le_mul_left a koala_ood_size_le_ext

/-- Merging two fractions with common denominator `D`. -/
theorem add_same_den_le (a b D : Nat) (hD : 0 < D) :
    le (add ⟨a, D, hD⟩ ⟨b, D, hD⟩) ⟨a + b, D, hD⟩ := by
  unfold le add
  dsimp only
  have hEq : (a * D + b * D) * D = (a + b) * (D * D) := by
    rw [← Nat.add_mul, Nat.mul_assoc]
  rw [hEq]
  exact Nat.le_refl _

end ErrRat

/-! ### 3. Domain-Bound BCIKS20 Johnson Proximity-Gap Formula & Certificate -/

/-- BCIKS20 Johnson-radius correlated-agreement leading error term `|L|^2 / (ρ^{3/2} * |F|)`
    for Reed–Solomon domain `|L| = 2^domainLog2` and arbitrary inverse-rate exponent `invRateLog2`
    (`ρ = 2^{-invRateLog2}`), using the conservative integer ceiling
    `⌈3 * invRateLog2 / 2⌉ = (3 * invRateLog2 + 1) / 2` so odd exponents NEVER drop a bit:
    - Round 0 (`domainLog2 = 26, invRateLog2 = 8`): `2 * 26 + (3 * 8 + 1) / 2 = 52 + 12 = 64` (`2^64`),
    - Round 1 (`domainLog2 = 25, invRateLog2 = 13`): `2 * 25 + (3 * 13 + 1) / 2 = 50 + 20 = 70`
      (`2^70`, conservatively bounding `2^{69.5}` without dropping 1.5 bits!). -/
def bciks20JohnsonErr (domainLog2 invRateLog2 fieldSize : Nat) (hPos : 0 < fieldSize) : ErrRat :=
  ⟨2 ^ (2 * domainLog2 + (3 * invRateLog2 + 1) / 2), fieldSize, hPos⟩

/-- Explicit BCIKS20 Johnson-radius proximity-gap error including an explicit `2^slackBits`
    Johnson-slack factor (modeling `η^{-3}` distance-to-Johnson slack, e.g. `slackBits = 18`). -/
def bciks20JohnsonErrWithSlack (domainLog2 invRateLog2 slackBits fieldSize : Nat)
    (hPos : 0 < fieldSize) : ErrRat :=
  ⟨2 ^ (2 * domainLog2 + (3 * invRateLog2 + 1) / 2 + slackBits), fieldSize, hPos⟩

/-- Exact multiplicative factorization of the explicit `η^{-3}` slack factor. -/
theorem bciks20JohnsonErrWithSlack_num_eq (domainLog2 invRateLog2 slackBits fieldSize : Nat)
    (hPos : 0 < fieldSize) :
    (bciks20JohnsonErrWithSlack domainLog2 invRateLog2 slackBits fieldSize hPos).num =
    (bciks20JohnsonErr domainLog2 invRateLog2 fieldSize hPos).num * 2 ^ slackBits :=
  Nat.pow_add 2 (2 * domainLog2 + (3 * invRateLog2 + 1) / 2) slackBits

/--
  **Non-Vacuous Domain-Bound BCIKS20 Proximity Certificate (`DomainBciksProximityBound`):**
  Binds the Reed–Solomon Johnson-radius proximity-gap error directly to the actual
  domain size `2^domainLog2`, rate `2^{-invRateLog2}`, and extension field size `fieldSize`
  via `bciks20JohnsonErr domainLog2 invRateLog2 fieldSize`.

  Unlike a disconnected abstract `(num, den)` hypothesis, this structure CANNOT be vacuously
  instantiated on `F_{p^5}` (or `F_{p^6}`) at `(domainLog2 = 26, invRateLog2 = 8, proxBudgetBits = 130)`
  — as formally proved in `domainBciks130_impossible_f5` and `domainBciks130_impossible_f6` below —
  and IS constructively inhabited over `F_{p^7}` (`domainBciks130_f7`) and `F_{p^9}` (`domainBciks204_f9`)!
-/
structure DomainBciksProximityBound
    (domainLog2 invRateLog2 fieldSize proxBudgetBits : Nat) where
  fieldPos   : 0 < fieldSize
  prox_bound : ErrRat.le (bciks20JohnsonErr domainLog2 invRateLog2 fieldSize fieldPos)
                         (ErrRat.pow2Inv proxBudgetBits)

def DomainBciksProximityBound.toErrRat {d r f b : Nat}
    (h : DomainBciksProximityBound d r f b) : ErrRat :=
  bciks20JohnsonErr d r f h.fieldPos

theorem DomainBciksProximityBound.le_budget {d r f b : Nat}
    (h : DomainBciksProximityBound d r f b) :
    ErrRat.le h.toErrRat (ErrRat.pow2Inv b) :=
  h.prox_bound

/-! ### 4. Core Soundness Composition Lemmas (Sumcheck, OOD, Classical & QROM Query Rounds) -/

/-- Rational error `m * d / |F_{p^5}|` for an `m`-round degree-`d` sumcheck over `F_{p^5}`. -/
def sumcheckErr (m d : Nat) : ErrRat :=
  ⟨m * d, KOALA_EXT_SIZE, koala_ext_size_pos⟩

/--
  **Theorem 1 (Sumcheck Error Union Bound over `F_{p^5}`):**
  Composing `m` rounds of degree-`d` Schwartz–Zippel checks (`d / |F_{p^5}|` per round)
  yields total interactive soundness error `≤ m * d / KOALA_EXT_SIZE`.
-/
theorem sumcheck_error_bound (m d : Nat) :
    ErrRat.le (ErrRat.sumList (List.replicate m ⟨d, KOALA_EXT_SIZE, koala_ext_size_pos⟩))
              (sumcheckErr m d) :=
  ErrRat.sumList_replicate_eq m d KOALA_EXT_SIZE koala_ext_size_pos

/-- Rational error `s * 2^numVars / (|F_{p^5}| - p)` for `s` OOD samples over `F_{p^5} \ F_p`. -/
def oodErr (s numVars : Nat) : ErrRat :=
  ⟨s * 2 ^ numVars, KOALA_OOD_SIZE, koala_ood_size_pos⟩

/--
  **Theorem 2 (WHIR Out-of-Domain Sampling Error Bound over `F_{p^5} \ F_p`):**
  Composing `s` independent OOD evaluation samples on an `numVars`-variate polynomial
  (degree `≤ 2^numVars` over `F_{p^5} \ F_p` of size `KOALA_EXT_SIZE - KOALA_P`) yields
  total OOD soundness error `≤ s * 2^numVars / (KOALA_EXT_SIZE - KOALA_P)`.
-/
theorem ood_error_bound (s numVars : Nat) :
    ErrRat.le (ErrRat.sumList (List.replicate s ⟨2 ^ numVars, KOALA_OOD_SIZE, koala_ood_size_pos⟩))
              (oodErr s numVars) :=
  ErrRat.sumList_replicate_eq s (2 ^ numVars) KOALA_OOD_SIZE koala_ood_size_pos

/--
  **Theorem 3a (WHIR Round Query + PoW Bound — Classical ROM Capacity Regime):**
  From `2^(req - pow) ≤ (2^r)^q`, proves `2^req ≤ 2^pow * 2^(r * q)` and the exact
  rational error bound `1 / (2^pow * 2^(r * q)) ≤ 1 / 2^req`.
-/
theorem whir_round_query_bound_classical (req pow r q : Nat)
    (h : 2 ^ (req - pow) ≤ (2 ^ r) ^ q) :
    2 ^ req ≤ 2 ^ pow * 2 ^ (r * q) ∧
    ErrRat.le (ErrRat.pow2Inv (pow + r * q)) (ErrRat.pow2Inv req) := by
  have hPowMul : (2 ^ r) ^ q = 2 ^ (r * q) := (Nat.pow_mul 2 r q).symm
  rw [hPowMul] at h
  have hExp : req - pow ≤ r * q := by
    by_cases hGt : req - pow ≤ r * q
    · exact hGt
    · exfalso
      have hLt : r * q < req - pow := by omega
      have hPowLt : 2 ^ (r * q) < 2 ^ (req - pow) := Nat.pow_lt_pow_right (by decide) hLt
      omega
  have hSum : req ≤ pow + r * q := by omega
  have h2 : 2 ^ req ≤ 2 ^ (pow + r * q) := Nat.pow_le_pow_right (by decide) hSum
  rw [Nat.pow_add] at h2
  exact ⟨h2, ErrRat.pow2Inv_mono hSum⟩

/--
  **Theorem 3b (WHIR Round Query + PoW Bound — Classical ROM Johnson Radius `δ_J = 1 - √ρ`):**
  Under the proven Johnson proximity bound, each STIR shift query achieves error `√ρ = 2^{-r/2}`,
  so `q` queries plus `pow` classical PoW bits satisfy `2^(2 * (req - pow)) ≤ (2^r)^q`,
  which proves `2^(2 * req) ≤ 2^(2 * pow) * 2^(r * q)` and rational error `≤ 2^{-req}`.
-/
theorem whir_round_query_bound_classical_johnson (req pow r q : Nat)
    (h : 2 ^ (2 * (req - pow)) ≤ (2 ^ r) ^ q) :
    2 ^ (2 * req) ≤ 2 ^ (2 * pow) * 2 ^ (r * q) ∧
    ErrRat.le (ErrRat.pow2Inv (pow + (r * q) / 2)) (ErrRat.pow2Inv req) := by
  have hPowMul : (2 ^ r) ^ q = 2 ^ (r * q) := (Nat.pow_mul 2 r q).symm
  rw [hPowMul] at h
  have hExp : 2 * (req - pow) ≤ r * q := by
    by_cases hLe : 2 * (req - pow) ≤ r * q
    · exact hLe
    · exfalso
      have hPowLt : 2 ^ (r * q) < 2 ^ (2 * (req - pow)) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
  have h2Req : 2 * req ≤ 2 * pow + r * q := by omega
  have hReq : req ≤ pow + (r * q) / 2 := by omega
  have hPow2 : 2 ^ (2 * req) ≤ 2 ^ (2 * pow + r * q) := Nat.pow_le_pow_right (by decide) h2Req
  rw [Nat.pow_add] at hPow2
  exact ⟨hPow2, ErrRat.pow2Inv_mono hReq⟩

/-- Round `i` strict QROM Joint-Grover Johnson + PoW rational error
    `2^{-((2 * powBits + invRateLog2 * queries) / 4)} = 2^{-((powBits + (invRateLog2 * queries) / 2) / 2)}`. -/
def qromJointGroverRoundErr (invRateLog2 queries powBits : Nat) : ErrRat :=
  ErrRat.pow2Inv ((2 * powBits + invRateLog2 * queries) / 4)

/-- Exact integer identity confirming that halving `(pow + (r * q) / 2)` under joint Grover search
    equals `(2 * pow + r * q) / 4` for all natural numbers. -/
theorem qromJointGrover_exp_eq (pow r q : Nat) :
    (pow + (r * q) / 2) / 2 = (2 * pow + r * q) / 4 := by
  omega

/--
  **Theorem 3c (WHIR Round Query + PoW Bound — Strict Post-Quantum QROM Joint-Grover Halving):**
  Under the proven Johnson proximity bound (`query_bits = (r * q) / 2`), a quantum adversary
  running **joint Grover search** simultaneously over PoW grinding nonces AND STIR query-pass
  witnesses obtains a quadratic speedup over the ENTIRE combined classical pass probability
  `2^{-(pow + query_bits)}`, yielding per-round soundness error:
    `ε_round^{QROM-joint} = √(2^{-query_bits} · 2^{-pow}) = 2^{-(query_bits + pow) / 2} = 2^{-(2 * pow + r * q) / 4}`.
  From `2 ^ (4 * req) ≤ 2 ^ (2 * pow) * (2 ^ r) ^ q` (equivalently `4 * req ≤ 2 * pow + r * q`,
  matching `whir_opt.rs::min_queries_exact` for `SecurityModel::QuantumQROM` verbatim!), proves:
    1. `4 * req ≤ 2 * pow + r * q`,
    2. `2 * req ≤ pow + (r * q) / 2`, AND
    3. `ErrRat.le (qromJointGroverRoundErr r q pow) (ErrRat.pow2Inv req)`.
-/
theorem whir_round_query_bound_qrom_joint_grover (req pow r q : Nat)
    (h : 2 ^ (4 * req) ≤ 2 ^ (2 * pow) * (2 ^ r) ^ q) :
    4 * req ≤ 2 * pow + r * q ∧
    2 * req ≤ pow + (r * q) / 2 ∧
    ErrRat.le (qromJointGroverRoundErr r q pow) (ErrRat.pow2Inv req) := by
  have hPowMul : (2 ^ r) ^ q = 2 ^ (r * q) := (Nat.pow_mul 2 r q).symm
  rw [hPowMul, ← Nat.pow_add] at h
  have hExp : 4 * req ≤ 2 * pow + r * q := by
    by_cases hLe : 4 * req ≤ 2 * pow + r * q
    · exact hLe
    · exfalso
      have hPowLt : 2 ^ (2 * pow + r * q) < 2 ^ (4 * req) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
  have hHalf : 2 * req ≤ pow + (r * q) / 2 := by omega
  have hReq : req ≤ (2 * pow + r * q) / 4 := by omega
  exact ⟨hExp, hHalf, ErrRat.pow2Inv_mono hReq⟩

/-- Equivalent exponent-form entry point for `whir_round_query_bound_qrom_joint_grover`
    avoiding large literal `2 ^ (4 * req)` reduction when instantiating concrete profiles. -/
theorem whir_round_query_bound_qrom_joint_grover_of_exp (req pow r q : Nat)
    (h : 4 * req ≤ 2 * pow + r * q) :
    2 ^ (4 * req) ≤ 2 ^ (2 * pow) * (2 ^ r) ^ q ∧
    2 * req ≤ pow + (r * q) / 2 ∧
    ErrRat.le (qromJointGroverRoundErr r q pow) (ErrRat.pow2Inv req) := by
  have hPow : 2 ^ (4 * req) ≤ 2 ^ (2 * pow + r * q) :=
    Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_add, Nat.pow_mul 2 r q] at hPow
  have hRes := whir_round_query_bound_qrom_joint_grover req pow r q hPow
  exact ⟨hPow, hRes.2.1, hRes.2.2⟩

/-! ### 5. Exact `log_w = 18` Spartan-WHIR + 7-Layer LogUp-GKR Interactive Field Soundness -/

/-- Exact `log_w = 18` circuit parameters matching `rust/ark-shield-core` (`1-in/1-chg/depth-10`):
    - `SC1` (R1CS Zero-Check): `log_c = 13` rounds, degree `3` (`eq * (A*B - C)`).
    - 7-layer `LogUp-GKR`: layers `(m, d)` = `(3,5), (5,5), (7,5), (9,5), (11,5), (13,5), (15,6)`
      plus `28` conservative layer-batching/folding challenges (`lam, rho, u0, u1`).
    - `LogUp` rational-function batching: `l_len + t_len = 117,848 ≤ 131,072 = 2^17` -> `2 * 131,072`.
    - `SC3` (Batched Linear Reduction): `log_w = 18` rounds, degree `2` + `20` linear batching terms.
    - WHIR OOD: `s = 2` samples over `F_{p^5} \ F_p` at Round 1 (`m = 12`; `whir_pcs.rs::whir_prove_chained`
      only samples OOD points for `r >= 1`, zero Round-0 OODs).
    - WHIR folding sumchecks: `fold_ks = [6, 4]` at degree `2` (`6 * 2 + 4 * 2`). -/
def sc1Num : Nat := 13 * 3
def gkrLayersNum : Nat := 3 * 5 + 5 * 5 + 7 * 5 + 9 * 5 + 11 * 5 + 13 * 5 + 15 * 6 + 28
def logupBatchNum : Nat := 2 * 131072
def sc3Num : Nat := 18 * 2 + 20
def whirFoldNum : Nat := 6 * 2 + 4 * 2
def whirOodR1Num : Nat := 2 * 2 ^ 12

/-- Combined conservative numerator of ALL interactive field checks over `F_{p^5}`. -/
def totalFieldNum : Nat :=
  sc1Num + gkrLayersNum + logupBatchNum + sc3Num + whirFoldNum + whirOodR1Num

/-- Exact composed `ErrRat` summing all interactive field checks individually over their exact domains. -/
def totalInteractiveFieldErr : ErrRat :=
  ErrRat.add
    (ErrRat.add
      (ErrRat.add (sumcheckErr 13 3) ⟨gkrLayersNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩)
      (ErrRat.add ⟨logupBatchNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩
        (ErrRat.add ⟨sc3Num, KOALA_EXT_SIZE, koala_ext_size_pos⟩
                    ⟨whirFoldNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩)))
    (oodErr 2 12)

theorem totalFieldNum_val : totalFieldNum = 270809 := by
  unfold totalFieldNum sc1Num gkrLayersNum logupBatchNum sc3Num whirFoldNum whirOodR1Num
  omega

/-- Exact denominator-aligned upper bound: `totalInteractiveFieldErr ≤ totalFieldNum / KOALA_OOD_SIZE`. -/
theorem totalInteractiveFieldErr_le_combined :
    ErrRat.le totalInteractiveFieldErr ⟨totalFieldNum, KOALA_OOD_SIZE, koala_ood_size_pos⟩ := by
  unfold totalInteractiveFieldErr sumcheckErr oodErr
  have h1 : ErrRat.le
      (ErrRat.add ⟨13 * 3, KOALA_EXT_SIZE, koala_ext_size_pos⟩
                  ⟨gkrLayersNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩)
      ⟨sc1Num + gkrLayersNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩ :=
    ErrRat.add_same_den_le sc1Num gkrLayersNum KOALA_EXT_SIZE koala_ext_size_pos
  have h2a : ErrRat.le
      (ErrRat.add ⟨sc3Num, KOALA_EXT_SIZE, koala_ext_size_pos⟩
                  ⟨whirFoldNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩)
      ⟨sc3Num + whirFoldNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩ :=
    ErrRat.add_same_den_le sc3Num whirFoldNum KOALA_EXT_SIZE koala_ext_size_pos
  have h2 : ErrRat.le
      (ErrRat.add ⟨logupBatchNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩
        (ErrRat.add ⟨sc3Num, KOALA_EXT_SIZE, koala_ext_size_pos⟩
                    ⟨whirFoldNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩))
      ⟨logupBatchNum + (sc3Num + whirFoldNum), KOALA_EXT_SIZE, koala_ext_size_pos⟩ :=
    ErrRat.le_trans
      (ErrRat.add_le_add (ErrRat.le_refl _) h2a)
      (ErrRat.add_same_den_le logupBatchNum (sc3Num + whirFoldNum) KOALA_EXT_SIZE koala_ext_size_pos)
  have hExt : ErrRat.le
      (ErrRat.add
        (ErrRat.add ⟨13 * 3, KOALA_EXT_SIZE, koala_ext_size_pos⟩
                    ⟨gkrLayersNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩)
        (ErrRat.add ⟨logupBatchNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩
          (ErrRat.add ⟨sc3Num, KOALA_EXT_SIZE, koala_ext_size_pos⟩
                      ⟨whirFoldNum, KOALA_EXT_SIZE, koala_ext_size_pos⟩)))
      ⟨(sc1Num + gkrLayersNum) + (logupBatchNum + (sc3Num + whirFoldNum)), KOALA_OOD_SIZE, koala_ood_size_pos⟩ :=
    ErrRat.le_trans
      (ErrRat.le_trans (ErrRat.add_le_add h1 h2)
        (ErrRat.add_same_den_le _ _ KOALA_EXT_SIZE koala_ext_size_pos))
      (ErrRat.over_ext_le_over_ood _)
  have hAll := ErrRat.le_trans
    (ErrRat.add_le_add hExt (ErrRat.le_refl ⟨whirOodR1Num, KOALA_OOD_SIZE, koala_ood_size_pos⟩))
    (ErrRat.add_same_den_le _ _ KOALA_OOD_SIZE koala_ood_size_pos)
  have hNumEq : ((sc1Num + gkrLayersNum) + (logupBatchNum + (sc3Num + whirFoldNum))) +
      whirOodR1Num = totalFieldNum := by
    unfold totalFieldNum; omega
  rwa [hNumEq] at hAll

/--
  **Theorem 4 (Exact KoalaBear `F_{p^5}` Interactive Field Soundness — `> 134` Bits, in fact `> 136` Bits!):**
  Across the entire `log_w = 18` Spartan-WHIR + 7-layer LogUp-GKR circuit (`SC1` + 7-layer
  `LogUp-GKR` + `LogUp` batching + `SC3` + WHIR Round-1 OOD + WHIR folding sumchecks,
  `totalFieldNum = 270,809`, `270,809 / (p^5 - p) ≈ 2^{-136.9}`):
    1. `totalFieldNum * 2 ^ 128 < KOALA_EXT_SIZE` (strictly `> 128` bits over `F_{p^5}`), AND
    2. `totalFieldNum * 2 ^ 134 < KOALA_OOD_SIZE` and `totalInteractiveFieldErr < 2^{-134}`, AND
    3. `totalFieldNum * 2 ^ 136 < KOALA_OOD_SIZE` and `totalInteractiveFieldErr < 2^{-136}`
       (strictly `> 136` bits even over `F_{p^5} \ F_p`!).
-/
theorem spartan_whir_f5_field_soundness_exact :
    totalFieldNum * 2 ^ 128 < KOALA_EXT_SIZE ∧
    totalFieldNum * 2 ^ 134 < KOALA_OOD_SIZE ∧
    ErrRat.lt totalInteractiveFieldErr (ErrRat.pow2Inv 134) ∧
    totalFieldNum * 2 ^ 136 < KOALA_OOD_SIZE ∧
    ErrRat.lt totalInteractiveFieldErr (ErrRat.pow2Inv 136) := by
  have h136 : totalFieldNum * 2 ^ 136 < KOALA_OOD_SIZE := by
    -- Factor out `2^120` using `126 * 2^24 = 2,113,929,216 ≤ 2,130,706,433 = KOALA_P`:
    -- `(126 * 2^24)^5 = 31,757,969,376 * 2^120`, while `270,809 * 2^16 = 17,747,738,624`.
    have hBase : 126 * 2 ^ 24 ≤ KOALA_P := by rw [koala_p_val]; omega
    have hPow5 : (126 * 2 ^ 24) ^ 5 ≤ KOALA_EXT_SIZE :=
      Nat.pow_le_pow_left hBase 5
    have hPowExpand : (126 * 2 ^ 24) ^ 5 = 31757969376 * 2 ^ 120 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have hExtGe : 31757969376 * 2 ^ 120 ≤ KOALA_EXT_SIZE := hPowExpand ▸ hPow5
    have hPLt120 : KOALA_P < 2 ^ 120 :=
      Nat.lt_of_lt_of_le (m := 2 ^ 31) (by rw [koala_p_val]; omega) (Nat.pow_le_pow_right (by decide) (by decide))
    have hOodGe : 31757969375 * 2 ^ 120 < KOALA_OOD_SIZE := by
      unfold KOALA_OOD_SIZE
      have hSplit : 31757969376 * 2 ^ 120 = 31757969375 * 2 ^ 120 + 2 ^ 120 := by
        rw [show (31757969376 : Nat) = 31757969375 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      have hSub1 : 31757969375 * 2 ^ 120 + KOALA_P < 31757969375 * 2 ^ 120 + 2 ^ 120 :=
        Nat.add_lt_add_left hPLt120 _
      have hSub2 : 31757969375 * 2 ^ 120 + KOALA_P < KOALA_EXT_SIZE :=
        Nat.lt_of_lt_of_le (hSplit ▸ hSub1) hExtGe
      exact Nat.lt_sub_of_add_lt hSub2
    have hLhsEq : totalFieldNum * 2 ^ 136 = 17747738624 * 2 ^ 120 := by
      rw [totalFieldNum_val, show (136 : Nat) = 16 + 120 from rfl, Nat.pow_add, ← Nat.mul_assoc]
    have hCmp : 17747738624 * 2 ^ 120 ≤ 31757969375 * 2 ^ 120 :=
      Nat.mul_le_mul_right (2 ^ 120) (by decide)
    exact hLhsEq ▸ Nat.lt_of_le_of_lt hCmp hOodGe
  have h134 : totalFieldNum * 2 ^ 134 < KOALA_OOD_SIZE :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left totalFieldNum (Nat.pow_le_pow_right (by decide) (by decide)))
      h136
  have h128 : totalFieldNum * 2 ^ 128 < KOALA_EXT_SIZE :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left totalFieldNum (Nat.pow_le_pow_right (by decide) (by decide)))
      (Nat.lt_of_lt_of_le h134 koala_ood_size_le_ext)
  have hRatLt136 : ErrRat.lt totalInteractiveFieldErr (ErrRat.pow2Inv 136) := by
    apply ErrRat.lt_of_le_of_lt totalInteractiveFieldErr_le_combined
    unfold ErrRat.lt ErrRat.pow2Inv
    simpa [Nat.one_mul] using h136
  have hRatLt134 : ErrRat.lt totalInteractiveFieldErr (ErrRat.pow2Inv 134) :=
    ErrRat.lt_of_lt_of_le hRatLt136 (ErrRat.pow2Inv_mono (by decide))
  exact ⟨h128, h134, hRatLt134, h136, hRatLt136⟩

/-! ### 6. End-to-End Composed `Pq100` (QROM) & `Cl128` (Classical) Soundness Theorems -/

/-- Exact 2-round WHIR profile specification matching `rust/ark-shield-core/src/whir_stark/whir_pcs.rs`. -/
structure Whir2RoundProfile where
  numVars   : Nat
  foldK0    : Nat
  foldK1    : Nat
  invRateR0 : Nat
  invRateR1 : Nat
  queries0  : Nat
  queries1  : Nat
  powBits0  : Nat
  powBits1  : Nat
  finalVars : Nat
  oodSamples : Nat
  hFoldSum  : foldK0 + foldK1 + finalVars = numVars

/-- Exact `log_w = 18` strict joint-Grover `Pq100` QROM profile
    (`fold_ks = [6, 4]`, `inv_rate_log2s = [8, 13]`, `queries = [44, 28]`, `pow_bits = [28, 22]`).
    Round 0: `(2 * 28 + 8 * 44) / 4 = 408 / 4 = 102` joint-Grover bits;
    Round 1: `(2 * 22 + 13 * 28) / 4 = 408 / 4 = 102` joint-Grover bits. -/
def pq100JointGroverProfile : Whir2RoundProfile where
  numVars    := 18
  foldK0     := 6
  foldK1     := 4
  invRateR0  := 8
  invRateR1  := 13
  queries0   := 44
  queries1   := 28
  powBits0   := 28
  powBits1   := 22
  finalVars  := 8
  oodSamples := 2
  hFoldSum   := rfl

/-- Exact `log_w = 18` `Cl128` classical profile (`PqStarkProfile::Cl128.build_whir_config(18)`). -/
def cl128Profile : Whir2RoundProfile where
  numVars    := 18
  foldK0     := 6
  foldK1     := 4
  invRateR0  := 8
  invRateR1  := 13
  queries0   := 26
  queries1   := 16
  powBits0   := 26
  powBits1   := 26
  finalVars  := 8
  oodSamples := 2
  hFoldSum   := rfl

/-- Round `i` Classical Johnson + PoW rational error `2^{-(pow + (r*q)/2)}`. -/
def classicalRoundErr (invRateLog2 queries powBits : Nat) : ErrRat :=
  ErrRat.pow2Inv (powBits + (invRateLog2 * queries) / 2)

/--
  **Theorem 5 (`whir_stir_query_rounds_joint_grover_100bit` — STIR Query + PoW Rounds Alone):**
  Honest, non-vacuous QROM bound for the two STIR query + PoW rounds ALONE of
  `pq100JointGroverProfile` (`inv_rate_log2s = [8, 13]`, `queries = [44, 28]`, `pow_bits = [28, 22]`):
    1. Round 0 joint-Grover QROM error `= 2^{-102} ≤ 2^{-102}` (`(2*28 + 8*44)/4 = 102`),
    2. Round 1 joint-Grover QROM error `= 2^{-102} ≤ 2^{-102}` (`(2*22 + 13*28)/4 = 102`),
    3. Combined two-round STIR query + PoW QROM error `r0Err + r1Err = 2^{-101}`
       (`≤ 2^{-101}` and strictly `< 2^{-100}`!), and likewise for any `q0 ≥ 44, q1 ≥ 28`.
  **Honest scope note:** This bounds ONLY the two STIR query + PoW rounds — NOT the
  `F_{p^5}` interactive sumcheck rounds, NOT the BCIKS20 proximity-gap term, and NOT
  256-bit SHA-256 Merkle collisions (whose exact quantum bottlenecks are proved in
  Theorems 6, 7, and 8 immediately below!).
-/
theorem whir_stir_query_rounds_joint_grover_100bit :
    let r0Err := qromJointGroverRoundErr pq100JointGroverProfile.invRateR0
                   pq100JointGroverProfile.queries0 pq100JointGroverProfile.powBits0
    let r1Err := qromJointGroverRoundErr pq100JointGroverProfile.invRateR1
                   pq100JointGroverProfile.queries1 pq100JointGroverProfile.powBits1
    ErrRat.le r0Err (ErrRat.pow2Inv 102) ∧
    ErrRat.le r1Err (ErrRat.pow2Inv 102) ∧
    ErrRat.le (ErrRat.add r0Err r1Err) (ErrRat.pow2Inv 101) ∧
    ErrRat.lt (ErrRat.add r0Err r1Err) (ErrRat.pow2Inv 100) ∧
    (∀ q0 q1 : Nat, 44 ≤ q0 → 28 ≤ q1 →
      ErrRat.le (ErrRat.add (qromJointGroverRoundErr 8 q0 28) (qromJointGroverRoundErr 13 q1 22))
                (ErrRat.pow2Inv 101)) := by
  have hr0 : ErrRat.le (qromJointGroverRoundErr 8 44 28) (ErrRat.pow2Inv 102) :=
    (whir_round_query_bound_qrom_joint_grover_of_exp 102 28 8 44 (by omega)).2.2
  have hr1 : ErrRat.le (qromJointGroverRoundErr 13 28 22) (ErrRat.pow2Inv 102) :=
    (whir_round_query_bound_qrom_joint_grover_of_exp 102 22 13 28 (by omega)).2.2
  have hSum101 : ErrRat.le (ErrRat.add (qromJointGroverRoundErr 8 44 28) (qromJointGroverRoundErr 13 28 22))
                           (ErrRat.pow2Inv 101) :=
    ErrRat.le_trans (ErrRat.add_le_add hr0 hr1) (ErrRat.add_pow2Inv_half 101)
  have h101Lt100 : ErrRat.lt (ErrRat.pow2Inv 101) (ErrRat.pow2Inv 100) := by
    unfold ErrRat.lt ErrRat.pow2Inv
    simp only [Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hSum100 : ErrRat.lt (ErrRat.add (qromJointGroverRoundErr 8 44 28) (qromJointGroverRoundErr 13 28 22))
                           (ErrRat.pow2Inv 100) :=
    ErrRat.lt_of_le_of_lt hSum101 h101Lt100
  refine ⟨hr0, hr1, hSum101, hSum100, ?_⟩
  intro q0 q1 hq0 hq1
  have h0 := (whir_round_query_bound_qrom_joint_grover_of_exp 102 28 8 q0 (by omega)).2.2
  have h1 := (whir_round_query_bound_qrom_joint_grover_of_exp 102 22 13 q1 (by omega)).2.2
  exact ErrRat.le_trans (ErrRat.add_le_add h0 h1) (ErrRat.add_pow2Inv_half 101)

/--
  **Theorem 6 (`whir_f5_sumcheck_qrom_grover_bottleneck` — Honest `F_{p^5}` QROM Bottlenecks):**
  Proves in exact integer arithmetic why a `log_w = 18` Spartan-WHIR + LogUp-GKR proof over
  KoalaBear `F_{p^5}` (`|F_{p^5}| = p^5 < 2^155`) CANNOT achieve 100-bit end-to-end QROM
  soundness without extending the field (e.g. to `F_{p^9}`) and adding per-round PoW:
    1. **0-PoW degree-5 LogUp-GKR sumcheck Grover attack:**
       `KOALA_EXT_SIZE / 5 < 2^153` and `KOALA_EXT_SIZE / 5 < (2^77)^2`, so ANY quantum
       Grover search cost `g` with `g * g ≤ KOALA_EXT_SIZE / 5` satisfies `g < 2^77` (`≪ 2^100`!).
    2. **QROM state-restoration bound over total interactive field error:**
       `totalFieldNum / KOALA_OOD_SIZE > 2^{-137}` (`KOALA_OOD_SIZE < totalFieldNum * 2^137`,
       with `270,809 / (p^5 - p) ≈ 2^{-136.9}`), so ANY rational square-root QROM error bound
       `qromErr = a / b` satisfying `qromErr^2 ≥ totalFieldNum / KOALA_OOD_SIZE`
       (`totalFieldNum * b^2 ≤ a^2 * KOALA_OOD_SIZE`) is strictly `> 2^{-69}` (`≪ 100` bits!).
-/
theorem whir_f5_sumcheck_qrom_grover_bottleneck :
    KOALA_EXT_SIZE < 2 ^ 155 ∧
    KOALA_EXT_SIZE / 5 < 2 ^ 153 ∧
    KOALA_EXT_SIZE / 5 < (2 ^ 77) ^ 2 ∧
    (∀ g : Nat, g * g ≤ KOALA_EXT_SIZE / 5 → g < 2 ^ 77) ∧
    ErrRat.lt (ErrRat.pow2Inv 137) ⟨totalFieldNum, KOALA_OOD_SIZE, koala_ood_size_pos⟩ ∧
    (∀ (a b : Nat) (hb : 0 < b),
      totalFieldNum * (b * b) ≤ (a * a) * KOALA_OOD_SIZE →
      ErrRat.lt (ErrRat.pow2Inv 69) ⟨a, b, hb⟩) := by
  have hF5Lt : KOALA_EXT_SIZE < 2 ^ 155 := by
    unfold KOALA_EXT_SIZE
    have hpLt : KOALA_P < 2 ^ 31 := by rw [koala_p_val]; omega
    have hPow5 : KOALA_P ^ 5 < (2 ^ 31) ^ 5 := Nat.pow_lt_pow_left hpLt (by decide)
    rw [← Nat.pow_mul] at hPow5
    exact hPow5
  have hDiv5Lt : KOALA_EXT_SIZE / 5 < 2 ^ 153 := by
    have h4 : 2 ^ 155 = 4 * 2 ^ 153 := by
      rw [show (155 : Nat) = 2 + 153 from rfl, Nat.pow_add]
    have hLt5 : KOALA_EXT_SIZE < 5 * 2 ^ 153 := by
      have hPos : 0 < 2 ^ 153 := Nat.pow_pos (by decide)
      omega
    exact Nat.div_lt_of_lt_mul hLt5
  have hSq77 : (2 ^ 77) ^ 2 = 2 ^ 154 := by
    rw [← Nat.pow_mul]
  have hDiv5Sq77 : KOALA_EXT_SIZE / 5 < (2 ^ 77) ^ 2 := by
    rw [hSq77]
    exact Nat.lt_trans hDiv5Lt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hGrover77 : ∀ g : Nat, g * g ≤ KOALA_EXT_SIZE / 5 → g < 2 ^ 77 := by
    intro g hg
    by_cases hlt : g < 2 ^ 77
    · exact hlt
    · exfalso
      have hge : 2 ^ 77 ≤ g := Nat.le_of_not_lt hlt
      have hSqLe : (2 ^ 77) ^ 2 ≤ g * g := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hge hge
      omega
  have hOodLt137 : KOALA_OOD_SIZE < totalFieldNum * 2 ^ 137 := by
    have hOodLe : KOALA_OOD_SIZE ≤ KOALA_EXT_SIZE := koala_ood_size_le_ext
    have hSplit : 2 ^ 155 = 262144 * 2 ^ 137 := by
      rw [show (155 : Nat) = 18 + 137 from rfl, Nat.pow_add]
    have hCmp : 262144 * 2 ^ 137 < totalFieldNum * 2 ^ 137 := by
      rw [totalFieldNum_val]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    exact Nat.lt_trans (Nat.lt_of_le_of_lt hOodLe (hSplit ▸ hF5Lt)) hCmp
  have hErrGt137 : ErrRat.lt (ErrRat.pow2Inv 137) ⟨totalFieldNum, KOALA_OOD_SIZE, koala_ood_size_pos⟩ := by
    unfold ErrRat.lt ErrRat.pow2Inv
    simpa [Nat.one_mul] using hOodLt137
  have hOodLt138 : KOALA_OOD_SIZE < totalFieldNum * 2 ^ 138 :=
    Nat.lt_of_lt_of_le hOodLt137
      (Nat.mul_le_mul_left totalFieldNum (Nat.pow_le_pow_right (by decide) (by decide)))
  have hQrom69 : ∀ (a b : Nat) (hb : 0 < b),
      totalFieldNum * (b * b) ≤ (a * a) * KOALA_OOD_SIZE →
      ErrRat.lt (ErrRat.pow2Inv 69) ⟨a, b, hb⟩ := by
    intro a b hb hSq
    unfold ErrRat.lt ErrRat.pow2Inv
    simp only [Nat.one_mul]
    by_cases hLt : b < a * 2 ^ 69
    · exact hLt
    · exfalso
      have hGe : a * 2 ^ 69 ≤ b := Nat.le_of_not_lt hLt
      have hSqGe : (a * 2 ^ 69) * (a * 2 ^ 69) ≤ b * b := Nat.mul_le_mul hGe hGe
      have hPow138 : (a * 2 ^ 69) * (a * 2 ^ 69) = (a * a) * 2 ^ 138 := by
        calc (a * 2 ^ 69) * (a * 2 ^ 69)
            = a * (2 ^ 69 * (a * 2 ^ 69)) := Nat.mul_assoc _ _ _
          _ = a * (a * (2 ^ 69 * 2 ^ 69)) := by
                congr 1
                rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 69) a, Nat.mul_assoc]
          _ = (a * a) * (2 ^ 69 * 2 ^ 69) := (Nat.mul_assoc _ _ _).symm
          _ = (a * a) * 2 ^ 138 := by rw [← Nat.pow_add]
      rw [hPow138] at hSqGe
      have hB2Pos : 0 < b * b := Nat.mul_pos hb hb
      have hStrict : (b * b) * KOALA_OOD_SIZE < (b * b) * (totalFieldNum * 2 ^ 138) :=
        Nat.mul_lt_mul_of_pos_left hOodLt138 hB2Pos
      have hRhs : (b * b) * (totalFieldNum * 2 ^ 138) = (totalFieldNum * (b * b)) * 2 ^ 138 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (b * b) totalFieldNum]
      have hUpper : (totalFieldNum * (b * b)) * 2 ^ 138 ≤ ((a * a) * KOALA_OOD_SIZE) * 2 ^ 138 :=
        Nat.mul_le_mul_right (2 ^ 138) hSq
      have hSwap : ((a * a) * KOALA_OOD_SIZE) * 2 ^ 138 = ((a * a) * 2 ^ 138) * KOALA_OOD_SIZE := by
        rw [Nat.mul_assoc, Nat.mul_comm KOALA_OOD_SIZE (2 ^ 138), ← Nat.mul_assoc]
      have hBack : ((a * a) * 2 ^ 138) * KOALA_OOD_SIZE ≤ (b * b) * KOALA_OOD_SIZE :=
        Nat.mul_le_mul_right KOALA_OOD_SIZE hSqGe
      omega
  exact ⟨hF5Lt, hDiv5Lt, hDiv5Sq77, hGrover77, hErrGt137, hQrom69⟩

/-! ### 7. Honest BCIKS20 Domain Ceiling Across `F_{p^5}`, `F_{p^6}`, `F_{p^7}`, `F_{p^8}`, `F_{p^9}` & BHT Collision Ceiling -/

/--
  **Theorem 7 (`bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling` — BOTH Round 0 & Round 1):**
  Proves in exact integer arithmetic the conservative-ceiling BCIKS20 Johnson proximity-gap ratios
  for BOTH WHIR rounds — Round 0 (`|L_0| = 2^26, ρ_0 = 2^{-8}`, num `2^64`) AND Round 1
  (`|L_1| = 2^25, ρ_1 = 2^{-13}`, exact `2^{69.5}`, conservative integer ceiling `2^70`) —
  across ALL FOUR KoalaBear extension fields `F_{p^5}`, `F_{p^6}`, `F_{p^7}`, and `F_{p^9}`:
    1. **`F_{p^5}` (`p^5 < 2^155`):**
       - Round 0: strictly `> 2^{-91}` classical (`> 2^{-45.5}` QROM-halved),
       - Round 1: strictly `> 2^{-85}` classical (`> 2^{-42.5}` QROM-halved!).
    2. **`F_{p^6}` (`2^185 < p^6 < 2^186`):**
       - Round 0: `< 2^{-121}` AND `> 2^{-122}` (fails `Cl128` `≤ 2^{-131}` and `Pq100` `≤ 2^{-204}`),
       - Round 1: `< 2^{-115}` AND `> 2^{-116}` (fails BOTH `Cl128` and `Pq100` even harder!).
    3. **`F_{p^7}` (`2^216 < p^7 < 2^217`):**
       - Round 0: `< 2^{-152}` (`< 2^{-131}`, `> 2^{-153}`),
       - Round 1: `< 2^{-146}` (`< 2^{-131}`, `> 2^{-147}`) — BOTH rounds `< 2^{-131}`, so their sum `< 2^{-130}`!
    4. **`F_{p^9}` (`2^278 < p^9`):**
       - Round 0: `< 2^{-214} = (2^{-107})^2` (`< 2^{-204}`),
       - Round 1: `< 2^{-208} = (2^{-104})^2` (`< 2^{-204}`, QROM-halved `< 2^{-104}`!).
-/
theorem bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling :
    -- Exact conservative numerators for Round 0 (2^64) and Round 1 (2^70 >= 2^{69.5})
    ((bciks20JohnsonErr 26 8 KOALA_EXT_SIZE koala_ext_size_pos).num = 2 ^ 64 ∧
     (bciks20JohnsonErr 25 13 KOALA_EXT_SIZE koala_ext_size_pos).num = 2 ^ 70) ∧
    -- F_{p^5}: Round 0 > 2^{-91} (> 2^{-92}), Round 1 > 2^{-85} (> 2^{-86})
    (KOALA_EXT_SIZE < 2 ^ 155 ∧
     ErrRat.lt (ErrRat.pow2Inv 91) (bciks20JohnsonErr 26 8 KOALA_EXT_SIZE koala_ext_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv (2 * 46)) (bciks20JohnsonErr 26 8 KOALA_EXT_SIZE koala_ext_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv 85) (bciks20JohnsonErr 25 13 KOALA_EXT_SIZE koala_ext_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv (2 * 43)) (bciks20JohnsonErr 25 13 KOALA_EXT_SIZE koala_ext_size_pos)) ∧
    -- F_{p^6}: Round 0 in (2^{-122}, 2^{-121}), Round 1 in (2^{-116}, 2^{-115}) — fails Cl128 & Pq100
    (2 ^ 185 < KOALA_EXT6_SIZE ∧
     KOALA_EXT6_SIZE < 2 ^ 186 ∧
     ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT6_SIZE koala_ext6_size_pos) (ErrRat.pow2Inv 121) ∧
     ErrRat.lt (ErrRat.pow2Inv 122) (bciks20JohnsonErr 26 8 KOALA_EXT6_SIZE koala_ext6_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv 130) (bciks20JohnsonErr 26 8 KOALA_EXT6_SIZE koala_ext6_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv 204) (bciks20JohnsonErr 26 8 KOALA_EXT6_SIZE koala_ext6_size_pos) ∧
     ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT6_SIZE koala_ext6_size_pos) (ErrRat.pow2Inv 115) ∧
     ErrRat.lt (ErrRat.pow2Inv 116) (bciks20JohnsonErr 25 13 KOALA_EXT6_SIZE koala_ext6_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv 131) (bciks20JohnsonErr 25 13 KOALA_EXT6_SIZE koala_ext6_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv 204) (bciks20JohnsonErr 25 13 KOALA_EXT6_SIZE koala_ext6_size_pos)) ∧
    -- F_{p^7}: Round 0 < 2^{-152} (< 2^{-131}) AND Round 1 < 2^{-146} (< 2^{-131})
    (2 ^ 216 < KOALA_EXT7_SIZE ∧
     KOALA_EXT7_SIZE < 2 ^ 217 ∧
     ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 152) ∧
     ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 131) ∧
     ErrRat.lt (ErrRat.pow2Inv 153) (bciks20JohnsonErr 26 8 KOALA_EXT7_SIZE koala_ext7_size_pos) ∧
     ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 146) ∧
     ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 131) ∧
     ErrRat.lt (ErrRat.pow2Inv 147) (bciks20JohnsonErr 25 13 KOALA_EXT7_SIZE koala_ext7_size_pos)) ∧
    -- F_{p^9}: Round 0 < 2^{-214} = (2^{-107})^2 AND Round 1 < 2^{-208} = (2^{-104})^2 (both < 2^{-204})
    (2 ^ 278 < KOALA_EXT9_SIZE ∧
     ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv 214) ∧
     ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv (2 * 107)) ∧
     ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv 204) ∧
     ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv 208) ∧
     ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv (2 * 104)) ∧
     ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv 204)) := by
  have hpLt : KOALA_P < 2 ^ 31 := by rw [koala_p_val]; omega
  have hpGt : 127 * 2 ^ 24 < KOALA_P := by rw [koala_p_val]; omega
  -- F_{p^5}
  have hF5Lt : KOALA_EXT_SIZE < 2 ^ 155 := by
    unfold KOALA_EXT_SIZE
    have h := Nat.pow_lt_pow_left hpLt (by decide : 5 ≠ 0)
    rwa [← Nat.pow_mul] at h
  have hF5R0Gt91 : ErrRat.lt (ErrRat.pow2Inv 91) (bciks20JohnsonErr 26 8 KOALA_EXT_SIZE koala_ext_size_pos) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF5Lt
  have hF5R0Gt92 : ErrRat.lt (ErrRat.pow2Inv (2 * 46)) (bciks20JohnsonErr 26 8 KOALA_EXT_SIZE koala_ext_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hF5R0Gt91
  have hF5R1Gt85 : ErrRat.lt (ErrRat.pow2Inv 85) (bciks20JohnsonErr 25 13 KOALA_EXT_SIZE koala_ext_size_pos) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF5Lt
  have hF5R1Gt86 : ErrRat.lt (ErrRat.pow2Inv (2 * 43)) (bciks20JohnsonErr 25 13 KOALA_EXT_SIZE koala_ext_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hF5R1Gt85
  -- F_{p^6}
  have hF6Gt : 2 ^ 185 < KOALA_EXT6_SIZE := by
    unfold KOALA_EXT6_SIZE
    have hPow := Nat.pow_lt_pow_left hpGt (by decide : 6 ≠ 0)
    have hExp : (127 * 2 ^ 24) ^ 6 = 127 ^ 6 * 2 ^ 144 := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have h127 : 2 ^ 41 ≤ 127 ^ 6 := by omega
    have hMul := Nat.mul_le_mul_right (2 ^ 144) h127
    rw [← Nat.pow_add] at hMul
    exact Nat.lt_of_le_of_lt hMul (hExp ▸ hPow)
  have hF6Lt : KOALA_EXT6_SIZE < 2 ^ 186 := by
    unfold KOALA_EXT6_SIZE
    have h := Nat.pow_lt_pow_left hpLt (by decide : 6 ≠ 0)
    rwa [← Nat.pow_mul] at h
  have hF6R0Lt121 : ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT6_SIZE koala_ext6_size_pos) (ErrRat.pow2Inv 121) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF6Gt
  have hF6R0Gt122 : ErrRat.lt (ErrRat.pow2Inv 122) (bciks20JohnsonErr 26 8 KOALA_EXT6_SIZE koala_ext6_size_pos) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF6Lt
  have hF6R0Gt130 : ErrRat.lt (ErrRat.pow2Inv 130) (bciks20JohnsonErr 26 8 KOALA_EXT6_SIZE koala_ext6_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hF6R0Gt122
  have hF6R0Gt204 : ErrRat.lt (ErrRat.pow2Inv 204) (bciks20JohnsonErr 26 8 KOALA_EXT6_SIZE koala_ext6_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hF6R0Gt122
  have hF6R1Lt115 : ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT6_SIZE koala_ext6_size_pos) (ErrRat.pow2Inv 115) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF6Gt
  have hF6R1Gt116 : ErrRat.lt (ErrRat.pow2Inv 116) (bciks20JohnsonErr 25 13 KOALA_EXT6_SIZE koala_ext6_size_pos) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF6Lt
  have hF6R1Gt131 : ErrRat.lt (ErrRat.pow2Inv 131) (bciks20JohnsonErr 25 13 KOALA_EXT6_SIZE koala_ext6_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hF6R1Gt116
  have hF6R1Gt204 : ErrRat.lt (ErrRat.pow2Inv 204) (bciks20JohnsonErr 25 13 KOALA_EXT6_SIZE koala_ext6_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hF6R1Gt116
  -- F_{p^7}
  have hF7Gt : 2 ^ 216 < KOALA_EXT7_SIZE := by
    unfold KOALA_EXT7_SIZE
    have hPow := Nat.pow_lt_pow_left hpGt (by decide : 7 ≠ 0)
    have hExp : (127 * 2 ^ 24) ^ 7 = 127 ^ 7 * 2 ^ 168 := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have h127 : 2 ^ 48 ≤ 127 ^ 7 := by omega
    have hMul := Nat.mul_le_mul_right (2 ^ 168) h127
    rw [← Nat.pow_add] at hMul
    exact Nat.lt_of_le_of_lt hMul (hExp ▸ hPow)
  have hF7Lt : KOALA_EXT7_SIZE < 2 ^ 217 := by
    unfold KOALA_EXT7_SIZE
    have h := Nat.pow_lt_pow_left hpLt (by decide : 7 ≠ 0)
    rwa [← Nat.pow_mul] at h
  have hF7R0Lt152 : ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 152) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF7Gt
  have hF7R0Lt131 : ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 131) :=
    ErrRat.lt_of_lt_of_le hF7R0Lt152 (ErrRat.pow2Inv_mono (by decide))
  have hF7R0Gt153 : ErrRat.lt (ErrRat.pow2Inv 153) (bciks20JohnsonErr 26 8 KOALA_EXT7_SIZE koala_ext7_size_pos) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF7Lt
  have hF7R1Lt146 : ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 146) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF7Gt
  have hF7R1Lt131 : ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 131) :=
    ErrRat.lt_of_lt_of_le hF7R1Lt146 (ErrRat.pow2Inv_mono (by decide))
  have hF7R1Gt147 : ErrRat.lt (ErrRat.pow2Inv 147) (bciks20JohnsonErr 25 13 KOALA_EXT7_SIZE koala_ext7_size_pos) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF7Lt
  -- F_{p^9}
  have hF9Gt : 2 ^ 278 < KOALA_EXT9_SIZE := by
    unfold KOALA_EXT9_SIZE
    have hPow := Nat.pow_lt_pow_left hpGt (by decide : 9 ≠ 0)
    have hExp : (127 * 2 ^ 24) ^ 9 = 127 ^ 9 * 2 ^ 216 := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have h127 : 2 ^ 62 ≤ 127 ^ 9 := by omega
    have hMul := Nat.mul_le_mul_right (2 ^ 216) h127
    rw [← Nat.pow_add, show (62 : Nat) + 216 = 278 from rfl] at hMul
    exact Nat.lt_of_le_of_lt hMul (hExp ▸ hPow)
  have hF9R0Lt214 : ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv 214) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add, show (2 * 26 + (3 * 8 + 1) / 2 + 214 : Nat) = 278 from rfl]
    exact hF9Gt
  have hF9R0Lt204 : ErrRat.lt (bciks20JohnsonErr 26 8 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv 204) :=
    ErrRat.lt_of_lt_of_le hF9R0Lt214 (ErrRat.pow2Inv_mono (by decide))
  have hF9R1Lt208 : ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv 208) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErr
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add, show (2 * 25 + (3 * 13 + 1) / 2 + 208 : Nat) = 278 from rfl]
    exact hF9Gt
  have hF9R1Lt204 : ErrRat.lt (bciks20JohnsonErr 25 13 KOALA_EXT9_SIZE koala_ext9_size_pos) (ErrRat.pow2Inv 204) :=
    ErrRat.lt_of_lt_of_le hF9R1Lt208 (ErrRat.pow2Inv_mono (by decide))
  exact ⟨⟨rfl, rfl⟩,
         ⟨hF5Lt, hF5R0Gt91, hF5R0Gt92, hF5R1Gt85, hF5R1Gt86⟩,
         ⟨hF6Gt, hF6Lt, hF6R0Lt121, hF6R0Gt122, hF6R0Gt130, hF6R0Gt204,
          hF6R1Lt115, hF6R1Gt116, hF6R1Gt131, hF6R1Gt204⟩,
         ⟨hF7Gt, hF7Lt, hF7R0Lt152, hF7R0Lt131, hF7R0Gt153,
          hF7R1Lt146, hF7R1Lt131, hF7R1Gt147⟩,
         ⟨hF9Gt, hF9R0Lt214, hF9R0Lt214, hF9R0Lt204,
          hF9R1Lt208, hF9R1Lt208, hF9R1Lt204⟩⟩

/--
  **Theorem 7b (`bciks20_with_eta_slack_f7_vs_f8` — Explicit BCIKS20 `η^{-3}` Johnson-Slack Parameterization):**
  Explicitly multiplies `bciks20JohnsonErr` by `2 ^ slackBits` with `slackBits = 18`
  (modeling the non-asymptotic BCIKS20 Johnson-radius slack factor `η^{-3}` when operating at
  distance `1 - √ρ - η` from the Johnson bound, with zero hidden constants!):
    1. Exact numerators: Round 0 + slack `= 2^{64+18} = 2^{82}`, Round 1 + slack `= 2^{70+18} = 2^{88}`.
    2. **`F_{p^7}` (`2^216 < |F_{p^7}| < 2^217`):**
       - Round 0 + slack `< 2^{-134} < 2^{-131}` (still passes),
       - **Round 1 + slack `2^{88} / |F_{p^7}|` lies strictly in `(2^{-129}, 2^{-128})`** (`≈ 2^{-128.9}`),
         strictly EXCEEDING `2^{-131}` and `2^{-130}` — proving `F_{p^7}` is borderline once `18`-bit
         `η^{-3}` slack is accounted for!
    3. **`F_{p^8}` (`2^247 < |F_{p^8}| < 2^248`):**
       - Round 0 + slack `< 2^{-165} < 2^{-131}`,
       - **Round 1 + slack `2^{88} / |F_{p^8}| < 2^{-159} < 2^{-131}`**,
       - Combined Round 0 + Round 1 proximity error with `18`-bit `η^{-3}` slack on `F_{p^8}` is
         strictly `< 2^{-158}` AND strictly `< 2^{-130}`!
-/
theorem bciks20_with_eta_slack_f7_vs_f8 :
    -- Exact slack-adjusted numerators (`slackBits = 18` for `η^{-3}`)
    ((bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT7_SIZE koala_ext7_size_pos).num = 2 ^ 82 ∧
     (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos).num = 2 ^ 88) ∧
    -- F_{p^7}: Round 0 passes (< 2^{-134}), Round 1 is in (2^{-129}, 2^{-128}) -> FAILS 131-bit budget!
    (ErrRat.lt (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 134) ∧
     ErrRat.lt (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos) (ErrRat.pow2Inv 128) ∧
     ErrRat.lt (ErrRat.pow2Inv 129) (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv 130) (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos) ∧
     ErrRat.lt (ErrRat.pow2Inv 131) (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos)) ∧
    -- F_{p^8}: BOTH Round 0 (< 2^{-165}) and Round 1 (< 2^{-159}) strictly beat 2^{-131}, sum < 2^{-158} < 2^{-130}!
    (2 ^ 247 < KOALA_EXT8_SIZE ∧
     KOALA_EXT8_SIZE < 2 ^ 248 ∧
     ErrRat.lt (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT8_SIZE koala_ext8_size_pos) (ErrRat.pow2Inv 165) ∧
     ErrRat.lt (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT8_SIZE koala_ext8_size_pos) (ErrRat.pow2Inv 159) ∧
     ErrRat.lt (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT8_SIZE koala_ext8_size_pos) (ErrRat.pow2Inv 131) ∧
     ErrRat.lt
       (ErrRat.add (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT8_SIZE koala_ext8_size_pos)
                   (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT8_SIZE koala_ext8_size_pos))
       (ErrRat.pow2Inv 158) ∧
     ErrRat.lt
       (ErrRat.add (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT8_SIZE koala_ext8_size_pos)
                   (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT8_SIZE koala_ext8_size_pos))
       (ErrRat.pow2Inv 130)) := by
  have hpLt : KOALA_P < 2 ^ 31 := by rw [koala_p_val]; omega
  have hpGt : 127 * 2 ^ 24 < KOALA_P := by rw [koala_p_val]; omega
  have hF7Gt : 2 ^ 216 < KOALA_EXT7_SIZE := bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.1.1
  have hF7Lt : KOALA_EXT7_SIZE < 2 ^ 217 := bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.1.2.1
  have hF7R0Lt134 : ErrRat.lt (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT7_SIZE koala_ext7_size_pos)
      (ErrRat.pow2Inv 134) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErrWithSlack
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF7Gt
  have hF7R1Lt128 : ErrRat.lt (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos)
      (ErrRat.pow2Inv 128) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErrWithSlack
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF7Gt
  have hF7R1Gt129 : ErrRat.lt (ErrRat.pow2Inv 129)
      (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErrWithSlack
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hF7Lt
  have hF7R1Gt130 : ErrRat.lt (ErrRat.pow2Inv 130)
      (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hF7R1Gt129
  have hF7R1Gt131 : ErrRat.lt (ErrRat.pow2Inv 131)
      (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT7_SIZE koala_ext7_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hF7R1Gt129
  -- F_{p^8}
  have hF8Gt : 2 ^ 247 < KOALA_EXT8_SIZE := by
    unfold KOALA_EXT8_SIZE
    have hPow := Nat.pow_lt_pow_left hpGt (by decide : 8 ≠ 0)
    have hExp : (127 * 2 ^ 24) ^ 8 = 127 ^ 8 * 2 ^ 192 := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have h127 : 2 ^ 55 ≤ 127 ^ 8 := by omega
    have hMul := Nat.mul_le_mul_right (2 ^ 192) h127
    rw [← Nat.pow_add, show (55 : Nat) + 192 = 247 from rfl] at hMul
    exact Nat.lt_of_le_of_lt hMul (hExp ▸ hPow)
  have hF8Lt : KOALA_EXT8_SIZE < 2 ^ 248 := by
    unfold KOALA_EXT8_SIZE
    have h := Nat.pow_lt_pow_left hpLt (by decide : 8 ≠ 0)
    rwa [← Nat.pow_mul] at h
  have hF8R0Lt165 : ErrRat.lt (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT8_SIZE koala_ext8_size_pos)
      (ErrRat.pow2Inv 165) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErrWithSlack
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add, show (2 * 26 + (3 * 8 + 1) / 2 + 18 + 165 : Nat) = 247 from rfl]
    exact hF8Gt
  have hF8R1Lt159 : ErrRat.lt (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT8_SIZE koala_ext8_size_pos)
      (ErrRat.pow2Inv 159) := by
    unfold ErrRat.lt ErrRat.pow2Inv bciks20JohnsonErrWithSlack
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add, show (2 * 25 + (3 * 13 + 1) / 2 + 18 + 159 : Nat) = 247 from rfl]
    exact hF8Gt
  have hF8R1Lt131 : ErrRat.lt (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT8_SIZE koala_ext8_size_pos)
      (ErrRat.pow2Inv 131) :=
    ErrRat.lt_of_lt_of_le hF8R1Lt159 (ErrRat.pow2Inv_mono (by decide))
  have hF8R0Le159 : ErrRat.le (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT8_SIZE koala_ext8_size_pos)
      (ErrRat.pow2Inv 159) :=
    ErrRat.le_of_lt (ErrRat.lt_of_lt_of_le hF8R0Lt165 (ErrRat.pow2Inv_mono (by decide)))
  have hF8Sum158 : ErrRat.lt
      (ErrRat.add (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT8_SIZE koala_ext8_size_pos)
                  (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT8_SIZE koala_ext8_size_pos))
      (ErrRat.pow2Inv 158) :=
    ErrRat.lt_of_lt_of_le
      (ErrRat.add_lt_add_of_le_of_lt hF8R0Le159 hF8R1Lt159)
      (ErrRat.add_pow2Inv_half 158)
  have hF8Sum130 : ErrRat.lt
      (ErrRat.add (bciks20JohnsonErrWithSlack 26 8 18 KOALA_EXT8_SIZE koala_ext8_size_pos)
                  (bciks20JohnsonErrWithSlack 25 13 18 KOALA_EXT8_SIZE koala_ext8_size_pos))
      (ErrRat.pow2Inv 130) :=
    ErrRat.lt_of_lt_of_le hF8Sum158 (ErrRat.pow2Inv_mono (by decide))
  exact ⟨⟨rfl, rfl⟩,
         ⟨hF7R0Lt134, hF7R1Lt128, hF7R1Gt129, hF7R1Gt130, hF7R1Gt131⟩,
         ⟨hF8Gt, hF8Lt, hF8R0Lt165, hF8R1Lt159, hF8R1Lt131, hF8Sum158, hF8Sum130⟩⟩

/--
  **Theorem 8 (`sha256_bht_quantum_collision_bound` — `< 86`-Bit BHT Quantum Collision Ceiling):**
  Proves in exact integer arithmetic that `(2 ^ 85) ^ 3 < 2 ^ 256 < (2 ^ 86) ^ 3`,
  establishing the Brassard–Høyer–Tapp (BHT) $O(2^{n/3})$ quantum collision ceiling of
  `85.33 < 86` bits (`≪ 100` bits!) on 256-bit SHA-256 Merkle digests.
-/
theorem sha256_bht_quantum_collision_bound :
    (2 ^ 85) ^ 3 < 2 ^ 256 ∧
    2 ^ 256 < (2 ^ 86) ^ 3 ∧
    (∀ q : Nat, q ^ 3 = 2 ^ 256 → q < 2 ^ 86) ∧
    (∀ q : Nat, q ^ 3 ≤ 2 ^ 256 → q < 2 ^ 86) := by
  have hLo : (2 ^ 85) ^ 3 < 2 ^ 256 := by
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hHi : 2 ^ 256 < (2 ^ 86) ^ 3 := by
    have h86 : 2 ^ 86 = 2 ^ 85 * 2 := Nat.pow_succ 2 85
    have hCube : (2 ^ 86) ^ 3 = (2 ^ 85) ^ 3 * 8 := by
      rw [h86, Nat.mul_pow]
    have h255 : (2 ^ 85) ^ 3 = 2 ^ 255 := by
      rw [← Nat.pow_mul]
    have h256 : 2 ^ 256 = 2 ^ 255 * 2 := Nat.pow_succ 2 255
    have hPos : 0 < 2 ^ 255 := Nat.pow_pos (by decide)
    rw [hCube, h255, h256]
    omega
  have hLe : ∀ q : Nat, q ^ 3 ≤ 2 ^ 256 → q < 2 ^ 86 := by
    intro q hq
    by_cases hlt : q < 2 ^ 86
    · exact hlt
    · exfalso
      have hge : 2 ^ 86 ≤ q := Nat.le_of_not_lt hlt
      have hPow := Nat.pow_le_pow_left hge 3
      omega
  exact ⟨hLo, hHi, fun q hEq => hLe q (Nat.le_of_eq hEq), hLe⟩

/-! ### 8. Non-Vacuous Domain-Bound Classical `Cl128` Soundness (Impossibility on `F_{p^5}`/`F_{p^6}`, 2-Round Witness on `F_{p^7}`) -/

/-- **Non-Vacuity Proof 1:** `DomainBciksProximityBound 26 8 KOALA_EXT_SIZE 130` is UNINHABITABLE on `F_{p^5}`! -/
theorem domainBciks130_impossible_f5 :
    DomainBciksProximityBound 26 8 KOALA_EXT_SIZE 130 → False := by
  intro h
  have hGt91 := bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.1.2.1
  have hGt130 : ErrRat.lt (ErrRat.pow2Inv 130) (bciks20JohnsonErr 26 8 KOALA_EXT_SIZE koala_ext_size_pos) :=
    ErrRat.lt_of_le_of_lt (ErrRat.pow2Inv_mono (by decide)) hGt91
  have hLe := h.prox_bound
  unfold ErrRat.lt at hGt130
  unfold ErrRat.le at hLe
  omega

/-- **Non-Vacuity Proof 2:** `DomainBciksProximityBound 26 8 KOALA_EXT6_SIZE 130` is ALSO UNINHABITABLE on `F_{p^6}`! -/
theorem domainBciks130_impossible_f6 :
    DomainBciksProximityBound 26 8 KOALA_EXT6_SIZE 130 → False := by
  intro h
  have hGt130 := bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.1.2.2.2.2.1
  have hLe := h.prox_bound
  unfold ErrRat.lt at hGt130
  unfold ErrRat.le at hLe
  omega

/-- **Constructive Witness on `F_{p^7}` (Round 0, 130-bit):** `DomainBciksProximityBound 26 8 KOALA_EXT7_SIZE 130`! -/
theorem domainBciks130_f7 : DomainBciksProximityBound 26 8 KOALA_EXT7_SIZE 130 :=
  ⟨koala_ext7_size_pos, ErrRat.le_of_lt
    (ErrRat.lt_of_lt_of_le
      bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.1.2.2.2.1
      (ErrRat.pow2Inv_mono (by decide)))⟩

/-- **Constructive Witness on `F_{p^7}` (Round 0, 131-bit):** `2^64 / |F_{p^7}| < 2^{-152} < 2^{-131}`! -/
theorem domainBciks131_r0_f7 : DomainBciksProximityBound 26 8 KOALA_EXT7_SIZE 131 :=
  ⟨koala_ext7_size_pos, ErrRat.le_of_lt
    bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.1.2.2.2.1⟩

/-- **Constructive Witness on `F_{p^7}` (Round 1, 131-bit):** `2^70 / |F_{p^7}| < 2^{-146} < 2^{-131}`! -/
theorem domainBciks131_r1_f7 : DomainBciksProximityBound 25 13 KOALA_EXT7_SIZE 131 :=
  ⟨koala_ext7_size_pos, ErrRat.le_of_lt
    bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.1.2.2.2.2.2.2.1⟩

/-- **Constructive Witness on `F_{p^9}` (Round 0, 204-bit):** `DomainBciksProximityBound 26 8 KOALA_EXT9_SIZE 204`! -/
theorem domainBciks204_f9 : DomainBciksProximityBound 26 8 KOALA_EXT9_SIZE 204 :=
  ⟨koala_ext9_size_pos, ErrRat.le_of_lt
    bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.2.2.2.2.1⟩

/-- **Constructive Witness on `F_{p^9}` (Round 1, 204-bit bare leading term):**
    `DomainBciksProximityBound 25 13 KOALA_EXT9_SIZE 204` (`2^70 / |F_{p^9}| < 2^{-208} < 2^{-204}`).
    Note: `F_{p^9}` covers the bare leading term `2^70`, whereas with `18`-bit `η^{-3}` Johnson
    slack (`2^88`, where `2^88 / |F_{p^9}| ≈ 2^{-190.9}`), `≤ 2^{-204}` classical requires `F_{p^{10}}`. -/
theorem domainBciks204_r1_f9 : DomainBciksProximityBound 25 13 KOALA_EXT9_SIZE 204 :=
  ⟨koala_ext9_size_pos, ErrRat.le_of_lt
    bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.2.2.2.2.2.2.2⟩

/--
  **Theorem 9 (`whir_cl128_classical_field_and_query_bound` — 2-Round Domain-Bound Classical `Cl128`):**
  Proves exact classical `Cl128` soundness (`totalErr < 2^{-128}`) for `cl128Profile`
  (`fold_ks = [6, 4]`, `inv_rate_log2s = [8, 13]`, `queries = [26, 16]`, `pow_bits = [26, 26]`)
  over ANY extension field of size `fieldSize ≥ KOALA_EXT_SIZE` equipped with explicit
  **domain-bound** proximity certificates for BOTH WHIR rounds:
    - Round 0: `DomainBciksProximityBound 26 8 fieldSize 131` (`2^64 / fieldSize ≤ 2^{-131}`), AND
    - Round 1: `DomainBciksProximityBound 25 13 fieldSize 131` (`2^70 / fieldSize ≤ 2^{-131}`,
      conservatively upper-bounding `2^{69.5} / fieldSize`):
    1. Round 0 classical Johnson query + PoW error `≤ 2^{-130}`,
    2. Round 1 classical Johnson query + PoW error `≤ 2^{-130}`,
    3. Combined 2-round domain-bound BCIKS20 proximity-gap error `prox0 + prox1 ≤ 2^{-130}`,
    4. Interactive field error over `fieldSize \ F_p` is `< 2^{-134} ≤ 2^{-130}`,
    5. **Total composed classical error is strictly `< 2^{-128}`!**
  Because BOTH proximity bounds are tied directly to `fieldSize`, this theorem CANNOT be
  vacuously instantiated on `F_{p^5}` or `F_{p^6}`, and IS unconditionally instantiated on
  `F_{p^7}` immediately below! (Note: for explicit `18`-bit `η^{-3}` Johnson-slack margin,
  see `bciks20_with_eta_slack_f7_vs_f8` proving `F_{p^8}` clears `< 2^{-158} < 2^{-130}`.)
-/
theorem whir_cl128_classical_field_and_query_bound
    (fieldSize : Nat)
    (hFieldGe : KOALA_EXT_SIZE ≤ fieldSize)
    (hProx0 : DomainBciksProximityBound 26 8 fieldSize 131)
    (hProx1 : DomainBciksProximityBound 25 13 fieldSize 131) :
    let oodPos : 0 < fieldSize - KOALA_P := by
      have h := koala_ood_size_pos
      unfold KOALA_OOD_SIZE at h
      omega
    let fieldErr : ErrRat := ⟨totalFieldNum, fieldSize - KOALA_P, oodPos⟩
    let r0Err := classicalRoundErr cl128Profile.invRateR0 cl128Profile.queries0 cl128Profile.powBits0
    let r1Err := classicalRoundErr cl128Profile.invRateR1 cl128Profile.queries1 cl128Profile.powBits1
    let proxErr := ErrRat.add hProx0.toErrRat hProx1.toErrRat
    let totalErr := ErrRat.add (ErrRat.add (ErrRat.add r0Err r1Err) proxErr) fieldErr
    ErrRat.le r0Err (ErrRat.pow2Inv 130) ∧
    ErrRat.le r1Err (ErrRat.pow2Inv 130) ∧
    ErrRat.le proxErr (ErrRat.pow2Inv 130) ∧
    ErrRat.lt fieldErr (ErrRat.pow2Inv 134) ∧
    ErrRat.lt fieldErr (ErrRat.pow2Inv 130) ∧
    ErrRat.lt totalErr (ErrRat.pow2Inv 128) := by
  dsimp only [classicalRoundErr, cl128Profile]
  have hr0 : ErrRat.le (ErrRat.pow2Inv (26 + (8 * 26) / 2)) (ErrRat.pow2Inv 130) :=
    (whir_round_query_bound_classical_johnson 130 26 8 26 (by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))).2
  have hr1 : ErrRat.le (ErrRat.pow2Inv (26 + (13 * 16) / 2)) (ErrRat.pow2Inv 130) :=
    (whir_round_query_bound_classical_johnson 130 26 13 16 (by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))).2
  have hProxSum : ErrRat.le (ErrRat.add hProx0.toErrRat hProx1.toErrRat) (ErrRat.pow2Inv 130) :=
    ErrRat.le_trans (ErrRat.add_le_add hProx0.le_budget hProx1.le_budget) (ErrRat.add_pow2Inv_half 130)
  have hOodPos : 0 < fieldSize - KOALA_P := by
    have h := koala_ood_size_pos
    unfold KOALA_OOD_SIZE at h
    omega
  have hOodMono : KOALA_OOD_SIZE ≤ fieldSize - KOALA_P := by
    unfold KOALA_OOD_SIZE
    omega
  have hField134 : ErrRat.lt ⟨totalFieldNum, fieldSize - KOALA_P, hOodPos⟩ (ErrRat.pow2Inv 134) := by
    unfold ErrRat.lt ErrRat.pow2Inv
    simp only [Nat.one_mul]
    exact Nat.lt_of_lt_of_le spartan_whir_f5_field_soundness_exact.2.1 hOodMono
  have hField130 : ErrRat.lt ⟨totalFieldNum, fieldSize - KOALA_P, hOodPos⟩ (ErrRat.pow2Inv 130) :=
    ErrRat.lt_of_lt_of_le hField134 (ErrRat.pow2Inv_mono (by decide))
  have hTot := ErrRat.union4_lt_pow2Inv (b := 128) hr0 hr1 hProxSum hField130
  exact ⟨hr0, hr1, hProxSum, hField134, hField130, hTot⟩

/--
  **Unconditional 2-Round Classical `Cl128` Corollary on KoalaBear `F_{p^7}` (ZERO Unproved Hypotheses!):**
  Discharges BOTH Round 0 (`domainBciks131_r0_f7`: `2^64 / |F_{p^7}| < 2^{-152} < 2^{-131}`) AND
  Round 1 (`domainBciks131_r1_f7`: `2^70 / |F_{p^7}| < 2^{-146} < 2^{-131}`) constructively, proving:
    1. Round 0 proximity error `< 2^{-152}` (`< 2^{-131}`),
    2. Round 1 proximity error `< 2^{-146}` (`< 2^{-131}`),
    3. Combined 2-round proximity error `prox0 + prox1 < 2^{-130}`,
    4. Total 2-round classical `Cl128` soundness error `< 2^{-128}` unconditionally over `F_{p^7}`!
-/
theorem whir_cl128_f7_classical_soundness_unconditional :
    let oodPos : 0 < KOALA_EXT7_SIZE - KOALA_P := by
      have h := koala_ood_size_pos
      have hGe : KOALA_EXT_SIZE ≤ KOALA_EXT7_SIZE :=
        Nat.pow_le_pow_right (by rw [koala_p_val]; omega) (by decide)
      unfold KOALA_OOD_SIZE at h
      omega
    let fieldErr : ErrRat := ⟨totalFieldNum, KOALA_EXT7_SIZE - KOALA_P, oodPos⟩
    let r0Err := classicalRoundErr cl128Profile.invRateR0 cl128Profile.queries0 cl128Profile.powBits0
    let r1Err := classicalRoundErr cl128Profile.invRateR1 cl128Profile.queries1 cl128Profile.powBits1
    let proxErr := ErrRat.add domainBciks131_r0_f7.toErrRat domainBciks131_r1_f7.toErrRat
    let totalErr := ErrRat.add (ErrRat.add (ErrRat.add r0Err r1Err) proxErr) fieldErr
    ErrRat.lt domainBciks131_r0_f7.toErrRat (ErrRat.pow2Inv 152) ∧
    ErrRat.lt domainBciks131_r1_f7.toErrRat (ErrRat.pow2Inv 146) ∧
    ErrRat.lt proxErr (ErrRat.pow2Inv 130) ∧
    ErrRat.lt totalErr (ErrRat.pow2Inv 128) := by
  have hGe : KOALA_EXT_SIZE ≤ KOALA_EXT7_SIZE :=
    Nat.pow_le_pow_right (by rw [koala_p_val]; omega) (by decide)
  have hR0Lt152 : ErrRat.lt domainBciks131_r0_f7.toErrRat (ErrRat.pow2Inv 152) :=
    bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.1.2.2.1
  have hR1Lt146 : ErrRat.lt domainBciks131_r1_f7.toErrRat (ErrRat.pow2Inv 146) :=
    bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.1.2.2.2.2.2.1
  have hR1Lt131 : ErrRat.lt domainBciks131_r1_f7.toErrRat (ErrRat.pow2Inv 131) :=
    bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling.2.2.2.1.2.2.2.2.2.2.1
  have hProxLt130 : ErrRat.lt
      (ErrRat.add domainBciks131_r0_f7.toErrRat domainBciks131_r1_f7.toErrRat)
      (ErrRat.pow2Inv 130) :=
    ErrRat.lt_of_lt_of_le
      (ErrRat.add_lt_add_of_le_of_lt domainBciks131_r0_f7.le_budget hR1Lt131)
      (ErrRat.add_pow2Inv_half 130)
  have hMain := whir_cl128_classical_field_and_query_bound KOALA_EXT7_SIZE hGe
    domainBciks131_r0_f7 domainBciks131_r1_f7
  exact ⟨hR0Lt152, hR1Lt146, hProxLt130, hMain.2.2.2.2.2⟩

/-! ### 9. Constructive 100-Bit End-to-End QROM Blueprint (`F_{p^{10}}` + `SHA-384` + `SHRINCS n=26`) -/

set_option exponentiation.threshold 512 in
/-- Decic extension field size `|F_{p^{10}}| = KOALA_P^10 ≈ 2^{309.9}`. -/
def KOALA_EXT10_SIZE : Nat := KOALA_P ^ 10

theorem koala_ext10_size_pos : 0 < KOALA_EXT10_SIZE :=
  Nat.pow_pos (by rw [koala_p_val]; omega)

set_option exponentiation.threshold 512 in
/-- **Theorem (`bciks20_f10_with_18bit_eta_slack`):**
    Over `F_{p^{10}}` (`|F_{p^{10}}| ≈ 2^{309.9}`), even WITH full `18`-bit `η^{-3}` Johnson
    slack margin (`2^{82}` Round 0, `2^{88}` Round 1), BOTH WHIR rounds satisfy
    `< 2^{-221} < 2^{-204}` classical proximity error (`> 102`-bit QROM Grover margin!). -/
theorem bciks20_f10_with_18bit_eta_slack :
    ErrRat.lt ⟨2 ^ 82, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 227) ∧
    ErrRat.lt ⟨2 ^ 88, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 221) ∧
    ErrRat.lt ⟨2 ^ 82, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 204) ∧
    ErrRat.lt ⟨2 ^ 88, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 204) := by
  have hBase : 2 ^ 309 < KOALA_EXT10_SIZE := by
    have hGe : 2 ^ 24 * 127 < KOALA_P := by rw [koala_p_val]; omega
    have hPow : (2 ^ 24 * 127) ^ 10 < KOALA_P ^ 10 := Nat.pow_lt_pow_left hGe (by decide)
    have hMid : 2 ^ 309 ≤ (2 ^ 24 * 127) ^ 10 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      have h127 : 2 ^ 69 ≤ 127 ^ 10 := by
        have h1 : 2 ^ 69 * 2 = 2 ^ 70 := by rw [← Nat.pow_succ]
        have h2 : 2 ^ 70 = (2 ^ 7) ^ 10 := by rw [← Nat.pow_mul]
        have h3 : (2 ^ 7) ^ 10 = 128 ^ 10 := by rfl
        have h4 : 128 ^ 10 < 2 * 127 ^ 10 := by decide
        omega
      calc 2 ^ 309 = 2 ^ 240 * 2 ^ 69 := by rw [← Nat.pow_add]
        _ ≤ 2 ^ 240 * 127 ^ 10 := Nat.mul_le_mul_left _ h127
    exact Nat.lt_of_le_of_lt hMid hPow
  have hR0 : ErrRat.lt ⟨2 ^ 82, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 227) := by
    unfold ErrRat.lt ErrRat.pow2Inv
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hBase
  have hR1 : ErrRat.lt ⟨2 ^ 88, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 221) := by
    unfold ErrRat.lt ErrRat.pow2Inv
    dsimp only
    rw [Nat.one_mul, ← Nat.pow_add]
    exact hBase
  have hR0' : ErrRat.lt ⟨2 ^ 82, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 204) :=
    ErrRat.lt_of_lt_of_le hR0 (ErrRat.pow2Inv_mono (by decide))
  have hR1' : ErrRat.lt ⟨2 ^ 88, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 204) :=
    ErrRat.lt_of_lt_of_le hR1 (ErrRat.pow2Inv_mono (by decide))
  exact ⟨hR0, hR1, hR0', hR1'⟩

set_option exponentiation.threshold 512 in
/-- **Theorem (`sha384_bht_quantum_collision_bound`):**
    A 384-bit digest (SHA-384) yields exact `128`-bit BHT quantum collision resistance
    (`(2^128)^3 = 2^384`), closing the `85.3`-bit SHA-256 BHT ceiling. -/
theorem sha384_bht_quantum_collision_bound :
    (2 ^ 128) ^ 3 = 2 ^ 384 ∧
    (∀ q : Nat, q < 2 ^ 128 → q ^ 3 < 2 ^ 384) := by
  refine ⟨by rw [← Nat.pow_mul], fun q hq => ?_⟩
  have hLt := Nat.pow_lt_pow_left hq (by decide : 3 ≠ 0)
  rwa [← Nat.pow_mul] at hLt

set_option exponentiation.threshold 512 in
/-- **Theorem (`whir_qrom100_f10_sha384_shrincs26_blueprint`):**
    Constructive **arithmetic parameter-sizing blueprint** (not a mechanized QROM
    compressed-oracle adversary) proving that upgrading Stage 3 to
    `F_{p^{10}}` + `SHA-384` + `n = 26`-byte `SHRINCS` clears `≥ 100`-bit margins
    simultaneously across ALL four arithmetic budgets — with generous circuit-growth
    headroom (`fieldNum ≤ 2^22`, covering `log_w = 18..20`, and `domainLog2 = 28, 27`
    for `2^{86}` / `2^{92}` with `18`-bit `η^{-3}` slack):
      1. STIR query + PoW rounds (`queries = [44, 28]`, `pow_bits = [28, 22]`: `< 2^{-100}` joint-Grover),
      2. `F_{p^{10}}` interactive field soundness (`< 2^{-286}` for any `fieldNum ≤ 2^22`)
         AND 2-round BCIKS20 proximity with `18`-bit `η^{-3}` slack even at `domainLog2 = 28, 27`
         (`< 2^{-216} < 2^{-203}` total),
      3. `SHA-384` BHT Merkle collision resistance (`(2^128)^3 = 2^384`, `128` bits `≥ 100`),
      4. `n = 26`-byte `SHRINCS` hash output (`208` bits classical `⇒ 104`-bit Grover `≥ 100`). -/
theorem whir_qrom100_f10_sha384_shrincs26_blueprint :
    let oodPos : 0 < KOALA_EXT10_SIZE - KOALA_P := by
      have h := koala_ood_size_pos
      have hGe : KOALA_EXT_SIZE ≤ KOALA_EXT10_SIZE :=
        Nat.pow_le_pow_right (by rw [koala_p_val]; omega) (by decide)
      unfold KOALA_OOD_SIZE at h
      omega
    let proxErr := ErrRat.add
      ⟨2 ^ 86, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩
      ⟨2 ^ 92, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩
    ErrRat.lt (ErrRat.add
      (qromJointGroverRoundErr pq100JointGroverProfile.invRateR0
        pq100JointGroverProfile.queries0 pq100JointGroverProfile.powBits0)
      (qromJointGroverRoundErr pq100JointGroverProfile.invRateR1
        pq100JointGroverProfile.queries1 pq100JointGroverProfile.powBits1))
      (ErrRat.pow2Inv 100) ∧
    (∀ fieldNum : Nat, fieldNum ≤ 2 ^ 22 →
      ErrRat.lt ⟨fieldNum, KOALA_EXT10_SIZE - KOALA_P, oodPos⟩ (ErrRat.pow2Inv 286)) ∧
    ErrRat.lt proxErr (ErrRat.pow2Inv 216) ∧
    (2 ^ 128) ^ 3 = 2 ^ 384 ∧
    (26 * 8) / 2 ≥ 100 := by
  have hBase : 2 ^ 309 < KOALA_EXT10_SIZE := by
    have hGe : 2 ^ 24 * 127 < KOALA_P := by rw [koala_p_val]; omega
    have hPow : (2 ^ 24 * 127) ^ 10 < KOALA_P ^ 10 := Nat.pow_lt_pow_left hGe (by decide)
    have hMid : 2 ^ 309 ≤ (2 ^ 24 * 127) ^ 10 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      have h127 : 2 ^ 69 ≤ 127 ^ 10 := by
        have h1 : 2 ^ 69 * 2 = 2 ^ 70 := by rw [← Nat.pow_succ]
        have h2 : 2 ^ 70 = (2 ^ 7) ^ 10 := by rw [← Nat.pow_mul]
        have h4 : 128 ^ 10 < 2 * 127 ^ 10 := by decide
        omega
      calc 2 ^ 309 = 2 ^ 240 * 2 ^ 69 := by rw [← Nat.pow_add]
        _ ≤ 2 ^ 240 * 127 ^ 10 := Nat.mul_le_mul_left _ h127
    exact Nat.lt_of_le_of_lt hMid hPow
  have hOodPos : 0 < KOALA_EXT10_SIZE - KOALA_P := by
    have h := koala_ood_size_pos
    have hGe : KOALA_EXT_SIZE ≤ KOALA_EXT10_SIZE :=
      Nat.pow_le_pow_right (by rw [koala_p_val]; omega) (by decide)
    unfold KOALA_OOD_SIZE at h; omega
  have hField286 : ∀ fieldNum : Nat, fieldNum ≤ 2 ^ 22 →
      ErrRat.lt ⟨fieldNum, KOALA_EXT10_SIZE - KOALA_P, hOodPos⟩ (ErrRat.pow2Inv 286) := by
    intro fieldNum hNum
    have hP : KOALA_P < 2 ^ 31 := by rw [koala_p_val]; decide
    have hSub : 2 ^ 308 < KOALA_EXT10_SIZE - KOALA_P := by
      have hSplit : 2 ^ 309 = 2 ^ 308 + 2 ^ 308 := by rw [← Nat.mul_two, ← Nat.pow_succ]
      have hLt : 2 ^ 31 < 2 ^ 308 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    unfold ErrRat.lt ErrRat.pow2Inv
    dsimp only
    rw [Nat.one_mul]
    calc fieldNum * 2 ^ 286
        ≤ 2 ^ 22 * 2 ^ 286 := Nat.mul_le_mul_right _ hNum
      _ = 2 ^ 308 := by rw [← Nat.pow_add]
      _ < KOALA_EXT10_SIZE - KOALA_P := hSub
  have hR0 : ErrRat.lt ⟨2 ^ 86, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 223) := by
    unfold ErrRat.lt ErrRat.pow2Inv; dsimp only; rw [Nat.one_mul, ← Nat.pow_add]; exact hBase
  have hR1 : ErrRat.lt ⟨2 ^ 92, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩ (ErrRat.pow2Inv 217) := by
    unfold ErrRat.lt ErrRat.pow2Inv; dsimp only; rw [Nat.one_mul, ← Nat.pow_add]; exact hBase
  have hProx216 : ErrRat.lt
      (ErrRat.add ⟨2 ^ 86, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩
                  ⟨2 ^ 92, KOALA_EXT10_SIZE, koala_ext10_size_pos⟩)
      (ErrRat.pow2Inv 216) :=
    ErrRat.lt_of_lt_of_le
      (ErrRat.add_lt_add_of_le_of_lt
        (ErrRat.le_of_lt (ErrRat.lt_of_lt_of_le hR0 (ErrRat.pow2Inv_mono (by decide))))
        hR1)
      (ErrRat.add_pow2Inv_half 216)
  have hStir := whir_stir_query_rounds_joint_grover_100bit
  exact ⟨hStir.2.2.2.1, hField286, hProx216, sha384_bht_quantum_collision_bound.1, by decide⟩

end ArkPrivacy.WhirComp
