/-
  ArkPrivacyLean.Group
  ====================
  Crypto-agile prime-order cyclic group foundation parameterized over an arbitrary
  group order `q > MAX_ROUND_ITEMS * VALUE_BOUND`.

  Provides concrete exact instantiations for BOTH:
    - `SECP_N` (`secp256k1`, Bitcoin mainnet `bark` today), and
    - `P521_N` (`NIST P-521`, drop-in larger-curve backend usable off-chain immediately).

  Proves exact Bitcoin value-conservation non-wraparound (`mod_q_balance_implies_exact_nat_balance`)
  for ANY valid order `q`, automatically covering both `secp256k1` and `P-521`, plus the
  integral-domain and modular binary bit-constraint theorems (`Scalar.mul_eq_zero_iff` and
  `Scalar.bit_eq_zero_or_one_mod`) under `[PrimeOrder q]`.

  Pure Lean 4 (zero Mathlib dependency, zero `sorry`, zero `native_decide`).
-/

namespace ArkPrivacy

/-- Exact `secp256k1` group order `n` (256-bit, Bitcoin mainnet). -/
def SECP_N : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Exact `secp256k1` base field prime `p = 2^256 - 2^32 - 977`. -/
def SECP_P : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- Exact `NIST P-521` group order `n` (521-bit, FIPS 186-4 / SEC 2). -/
def P521_N : Nat :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

/-- Exact `NIST P-521` Mersenne base field prime `p = 2^521 - 1`. -/
def P521_P : Nat := 2 ^ 521 - 1

/-- Maximum total Bitcoin supply in satoshis: 21,000,000 BTC = 2.1 * 10^15 sat. -/
def MAX_BTC_SATS : Nat := 21000000 * 100000000

/-- 51-bit per-output range proof bound (`2^51 > MAX_BTC_SATS`). -/
def VALUE_BOUND : Nat := 2 ^ 51

/-- Maximum number of inputs or outputs in a single WS-Ark round. -/
def MAX_ROUND_ITEMS : Nat := 4096

/--
  Typeclass certifying that group order `q` exceeds the maximum possible round sum
  (`4096 * 2^51 = 2^63 < q`), guaranteeing zero modular wraparound.

  Note on zero-axiom discipline: concrete curve orders `SECP_N` and `P521_N` have
  zero-axiom `ValidGroupOrder` instances proved below via pure arithmetic (`omega`).
-/
class ValidGroupOrder (q : Nat) : Prop where
  gt_round_sum : MAX_ROUND_ITEMS * VALUE_BOUND < q

theorem max_btc_lt_value_bound : MAX_BTC_SATS < VALUE_BOUND := by
  unfold MAX_BTC_SATS VALUE_BOUND; omega

theorem round_sum_pos : 1 < MAX_ROUND_ITEMS * VALUE_BOUND := by
  unfold MAX_ROUND_ITEMS VALUE_BOUND; omega

theorem ValidGroupOrder.gt_one (q : Nat) [h : ValidGroupOrder q] : 1 < q := by
  have h1 := round_sum_pos
  have h2 := h.gt_round_sum
  omega

theorem ValidGroupOrder.pos (q : Nat) [ValidGroupOrder q] : 0 < q := by
  have h := ValidGroupOrder.gt_one q
  omega

/--
  Typeclass capturing Euclid's lemma (primality / integral-domain property) for a
  valid group order `q`.

  While `SECP_N` and `P521_N` have concrete zero-axiom `ValidGroupOrder` proofs,
  `PrimeOrder` abstracts prime divisibility (`q ∣ a * b → q ∣ a ∨ q ∣ b`) over
  `Scalar q` so modular integral-domain theorems (such as `Scalar.mul_eq_zero_iff`
  and `Scalar.bit_eq_zero_or_one_mod`) can be machine-checked without importing a
  Mathlib primality prover or declaring unverified global axioms.
-/
class PrimeOrder (q : Nat) : Prop extends ValidGroupOrder q where
  q_gt_one : 1 < q
  prime_dvd : ∀ a b : Nat, q ∣ a * b → q ∣ a ∨ q ∣ b

instance instValidSecpN : ValidGroupOrder SECP_N where
  gt_round_sum := by unfold MAX_ROUND_ITEMS VALUE_BOUND SECP_N; omega

instance instValidP521N : ValidGroupOrder P521_N where
  gt_round_sum := by unfold MAX_ROUND_ITEMS VALUE_BOUND P521_N; omega

/-- Scalar element of `Z / q Z` for any valid group order `q`. -/
structure Scalar (q : Nat) where
  val : Nat
  isLt : val < q
deriving DecidableEq, Repr

namespace Scalar

section ValidOrder

variable {q : Nat} [ValidGroupOrder q]

def ofNat (x : Nat) : Scalar q :=
  ⟨x % q, Nat.mod_lt x (ValidGroupOrder.pos q)⟩

def zero : Scalar q := ofNat 0
def one : Scalar q := ofNat 1

def add (a b : Scalar q) : Scalar q := ofNat (a.val + b.val)
def mul (a b : Scalar q) : Scalar q := ofNat (a.val * b.val)
def neg (a : Scalar q) : Scalar q := ofNat (q - a.val % q)
def sub (a b : Scalar q) : Scalar q := add a (neg b)

instance : Zero (Scalar q) := ⟨zero⟩
instance : One (Scalar q) := ⟨one⟩
instance : Add (Scalar q) := ⟨add⟩
instance : Mul (Scalar q) := ⟨mul⟩
instance : Neg (Scalar q) := ⟨neg⟩
instance : Sub (Scalar q) := ⟨sub⟩

omit [ValidGroupOrder q] in
@[ext]
theorem ext {a b : Scalar q} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

theorem ofNat_val (x : Nat) : (ofNat (q := q) x).val = x % q := rfl
theorem zero_val : (0 : Scalar q).val = 0 := by
  change (ofNat (q := q) 0).val = 0
  simp [ofNat]
theorem one_val : (1 : Scalar q).val = 1 := by
  change (ofNat (q := q) 1).val = 1
  simp [ofNat, Nat.mod_eq_of_lt (ValidGroupOrder.gt_one q)]

theorem add_val (a b : Scalar q) : (a + b).val = (a.val + b.val) % q := rfl
theorem mul_val (a b : Scalar q) : (a * b).val = (a.val * b.val) % q := rfl

theorem add_comm (a b : Scalar q) : a + b = b + a := by
  ext; simp [add_val, Nat.add_comm]

theorem add_assoc (a b c : Scalar q) : (a + b) + c = a + (b + c) := by
  ext
  simp [add_val, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem zero_add (a : Scalar q) : 0 + a = a := by
  ext; simp [add_val, zero_val, Nat.mod_eq_of_lt a.isLt]

theorem add_zero (a : Scalar q) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : Scalar q) : a + (-a) = 0 := by
  ext
  have h1 : a.val < q := a.isLt
  change (a.val + (q - a.val % q) % q) % q = 0 % q
  rw [Nat.mod_eq_of_lt h1, Nat.add_mod_mod]
  have h2 : a.val + (q - a.val) = q := by omega
  rw [h2, Nat.mod_self, Nat.zero_mod]

theorem add_left_neg (a : Scalar q) : (-a) + a = 0 := by
  rw [add_comm, add_right_neg]

theorem sub_eq_add_neg (a b : Scalar q) : a - b = a + (-b) := rfl

theorem sub_self (a : Scalar q) : a - a = 0 := add_right_neg a

theorem add_sub_cancel (a b : Scalar q) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : Scalar q) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem neg_neg (a : Scalar q) : -(-a) = a := by
  have h := add_left_neg (-a)
  have h2 : (-(-a)) + (-a) + a = 0 + a := congrArg (· + a) h
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h2
  exact h2

theorem mul_comm (a b : Scalar q) : a * b = b * a := by
  ext; simp [mul_val, Nat.mul_comm]

theorem mul_assoc (a b c : Scalar q) : (a * b) * c = a * (b * c) := by
  ext
  simp [mul_val, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem one_mul (a : Scalar q) : 1 * a = a := by
  ext; simp [mul_val, one_val, Nat.mod_eq_of_lt a.isLt]

theorem mul_one (a : Scalar q) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Scalar q) : 0 * a = 0 := by
  ext; simp [mul_val, zero_val]

theorem mul_zero (a : Scalar q) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Scalar q) : a * (b + c) = a * b + a * c := by
  ext
  simp only [mul_val, add_val]
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

theorem right_distrib (a b c : Scalar q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : Scalar q) : a * (-b) = -(a * b) := by
  have h : a * (-b) + a * b = -(a * b) + a * b := by
    rw [← left_distrib, add_left_neg, mul_zero, add_left_neg]
  have h2 := congrArg (· + (-(a * b))) h
  rwa [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at h2

theorem neg_mul (a b : Scalar q) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_one_sq : (-1 : Scalar q) * (-1 : Scalar q) = 1 := by
  rw [neg_mul, mul_neg, one_mul, neg_neg]

theorem ofNat_add (x y : Nat) : ofNat (q := q) (x + y) = ofNat x + ofNat y := by
  ext
  simp [ofNat_val, add_val, Nat.add_mod]

theorem ofNat_mul (x y : Nat) : ofNat (q := q) (x * y) = ofNat x * ofNat y := by
  ext
  simp [ofNat_val, mul_val, Nat.mul_mod]

theorem mul_sub (a b c : Scalar q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Scalar q) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem neg_add (a b : Scalar q) : -(a + b) = (-a) + (-b) := by
  have h : -(a + b) + (a + b) = ((-a) + (-b)) + (a + b) := by
    rw [add_left_neg]
    rw [add_assoc (-a) (-b) (a + b), ← add_assoc (-b) a b, add_comm (-b) a,
        add_assoc a (-b) b, add_left_neg, add_zero, add_left_neg]
  have h2 := congrArg (· + (-(a + b))) h
  rwa [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at h2

theorem sub_eq_zero {a b : Scalar q} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rwa [sub_add_cancel, zero_add] at h1

theorem ofNat_inj_of_lt {x y : Nat} (hx : x < q) (hy : y < q)
    (h : ofNat (q := q) x = ofNat y) : x = y := by
  have hv := congrArg Scalar.val h
  simp only [ofNat_val, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
  exact hv

end ValidOrder

section PrimeField

variable {q : Nat} [hP : PrimeOrder q]

/--
  **Theorem (Integral Domain Property of `Scalar q`):**
  Over any prime group order `[PrimeOrder q]`, `Scalar q` has zero nontrivial
  zero divisors: `a * b = 0 ↔ a = 0 ∨ b = 0`.
-/
theorem mul_eq_zero_iff (a b : Scalar q) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have hVal : (a.val * b.val) % q = 0 := by
      have hv := congrArg Scalar.val h
      simpa [mul_val, zero_val] using hv
    have hDvd : q ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hVal
    rcases hP.prime_dvd a.val b.val hDvd with ha | hb
    · left
      have haMod : a.val % q = 0 := Nat.mod_eq_zero_of_dvd ha
      rw [Nat.mod_eq_of_lt a.isLt] at haMod
      exact ext (by rw [zero_val]; exact haMod)
    · right
      have hbMod : b.val % q = 0 := Nat.mod_eq_zero_of_dvd hb
      rw [Nat.mod_eq_of_lt b.isLt] at hbMod
      exact ext (by rw [zero_val]; exact hbMod)
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul b
    · exact mul_zero a

/--
  **Theorem (Modular Binary Bit Constraint over `Scalar q`):**
  Over any prime group order `[PrimeOrder q]`, the Bulletproofs quadratic constraint
  `b * (b - 1) = 0` in `Z / q Z` forces `b = 0 ∨ b = 1` (closing the gap between
  modular field arithmetic and `Nat` bit bounds).
-/
theorem bit_eq_zero_or_one_mod (b : Scalar q) (h : b * (b - 1) = 0) :
    b = 0 ∨ b = 1 := by
  rcases (mul_eq_zero_iff b (b - 1)).mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero h1)

end PrimeField

end Scalar

/-- Sum of a list of natural numbers (satoshi amounts). -/
def listSum (xs : List Nat) : Nat := xs.foldl (· + ·) 0

private theorem foldl_add_shift (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x, Nat.add_assoc]

theorem listSum_bound (xs : List Nat) (B : Nat) (hB : ∀ x ∈ xs, x < B) :
    listSum xs ≤ xs.length * B := by
  unfold listSum
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
    rw [foldl_add_shift]
    have hx : x < B := hB x (List.mem_cons_self ..)
    have hrest : rest.foldl (· + ·) 0 ≤ rest.length * B :=
      ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
    have hmul : (rest.length + 1) * B = rest.length * B + B :=
      Nat.add_mul rest.length 1 B |>.trans (by simp)
    omega

/--
  **Theorem (Crypto-Agile Exact Bitcoin Value Conservation — Generic over `q`):**
  For ANY valid prime group order `q` (`SECP_N`, `P521_N`, or any future curve
  with `4096 * 2^51 < q`), modular Pedersen balance `∑ in_i ≡ ∑ out_j + fee (mod q)`
  together with 51-bit range bounds forces EXACT integer satoshi equality over `Nat`!
-/
theorem mod_q_balance_implies_exact_nat_balance
    (q : Nat) [hQ : ValidGroupOrder q]
    (ins outs : List Nat) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ v ∈ ins, v < VALUE_BOUND)
    (hOutBound : ∀ v ∈ outs, v < VALUE_BOUND)
    (hFeeBound : fee < VALUE_BOUND)
    (hModEq : Scalar.ofNat (q := q) (listSum ins) = Scalar.ofNat (listSum outs + fee)) :
    listSum ins = listSum outs + fee := by
  have h1 : listSum ins ≤ ins.length * VALUE_BOUND := listSum_bound ins VALUE_BOUND hInBound
  have h2 : listSum outs ≤ outs.length * VALUE_BOUND := listSum_bound outs VALUE_BOUND hOutBound
  have h1' : ins.length * VALUE_BOUND ≤ MAX_ROUND_ITEMS * VALUE_BOUND :=
    Nat.mul_le_mul_right VALUE_BOUND hInLen
  have h2' : (outs.length + 1) * VALUE_BOUND ≤ MAX_ROUND_ITEMS * VALUE_BOUND :=
    Nat.mul_le_mul_right VALUE_BOUND hOutLen
  have hBoundQ := hQ.gt_round_sum
  have hInLt : listSum ins < q := by omega
  have hOutLt : listSum outs + fee < q := by
    have hexp : (outs.length + 1) * VALUE_BOUND = outs.length * VALUE_BOUND + VALUE_BOUND := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  exact Scalar.ofNat_inj_of_lt hInLt hOutLt hModEq

/--
  Abstract prime-order cyclic group `PrimeGroup G q` of order `q`
  (unified formal interface for `secp256k1`, `NIST P-521`, and future curves!).
  Because `q` is an `outParam`, `add`, `neg`, `smul`, `zero`, and `gen` infer `q`
  automatically from `G`.
-/
class PrimeGroup (G : Type) (q : outParam Nat) [ValidGroupOrder q] where
  zero : G
  add : G → G → G
  neg : G → G
  smul : Scalar q → G → G
  gen : G
  add_comm : ∀ x y : G, add x y = add y x
  add_assoc : ∀ x y z : G, add (add x y) z = add x (add y z)
  zero_add : ∀ x : G, add zero x = x
  add_right_neg : ∀ x : G, add x (neg x) = zero
  smul_zero : ∀ x : G, smul 0 x = zero
  smul_one : ∀ x : G, smul 1 x = x
  smul_add_scalar : ∀ (a b : Scalar q) (x : G), smul (a + b) x = add (smul a x) (smul b x)
  smul_add_point : ∀ (a : Scalar q) (x y : G), smul a (add x y) = add (smul a x) (smul a y)
  smul_mul : ∀ (a b : Scalar q) (x : G), smul (a * b) x = smul a (smul b x)
  smul_point_zero : ∀ a : Scalar q, smul a zero = zero
  gen_inj : ∀ a b : Scalar q, smul a gen = smul b gen → a = b

namespace PrimeGroup

variable {G : Type} {q : Nat} [ValidGroupOrder q] [PrimeGroup G q]

def sub (x y : G) : G := add x (neg y)

theorem add_zero (x : G) : add x zero = x := by
  rw [add_comm, zero_add]

theorem add_left_neg (x : G) : add (neg x) x = zero := by
  rw [add_comm, add_right_neg]

theorem add_right_cancel {x y z : G} (h : add x z = add y z) : x = y := by
  have h1 := congrArg (fun p => add p (neg z)) h
  simpa [add_assoc, add_right_neg, add_zero] using h1

theorem sub_self (x : G) : sub x x = zero := add_right_neg x

theorem add_sub_cancel (x y : G) : sub (add x y) y = x := by
  simp [sub, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (x y : G) : add (sub x y) y = x := by
  simp [sub, add_assoc, add_left_neg, add_zero]

theorem smul_neg_scalar (a : Scalar q) (x : G) : smul (-a) x = neg (smul a x) := by
  apply add_right_cancel (z := smul a x)
  rw [← smul_add_scalar, Scalar.add_left_neg, smul_zero, add_left_neg]

theorem smul_sub_scalar (a b : Scalar q) (x : G) :
    smul (a - b) x = sub (smul a x) (smul b x) := by
  rw [Scalar.sub_eq_add_neg, smul_add_scalar, smul_neg_scalar]; rfl

theorem smul_neg_point (a : Scalar q) (x : G) : smul a (neg x) = neg (smul a x) := by
  apply add_right_cancel (z := smul a x)
  rw [← smul_add_point, add_left_neg, smul_point_zero, add_left_neg]

theorem smul_sub_point (a : Scalar q) (x y : G) :
    smul a (sub x y) = sub (smul a x) (smul a y) := by
  unfold sub
  rw [smul_add_point, smul_neg_point]

end PrimeGroup

end ArkPrivacy
