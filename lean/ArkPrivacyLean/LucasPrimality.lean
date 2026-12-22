/-
  ArkPrivacyLean.LucasPrimality
  =============================
  Pure Lean 4 (`v4.33.1`, ZERO Mathlib, ZERO `VCVio`, ZERO `sorry`, ZERO `native_decide`,
  ZERO custom axioms) machine-checked primality proofs via:
    1. Pure-Lean primality (`IsPrime`), Euclid's lemma (`isPrime_dvd_mul`), list-product
       prime divisibility (`isPrime_dvd_listProd`), and trial-division verifier
       (`smallPrimeOk` + `isPrime_of_smallPrimeOk`).
    2. Fuel-parameterized binary modular exponentiation (`powModGo` + `powModGo_eq`)
       and a complete pure-Lean proof of the Lucas Primality Converse (`prime_of_lucasOk`),
       with constructive finite pigeonhole (`fin_inj_surj`, `fin_inj_le`) and ZERO `ZMod`.
    3. Pure-Lean Lucas–Lehmer primality prover (`lucasLehmerOk` + `prime_of_lucasLehmerOk`)
       over the elementary quadratic ring `Z[√3] / q Z[√3]`, certifying the 521-bit
       Mersenne base field prime `P521_P = 2^521 - 1` unconditionally via `decide +kernel`.
    4. Kernel-checked (`decide +kernel`) Pratt/Lucas recursive primality certificates for:
       - `WhirComp.KOALA_P` (`2^31 - 2^24 + 1 = 2,130,706,433`),
       - `SECP_N` (Bitcoin `secp256k1` group order, 256-bit — 13-node Pratt/Lucas tree),
         providing `instance instPrimeSecpN : PrimeOrder SECP_N` with `[propext, Quot.sound]`,
       - `SECP_P` (Bitcoin `secp256k1` base field prime `2^256 - 2^32 - 977` — 11-node tree),
       - `P521_P` (NIST P-521 Mersenne base field prime `2^521 - 1` — Lucas–Lehmer),
       - `P521_N` (NIST P-521 521-bit group order — complete 63-node Pratt/Lucas tree imported
         from `ArkPrivacyLean.P521OrderPrimeCert`, originally extracted from `Roasbeef/libp521`),
         providing `instance instPrimeP521N : PrimeOrder P521_N` with `[propext, Quot.sound]`
         (ZERO `Classical.choice`, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`).
    5. Unconditional concrete `secp256k1_*` and `p521_*` instantiations automatically discharging
       `[PrimeOrder SECP_N]` and `[PrimeOrder P521_N]` via `instPrimeSecpN` and `instPrimeP521N`
       across `Group`, `BulletproofSoundness`, `ForkingLemma`, `IpaExtraction`,
       `CmzAgmUnforgeability`, and `GameHopping`.
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.BulletproofSoundness
import ArkPrivacyLean.ForkingLemma
import ArkPrivacyLean.IpaExtraction
import ArkPrivacyLean.CmzAgmUnforgeability
import ArkPrivacyLean.GameHopping
import ArkPrivacyLean.WhirSoundnessComposition
import ArkPrivacyLean.P521OrderPrimeCert

namespace ArkPrivacy.Primality

/-! ### 1. Pure-Lean Primality Definition, Euclid's Lemma & Trial Division Verifier -/

/-- Pure-Lean definition of primality over `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/--
  **Theorem (Euclid's Lemma — Pure Lean 4):**
  If `p` is prime and `p ∣ x * y`, then `p ∣ x ∨ p ∣ y`.
-/
theorem isPrime_dvd_mul {p x y : Nat} (hp : IsPrime p) (h : p ∣ x * y) :
    p ∣ x ∨ p ∣ y := by
  have hGcdDvd : Nat.gcd p x ∣ p := Nat.gcd_dvd_left p x
  rcases hp.2 (Nat.gcd p x) hGcdDvd with h1 | hpEq
  · right
    have hCop : Nat.Coprime p x := h1
    exact hCop.dvd_of_dvd_mul_left h
  · left
    rw [← hpEq]
    exact Nat.gcd_dvd_right p x

/--
  **Theorem (Prime Divisibility of a List Product):**
  If `p` is prime and `p ∣ xs.prod`, then `p` divides some element `q ∈ xs`.
-/
theorem isPrime_dvd_listProd {p : Nat} (hp : IsPrime p) {xs : List Nat} (h : p ∣ xs.prod) :
    ∃ q ∈ xs, p ∣ q := by
  induction xs with
  | nil =>
    simp only [List.prod_nil] at h
    have hLe : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have hp1 := hp.1
    omega
  | cons q rest ih =>
    rw [List.prod_cons] at h
    rcases isPrime_dvd_mul hp h with hq | hRest
    · exact ⟨q, List.mem_cons_self .., hq⟩
    · rcases ih hRest with ⟨r, hrMem, hpr⟩
      exact ⟨r, List.mem_cons_of_mem q hrMem, hpr⟩

/--
  **Theorem (Prime Dividing Prime Implies Equality):**
  If `p` and `q` are both prime and `p ∣ q`, then `p = q`.
-/
theorem isPrime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) :
    p = q := by
  rcases hq.2 p hd with h1 | hEq
  · have hp1 := hp.1
    omega
  · exact hEq

/-- Bounded trial-division helper checking that no `d ∈ [lo, lo + fuel)` with `d * d ≤ p` divides `p`. -/
def noDivisorGo (p : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, fuel + 1 =>
      if p < lo * lo then true
      else decide (p % lo ≠ 0) && noDivisorGo p (lo + 1) fuel

private theorem noDivisorGo_spec (p : Nat) :
    ∀ (fuel lo : Nat),
      noDivisorGo p lo fuel = true →
      ∀ k : Nat, lo ≤ k → k < lo + fuel → k * k ≤ p → p % k ≠ 0
  | 0, lo, _, k, hLo, hHi, _ => by omega
  | fuel + 1, lo, hOk, k, hLo, hHi, hSq => by
    unfold noDivisorGo at hOk
    by_cases hStop : p < lo * lo
    · have hMulLe : lo * lo ≤ k * k := Nat.mul_le_mul hLo hLo
      omega
    · simp only [hStop, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hOk
      rcases Nat.eq_or_lt_of_le hLo with rfl | hLt
      · exact hOk.1
      · exact noDivisorGo_spec p fuel (lo + 1) hOk.2 k (by omega) (by omega) hSq

/-- Kernel-computable trial-division primality check for primes strictly below `(bound + 2)^2`. -/
def smallPrimeOk (p : Nat) (bound : Nat) : Bool :=
  decide (1 < p) && decide (p < (bound + 2) * (bound + 2)) && noDivisorGo p 2 bound

/--
  **Theorem (Soundness of Trial Division `smallPrimeOk`):**
  If `smallPrimeOk p bound = true`, then `IsPrime p`.
-/
theorem isPrime_of_smallPrimeOk {p bound : Nat} (h : smallPrimeOk p bound = true) :
    IsPrime p := by
  unfold smallPrimeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hp1, hpBound⟩, hNoDiv⟩
  refine ⟨hp1, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      rcases hd with ⟨k, hk⟩
      have hdPos : 0 < d := by
        cases d with
        | zero => simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hkPos : 0 < k := by
        cases k with
        | zero => simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hdGe2 : 2 ≤ d := by omega
      have hkGe2 : 2 ≤ k := by
        rcases Nat.eq_or_lt_of_le hkPos with hk1 | hkGt1
        · rw [← hk1, Nat.mul_one] at hk
          exact absurd hk.symm hdp
        · omega
      have hMinCheck : ∀ m : Nat, 2 ≤ m → m ∣ p → m * m ≤ p → False := by
        intro m hm2 hmDvd hmSq
        have hmLt : m < bound + 2 := by
          by_cases hLt : m < bound + 2
          · exact hLt
          · exfalso
            have hGe : bound + 2 ≤ m := by omega
            have hSqGe : (bound + 2) * (bound + 2) ≤ m * m := Nat.mul_le_mul hGe hGe
            omega
        have hNe0 : p % m ≠ 0 :=
          noDivisorGo_spec p bound 2 hNoDiv m hm2 (by omega) hmSq
        exact hNe0 (Nat.mod_eq_zero_of_dvd hmDvd)
      rcases Nat.le_total d k with hdk | hkd
      · exact hMinCheck d hdGe2 ⟨k, hk⟩ (by rw [hk]; exact Nat.mul_le_mul_left d hdk)
      · exact hMinCheck k hkGe2 ⟨d, by rw [Nat.mul_comm]; exact hk⟩
          (by rw [hk]; exact Nat.mul_le_mul_right k hkd)

/-! ### 2. Fuel-Parameterized Modular Exponentiation & Pure-Lean Lucas Primality Converse -/

/-- Fuel-parameterized binary-squaring modular exponentiation (`acc * b^e mod m`). -/
def powModGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
      powModGo m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

private theorem pow_mod_eq (m b : Nat) : ∀ k : Nat, (b % m) ^ k % m = b ^ k % m
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, pow_mod_eq m b k, Nat.mod_mod, ← Nat.mul_mod]

/--
  **Theorem (Exact Correctness of `powModGo` over Pure `Nat`):**
  Whenever `e < 2 ^ f`, `powModGo m f b e acc % m = (acc * b ^ e) % m`.
-/
theorem powModGo_eq (m : Nat) :
    ∀ (f b e acc : Nat), e < 2 ^ f → powModGo m f b e acc % m = (acc * b ^ e) % m
  | 0, b, e, acc, hLt => by
    have he0 : e = 0 := by simp at hLt; omega
    subst he0
    simp [powModGo]
  | f + 1, b, e, acc, hLt => by
    unfold powModGo
    have hHalfLt : e / 2 < 2 ^ f := by
      rw [Nat.pow_succ] at hLt
      omega
    rw [powModGo_eq m f (b * b % m) (e / 2) _ hHalfLt]
    have hSqPow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
      have hSq : b * b = b ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      rw [hSq, ← Nat.pow_mul]
    have hBaseMod : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [pow_mod_eq, hSqPow]
    by_cases hOdd : e % 2 = 1
    · simp only [hOdd, ↓reduceIte]
      have hDecomp : e = 2 * (e / 2) + 1 := by omega
      calc ((acc * b % m) * (b * b % m) ^ (e / 2)) % m
          = ((acc * b % m % m) * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ m
        _ = ((acc * b % m) * (b ^ (2 * (e / 2)) % m)) % m := by rw [Nat.mod_mod, hBaseMod]
        _ = ((acc * b) * b ^ (2 * (e / 2))) % m := (Nat.mul_mod _ _ m).symm
        _ = (acc * (b ^ (2 * (e / 2)) * b)) % m := by
            rw [Nat.mul_assoc, Nat.mul_comm b (b ^ (2 * (e / 2)))]
        _ = (acc * b ^ (2 * (e / 2) + 1)) % m := by rw [← Nat.pow_succ]
        _ = (acc * b ^ e) % m := by rw [← hDecomp]
    · simp only [hOdd, ↓reduceIte]
      have hDecomp : e = 2 * (e / 2) := by omega
      calc (acc * (b * b % m) ^ (e / 2)) % m
          = ((acc % m) * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ m
        _ = ((acc % m) * (b ^ (2 * (e / 2)) % m)) % m := by rw [hBaseMod]
        _ = (acc * b ^ (2 * (e / 2))) % m := (Nat.mul_mod _ _ m).symm
        _ = (acc * b ^ e) % m := by rw [← hDecomp]

/-- Kernel-computable Lucas primality certificate checker. -/
def lucasOk (p fuel a : Nat) (qs : List Nat) : Bool :=
  decide (1 < p) &&
  decide (qs.prod = p - 1) &&
  decide (p - 1 < 2 ^ fuel) &&
  decide (powModGo p fuel a (p - 1) 1 % p = 1) &&
  qs.all (fun q => decide (0 < q) && decide (powModGo p fuel a ((p - 1) / q) 1 % p ≠ 1))

/-! #### Constructive Finite Pigeonhole (`fin_inj_surj` & `fin_inj_le`) -/

private def finSwap {n : Nat} (z : Fin (n + 1)) (w : Fin (n + 1)) : Fin (n + 1) :=
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  if w = last then z else if w = z then last else w

private theorem finSwap_invol {n : Nat} (z w : Fin (n + 1)) :
    finSwap z (finSwap z w) = w := by
  unfold finSwap
  dsimp only
  by_cases h1 : w = ⟨n, Nat.lt_succ_self n⟩
  · subst h1
    simp only [↓reduceIte]
    by_cases hz : z = ⟨n, Nat.lt_succ_self n⟩
    · simp [hz]
    · simp [hz]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w = z
    · subst h2
      simp only [↓reduceIte]
    · simp [h1, h2]

private theorem finSwap_self {n : Nat} (z : Fin (n + 1)) :
    finSwap z z = ⟨n, Nat.lt_succ_self n⟩ := by
  unfold finSwap
  dsimp only
  by_cases hz : z = ⟨n, Nat.lt_succ_self n⟩
  · simp [hz]
  · simp [hz]

private theorem finSwap_inj {n : Nat} (z : Fin (n + 1)) :
    Function.Injective (finSwap z) := by
  intro x y h
  have h1 := congrArg (finSwap z) h
  rwa [finSwap_invol, finSwap_invol] at h1

/--
  **Theorem (Constructive Finite Pigeonhole — Injective Implies Surjective on `Fin n`):**
  Every injective function `f : Fin n → Fin n` is surjective.
-/
theorem fin_inj_surj :
    ∀ {n : Nat} (f : Fin n → Fin n), Function.Injective f → Function.Surjective f
  | 0, _, _ => fun y => Fin.elim0 y
  | n + 1, f, hfInj => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let z : Fin (n + 1) := f last
    let f' : Fin (n + 1) → Fin (n + 1) := fun x => finSwap z (f x)
    have hf'Inj : Function.Injective f' := fun x y h => hfInj (finSwap_inj z h)
    have hf'Last : f' last = last := finSwap_self z
    have hLt : ∀ x : Fin n, (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n := by
      intro x
      have hNe : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
        intro hEq
        have hX := hf'Inj (hEq.trans hf'Last.symm)
        have hVal := congrArg Fin.val hX
        dsimp only [last] at hVal
        omega
      have hValNe : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := by
        intro hEq
        apply hNe
        exact Fin.ext hEq
      have hBound := (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      omega
    let g : Fin n → Fin n := fun x => ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hLt x⟩
    have hgInj : Function.Injective g := by
      intro x y h
      have hVal : (g x).val = (g y).val := congrArg Fin.val h
      dsimp only [g] at hVal
      have hEq := hf'Inj (Fin.ext hVal)
      have hXVal : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)).val =
          (⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (n + 1)).val := congrArg Fin.val hEq
      exact Fin.ext hXVal
    have hgSurj : Function.Surjective g := fin_inj_surj g hgInj
    intro y
    let y' : Fin (n + 1) := finSwap z y
    by_cases hyLast : y' = last
    · refine ⟨last, ?_⟩
      have h1 : finSwap z (f last) = finSwap z y := hf'Last.trans hyLast.symm
      exact finSwap_inj z h1
    · have hyValNe : y'.val ≠ n := fun hEq => hyLast (Fin.ext hEq)
      have hyLt : y'.val < n := by have := y'.isLt; omega
      rcases hgSurj ⟨y'.val, hyLt⟩ with ⟨x, hx⟩
      refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
      have hVal : (g x).val = y'.val := congrArg Fin.val hx
      dsimp only [g] at hVal
      have hEq : finSwap z (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) = finSwap z y := Fin.ext hVal
      exact finSwap_inj z hEq

/--
  **Theorem (Constructive Finite Pigeonhole — Injective Implies `m ≤ n`):**
  If there exists an injection `f : Fin m → Fin n`, then `m ≤ n`.
-/
theorem fin_inj_le :
    ∀ {n m : Nat} (f : Fin m → Fin n), Function.Injective f → m ≤ n
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, m + 1, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | n + 1, 0, _, _ => Nat.zero_le (n + 1)
  | n + 1, m + 1, f, hfInj => by
    let lastM : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let lastN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let z : Fin (n + 1) := f lastM
    let f' : Fin (m + 1) → Fin (n + 1) := fun x => finSwap z (f x)
    have hf'Inj : Function.Injective f' := fun x y h => hfInj (finSwap_inj z h)
    have hf'Last : f' lastM = lastN := finSwap_self z
    have hLt : ∀ x : Fin m, (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n := by
      intro x
      have hNe : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ lastN := by
        intro hEq
        have hX := hf'Inj (hEq.trans hf'Last.symm)
        have hVal := congrArg Fin.val hX
        dsimp only [lastM] at hVal
        omega
      have hValNe : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n :=
        fun hEq => hNe (Fin.ext hEq)
      have hBound := (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      omega
    let g : Fin m → Fin n := fun x => ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hLt x⟩
    have hgInj : Function.Injective g := by
      intro x y h
      have hVal : (g x).val = (g y).val := congrArg Fin.val h
      dsimp only [g] at hVal
      have hEq := hf'Inj (Fin.ext hVal)
      have hXVal : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)).val =
          (⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (m + 1)).val := congrArg Fin.val hEq
      exact Fin.ext hXVal
    have hRec : m ≤ n := fin_inj_le g hgInj
    omega

/-! #### Constructive Minimal Order & Smallest Prime Divisor Helpers -/

private def minOrderFrom (p a : Nat) : Nat → Nat → Nat
  | d, 0 => d
  | d, fuel + 1 => if a ^ d % p = 1 then d else minOrderFrom p a (d + 1) fuel

private theorem minOrderFrom_ge (p a : Nat) :
    ∀ (fuel d : Nat), d ≤ minOrderFrom p a d fuel
  | 0, d => Nat.le_refl d
  | fuel + 1, d => by
    unfold minOrderFrom
    split
    · exact Nat.le_refl d
    · have h := minOrderFrom_ge p a fuel (d + 1); omega

private theorem minOrderFrom_min (p a : Nat) :
    ∀ (fuel d k : Nat), d ≤ k → k < minOrderFrom p a d fuel → a ^ k % p ≠ 1
  | 0, d, k, hGe, hLt => by unfold minOrderFrom at hLt; omega
  | fuel + 1, d, k, hGe, hLt => by
    unfold minOrderFrom at hLt
    by_cases hd : a ^ d % p = 1
    · simp only [hd, ↓reduceIte] at hLt
      omega
    · simp only [hd, ↓reduceIte] at hLt
      rcases Nat.eq_or_lt_of_le hGe with rfl | hGt
      · exact hd
      · exact minOrderFrom_min p a fuel (d + 1) k (by omega) hLt

private theorem minOrderFrom_hit (p a : Nat) :
    ∀ (fuel d : Nat),
      (∃ k : Nat, d ≤ k ∧ k ≤ d + fuel ∧ a ^ k % p = 1) →
      minOrderFrom p a d fuel ≤ d + fuel ∧ a ^ (minOrderFrom p a d fuel) % p = 1
  | 0, d, ⟨k, hGe, hLe, hk⟩ => by
    have hEq : k = d := by omega
    rw [hEq] at hk
    exact ⟨Nat.le_refl d, hk⟩
  | fuel + 1, d, ⟨k, hGe, hLe, hk⟩ => by
    unfold minOrderFrom
    by_cases hd : a ^ d % p = 1
    · rw [if_pos hd]
      exact ⟨by omega, hd⟩
    · rw [if_neg hd]
      have hkNe : k ≠ d := fun hEq => hd (hEq ▸ hk)
      have hRec := minOrderFrom_hit p a fuel (d + 1) ⟨k, by omega, by omega, hk⟩
      exact ⟨by omega, hRec.2⟩

private def smallestDivFrom (n : Nat) : Nat → Nat → Nat
  | d, 0 => d
  | d, fuel + 1 => if n % d = 0 then d else smallestDivFrom n (d + 1) fuel

private theorem smallestDivFrom_ge (n : Nat) :
    ∀ (fuel d : Nat), d ≤ smallestDivFrom n d fuel
  | 0, d => Nat.le_refl d
  | fuel + 1, d => by
    unfold smallestDivFrom
    split
    · exact Nat.le_refl d
    · have h := smallestDivFrom_ge n fuel (d + 1); omega

private theorem smallestDivFrom_min (n : Nat) :
    ∀ (fuel d k : Nat), d ≤ k → k < smallestDivFrom n d fuel → n % k ≠ 0
  | 0, d, k, hGe, hLt => by unfold smallestDivFrom at hLt; omega
  | fuel + 1, d, k, hGe, hLt => by
    unfold smallestDivFrom at hLt
    by_cases hd : n % d = 0
    · simp only [hd, ↓reduceIte] at hLt
      omega
    · simp only [hd, ↓reduceIte] at hLt
      rcases Nat.eq_or_lt_of_le hGe with rfl | hGt
      · exact hd
      · exact smallestDivFrom_min n fuel (d + 1) k (by omega) hLt

private theorem smallestDivFrom_hit (n : Nat) :
    ∀ (fuel d : Nat),
      (∃ k : Nat, d ≤ k ∧ k ≤ d + fuel ∧ n % k = 0) →
      smallestDivFrom n d fuel ≤ d + fuel ∧ n % (smallestDivFrom n d fuel) = 0
  | 0, d, ⟨k, hGe, hLe, hk⟩ => by
    have hEq : k = d := by omega
    rw [hEq] at hk
    exact ⟨Nat.le_refl d, hk⟩
  | fuel + 1, d, ⟨k, hGe, hLe, hk⟩ => by
    unfold smallestDivFrom
    by_cases hd : n % d = 0
    · rw [if_pos hd]
      exact ⟨by omega, hd⟩
    · rw [if_neg hd]
      have hkNe : k ≠ d := fun hEq => hd (hEq ▸ hk)
      have hRec := smallestDivFrom_hit n fuel (d + 1) ⟨k, by omega, by omega, hk⟩
      exact ⟨by omega, hRec.2⟩

/-- Every integer `n > 1` admits a prime divisor `q ∣ n`. -/
private theorem exists_prime_dvd {n : Nat} (hn : 1 < n) : ∃ q : Nat, IsPrime q ∧ q ∣ n := by
  let q := smallestDivFrom n 2 (n - 2)
  have hGe : 2 ≤ q := smallestDivFrom_ge n (n - 2) 2
  have hHit := smallestDivFrom_hit n (n - 2) 2 ⟨n, by omega, by omega, Nat.mod_self n⟩
  have hDvd : q ∣ n := Nat.dvd_of_mod_eq_zero hHit.2
  refine ⟨q, ⟨by omega, ?_⟩, hDvd⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdq : d = q
    · exact Or.inr hdq
    · exfalso
      have hdPos : 0 < d := by
        cases d with
        | zero =>
          rcases hd with ⟨k, hk⟩
          simp at hk
          omega
        | succ _ => exact Nat.succ_pos _
      have hdLe : d ≤ q := Nat.le_of_dvd (by omega) hd
      have hNotDvd := smallestDivFrom_min n (n - 2) 2 d (by omega) (by omega)
      exact hNotDvd (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd hDvd))

/--
  **Theorem (Pure-Lean Lucas Primality Converse — ZERO Mathlib, ZERO `ZMod`):**
  If every factor `q ∈ qs` is prime and `lucasOk p fuel a qs = true`, then `IsPrime p`.
-/
theorem prime_of_lucasOk {p fuel a : Nat} {qs : List Nat}
    (hq : ∀ q ∈ qs, IsPrime q) (h : lucasOk p fuel a qs = true) :
    IsPrime p := by
  unfold lucasOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hp1, hProd⟩, hFuel⟩, hFermatGo⟩, hLucasGo⟩
  have hFermat : a ^ (p - 1) % p = 1 := by
    have hEq := powModGo_eq p fuel a (p - 1) 1 hFuel
    rw [Nat.one_mul] at hEq
    exact hEq.symm.trans hFermatGo
  have hLucas : ∀ q ∈ qs, 0 < q ∧ a ^ ((p - 1) / q) % p ≠ 1 := by
    intro q hqMem
    have hqOk := hLucasGo q hqMem
    have hqPos : 0 < q := hqOk.1
    have hDivLt : (p - 1) / q < 2 ^ fuel :=
      Nat.lt_of_le_of_lt (Nat.div_le_self (p - 1) q) hFuel
    have hEq := powModGo_eq p fuel a ((p - 1) / q) 1 hDivLt
    rw [Nat.one_mul] at hEq
    refine ⟨hqPos, ?_⟩
    rw [← hEq]
    exact hqOk.2
  -- Step 1: `Nat.Coprime a p` from `a^(p-1) % p = 1`.
  have hCop : Nat.Coprime a p := by
    let g := Nat.gcd a p
    have hgA : g ∣ a := Nat.gcd_dvd_left a p
    have hgP : g ∣ p := Nat.gcd_dvd_right a p
    have hPowDvd : g ∣ a ^ (p - 1) := by
      have hSub : p - 1 = (p - 2) + 1 := by omega
      rw [hSub, Nat.pow_succ]
      exact Nat.dvd_trans hgA (Nat.dvd_mul_left a (a ^ (p - 2)))
    have hModDvd : g ∣ a ^ (p - 1) % p := by
      have hDivMod : p * (a ^ (p - 1) / p) + a ^ (p - 1) % p = a ^ (p - 1) :=
        Nat.div_add_mod (a ^ (p - 1)) p
      have hLeft : g ∣ p * (a ^ (p - 1) / p) :=
        Nat.dvd_trans hgP (Nat.dvd_mul_right p _)
      exact (Nat.dvd_add_right hLeft).mp (hDivMod.symm ▸ hPowDvd)
    rw [hFermat] at hModDvd
    exact Nat.eq_one_of_dvd_one hModDvd
  -- Step 2: Minimal multiplicative order `ord` of `a` mod `p`.
  let ord := minOrderFrom p a 1 (p - 2)
  have hOrdGe1 : 1 ≤ ord := minOrderFrom_ge p a (p - 2) 1
  have hOrdHit := minOrderFrom_hit p a (p - 2) 1 ⟨p - 1, by omega, by omega, hFermat⟩
  have hOrdLe : ord ≤ p - 1 := by omega
  have hOrdPow : a ^ ord % p = 1 := hOrdHit.2
  have hOrdMin : ∀ k : Nat, 1 ≤ k → k < ord → a ^ k % p ≠ 1 :=
    fun k hk1 hkLt => minOrderFrom_min p a (p - 2) 1 k hk1 hkLt
  -- Step 3: `ord ∣ m` whenever `a ^ m % p = 1`.
  have hOrdDvd : ∀ m : Nat, a ^ m % p = 1 → ord ∣ m := by
    intro m hm
    have hPowMul : ∀ t : Nat, a ^ (ord * t) % p = 1 := by
      intro t
      rw [Nat.pow_mul, ← pow_mod_eq p (a ^ ord) t, hOrdPow, Nat.one_pow, Nat.mod_eq_of_lt hp1]
    have hRemEq : a ^ (m % ord) % p = 1 := by
      have hSplit : m = ord * (m / ord) + m % ord := (Nat.div_add_mod m ord).symm
      have h1 : a ^ m % p = ((a ^ (ord * (m / ord)) % p) * (a ^ (m % ord) % p)) % p := by
        calc a ^ m % p
            = a ^ (ord * (m / ord) + m % ord) % p := by rw [← hSplit]
          _ = (a ^ (ord * (m / ord)) * a ^ (m % ord)) % p := by rw [Nat.pow_add]
          _ = ((a ^ (ord * (m / ord)) % p) * (a ^ (m % ord) % p)) % p := Nat.mul_mod _ _ p
      rw [hm, hPowMul (m / ord), Nat.one_mul, Nat.mod_mod] at h1
      exact h1.symm
    have hRemLt : m % ord < ord := Nat.mod_lt m (by omega)
    by_cases hRem0 : m % ord = 0
    · exact Nat.dvd_of_mod_eq_zero hRem0
    · exact absurd hRemEq (hOrdMin (m % ord) (by omega) hRemLt)
  -- Step 4: Prove `ord = p - 1`.
  have hOrdEq : ord = p - 1 := by
    by_cases hEq : ord = p - 1
    · exact hEq
    · exfalso
      have hOrdLt : ord < p - 1 := by omega
      have hDvdPm1 : ord ∣ p - 1 := hOrdDvd (p - 1) hFermat
      rcases hDvdPm1 with ⟨r, hr⟩
      have hrGt1 : 1 < r := by
        by_cases hGt1 : 1 < r
        · exact hGt1
        · rcases Nat.eq_zero_or_pos r with rfl | hrPos
          · simp at hr; omega
          · have hr1 : r = 1 := by omega
            rw [hr1, Nat.mul_one] at hr
            omega
      rcases exists_prime_dvd hrGt1 with ⟨q, hqPrime, hqDvdR⟩
      rcases hqDvdR with ⟨s, hs⟩
      have hPm1Factor : p - 1 = q * (ord * s) := by
        rw [hr, hs, Nat.mul_left_comm]
      have hqDvdProd : q ∣ qs.prod := by
        rw [hProd]
        exact ⟨ord * s, hPm1Factor⟩
      rcases isPrime_dvd_listProd hqPrime hqDvdProd with ⟨q', hq'Mem, hqq'⟩
      have hqEq : q = q' := isPrime_eq_of_dvd hqPrime (hq q' hq'Mem) hqq'
      have hqMem : q ∈ qs := hqEq ▸ hq'Mem
      have hqPos : 0 < q := by have := hqPrime.1; omega
      have hDivEq : (p - 1) / q = ord * s := by
        rw [hPm1Factor, Nat.mul_div_cancel_left (ord * s) hqPos]
      have hPowOne : a ^ ((p - 1) / q) % p = 1 := by
        rw [hDivEq, Nat.pow_mul, ← pow_mod_eq p (a ^ ord) s, hOrdPow, Nat.one_pow,
            Nat.mod_eq_of_lt hp1]
      exact (hLucas q hqMem).2 hPowOne
  -- Step 5: Construct well-defined injective `f : Fin (p - 1) → Fin (p - 1)`, `k ↦ (a^k % p) - 1`.
  have hPowNeZero : ∀ k : Nat, a ^ k % p ≠ 0 := by
    intro k h0
    have hDvd : p ∣ a ^ k := Nat.dvd_of_mod_eq_zero h0
    have hCopK : Nat.Coprime (a ^ k) p := Nat.Coprime.pow_left k hCop
    have hP1 : p ∣ 1 := by
      have : p ∣ Nat.gcd (a ^ k) p := Nat.dvd_gcd hDvd (Nat.dvd_refl p)
      rwa [hCopK] at this
    have hLe : p ≤ 1 := Nat.le_of_dvd (by decide) hP1
    omega
  let f : Fin (p - 1) → Fin (p - 1) := fun k =>
    ⟨a ^ k.val % p - 1, by
      have hLt : a ^ k.val % p < p := Nat.mod_lt _ (by omega)
      have hNe : a ^ k.val % p ≠ 0 := hPowNeZero k.val
      omega⟩
  have hfInj : Function.Injective f := by
    intro i j hij
    have hModEq : a ^ i.val % p = a ^ j.val % p := by
      have hVal := congrArg Fin.val hij
      dsimp only [f] at hVal
      have hiNe := hPowNeZero i.val
      have hjNe := hPowNeZero j.val
      omega
    have hNoLt : ∀ x y : Fin (p - 1), x.val < y.val → a ^ x.val % p = a ^ y.val % p → False := by
      intro x y hxy hEq
      have hInvMul : (a ^ (p - 1 - x.val) * (a ^ x.val % p)) % p =
          (a ^ (p - 1 - x.val) * (a ^ y.val % p)) % p := by rw [hEq]
      rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.pow_add, ← Nat.pow_add] at hInvMul
      have hExpL : p - 1 - x.val + x.val = p - 1 := by have := x.isLt; omega
      have hExpR : p - 1 - x.val + y.val = (p - 1) + (y.val - x.val) := by
        have := x.isLt; omega
      rw [hExpL, hFermat, hExpR, Nat.pow_add, Nat.mul_mod, hFermat, Nat.one_mul, Nat.mod_mod] at hInvMul
      have hDiffPos : 1 ≤ y.val - x.val := by omega
      have hDiffLt : y.val - x.val < ord := by rw [hOrdEq]; have := y.isLt; omega
      exact hOrdMin (y.val - x.val) hDiffPos hDiffLt hInvMul.symm
    rcases Nat.lt_trichotomy i.val j.val with hLt | hEq | hGt
    · exact absurd hModEq (hNoLt i j hLt)
    · exact Fin.ext hEq
    · exact absurd hModEq.symm (hNoLt j i hGt)
  -- Step 6: Surjectivity via constructive finite pigeonhole.
  have hfSurj : Function.Surjective f := fin_inj_surj f hfInj
  -- Step 7: Every `d` with `1 ≤ d < p` is coprime to `p`, hence `IsPrime p`.
  refine ⟨hp1, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hdPos : 0 < d := by
        cases d with
        | zero => rcases hd with ⟨k, hk⟩; simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hdLe : d ≤ p := Nat.le_of_dvd (by omega) hd
      have hdLt : d < p := by omega
      rcases hfSurj ⟨d - 1, by omega⟩ with ⟨k, hk⟩
      have hPowEqD : a ^ k.val % p = d := by
        have hVal := congrArg Fin.val hk
        dsimp only [f] at hVal
        have hkNe := hPowNeZero k.val
        omega
      have hdDvdPow : d ∣ a ^ k.val := by
        have hSplit : p * (a ^ k.val / p) + a ^ k.val % p = a ^ k.val :=
          Nat.div_add_mod (a ^ k.val) p
        rw [← hSplit, hPowEqD]
        exact Nat.dvd_add (Nat.dvd_trans hd (Nat.dvd_mul_right p _)) (Nat.dvd_refl d)
      have hCopK : Nat.Coprime (a ^ k.val) p := Nat.Coprime.pow_left k.val hCop
      have hdDvd1 : d ∣ 1 := by
        have : d ∣ Nat.gcd (a ^ k.val) p := Nat.dvd_gcd hdDvdPow hd
        rwa [hCopK] at this
      exact hd1 (Nat.eq_one_of_dvd_one hdDvd1)

/-- Lift any `IsPrime q` + `[ValidGroupOrder q]` into a zero-axiom `PrimeOrder q` instance. -/
theorem primeOrder_of_isPrime {q : Nat} [ValidGroupOrder q] (hp : IsPrime q) : PrimeOrder q where
  q_gt_one := hp.1
  prime_dvd := fun _ _ h => isPrime_dvd_mul hp h

/-! ### 3. Pure-Lean Lucas–Lehmer Primality Test (Certifying 521-bit Mersenne `P521_P = 2^521 - 1`) -/

/-- Tail-recursive Lucas–Lehmer iteration `s ↦ (s^2 - 2) mod m` (avoiding `Nat` underflow via `+ m - 2`). -/
def llGo (m : Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => llGo m k ((s * s + m - 2) % m)

/-- Non-tail recursive Lucas–Lehmer sequence `s_0 = 4 % m`, `s_{k+1} = (s_k^2 + m - 2) % m`. -/
def llSeq (m : Nat) : Nat → Nat
  | 0 => 4 % m
  | k + 1 => let s := llSeq m k; (s * s + m - 2) % m

private theorem llGo_eq_llSeq (m : Nat) :
    ∀ (k j : Nat), llGo m k (llSeq m j) = llSeq m (j + k)
  | 0, j => rfl
  | k + 1, j => by
    unfold llGo
    have hStep : (llSeq m j * llSeq m j + m - 2) % m = llSeq m (j + 1) := rfl
    rw [hStep, llGo_eq_llSeq m k (j + 1)]
    congr 1
    omega

/-- Pure-recursive power of 2 avoiding elaborator `Nat.pow` threshold warnings for large `p`. -/
def pow2Nat : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2Nat k

private theorem pow2Nat_eq : ∀ k : Nat, pow2Nat k = 2 ^ k
  | 0 => rfl
  | k + 1 => by rw [pow2Nat, pow2Nat_eq k, Nat.pow_succ, Nat.mul_comm]

/-- Kernel-computable Lucas–Lehmer primality check for Mersenne number `M_p = 2^p - 1`. -/
def lucasLehmerOk (p : Nat) : Bool :=
  let m := pow2Nat p - 1
  decide (2 ≤ p) && decide (llGo m (p - 2) (4 % m) % m = 0)

section LucasLehmerRing

/-- Elementary commutative quadratic ring `Z[√3] / q Z[√3]` represented by canonical pairs `(re, im)`. -/
private structure QuadZ (q : Nat) where
  re : Nat
  im : Nat
  reLt : re < q
  imLt : im < q
deriving DecidableEq

private theorem QuadZ.ext {q : Nat} {x y : QuadZ q} (hRe : x.re = y.re) (hIm : x.im = y.im) :
    x = y := by
  cases x; cases y; simp_all

private def qZero {q : Nat} (hq : 3 ≤ q) : QuadZ q := ⟨0, 0, by omega, by omega⟩
private def qOne {q : Nat} (hq : 3 ≤ q) : QuadZ q := ⟨1, 0, by omega, by omega⟩
private def qOfNat {q : Nat} (hq : 3 ≤ q) (n : Nat) : QuadZ q :=
  ⟨n % q, 0, Nat.mod_lt _ (by omega), by omega⟩

private def qAdd {q : Nat} (hq : 3 ≤ q) (x y : QuadZ q) : QuadZ q :=
  ⟨(x.re + y.re) % q, (x.im + y.im) % q, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

private def qNeg {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) : QuadZ q :=
  ⟨(q - x.re) % q, (q - x.im) % q, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

private def qMul {q : Nat} (hq : 3 ≤ q) (x y : QuadZ q) : QuadZ q :=
  ⟨(x.re * y.re + 3 * (x.im * y.im)) % q, (x.re * y.im + x.im * y.re) % q,
   Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

private def qPow {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) : Nat → QuadZ q
  | 0 => qOne hq
  | k + 1 => qMul hq (qPow hq x k) x

private theorem qAdd_comm {q : Nat} (hq : 3 ≤ q) (x y : QuadZ q) :
    qAdd hq x y = qAdd hq y x :=
  QuadZ.ext (by simp [qAdd, Nat.add_comm]) (by simp [qAdd, Nat.add_comm])

private theorem qAdd_assoc {q : Nat} (hq : 3 ≤ q) (x y z : QuadZ q) :
    qAdd hq (qAdd hq x y) z = qAdd hq x (qAdd hq y z) :=
  QuadZ.ext
    (by simp [qAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
    (by simp [qAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

private theorem qAdd_zero {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) :
    qAdd hq x (qZero hq) = x :=
  QuadZ.ext (by simp [qAdd, qZero, Nat.mod_eq_of_lt x.reLt])
            (by simp [qAdd, qZero, Nat.mod_eq_of_lt x.imLt])

private theorem qAdd_right_neg {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) :
    qAdd hq x (qNeg hq x) = qZero hq := by
  apply QuadZ.ext
  · change (x.re + (q - x.re) % q) % q = 0
    rw [Nat.add_mod_mod]
    have hSum : x.re + (q - x.re) = q := by have := x.reLt; omega
    rw [hSum, Nat.mod_self]
  · change (x.im + (q - x.im) % q) % q = 0
    rw [Nat.add_mod_mod]
    have hSum : x.im + (q - x.im) = q := by have := x.imLt; omega
    rw [hSum, Nat.mod_self]

private theorem qAdd_right_cancel {q : Nat} (hq : 3 ≤ q) {x y z : QuadZ q}
    (h : qAdd hq x z = qAdd hq y z) : x = y := by
  have h1 := congrArg (fun w => qAdd hq w (qNeg hq z)) h
  rwa [qAdd_assoc, qAdd_assoc, qAdd_right_neg, qAdd_zero, qAdd_zero] at h1

private theorem qMul_comm {q : Nat} (hq : 3 ≤ q) (x y : QuadZ q) :
    qMul hq x y = qMul hq y x :=
  QuadZ.ext
    (by simp [qMul, Nat.mul_comm])
    (by simp [qMul, Nat.mul_comm, Nat.add_comm])

private theorem qMul_one {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) :
    qMul hq x (qOne hq) = x :=
  QuadZ.ext
    (by simp [qMul, qOne, Nat.mod_eq_of_lt x.reLt])
    (by simp [qMul, qOne, Nat.mod_eq_of_lt x.imLt])

private theorem qOne_mul {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) :
    qMul hq (qOne hq) x = x := by
  rw [qMul_comm, qMul_one]

private theorem qMul_zero {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) :
    qMul hq x (qZero hq) = qZero hq :=
  QuadZ.ext (by simp [qMul, qZero]) (by simp [qMul, qZero])

private theorem mul_mod_mul_left (q a b c : Nat) :
    (a * (b % q * c)) % q = (a * (b * c)) % q := by
  calc (a * (b % q * c)) % q
      = (a * (b % q * c % q)) % q := (Nat.mul_mod_mod a (b % q * c) q).symm
    _ = (a * (b * c % q)) % q := by rw [Nat.mod_mul_mod]
    _ = (a * (b * c)) % q := Nat.mul_mod_mod a (b * c) q

private theorem mul_mod_mul_right (q a b c : Nat) :
    (a * (b * (c % q))) % q = (a * (b * c)) % q := by
  calc (a * (b * (c % q))) % q
      = (a * (b * (c % q) % q)) % q := (Nat.mul_mod_mod a (b * (c % q)) q).symm
    _ = (a * (b * c % q)) % q := by rw [Nat.mul_mod_mod b c q]
    _ = (a * (b * c)) % q := Nat.mul_mod_mod a (b * c) q

private theorem qMul_assoc {q : Nat} (hq : 3 ≤ q) (x y z : QuadZ q) :
    qMul hq (qMul hq x y) z = qMul hq x (qMul hq y z) := by
  apply QuadZ.ext
  · change ((x.re * y.re + 3 * (x.im * y.im)) % q * z.re +
            3 * ((x.re * y.im + x.im * y.re) % q * z.im)) % q =
           (x.re * ((y.re * z.re + 3 * (y.im * z.im)) % q) +
            3 * (x.im * ((y.re * z.im + y.im * z.re) % q))) % q
    rw [Nat.add_mod, Nat.mod_mul_mod, mul_mod_mul_left, ← Nat.add_mod]
    rw [Nat.add_mod (x.re * _), Nat.mul_mod_mod, mul_mod_mul_right, ← Nat.add_mod]
    congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h2 : x.re * (3 * (y.im * z.im)) = 3 * (x.re * (y.im * z.im)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm x.re 3, Nat.mul_assoc]
    rw [h2]
    omega
  · change ((x.re * y.re + 3 * (x.im * y.im)) % q * z.im +
            (x.re * y.im + x.im * y.re) % q * z.re) % q =
           (x.re * ((y.re * z.im + y.im * z.re) % q) +
            x.im * ((y.re * z.re + 3 * (y.im * z.im)) % q)) % q
    rw [Nat.add_mod, Nat.mod_mul_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [Nat.add_mod (x.re * _), Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.add_mod]
    congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h1 : x.im * (3 * (y.im * z.im)) = 3 * (x.im * (y.im * z.im)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm x.im 3, Nat.mul_assoc]
    rw [h1]
    omega

private theorem qLeft_distrib {q : Nat} (hq : 3 ≤ q) (x y z : QuadZ q) :
    qMul hq x (qAdd hq y z) = qAdd hq (qMul hq x y) (qMul hq x z) := by
  apply QuadZ.ext
  · change (x.re * ((y.re + z.re) % q) + 3 * (x.im * ((y.im + z.im) % q))) % q =
           ((x.re * y.re + 3 * (x.im * y.im)) % q + (x.re * z.re + 3 * (x.im * z.im)) % q) % q
    rw [Nat.add_mod, Nat.mul_mod_mod, mul_mod_mul_right, ← Nat.add_mod]
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1
    simp only [Nat.mul_add]
    omega
  · change (x.re * ((y.im + z.im) % q) + x.im * ((y.re + z.re) % q)) % q =
           ((x.re * y.im + x.im * y.re) % q + (x.re * z.im + x.im * z.re) % q) % q
    rw [Nat.add_mod, Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.add_mod]
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1
    simp only [Nat.mul_add]
    omega

private theorem qRight_distrib {q : Nat} (hq : 3 ≤ q) (x y z : QuadZ q) :
    qMul hq (qAdd hq x y) z = qAdd hq (qMul hq x z) (qMul hq y z) := by
  rw [qMul_comm hq, qLeft_distrib hq, qMul_comm hq z x, qMul_comm hq z y]

private theorem qPow_add {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) (a : Nat) :
    ∀ b : Nat, qPow hq x (a + b) = qMul hq (qPow hq x a) (qPow hq x b)
  | 0 => by simp [qPow, qMul_one]
  | b + 1 => by
    rw [Nat.add_succ, qPow, qPow_add hq x a b, qPow, qMul_assoc]

private theorem qPow_mul {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) (a : Nat) :
    ∀ b : Nat, qPow hq x (a * b) = qPow hq (qPow hq x a) b
  | 0 => rfl
  | b + 1 => by
    rw [Nat.mul_succ, qPow_add, qPow_mul hq x a b, qPow]

private theorem qOne_pow {q : Nat} (hq : 3 ≤ q) : ∀ k : Nat, qPow hq (qOne hq) k = qOne hq
  | 0 => rfl
  | k + 1 => by rw [qPow, qOne_pow hq k, qMul_one]

private theorem qMul_pow {q : Nat} (hq : 3 ≤ q) (x y : QuadZ q) :
    ∀ k : Nat, qPow hq (qMul hq x y) k = qMul hq (qPow hq x k) (qPow hq y k)
  | 0 => by simp [qPow, qMul_one]
  | k + 1 => by
    rw [qPow, qPow, qPow, qMul_pow hq x y k]
    rw [qMul_assoc hq, ← qMul_assoc hq (qPow hq y k) x y,
        qMul_comm hq (qPow hq y k) x,
        qMul_assoc hq x (qPow hq y k) y, ← qMul_assoc hq]

private def minOrderQuad {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) : Nat → Nat → Nat
  | d, 0 => d
  | d, fuel + 1 => if qPow hq x d = qOne hq then d else minOrderQuad hq x (d + 1) fuel

private theorem minOrderQuad_ge {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) :
    ∀ (fuel d : Nat), d ≤ minOrderQuad hq x d fuel
  | 0, d => Nat.le_refl d
  | fuel + 1, d => by
    unfold minOrderQuad
    split
    · exact Nat.le_refl d
    · have h := minOrderQuad_ge hq x fuel (d + 1); omega

private theorem minOrderQuad_min {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) :
    ∀ (fuel d k : Nat), d ≤ k → k < minOrderQuad hq x d fuel → qPow hq x k ≠ qOne hq
  | 0, d, k, hGe, hLt => by unfold minOrderQuad at hLt; omega
  | fuel + 1, d, k, hGe, hLt => by
    unfold minOrderQuad at hLt
    by_cases hd : qPow hq x d = qOne hq
    · simp only [hd, ↓reduceIte] at hLt
      omega
    · simp only [hd, ↓reduceIte] at hLt
      rcases Nat.eq_or_lt_of_le hGe with rfl | hGt
      · exact hd
      · exact minOrderQuad_min hq x fuel (d + 1) k (by omega) hLt

private theorem minOrderQuad_hit {q : Nat} (hq : 3 ≤ q) (x : QuadZ q) :
    ∀ (fuel d : Nat),
      (∃ k : Nat, d ≤ k ∧ k ≤ d + fuel ∧ qPow hq x k = qOne hq) →
      minOrderQuad hq x d fuel ≤ d + fuel ∧ qPow hq x (minOrderQuad hq x d fuel) = qOne hq
  | 0, d, ⟨k, hGe, hLe, hk⟩ => by
    have hEq : k = d := by omega
    rw [hEq] at hk
    exact ⟨Nat.le_refl d, hk⟩
  | fuel + 1, d, ⟨k, hGe, hLe, hk⟩ => by
    unfold minOrderQuad
    by_cases hd : qPow hq x d = qOne hq
    · rw [if_pos hd]
      exact ⟨by omega, hd⟩
    · rw [if_neg hd]
      have hkNe : k ≠ d := fun hEq => hd (hEq ▸ hk)
      have hRec := minOrderQuad_hit hq x fuel (d + 1) ⟨k, by omega, by omega, hk⟩
      exact ⟨by omega, hRec.2⟩

private theorem prime_two : IsPrime 2 :=
  isPrime_of_smallPrimeOk (bound := 2) (by decide +kernel)

private theorem dvd_two_pow_even {k c : Nat} (hc : 1 < c) (hDvd : c ∣ 2 ^ k) : 2 ∣ c := by
  rcases exists_prime_dvd hc with ⟨r, hrPrime, hrDvdC⟩
  have hrDvdPow : r ∣ 2 ^ k := Nat.dvd_trans hrDvdC hDvd
  have hPow2 : ∀ j : Nat, r ∣ 2 ^ j → r = 2 := by
    intro j
    induction j with
    | zero =>
      intro h1
      have hLe : r ≤ 1 := Nat.le_of_dvd (by decide) h1
      have := hrPrime.1
      omega
    | succ j ih =>
      intro hStep
      rw [Nat.pow_succ] at hStep
      rcases isPrime_dvd_mul hrPrime hStep with hJ | h2
      · exact ih hJ
      · exact isPrime_eq_of_dvd hrPrime prime_two h2
  have hrEq2 : r = 2 := hPow2 k hrDvdPow
  exact hrEq2 ▸ hrDvdC

/--
  **Theorem (Pure-Lean Lucas–Lehmer Primality Theorem — ZERO Mathlib):**
  If `lucasLehmerOk p = true`, then the Mersenne number `2 ^ p - 1` is prime!
  Proof works over the elementary ring `Z[√3] / q Z[√3]` (`QuadZ q`) for any
  hypothetical divisor `q ∣ 2^p - 1` with `1 < q` and `q^2 ≤ 2^p - 1`, showing
  `ω = 2 + √3` has exact multiplicative order `2^p` and injecting `Fin (2^p)` into
  `QuadZ q \ {0}` of cardinality `q^2 - 1 < 2^p`, contradicting `fin_inj_le`.
-/
theorem prime_of_lucasLehmerOk {p : Nat} (h : lucasLehmerOk p = true) :
    IsPrime (2 ^ p - 1) := by
  unfold lucasLehmerOk at h
  dsimp only at h
  rw [pow2Nat_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hp2, hGo⟩
  let M := 2 ^ p - 1
  have hPowGe4 : 4 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) hp2
  have hMGe3 : 3 ≤ M := by dsimp only [M]; omega
  have hSeqZero : llSeq M (p - 2) % M = 0 := by
    have hEq := llGo_eq_llSeq M (p - 2) 0
    simp only [Nat.zero_add] at hEq
    change llGo M (p - 2) (llSeq M 0) % M = 0 at hGo
    rwa [hEq] at hGo
  refine ⟨by omega, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdM : d = M
    · exact Or.inr hdM
    · exfalso
      -- Extract a nontrivial divisor `q ∣ M` with `1 < q` and `q * q ≤ M`.
      rcases hd with ⟨k, hk⟩
      have hdPos : 0 < d := by
        cases d with
        | zero => simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hkPos : 0 < k := by
        cases k with
        | zero => simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hdGe2 : 2 ≤ d := by omega
      have hkGe2 : 2 ≤ k := by
        rcases Nat.eq_or_lt_of_le hkPos with hk1 | hkGt1
        · rw [← hk1, Nat.mul_one] at hk; exact absurd hk.symm hdM
        · omega
      have hExistsSmall : ∃ q : Nat, 2 ≤ q ∧ q ∣ M ∧ q * q ≤ M := by
        rcases Nat.le_total d k with hdk | hkd
        · exact ⟨d, hdGe2, ⟨k, hk⟩, by dsimp only [M]; rw [hk]; exact Nat.mul_le_mul_left d hdk⟩
        · exact ⟨k, hkGe2, ⟨d, by rw [Nat.mul_comm]; exact hk⟩,
                 by dsimp only [M]; rw [hk]; exact Nat.mul_le_mul_right k hkd⟩
      rcases hExistsSmall with ⟨q, hqGe2, hqDvdM, hqSqLe⟩
      -- `M = 2^p - 1` is odd, so `q ≠ 2`, hence `3 ≤ q`.
      have hMOdd : M % 2 = 1 := by
        have hEven : 2 ^ p % 2 = 0 := by
          have hpSub : p = (p - 1) + 1 := by omega
          rw [hpSub, Nat.pow_succ]
          exact Nat.mul_mod_left (2 ^ (p - 1)) 2
        dsimp only [M]
        omega
      have hqNe2 : q ≠ 2 := by
        intro hq2
        rw [hq2] at hqDvdM
        have := Nat.mod_eq_zero_of_dvd hqDvdM
        omega
      have hq3 : 3 ≤ q := by omega
      -- Work in `QuadZ q`: `ω = 2 + √3`, `ω̄ = 2 - √3`.
      let w : QuadZ q := ⟨2, 1, by omega, by omega⟩
      let wb : QuadZ q := ⟨2, q - 1, by omega, by omega⟩
      have hProd : qMul hq3 w wb = qOne hq3 := by
        apply QuadZ.ext
        · change (2 * 2 + 3 * (1 * (q - 1))) % q = 1
          have hEq : 2 * 2 + 3 * (1 * (q - 1)) = 1 + q * 3 := by omega
          rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · change (2 * (q - 1) + 1 * 2) % q = 0
          have hEq : 2 * (q - 1) + 1 * 2 = q * 2 := by omega
          rw [hEq, Nat.mul_mod_right]
      have hSum0 : qAdd hq3 w wb = qOfNat hq3 4 := by
        apply QuadZ.ext
        · rfl
        · change (1 + (q - 1)) % q = 0
          have hEq : 1 + (q - 1) = q := by omega
          rw [hEq, Nat.mod_self]
      have hTwo : qAdd hq3 (qOne hq3) (qOne hq3) = qOfNat hq3 2 := by
        apply QuadZ.ext <;> simp [qAdd, qOne, qOfNat]
      -- Induction: `qOfNat (llSeq M j) = ω^(2^j) + ω̄^(2^j)` in `QuadZ q`.
      have hSeqMod : ∀ j : Nat,
          qOfNat hq3 (llSeq M j) = qAdd hq3 (qPow hq3 w (2 ^ j)) (qPow hq3 wb (2 ^ j)) := by
        intro j
        induction j with
        | zero =>
          simp only [Nat.pow_zero, llSeq]
          have hPow1 : ∀ x : QuadZ q, qPow hq3 x 1 = x := fun x => by
            simp [qPow, qOne_mul]
          rw [hPow1, hPow1, hSum0]
          apply QuadZ.ext
          · change (4 % M) % q = 4 % q
            exact Nat.mod_mod_of_dvd 4 hqDvdM
          · rfl
        | succ j ih =>
          let s := llSeq M j
          let u := qPow hq3 w (2 ^ j)
          let v := qPow hq3 wb (2 ^ j)
          have hPow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
          have hSqStep : qAdd hq3 (qOfNat hq3 (llSeq M (j + 1))) (qOfNat hq3 2) =
              qMul hq3 (qOfNat hq3 s) (qOfNat hq3 s) := by
            apply QuadZ.ext
            · change (((s * s + M - 2) % M) % q + 2 % q) % q =
                     ((s % q) * (s % q) + 3 * (0 * 0)) % q
              rw [Nat.mod_mod_of_dvd _ hqDvdM, Nat.add_mod_mod, Nat.mod_add_mod]
              have hAdd2 : s * s + M - 2 + 2 = s * s + M := by omega
              rw [hAdd2]
              rcases hqDvdM with ⟨t, ht⟩
              rw [ht, Nat.add_mul_mod_self_left]
              simp only [Nat.mul_zero, Nat.add_zero]
              exact Nat.mul_mod s s q
            · simp [qAdd, qMul, qOfNat]
          have hRhs : qMul hq3 (qAdd hq3 u v) (qAdd hq3 u v) =
              qAdd hq3 (qAdd hq3 (qMul hq3 u u) (qMul hq3 v v)) (qOfNat hq3 2) := by
            have huv : qMul hq3 u v = qOne hq3 := by
              dsimp only [u, v]
              rw [← qMul_pow, hProd, qOne_pow]
            rw [qRight_distrib, qLeft_distrib, qLeft_distrib, qMul_comm hq3 v u, huv]
            rw [qAdd_assoc (hq := hq3), ← qAdd_assoc (hq := hq3) (qOne hq3) (qOne hq3),
                qAdd_comm hq3 (qAdd hq3 (qOne hq3) (qOne hq3)) (qMul hq3 v v),
                ← qAdd_assoc (hq := hq3), hTwo]
          rw [ih, hRhs] at hSqStep
          have hCancel := qAdd_right_cancel hq3 hSqStep
          rw [hCancel, hPow2, qPow_add, qPow_add]
      -- At `j = p - 2`: `ω^(2^(p-2)) + ω̄^(2^(p-2)) = 0` ⇒ `ω^(2^(p-1)) = -1` ⇒ `ω^(2^p) = 1`.
      have hZeroAtPm2 : qAdd hq3 (qPow hq3 w (2 ^ (p - 2))) (qPow hq3 wb (2 ^ (p - 2))) = qZero hq3 := by
        rw [← hSeqMod (p - 2)]
        apply QuadZ.ext
        · change llSeq M (p - 2) % q = 0
          rw [← Nat.mod_mod_of_dvd (llSeq M (p - 2)) hqDvdM, hSeqZero, Nat.zero_mod]
        · rfl
      have hHalfPow : qPow hq3 w (2 ^ (p - 1)) = qNeg hq3 (qOne hq3) := by
        have hMulW := congrArg (fun x => qMul hq3 x (qPow hq3 w (2 ^ (p - 2)))) hZeroAtPm2
        rw [qRight_distrib, qMul_comm hq3 (qZero hq3), qMul_zero, ← qPow_add] at hMulW
        have hExp : 2 ^ (p - 2) + 2 ^ (p - 2) = 2 ^ (p - 1) := by
          have : p - 1 = (p - 2) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        have hCancelWB : qMul hq3 (qPow hq3 wb (2 ^ (p - 2))) (qPow hq3 w (2 ^ (p - 2))) = qOne hq3 := by
          rw [← qMul_pow, qMul_comm, hProd, qOne_pow]
        rw [hExp, hCancelWB] at hMulW
        have hSub := congrArg (fun x => qAdd hq3 x (qNeg hq3 (qOne hq3))) hMulW
        rw [qAdd_assoc, qAdd_right_neg, qAdd_zero, qAdd_comm, qAdd_zero] at hSub
        exact hSub
      have hNegOneSq : qMul hq3 (qNeg hq3 (qOne hq3)) (qNeg hq3 (qOne hq3)) = qOne hq3 := by
        apply QuadZ.ext
        · change (((q - 1) % q) * ((q - 1) % q) + 3 * (((q - 0) % q) * ((q - 0) % q))) % q = 1
          rw [Nat.mod_eq_of_lt (by omega : q - 1 < q), Nat.sub_zero, Nat.mod_self]
          simp only [Nat.mul_zero, Nat.add_zero]
          have hSq : (q - 1) * (q - 1) = 1 + q * (q - 2) := by
            let t := q - 2
            have hqEq : q = t + 2 := by omega
            have hqm1 : q - 1 = t + 1 := by omega
            rw [hqm1]
            calc (t + 1) * (t + 1)
                = t * t + 2 * t + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              _ = 1 + (t + 2) * t := by rw [Nat.add_mul]; omega
              _ = 1 + q * t := by rw [← hqEq]
          rw [hSq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · change (((q - 1) % q) * ((q - 0) % q) + ((q - 0) % q) * ((q - 1) % q)) % q = 0
          rw [Nat.sub_zero, Nat.mod_self]
          simp
      have hFullPow : qPow hq3 w (2 ^ p) = qOne hq3 := by
        have hExp : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
          have hpEq : p = (p - 1) + 1 := by omega
          calc 2 ^ p
              = 2 ^ ((p - 1) + 1) := by rw [← hpEq]
            _ = 2 ^ (p - 1) * 2 := Nat.pow_succ 2 (p - 1)
            _ = 2 ^ (p - 1) + 2 ^ (p - 1) := by omega
        rw [hExp, qPow_add, hHalfPow, hNegOneSq]
      -- Exact multiplicative order of `w` in `QuadZ q` is `2 ^ p`.
      let ord := minOrderQuad hq3 w 1 (2 ^ p - 1)
      have hOrdGe1 : 1 ≤ ord := minOrderQuad_ge hq3 w (2 ^ p - 1) 1
      have hOrdHit := minOrderQuad_hit hq3 w (2 ^ p - 1) 1
        ⟨2 ^ p, by omega, by omega, hFullPow⟩
      have hOrdLe : ord ≤ 2 ^ p := by omega
      have hOrdPow : qPow hq3 w ord = qOne hq3 := hOrdHit.2
      have hOrdMin : ∀ j : Nat, 1 ≤ j → j < ord → qPow hq3 w j ≠ qOne hq3 :=
        fun j hj1 hjLt => minOrderQuad_min hq3 w (2 ^ p - 1) 1 j hj1 hjLt
      have hOrdDvd : ∀ m : Nat, qPow hq3 w m = qOne hq3 → ord ∣ m := by
        intro m hm
        have hSplit : m = ord * (m / ord) + m % ord := (Nat.div_add_mod m ord).symm
        have hRemEq : qPow hq3 w (m % ord) = qOne hq3 := by
          rw [hSplit, qPow_add, qPow_mul, hOrdPow, qOne_pow, qOne_mul] at hm
          exact hm
        have hRemLt : m % ord < ord := Nat.mod_lt m (by omega)
        by_cases hRem0 : m % ord = 0
        · exact Nat.dvd_of_mod_eq_zero hRem0
        · exact absurd hRemEq (hOrdMin (m % ord) (by omega) hRemLt)
      have hOrdEq : ord = 2 ^ p := by
        by_cases hEq : ord = 2 ^ p
        · exact hEq
        · exfalso
          rcases hOrdDvd (2 ^ p) hFullPow with ⟨c, hc⟩
          have hcGt1 : 1 < c := by
            by_cases hGt1 : 1 < c
            · exact hGt1
            · rcases Nat.eq_zero_or_pos c with rfl | hcPos
              · simp at hc
              · have hc1 : c = 1 := by omega
                rw [hc1, Nat.mul_one] at hc; omega
          have hcEven : 2 ∣ c := dvd_two_pow_even hcGt1 ⟨ord, by rw [Nat.mul_comm]; exact hc⟩
          rcases hcEven with ⟨c', rfl⟩
          have hDivHalf : 2 ^ (p - 1) = ord * c' := by
            have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
              have hpEq : p = (p - 1) + 1 := by omega
              calc 2 ^ p
                  = 2 ^ ((p - 1) + 1) := by rw [← hpEq]
                _ = 2 ^ (p - 1) * 2 := Nat.pow_succ 2 (p - 1)
                _ = 2 * 2 ^ (p - 1) := Nat.mul_comm _ _
            have hEq2 : 2 * 2 ^ (p - 1) = 2 * (ord * c') := by
              rw [← h2p, hc, Nat.mul_left_comm]
            omega
          have hHalfOne : qPow hq3 w (2 ^ (p - 1)) = qOne hq3 := by
            rw [hDivHalf, qPow_mul, hOrdPow, qOne_pow]
          rw [hHalfPow] at hHalfOne
          have hRe := congrArg QuadZ.re hHalfOne
          change (q - 1) % q = 1 at hRe
          rw [Nat.mod_eq_of_lt (by omega : q - 1 < q)] at hRe
          omega
      -- Every `w^i` is nonzero and distinct for `i ∈ Fin (2^p)` → inject `Fin (2^p) → Fin (q*q - 1)`.
      have hPowNeZero : ∀ i : Nat, qPow hq3 w i ≠ qZero hq3 := by
        intro i h0
        have hMul := congrArg (fun x => qMul hq3 x (qPow hq3 wb i)) h0
        rw [← qMul_pow, hProd, qOne_pow, qMul_comm, qMul_zero] at hMul
        have hRe := congrArg QuadZ.re hMul
        change 1 = 0 at hRe
        omega
      let enc : Fin (2 ^ p) → Fin (q * q - 1) := fun i =>
        let z := qPow hq3 w i.val
        ⟨z.re * q + z.im - 1, by
          have hNe : z ≠ qZero hq3 := hPowNeZero i.val
          have hPos : 1 ≤ z.re * q + z.im := by
            by_cases h0 : z.re * q + z.im = 0
            · exfalso
              have hIm0 : z.im = 0 := by omega
              have hReMul0 : z.re * q = 0 := by omega
              have hRe0 : z.re = 0 := by
                rcases Nat.mul_eq_zero.mp hReMul0 with h1 | h2
                · exact h1
                · omega
              exact hNe (QuadZ.ext hRe0 hIm0)
            · omega
          have hMax : z.re * q + z.im < q * q := by
            have hReLe : z.re + 1 ≤ q := z.reLt
            have hMulLe : (z.re + 1) * q ≤ q * q := Nat.mul_le_mul_right q hReLe
            have hExp : (z.re + 1) * q = z.re * q + q := by rw [Nat.add_mul, Nat.one_mul]
            have hImLt := z.imLt
            omega
          omega⟩
      have hEncInj : Function.Injective enc := by
        intro i j hij
        have hVal := congrArg Fin.val hij
        dsimp only [enc] at hVal
        let zi := qPow hq3 w i.val
        let zj := qPow hq3 w j.val
        change zi.re * q + zi.im - 1 = zj.re * q + zj.im - 1 at hVal
        have hPosI : 1 ≤ zi.re * q + zi.im := by
          by_cases h0 : zi.re * q + zi.im = 0
          · exfalso
            have hIm0 : zi.im = 0 := by omega
            have hRe0 : zi.re = 0 := by
              rcases Nat.mul_eq_zero.mp (by omega : zi.re * q = 0) with h1 | h2
              · exact h1
              · omega
            exact hPowNeZero i.val (QuadZ.ext hRe0 hIm0)
          · omega
        have hPosJ : 1 ≤ zj.re * q + zj.im := by
          by_cases h0 : zj.re * q + zj.im = 0
          · exfalso
            have hIm0 : zj.im = 0 := by omega
            have hRe0 : zj.re = 0 := by
              rcases Nat.mul_eq_zero.mp (by omega : zj.re * q = 0) with h1 | h2
              · exact h1
              · omega
            exact hPowNeZero j.val (QuadZ.ext hRe0 hIm0)
          · omega
        have hNatEq : zi.re * q + zi.im = zj.re * q + zj.im := by omega
        have hImEq : zi.im = zj.im := by
          have h1 := congrArg (· % q) hNatEq
          rw [Nat.mul_comm zi.re q, Nat.mul_comm zj.re q,
              Nat.mul_add_mod, Nat.mul_add_mod,
              Nat.mod_eq_of_lt zi.imLt, Nat.mod_eq_of_lt zj.imLt] at h1
          exact h1
        have hReEq : zi.re = zj.re := by
          have hMulEq : zi.re * q = zj.re * q := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) hMulEq
        have hPowEq : qPow hq3 w i.val = qPow hq3 w j.val := QuadZ.ext hReEq hImEq
        have hNoLt : ∀ x y : Fin (2 ^ p), x.val < y.val → qPow hq3 w x.val = qPow hq3 w y.val → False := by
          intro x y hxy hEq
          have hMul := congrArg (fun u => qMul hq3 u (qPow hq3 wb x.val)) hEq
          rw [← qMul_pow, hProd, qOne_pow] at hMul
          have hSplit : y.val = (y.val - x.val) + x.val := by omega
          rw [hSplit, qPow_add, qMul_assoc, ← qMul_pow, hProd, qOne_pow, qMul_one] at hMul
          exact hOrdMin (y.val - x.val) (by omega) (by rw [hOrdEq]; have := y.isLt; omega) hMul.symm
        rcases Nat.lt_trichotomy i.val j.val with hLt | hEq | hGt
        · exact absurd hPowEq (hNoLt i j hLt)
        · exact Fin.ext hEq
        · exact absurd hPowEq.symm (hNoLt j i hGt)
      have hPigeon : 2 ^ p ≤ q * q - 1 := fin_inj_le enc hEncInj
      omega

end LucasLehmerRing

/-! ### 4. Kernel-Checked Pratt/Lucas & Lucas–Lehmer Certificates (`decide +kernel`, ZERO `native_decide`) -/

/-! #### 4a. Trial-Division Leaf Primes (All `≤ 41,201`, Checked via `smallPrimeOk` + `decide +kernel`) -/

private theorem prime_2     : IsPrime 2     := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_3     : IsPrime 3     := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_5     : IsPrime 5     := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_7     : IsPrime 7     := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_11    : IsPrime 11    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_17    : IsPrime 17    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_19    : IsPrime 19    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_29    : IsPrime 29    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_31    : IsPrime 31    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_41    : IsPrime 41    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_53    : IsPrime 53    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_59    : IsPrime 59    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_97    : IsPrime 97    := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_101   : IsPrime 101   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_109   : IsPrime 109   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_113   : IsPrime 113   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_127   : IsPrime 127   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_149   : IsPrime 149   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_239   : IsPrime 239   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_293   : IsPrime 293   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_461   : IsPrime 461   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_631   : IsPrime 631   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_797   : IsPrime 797   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_971   : IsPrime 971   := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_1373  : IsPrime 1373  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_1627  : IsPrime 1627  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_1871  : IsPrime 1871  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2011  : IsPrime 2011  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2621  : IsPrime 2621  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2657  : IsPrime 2657  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2731  : IsPrime 2731  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_2861  : IsPrime 2861  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_4051  : IsPrime 4051  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_4423  : IsPrime 4423  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_5323  : IsPrime 5323  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_7723  : IsPrime 7723  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_9349  : IsPrime 9349  := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_13441 : IsPrime 13441 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_16699 : IsPrime 16699 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_20113 : IsPrime 20113 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_24809 : IsPrime 24809 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_28181 : IsPrime 28181 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)
private theorem prime_41201 : IsPrime 41201 := isPrime_of_smallPrimeOk (bound := 205) (by decide +kernel)

/-! #### 4b. Bonus 1: KoalaBear Base Field Prime `KOALA_P = 2^31 - 2^24 + 1 = 2,130,706,433` -/

/--
  **Theorem (KoalaBear Base Field Primality):**
  Kernel-checked Lucas certificate for `WhirComp.KOALA_P = 2^31 - 2^24 + 1 = 2,130,706,433`
  (`a = 3`, `p - 1 = 2^24 * 127`).
-/
theorem koala_p_prime : IsPrime WhirComp.KOALA_P := by
  rw [WhirComp.koala_p_val]
  refine prime_of_lucasOk (fuel := 32) (a := 3)
    (qs := List.replicate 24 2 ++ [127]) ?_ (by decide +kernel)
  intro q hq
  rcases List.mem_append.mp hq with h2 | h127
  · rw [List.eq_of_mem_replicate h2]; exact prime_2
  · simp only [List.mem_singleton] at h127; rw [h127]; exact prime_127

/-! #### 4c. Main 1: `secp256k1` Group Order `SECP_N` (13-Node Pratt/Lucas Tree) & `instPrimeSecpN` -/

private theorem secpN_node_85831 : IsPrime 85831 := by
  refine prime_of_lucasOk (fuel := 18) (a := 3) (qs := [2, 3, 5, 2861]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2861

private theorem secpN_node_120233 : IsPrime 120233 := by
  refine prime_of_lucasOk (fuel := 18) (a := 3) (qs := [2, 2, 2, 7, 19, 113]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_113

private theorem secpN_node_305873 : IsPrime 305873 := by
  refine prime_of_lucasOk (fuel := 20) (a := 3) (qs := [2, 2, 2, 2, 7, 2731]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_2731

private theorem secpN_node_1627771 : IsPrime 1627771 := by
  refine prime_of_lucasOk (fuel := 22) (a := 3) (qs := [2, 3, 5, 29, 1871]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_1871

private theorem secpN_node_4681609 : IsPrime 4681609 := by
  refine prime_of_lucasOk (fuel := 24) (a := 23) (qs := [2, 2, 2, 3, 97, 2011]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_97
  · exact prime_2011

private theorem secpN_node_44706919 : IsPrime 44706919 := by
  refine prime_of_lucasOk (fuel := 27) (a := 6) (qs := [2, 3, 797, 9349]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_797
  · exact prime_9349

private theorem secpN_node_545358713 : IsPrime 545358713 := by
  refine prime_of_lucasOk (fuel := 31) (a := 5) (qs := [2, 2, 2, 41, 59, 28181]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_59
  · exact prime_28181

private theorem secpN_node_297159362677 : IsPrime 297159362677 := by
  refine prime_of_lucasOk (fuel := 40) (a := 2) (qs := [2, 2, 3, 3, 11, 461, 1627771]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_461
  · exact secpN_node_1627771

private theorem secpN_node_107361793816595537 : IsPrime 107361793816595537 := by
  refine prime_of_lucasOk (fuel := 58) (a := 3)
    (qs := [2, 2, 2, 2, 16699, 85831, 4681609]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_16699
  · exact secpN_node_85831
  · exact secpN_node_4681609

private theorem secpN_node_174723607534414371449 : IsPrime 174723607534414371449 := by
  refine prime_of_lucasOk (fuel := 69) (a := 3)
    (qs := [2, 2, 2, 17, 59, 4051, 120233, 44706919]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_59
  · exact prime_4051
  · exact secpN_node_120233
  · exact secpN_node_44706919

private theorem secpN_node_29047611873442575647497758179 :
    IsPrime 29047611873442575647497758179 := by
  refine prime_of_lucasOk (fuel := 96) (a := 2)
    (qs := [2, 293, 305873, 545358713, 297159362677]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_293
  · exact secpN_node_305873
  · exact secpN_node_545358713
  · exact secpN_node_297159362677

private theorem secpN_node_341948486974166000522343609283189 :
    IsPrime 341948486974166000522343609283189 := by
  refine prime_of_lucasOk (fuel := 110) (a := 2)
    (qs := [2, 2, 3, 3, 3, 109, 29047611873442575647497758179]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_109
  · exact secpN_node_29047611873442575647497758179

/--
  **Main Theorem (`secp256k1` Group Order Primality):**
  Complete 13-node kernel-checked (`decide +kernel`) Pratt/Lucas certificate proving
  that the Bitcoin `secp256k1` group order `SECP_N` is prime — ZERO Mathlib, ZERO axioms!
-/
theorem secp_n_prime : IsPrime SECP_N := by
  refine prime_of_lucasOk (fuel := 257) (a := 7)
    (qs := [2, 2, 2, 2, 2, 2, 3, 149, 631,
            107361793816595537, 174723607534414371449,
            341948486974166000522343609283189]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_149
  · exact prime_631
  · exact secpN_node_107361793816595537
  · exact secpN_node_174723607534414371449
  · exact secpN_node_341948486974166000522343609283189

/-- Unconditional zero-axiom `PrimeOrder SECP_N` instance automatically discharging `[PrimeOrder SECP_N]`. -/
instance instPrimeSecpN : PrimeOrder SECP_N :=
  primeOrder_of_isPrime secp_n_prime

/-! #### 4d. Bonus 2: `secp256k1` Base Field Prime `SECP_P = 2^256 - 2^32 - 977` (11-Node Tree) -/

private theorem secpP_node_96557 : IsPrime 96557 := by
  refine prime_of_lucasOk (fuel := 18) (a := 2) (qs := [2, 2, 101, 239]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_101
  · exact prime_239

private theorem secpP_node_1206781 : IsPrime 1206781 := by
  refine prime_of_lucasOk (fuel := 22) (a := 10) (qs := [2, 2, 3, 5, 20113]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_20113

private theorem secpP_node_7240687 : IsPrime 7240687 := by
  refine prime_of_lucasOk (fuel := 24) (a := 3) (qs := [2, 3, 1206781]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact secpP_node_1206781

private theorem secpP_node_13331831 : IsPrime 13331831 := by
  refine prime_of_lucasOk (fuel := 25) (a := 13) (qs := [2, 5, 971, 1373]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_971
  · exact prime_1373

private theorem secpP_node_107590001 : IsPrime 107590001 := by
  refine prime_of_lucasOk (fuel := 28) (a := 3)
    (qs := [2, 2, 2, 2, 5, 5, 5, 5, 7, 29, 53]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_29
  · exact prime_53

private theorem secpP_node_173378833005251801 : IsPrime 173378833005251801 := by
  refine prime_of_lucasOk (fuel := 59) (a := 6)
    (qs := [2, 2, 2, 5, 5, 2621, 24809, 13331831]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_2621
  · exact prime_24809
  · exact secpP_node_13331831

private theorem secpP_node_22149492674086928081353 :
    IsPrime 22149492674086928081353 := by
  refine prime_of_lucasOk (fuel := 76) (a := 5)
    (qs := [2, 2, 2, 3, 5323, 173378833005251801]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5323
  · exact secpP_node_173378833005251801

private theorem secpP_node_132896956044521568488119 :
    IsPrime 132896956044521568488119 := by
  refine prime_of_lucasOk (fuel := 78) (a := 6)
    (qs := [2, 3, 22149492674086928081353]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact secpP_node_22149492674086928081353

private theorem secpP_node_255515944373312847190720520512484175977 :
    IsPrime 255515944373312847190720520512484175977 := by
  refine prime_of_lucasOk (fuel := 129) (a := 3)
    (qs := [2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001]) ?_
    (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_11
  · exact prime_1627
  · exact prime_2657
  · exact prime_4423
  · exact prime_41201
  · exact secpP_node_96557
  · exact secpP_node_7240687
  · exact secpP_node_107590001

private theorem secpP_node_205115282021455665897114700593932402728804164701536103180137503955397371 :
    IsPrime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  refine prime_of_lucasOk (fuel := 238) (a := 10)
    (qs := [2, 3, 5, 29, 29, 31, 7723,
            132896956044521568488119,
            255515944373312847190720520512484175977]) ?_ (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_29
  · exact prime_31
  · exact prime_7723
  · exact secpP_node_132896956044521568488119
  · exact secpP_node_255515944373312847190720520512484175977

/--
  **Theorem (`secp256k1` Base Field Primality):**
  Complete 11-node kernel-checked (`decide +kernel`) Pratt/Lucas certificate proving
  that the Bitcoin `secp256k1` base field prime `SECP_P = 2^256 - 2^32 - 977` is prime.
-/
theorem secp_p_prime : IsPrime SECP_P := by
  refine prime_of_lucasOk (fuel := 257) (a := 3)
    (qs := [2, 3, 7, 13441,
            205115282021455665897114700593932402728804164701536103180137503955397371]) ?_
    (by decide +kernel)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13441
  · exact secpP_node_205115282021455665897114700593932402728804164701536103180137503955397371

/-! #### 4e. Bonus 3 & Unconditional NIST `P-521` Primality (`P521_P` & `P521_N`) -/

/--
  **Theorem (NIST `P-521` Mersenne Base Field Primality):**
  Unconditional kernel-checked (`decide +kernel`) Lucas–Lehmer certificate proving that
  the 521-bit Mersenne prime `P521_P = 2^521 - 1` (157 decimal digits) is prime!
-/
theorem p521_p_prime : IsPrime P521_P := by
  unfold P521_P
  exact prime_of_lucasLehmerOk (p := 521) (by decide +kernel)

/--
  142-digit (471-bit) cofactor `C_471` of `P521_N - 1`, which factors completely into
  the 25-digit prime `1647781915921980690468599` times the 118-digit prime `P521_N_P118`.
-/
def P521_N_C471 : Nat :=
  5957052605541718624294970140523539941935087763382536356821169828042397512981165785810838702647083335990826795427725898030721345295869362317857

/-- 118-digit prime factor of `P521_N - 1` (certified via recursive Lucas tree in `P521OrderPrimeCert.lean`). -/
def P521_N_P118 : Nat :=
  3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943

/-- Exact kernel-checked partial factorization identity for `P521_N - 1` (retained for compatibility). -/
theorem p521_n_sub_one_partial_factor :
    P521_N - 1 = 2 ^ 3 * 7 * 11 * 1283 * 1458105463 * P521_N_C471 := by
  decide +kernel

/-- Exact kernel-checked complete prime factorization of `P521_N - 1`. -/
theorem p521_n_sub_one_complete_factor :
    P521_N - 1 = 2 ^ 3 * 7 * 11 * 1283 * 1458105463 * 1647781915921980690468599 * P521_N_P118 := by
  decide +kernel

/--
  **Theorem (NIST `P-521` Group Order Primality — Pure Lean 4, Zero Mathlib, Zero `Classical.choice`):**
  Unconditional kernel-checked (`decide +kernel`) 63-node Pratt/Lucas primality certificate
  proving that the 521-bit `secp521r1` group order `P521_N` is prime!
  Depends ONLY on `[propext, Quot.sound]`.
-/
theorem p521_n_prime : IsPrime P521_N := by
  have h := ArkPrivacy.P521Cert.p521_n_prime
  exact ⟨h.1, h.2⟩

/--
  **Unconditional `PrimeOrder P521_N` Instance (Constructive, Zero `Classical.choice`):**
  Automatically discharges `[PrimeOrder P521_N]` across all concrete NIST `P-521` theorems!
-/
instance instPrimeP521N : PrimeOrder P521_N :=
  primeOrder_of_isPrime p521_n_prime

/-! ### 5. Unconditional Concrete `secp256k1` and NIST `P-521` Instantiations -/

/-- **Unconditional `secp256k1` Modular Bit Constraint** (auto-discharges `[PrimeOrder SECP_N]`). -/
theorem secp256k1_bit_eq_zero_or_one
    (b : Scalar SECP_N) (h : b * (b - 1) = 0) :
    b = 0 ∨ b = 1 :=
  Scalar.bit_eq_zero_or_one_mod b h

/-- **Unconditional `secp256k1` 64-Slot Padded Bulletproofs Modular-Bit Satoshi Conservation**. -/
theorem secp256k1_bulletproof_padded64_conservation
    (ins outs : List Nat) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ v ∈ ins, v < VALUE_BOUND)
    (hOutBits : ∀ v ∈ outs, ∃ aL : List (Scalar SECP_N),
      aL.length = 64 ∧ (∀ b ∈ aL, b * (b - 1) = 0) ∧
      Bulletproof.evalWeighted64 (aL.map Scalar.val) = v)
    (hFeeBound : fee < VALUE_BOUND)
    (hModEq : Scalar.ofNat (q := SECP_N) (listSum ins) = Scalar.ofNat (listSum outs + fee)) :
    listSum ins = listSum outs + fee :=
  Bulletproof.bulletproof_padded64_mod_q_conservation SECP_N ins outs fee
    hInLen hOutLen hInBound hOutBits hFeeBound hModEq

/-- **Unconditional `secp256k1` 9-Equation `HonestIssue` ROM Key-Extraction Bound**. -/
theorem secp256k1_honest_issue_rom_extraction
    {G : Type} [PrimeGroup G SECP_N] [DecidableEq G]
    {Q R H : Nat} (P : Forking.RomHonestIssueProver Q R H SECP_N G) :
    let extractedForks := Forking.extractedHonestIssueForksCount P
    let totalAcc := Forking.totalAccQ P.accQ
    Q * R * extractedForks + Q * R * totalAcc ≥ totalAcc * totalAcc :=
  Forking.honest_issue_rom_extraction_bound P

/-- **Unconditional `secp256k1` 6-Round (`n = 64`) Bulletproofs IPA Tree Extraction**. -/
theorem secp256k1_ipa_6round_bp51_extraction
    {G : Type} [PrimeGroup G SECP_N]
    (gVec hVec : List G) (u P : G)
    (hgLen : gVec.length = 64) (hhLen : hVec.length = 64)
    (tree : IpaExt.IpaForkTree SECP_N 6 gVec hVec u P) :
    (∃ a b : List (Scalar SECP_N),
      a.length = 64 ∧ b.length = 64 ∧ IpaExt.ipaCommit gVec hVec u a b = P) ∨
    (∃ coeffs : List (Scalar SECP_N), IpaExt.NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs) :=
  IpaExt.ipa_6round_bp51_extraction gVec hVec u P hgLen hhLen tree

/-- **Unconditional `secp256k1` 8-Round (`n = 256`, `m = 4`) Aggregated Bulletproofs IPA Tree Extraction**. -/
theorem secp256k1_ipa_8round_agg4_extraction
    {G : Type} [PrimeGroup G SECP_N]
    (gVec hVec : List G) (u P : G)
    (hgLen : gVec.length = 256) (hhLen : hVec.length = 256)
    (tree : IpaExt.IpaForkTree SECP_N 8 gVec hVec u P) :
    (∃ a b : List (Scalar SECP_N),
      a.length = 256 ∧ b.length = 256 ∧ IpaExt.ipaCommit gVec hVec u a b = P) ∨
    (∃ coeffs : List (Scalar SECP_N), IpaExt.NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs) :=
  IpaExt.ipa_8round_agg4_extraction gVec hVec u P hgLen hhLen tree

/-- **Unconditional `secp256k1` CMZ14 `MAC_GGM` AGM EUF-CMA Unforgeability Bound (`≤ 3 / SECP_N`)**. -/
theorem secp256k1_cmz14_agm_euf_cma_bound
    {Q : Nat} (rep : CmzAgm.AgmForgeryRep SECP_N Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) :
    CmzAgm.countAffineQuad SECP_N 4 (Q + 1) (CmzAgm.forgeryPoly rep) * SECP_N ≤
      3 * SECP_N ^ (5 + Q) ∧
    CmzAgm.countAffineQuad SECP_N 4 (Q + 1) (CmzAgm.forgeryPoly rep) ≤
      3 * SECP_N ^ (4 + Q) :=
  CmzAgm.cmz14_agm_euf_cma_bound rep hUNZ hFresh

/-- **Unconditional `secp256k1` ElGamal IND-CPA ≤ DDH Concrete Reduction**. -/
theorem secp256k1_elgamal_indcpa_le_ddh
    {G : Type} [PrimeGroup G SECP_N]
    (A : G → G × G → Bool) (m0 m1 : G) (d0 d1 : Scalar SECP_N)
    (hm0 : m0 = PrimeGroup.smul d0 PrimeGroup.gen)
    (hm1 : m1 = PrimeGroup.smul d1 PrimeGroup.gen) :
    (SECP_N * Games.indcpaAdv A m0 m1 = Games.ddhBitAdv A m0 m1) ∧
    (SECP_N * Games.indcpaAdv A m0 m1 ≤
      Games.ddhAdv (Games.ddhReduction A m0 m1 false) +
      Games.ddhAdv (Games.ddhReduction A m0 m1 true)) ∧
    (SECP_N * Games.indcpaAdv A m0 m1 ≤
      2 * max (Games.ddhAdv (Games.ddhReduction A m0 m1 false))
              (Games.ddhAdv (Games.ddhReduction A m0 m1 true))) :=
  Games.elgamal_indcpa_le_ddh A m0 m1 d0 d1 hm0 hm1

/-! #### Unconditional NIST `P-521` Instantiations (Auto-Discharging `[PrimeOrder P521_N]` via `instPrimeP521N`) -/

/-- **Unconditional NIST `P-521` Modular Bit Constraint** (auto-discharges `[PrimeOrder P521_N]`). -/
theorem p521_bit_eq_zero_or_one
    (b : Scalar P521_N) (h : b * (b - 1) = 0) :
    b = 0 ∨ b = 1 :=
  Scalar.bit_eq_zero_or_one_mod b h

/-- **Unconditional NIST `P-521` 64-Slot Padded Bulletproofs Modular-Bit Satoshi Conservation**. -/
theorem p521_bulletproof_padded64_conservation
    (ins outs : List Nat) (fee : Nat)
    (hInLen : ins.length ≤ MAX_ROUND_ITEMS)
    (hOutLen : outs.length + 1 ≤ MAX_ROUND_ITEMS)
    (hInBound : ∀ v ∈ ins, v < VALUE_BOUND)
    (hOutBits : ∀ v ∈ outs, ∃ aL : List (Scalar P521_N),
      aL.length = 64 ∧ (∀ b ∈ aL, b * (b - 1) = 0) ∧
      Bulletproof.evalWeighted64 (aL.map Scalar.val) = v)
    (hFeeBound : fee < VALUE_BOUND)
    (hModEq : Scalar.ofNat (q := P521_N) (listSum ins) = Scalar.ofNat (listSum outs + fee)) :
    listSum ins = listSum outs + fee :=
  Bulletproof.bulletproof_padded64_mod_q_conservation P521_N ins outs fee
    hInLen hOutLen hInBound hOutBits hFeeBound hModEq

/-- **Unconditional NIST `P-521` 9-Equation `HonestIssue` ROM Key-Extraction Bound**. -/
theorem p521_honest_issue_rom_extraction
    {G : Type} [PrimeGroup G P521_N] [DecidableEq G]
    {Q R H : Nat} (P : Forking.RomHonestIssueProver Q R H P521_N G) :
    let extractedForks := Forking.extractedHonestIssueForksCount P
    let totalAcc := Forking.totalAccQ P.accQ
    Q * R * extractedForks + Q * R * totalAcc ≥ totalAcc * totalAcc :=
  Forking.honest_issue_rom_extraction_bound P

/-- **Unconditional NIST `P-521` 6-Round (`n = 64`) Bulletproofs IPA Tree Extraction**. -/
theorem p521_ipa_6round_bp51_extraction
    {G : Type} [PrimeGroup G P521_N]
    (gVec hVec : List G) (u P : G)
    (hgLen : gVec.length = 64) (hhLen : hVec.length = 64)
    (tree : IpaExt.IpaForkTree P521_N 6 gVec hVec u P) :
    (∃ a b : List (Scalar P521_N),
      a.length = 64 ∧ b.length = 64 ∧ IpaExt.ipaCommit gVec hVec u a b = P) ∨
    (∃ coeffs : List (Scalar P521_N), IpaExt.NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs) :=
  IpaExt.ipa_6round_bp51_extraction gVec hVec u P hgLen hhLen tree

/-- **Unconditional NIST `P-521` 8-Round (`n = 256`, `m = 4`) Aggregated Bulletproofs IPA Tree Extraction**. -/
theorem p521_ipa_8round_agg4_extraction
    {G : Type} [PrimeGroup G P521_N]
    (gVec hVec : List G) (u P : G)
    (hgLen : gVec.length = 256) (hhLen : hVec.length = 256)
    (tree : IpaExt.IpaForkTree P521_N 8 gVec hVec u P) :
    (∃ a b : List (Scalar P521_N),
      a.length = 256 ∧ b.length = 256 ∧ IpaExt.ipaCommit gVec hVec u a b = P) ∨
    (∃ coeffs : List (Scalar P521_N), IpaExt.NonTrivialDLogRel (gVec ++ hVec ++ [u]) coeffs) :=
  IpaExt.ipa_8round_agg4_extraction gVec hVec u P hgLen hhLen tree

/-- **Unconditional NIST `P-521` CMZ14 `MAC_GGM` AGM EUF-CMA Unforgeability Bound (`≤ 3 / P521_N`)**. -/
theorem p521_cmz14_agm_euf_cma_bound
    {Q : Nat} (rep : CmzAgm.AgmForgeryRep P521_N Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) :
    CmzAgm.countAffineQuad P521_N 4 (Q + 1) (CmzAgm.forgeryPoly rep) * P521_N ≤
      3 * P521_N ^ (5 + Q) ∧
    CmzAgm.countAffineQuad P521_N 4 (Q + 1) (CmzAgm.forgeryPoly rep) ≤
      3 * P521_N ^ (4 + Q) :=
  CmzAgm.cmz14_agm_euf_cma_bound rep hUNZ hFresh

/-- **Unconditional `secp256k1` Full `BlindIssueResponse` CMZ14 AGM EUF-CMA Bound (`≤ 4 / SECP_N`)**. -/
theorem secp256k1_cmz14_full_blind_issue_agm_euf_cma_bound
    {Q : Nat} (rep : CmzAgm.FullBlindIssueAgmRep SECP_N Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) :
    CmzAgm.countFullBlindRoots SECP_N Q (CmzAgm.fullBlindPolyA rep) (CmzAgm.fullBlindPolyB rep) * SECP_N ≤
      4 * SECP_N ^ (5 + 2 * Q) ∧
    CmzAgm.countFullBlindRoots SECP_N Q (CmzAgm.fullBlindPolyA rep) (CmzAgm.fullBlindPolyB rep) ≤
      4 * SECP_N ^ (4 + 2 * Q) :=
  CmzAgm.cmz14_full_blind_issue_agm_euf_cma_bound rep hUNZ hFresh

/-- **Unconditional NIST `P-521` Full `BlindIssueResponse` CMZ14 AGM EUF-CMA Bound (`≤ 4 / P521_N`)**. -/
theorem p521_cmz14_full_blind_issue_agm_euf_cma_bound
    {Q : Nat} (rep : CmzAgm.FullBlindIssueAgmRep P521_N Q)
    (hUNZ : rep.uNonZero) (hFresh : rep.isFresh) :
    CmzAgm.countFullBlindRoots P521_N Q (CmzAgm.fullBlindPolyA rep) (CmzAgm.fullBlindPolyB rep) * P521_N ≤
      4 * P521_N ^ (5 + 2 * Q) ∧
    CmzAgm.countFullBlindRoots P521_N Q (CmzAgm.fullBlindPolyA rep) (CmzAgm.fullBlindPolyB rep) ≤
      4 * P521_N ^ (4 + 2 * Q) :=
  CmzAgm.cmz14_full_blind_issue_agm_euf_cma_bound rep hUNZ hFresh

/-- **Unconditional NIST `P-521` ElGamal IND-CPA ≤ DDH Concrete Reduction**. -/
theorem p521_elgamal_indcpa_le_ddh
    {G : Type} [PrimeGroup G P521_N]
    (A : G → G × G → Bool) (m0 m1 : G) (d0 d1 : Scalar P521_N)
    (hm0 : m0 = PrimeGroup.smul d0 PrimeGroup.gen)
    (hm1 : m1 = PrimeGroup.smul d1 PrimeGroup.gen) :
    (P521_N * Games.indcpaAdv A m0 m1 = Games.ddhBitAdv A m0 m1) ∧
    (P521_N * Games.indcpaAdv A m0 m1 ≤
      Games.ddhAdv (Games.ddhReduction A m0 m1 false) +
      Games.ddhAdv (Games.ddhReduction A m0 m1 true)) ∧
    (P521_N * Games.indcpaAdv A m0 m1 ≤
      2 * max (Games.ddhAdv (Games.ddhReduction A m0 m1 false))
              (Games.ddhAdv (Games.ddhReduction A m0 m1 true))) :=
  Games.elgamal_indcpa_le_ddh A m0 m1 d0 d1 hm0 hm1

end ArkPrivacy.Primality
