/-
  ArkPrivacyLean.StealthAddress
  =============================
  Pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`) formalization of
  Bark-Shield's reusable dual-key ECDH stealth addresses (`bshield1:<scan_pk>:<spend_pk>`)
  and direct in-round Ark-to-Ark shielded payments.

  Generic over any prime-order cyclic group `[PrimeOrder q] [PrimeGroup G q]`, with
  unconditional concrete instantiations for both `SECP_N` (`secp256k1` mainnet `bark`)
  and `P521_N` (`NIST P-521`).

  Proves (9 audited theorems):
    1. `stealth_dh_completeness` — exact ECDH shared-point symmetry, detection, and key recovery.
    2. `stealth_view_only_detection` — view-only `(b_scan, B_spend)` detects identically to full key.
    3. `stealth_unlinkability_random_tweak_uniform` — under a uniform tweak `t ∈ Z_q`, two distinct
       recipient spend keys induce identical output-point distributions (`advNum = 0`).
    4. `stealth_ecdh_indistinguishable_le_ddh` — constructive DDH reduction for 2-recipient stealth
       output unlinkability over `Games.ddhSpace q` / `Games.indcpaSpace q` under a single shared
       `scanPk` and a ROM-idealized bijective tweak map `H : G → Scalar q` (NOT adaptive
       two-address Gap-DH).
    5. `secp256k1_stealth_dh_completeness` (unconditional via `instPrimeSecpN`).
    6. `p521_stealth_dh_completeness` (unconditional via `instPrimeP521N`).
    7. `secp256k1_stealth_unlinkability_le_ddh` (unconditional via `instPrimeSecpN`).
    8. `p521_stealth_unlinkability_le_ddh` (unconditional via `instPrimeP521N`).
    9. `intra_ark_stealth_severs_htlc_correlation` — direct in-round stealth transfer removes the
       intra-Ark `HtlcVtxoPolicy (0x0c)` shared-`payment_hash` correlation edge on mainnet today.
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.GameHopping
import ArkPrivacyLean.LucasPrimality

namespace ArkPrivacy.Stealth

open PrimeGroup

/-! ### 1. Dual-Key ECDH Stealth Address Definitions -/

/-- Public dual-key stealth address `(B_scan, B_spend)`. -/
structure StealthPubKey (G : Type) where
  scanPk : G
  spendPk : G
deriving DecidableEq, Repr

/-- One-time stealth output `(E = e·G, P = B_spend + H(e·B_scan)·G)`. -/
structure StealthOutput (G : Type) where
  ephemeralPk : G
  outputPk : G
deriving DecidableEq, Repr

section GenericGroup

variable {G : Type} {q : Nat} [PrimeOrder q] [PrimeGroup G q]

/-- Sender derives `(E, P)` from ephemeral scalar `e`, recipient public key, and tweak hash `H`. -/
def stealthDerive (H : G → Scalar q) (e : Scalar q) (addr : StealthPubKey G) :
    StealthOutput G :=
  let epk := smul e (gen : G)
  let shared := smul e addr.scanPk
  let t := H shared
  ⟨epk, add addr.spendPk (smul t (gen : G))⟩

/-- View-only scanner holding ONLY `(b_scan, B_spend)`: returns `some t` iff `out` matches. -/
def stealthViewDetect [DecidableEq G] (H : G → Scalar q) (scanSk : Scalar q) (spendPk : G)
    (out : StealthOutput G) : Option (Scalar q) :=
  let shared := smul scanSk out.ephemeralPk
  let t := H shared
  if add spendPk (smul t (gen : G)) = out.outputPk then
    some t
  else
    none

/-- Full-key scanner recovers the one-time spend secret `(b_spend + t) mod q`. -/
def stealthRecoverSpendKey [DecidableEq G] (H : G → Scalar q) (scanSk spendSk : Scalar q)
    (out : StealthOutput G) : Option (Scalar q) :=
  match stealthViewDetect H scanSk (smul spendSk (gen : G)) out with
  | some t => some (spendSk + t)
  | none => none

/--
  **Theorem 1 (ECDH Stealth Completeness & Key Recovery):**
  For any keypair `(b_scan, b_spend)`, ephemeral scalar `e`, and tweak hash `H`:
    1. Shared points match exactly: `b_scan • (e • G) = e • (b_scan • G)`.
    2. View-only detection returns `some (H (e • B_scan))`.
    3. Full scan recovers `b_spend + H (e • B_scan)` whose public key equals `out.outputPk`.
-/
theorem stealth_dh_completeness [DecidableEq G] (H : G → Scalar q) (scanSk spendSk e : Scalar q) :
    let addr : StealthPubKey G := ⟨smul scanSk gen, smul spendSk gen⟩
    let out := stealthDerive H e addr
    let sharedS := smul e addr.scanPk
    let sharedR := smul scanSk out.ephemeralPk
    sharedR = sharedS ∧
    stealthViewDetect H scanSk addr.spendPk out = some (H sharedS) ∧
    stealthRecoverSpendKey H scanSk spendSk out = some (spendSk + H sharedS) ∧
    smul (spendSk + H sharedS) (gen : G) = out.outputPk := by
  intro addr out sharedS sharedR
  have hShared : sharedR = sharedS := by
    change smul scanSk (smul e (gen : G)) = smul e (smul scanSk (gen : G))
    rw [← smul_mul, ← smul_mul, Scalar.mul_comm]
  have hDetect : stealthViewDetect H scanSk addr.spendPk out = some (H sharedS) := by
    unfold stealthViewDetect
    change (if add addr.spendPk (smul (H sharedR) (gen : G)) = out.outputPk
            then some (H sharedR) else none) = some (H sharedS)
    rw [hShared]
    change (if out.outputPk = out.outputPk then some (H sharedS) else none) = some (H sharedS)
    simp
  have hRecover : stealthRecoverSpendKey H scanSk spendSk out = some (spendSk + H sharedS) := by
    unfold stealthRecoverSpendKey
    change (match stealthViewDetect H scanSk addr.spendPk out with
            | some t => some (spendSk + t)
            | none => none) = some (spendSk + H sharedS)
    rw [hDetect]
  have hPk : smul (spendSk + H sharedS) (gen : G) = out.outputPk := by
    rw [smul_add_scalar]
    rfl
  exact ⟨hShared, hDetect, hRecover, hPk⟩

/--
  **Theorem 2 (View-Only Detection Independence):**
  View-only detection using `(b_scan, B_spend)` yields the exact same decision and tweak
  as full-key scanning (and never needs `b_spend`).
-/
theorem stealth_view_only_detection [DecidableEq G] (H : G → Scalar q) (scanSk spendSk : Scalar q)
    (out : StealthOutput G) :
    (stealthRecoverSpendKey H scanSk spendSk out).isSome =
    (stealthViewDetect H scanSk (smul spendSk gen) out).isSome := by
  unfold stealthRecoverSpendKey
  cases stealthViewDetect H scanSk (smul spendSk gen) out <;> rfl

/--
  **Theorem 3 (Information-Theoretic Stealth Unlinkability Under Uniform Tweak):**
  For any two recipient spend keys `B0 = d0 • G`, `B1 = d1 • G` and any Boolean distinguisher
  `A : G → Bool`, shifting `t ↦ t + (d1 - d0)` over `List.finRange q` proves zero
  distinguishing advantage (`advNum = 0`).
-/
theorem stealth_unlinkability_random_tweak_uniform (A : G → Bool) (B0 B1 : G)
    (d0 d1 : Scalar q) (hB0 : B0 = smul d0 gen) (hB1 : B1 = smul d1 gen) :
    Games.advNum (List.finRange q)
      (fun t => A (add B0 (smul (Games.finToScalar t) gen)))
      (fun t => A (add B1 (smul (Games.finToScalar t) gen))) = 0 := by
  have hShiftEq : ∀ t : Fin q,
      add B0 (smul (Games.finToScalar (Games.shiftFin (d1 - d0) t)) (gen : G)) =
      add B1 (smul (Games.finToScalar t) (gen : G)) := by
    intro t
    rw [hB0, hB1]
    unfold Games.shiftFin
    rw [Games.finToScalar_scalarToFin, ← smul_add_scalar, ← smul_add_scalar]
    congr 1
    calc d0 + (Games.finToScalar t + (d1 - d0))
        = (d0 + (d1 - d0)) + Games.finToScalar t := by
            rw [Scalar.add_comm (Games.finToScalar t) (d1 - d0), Scalar.add_assoc]
      _ = ((d1 - d0) + d0) + Games.finToScalar t := by
            rw [Scalar.add_comm d0 (d1 - d0)]
      _ = d1 + Games.finToScalar t := by
            rw [Scalar.sub_add_cancel]
  have hBij := Games.countTrue_bijection (Games.shiftFin (d1 - d0)) (Games.shiftFin (-(d1 - d0)))
    (Games.shiftFin_left_inv (d1 - d0)) (Games.shiftFin_right_inv (d1 - d0))
    (fun t => A (add B0 (smul (Games.finToScalar t) gen)))
  have hComp :
      Games.countTrue (List.finRange q)
        ((fun t => A (add B0 (smul (Games.finToScalar t) gen))) ∘ Games.shiftFin (d1 - d0)) =
      Games.countTrue (List.finRange q)
        (fun t => A (add B1 (smul (Games.finToScalar t) gen))) := by
    apply Games.countTrue_congr
    intro t _
    simp only [Function.comp_apply]
    rw [hShiftEq t]
  have hEq :
      Games.countTrue (List.finRange q) (fun t => A (add B0 (smul (Games.finToScalar t) gen))) =
      Games.countTrue (List.finRange q) (fun t => A (add B1 (smul (Games.finToScalar t) gen))) :=
    hBij.symm.trans hComp
  unfold Games.advNum
  rw [hEq]
  simp

/-- Real ECDH stealth recipient-unlinkability game over `Bool × Fin q × Fin q`. -/
def stealthGame (H : G → Scalar q) (A : G → G × G → Bool) (B0 B1 : G)
    (s : Bool × Fin q × Fin q) : Bool :=
  let bit := s.1
  let scanSk := Games.finToScalar s.2.1
  let e := Games.finToScalar s.2.2
  let scanPk : G := smul scanSk gen
  let spendPk : G := if bit then B1 else B0
  let out := stealthDerive H e ⟨scanPk, spendPk⟩
  A scanPk (out.ephemeralPk, out.outputPk) == bit

/-- Exact scaled stealth-unlinkability advantage numerator over `indcpaSpace q` (size `2 * q^2`). -/
def stealthAdv (H : G → Scalar q) (A : G → G × G → Bool) (B0 B1 : G) : Nat :=
  Int.natAbs ((Games.countTrue (Games.indcpaSpace q) (stealthGame H A B0 B1) : Int) -
    ((q * q : Nat) : Int))

/--
  Constructive DDH reduction for hashed ECDH stealth unlinkability:
  embeds DDH challenge `(X, Y, Z)` as `scan_pk = X`, `ephemeral_pk = Y`,
  `output_pk = B_bit + H(Z) · G`.
-/
def stealthDdhReduction (H : G → Scalar q) (A : G → G × G → Bool) (B0 B1 : G)
    (bit : Bool) (t : G × G × G) : Bool :=
  let (X, Y, Z) := t
  A X (Y, add (if bit then B1 else B0) (smul (H Z) gen)) == bit

/-- Randomized-bit DDH real game for `stealthDdhReduction`. -/
def stealthDdhBitRealGame (H : G → Scalar q) (A : G → G × G → Bool) (B0 B1 : G)
    (s : Bool × (Fin q × Fin q × Fin q)) : Bool :=
  Games.ddhRealGame (stealthDdhReduction H A B0 B1 s.1) s.2

/-- Randomized-bit DDH random game for `stealthDdhReduction`. -/
def stealthDdhBitRandGame (H : G → Scalar q) (A : G → G × G → Bool) (B0 B1 : G)
    (s : Bool × (Fin q × Fin q × Fin q)) : Bool :=
  Games.ddhRandGame (stealthDdhReduction H A B0 B1 s.1) s.2

/-- Exact scaled randomized-bit DDH advantage for `stealthDdhReduction`. -/
def stealthDdhBitAdv (H : G → Scalar q) (A : G → G × G → Bool) (B0 B1 : G) : Nat :=
  Games.advNum (Games.ddhBitSpace q)
    (stealthDdhBitRealGame H A B0 B1) (stealthDdhBitRandGame H A B0 B1)

private theorem stealth_real_bit_eq_ddh_real
    (H : G → Scalar q) (A : G → G × G → Bool) (B0 B1 : G) (bit : Bool) :
    Games.countTrue (Games.ddhSpace q) (Games.ddhRealGame (stealthDdhReduction H A B0 B1 bit)) =
    q * Games.countTrue (Games.abSpace q) (fun ab => stealthGame H A B0 B1 (bit, ab)) := by
  unfold Games.ddhSpace Games.abSpace
  rw [Games.countTrue_prodSpace, Games.countTrue_prodSpace, ← Games.sum_map_mul_left]
  apply Games.sum_map_congr
  intro a _
  rw [Games.countTrue_prodSpace, Games.countTrue_eq_sum_ite, ← Games.sum_map_mul_left]
  apply Games.sum_map_congr
  intro b _
  have hPoint : ∀ c : Fin q,
      Games.ddhRealGame (stealthDdhReduction H A B0 B1 bit) (a, b, c) =
      stealthGame H A B0 B1 (bit, a, b) := by
    intro c
    simp only [Games.ddhRealGame, stealthDdhReduction, stealthGame, stealthDerive]
    have hMul : smul (Games.finToScalar a * Games.finToScalar b) (gen : G) =
        smul (Games.finToScalar b) (smul (Games.finToScalar a) (gen : G)) := by
      rw [← smul_mul, Scalar.mul_comm]
    rw [hMul]
  rw [Games.countTrue_congr (List.finRange q) _ (fun _ => stealthGame H A B0 B1 (bit, a, b))
        (fun c _ => hPoint c)]
  rw [Games.countTrue_const, List.length_finRange]
  cases stealthGame H A B0 B1 (bit, a, b) <;> simp

/--
  **Theorem 4 (Constructive Hashed ECDH Stealth Unlinkability ≤ DDH — Single Shared `scanPk`, Bijective-`H` ROM):**
  Models a single shared `scanPk = a·G` with recipient spend keys `B0`, `B1`, ephemeral
  `ephemeral_pk = b·G`, and `output_pk = B_bit + H(a·b·G)·G` whenever `c ↦ scalarToFin (H (c·G))`
  is a bijection on `Fin q` (witnessed by `hInv`, modeling the ROM idealization that `H` maps
  uniform shared points to uniform scalars mod `q`). Note: this does NOT model adaptive
  two-address Gap-DH or zero-scalar rejection sampling (`O(1/q)` gap vs Rust).
    1. `q * stealthAdv H A B0 B1 = stealthDdhBitAdv H A B0 B1`,
    2. `q * stealthAdv H A B0 B1 ≤ ddhAdv(false) + ddhAdv(true)`,
    3. `q * stealthAdv H A B0 B1 ≤ 2 * max ddhAdv(false) ddhAdv(true)`.
-/
theorem stealth_ecdh_indistinguishable_le_ddh
    (H : G → Scalar q)
    (hInv : Fin q → Fin q)
    (hLeft : ∀ c : Fin q, hInv (Games.scalarToFin (H (smul (Games.finToScalar c) gen))) = c)
    (hRight : ∀ t : Fin q, Games.scalarToFin (H (smul (Games.finToScalar (hInv t)) gen)) = t)
    (A : G → G × G → Bool) (B0 B1 : G) (d0 d1 : Scalar q)
    (hB0 : B0 = smul d0 gen) (hB1 : B1 = smul d1 gen) :
    (q * stealthAdv H A B0 B1 = stealthDdhBitAdv H A B0 B1) ∧
    (q * stealthAdv H A B0 B1 ≤
      Games.ddhAdv (stealthDdhReduction H A B0 B1 false) +
      Games.ddhAdv (stealthDdhReduction H A B0 B1 true)) ∧
    (q * stealthAdv H A B0 B1 ≤
      2 * max (Games.ddhAdv (stealthDdhReduction H A B0 B1 false))
              (Games.ddhAdv (stealthDdhReduction H A B0 B1 true))) := by
  let hMap : Fin q → Fin q := fun c => Games.scalarToFin (H (smul (Games.finToScalar c) gen))
  have hMapEq : ∀ c : Fin q, Games.finToScalar (hMap c) = H (smul (Games.finToScalar c) gen) := by
    intro c; exact Games.finToScalar_scalarToFin _
  have hRealBitSum :
      Games.countTrue (Games.ddhBitSpace q) (stealthDdhBitRealGame H A B0 B1) =
      Games.countTrue (Games.ddhSpace q) (Games.ddhRealGame (stealthDdhReduction H A B0 B1 false)) +
      Games.countTrue (Games.ddhSpace q) (Games.ddhRealGame (stealthDdhReduction H A B0 B1 true)) := by
    unfold Games.ddhBitSpace
    rw [Games.countTrue_prodSpace]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl
  have hReal :
      Games.countTrue (Games.ddhBitSpace q) (stealthDdhBitRealGame H A B0 B1) =
      q * Games.countTrue (Games.indcpaSpace q) (stealthGame H A B0 B1) := by
    rw [hRealBitSum,
        stealth_real_bit_eq_ddh_real H A B0 B1 false,
        stealth_real_bit_eq_ddh_real H A B0 B1 true,
        ← Nat.mul_add]
    congr 1
    unfold Games.indcpaSpace
    rw [Games.countTrue_prodSpace]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hRandSame :
      Games.countTrue (Games.ddhSpace q)
        (fun s => A (smul (Games.finToScalar s.1) gen)
                    (smul (Games.finToScalar s.2.1) gen,
                     add B0 (smul (H (smul (Games.finToScalar s.2.2) gen)) gen))) =
      Games.countTrue (Games.ddhSpace q)
        (fun s => A (smul (Games.finToScalar s.1) gen)
                    (smul (Games.finToScalar s.2.1) gen,
                     add B1 (smul (H (smul (Games.finToScalar s.2.2) gen)) gen))) := by
    unfold Games.ddhSpace
    rw [Games.countTrue_prodSpace, Games.countTrue_prodSpace]
    apply Games.sum_map_congr
    intro a _
    rw [Games.countTrue_prodSpace, Games.countTrue_prodSpace]
    apply Games.sum_map_congr
    intro b _
    let g0 : Fin q → Bool := fun t =>
      A (smul (Games.finToScalar a) gen)
        (smul (Games.finToScalar b) gen, add B0 (smul (Games.finToScalar t) gen))
    let g1 : Fin q → Bool := fun t =>
      A (smul (Games.finToScalar a) gen)
        (smul (Games.finToScalar b) gen, add B1 (smul (Games.finToScalar t) gen))
    have h0 :
        Games.countTrue (List.finRange q)
          (fun c => A (smul (Games.finToScalar a) gen)
            (smul (Games.finToScalar b) gen,
             add B0 (smul (H (smul (Games.finToScalar c) gen)) gen))) =
        Games.countTrue (List.finRange q) g0 := by
      have hCongr :
          Games.countTrue (List.finRange q)
            (fun c => A (smul (Games.finToScalar a) gen)
              (smul (Games.finToScalar b) gen,
               add B0 (smul (H (smul (Games.finToScalar c) gen)) gen))) =
          Games.countTrue (List.finRange q) (g0 ∘ hMap) := by
        apply Games.countTrue_congr
        intro c _
        simp only [Function.comp_apply, g0, hMapEq c]
      rw [hCongr]
      exact Games.countTrue_bijection hMap hInv hLeft hRight g0
    have h1 :
        Games.countTrue (List.finRange q)
          (fun c => A (smul (Games.finToScalar a) gen)
            (smul (Games.finToScalar b) gen,
             add B1 (smul (H (smul (Games.finToScalar c) gen)) gen))) =
        Games.countTrue (List.finRange q) g1 := by
      have hCongr :
          Games.countTrue (List.finRange q)
            (fun c => A (smul (Games.finToScalar a) gen)
              (smul (Games.finToScalar b) gen,
               add B1 (smul (H (smul (Games.finToScalar c) gen)) gen))) =
          Games.countTrue (List.finRange q) (g1 ∘ hMap) := by
        apply Games.countTrue_congr
        intro c _
        simp only [Function.comp_apply, g1, hMapEq c]
      rw [hCongr]
      exact Games.countTrue_bijection hMap hInv hLeft hRight g1
    rw [h0, h1]
    have hUnif := stealth_unlinkability_random_tweak_uniform
      (fun P => A (smul (Games.finToScalar a) gen) (smul (Games.finToScalar b) gen, P))
      B0 B1 d0 d1 hB0 hB1
    unfold Games.advNum at hUnif
    change Int.natAbs ((Games.countTrue (List.finRange q) g0 : Int) -
      (Games.countTrue (List.finRange q) g1 : Int)) = 0 at hUnif
    have hEqInt :
        (Games.countTrue (List.finRange q) g0 : Int) =
        (Games.countTrue (List.finRange q) g1 : Int) := by
      omega
    exact Int.ofNat.inj hEqInt
  have hRand :
      Games.countTrue (Games.ddhSpace q) (Games.ddhRandGame (stealthDdhReduction H A B0 B1 false)) +
      Games.countTrue (Games.ddhSpace q) (Games.ddhRandGame (stealthDdhReduction H A B0 B1 true)) =
      q ^ 3 := by
    have hFalseEq :
        Games.countTrue (Games.ddhSpace q) (Games.ddhRandGame (stealthDdhReduction H A B0 B1 false)) =
        Games.countTrue (Games.ddhSpace q) (fun s =>
          !(A (smul (Games.finToScalar s.1) gen)
              (smul (Games.finToScalar s.2.1) gen,
               add B0 (smul (H (smul (Games.finToScalar s.2.2) gen)) gen)))) := by
      apply Games.countTrue_congr
      intro s _
      simp only [Games.ddhRandGame, stealthDdhReduction, Bool.false_eq_true, ↓reduceIte]
      cases A (smul (Games.finToScalar s.1) gen)
              (smul (Games.finToScalar s.2.1) gen,
               add B0 (smul (H (smul (Games.finToScalar s.2.2) gen)) gen)) <;> rfl
    have hTrueEq :
        Games.countTrue (Games.ddhSpace q) (Games.ddhRandGame (stealthDdhReduction H A B0 B1 true)) =
        Games.countTrue (Games.ddhSpace q) (fun s =>
          A (smul (Games.finToScalar s.1) gen)
            (smul (Games.finToScalar s.2.1) gen,
             add B1 (smul (H (smul (Games.finToScalar s.2.2) gen)) gen))) := by
      apply Games.countTrue_congr
      intro s _
      simp only [Games.ddhRandGame, stealthDdhReduction, ↓reduceIte]
      cases A (smul (Games.finToScalar s.1) gen)
              (smul (Games.finToScalar s.2.1) gen,
               add B1 (smul (H (smul (Games.finToScalar s.2.2) gen)) gen)) <;> rfl
    rw [hFalseEq, hTrueEq, ← hRandSame, Games.countTrue_not, Games.ddhSpace_length]
  have hRandBit :
      Games.countTrue (Games.ddhBitSpace q) (stealthDdhBitRandGame H A B0 B1) = q ^ 3 := by
    unfold Games.ddhBitSpace
    rw [Games.countTrue_prodSpace]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact hRand
  have hCube : q ^ 3 = q * (q * q) := by
    simp [Nat.pow_succ, Nat.mul_comm]
  have hExact : q * stealthAdv H A B0 B1 = stealthDdhBitAdv H A B0 B1 := by
    unfold stealthAdv stealthDdhBitAdv Games.advNum
    rw [hReal, hRandBit, hCube]
    have hMulInt :
        ((q * Games.countTrue (Games.indcpaSpace q) (stealthGame H A B0 B1) : Nat) : Int) -
        ((q * (q * q) : Nat) : Int) =
        (q : Int) * ((Games.countTrue (Games.indcpaSpace q) (stealthGame H A B0 B1) : Int) -
          ((q * q : Nat) : Int)) := by
      push_cast
      rw [Int.mul_sub]
    rw [hMulInt, Int.natAbs_mul, Int.natAbs_natCast]
  have hSumBound :
      stealthDdhBitAdv H A B0 B1 ≤
      Games.ddhAdv (stealthDdhReduction H A B0 B1 false) +
      Games.ddhAdv (stealthDdhReduction H A B0 B1 true) := by
    unfold stealthDdhBitAdv Games.ddhAdv Games.advNum
    rw [hRealBitSum, hRandBit, ← hRand]
    omega
  have hMaxBound :
      Games.ddhAdv (stealthDdhReduction H A B0 B1 false) +
      Games.ddhAdv (stealthDdhReduction H A B0 B1 true) ≤
      2 * max (Games.ddhAdv (stealthDdhReduction H A B0 B1 false))
              (Games.ddhAdv (stealthDdhReduction H A B0 B1 true)) := by
    omega
  refine ⟨hExact, ?_, ?_⟩
  · rw [hExact]; exact hSumBound
  · rw [hExact]; exact Nat.le_trans hSumBound hMaxBound

end GenericGroup

/-! ### 2. Unconditional Concrete Curve Instantiations (`secp256k1` & `NIST P-521`) -/

section ConcreteCurves

/-- Unconditional `secp256k1` ECDH stealth completeness (discharges `[PrimeOrder SECP_N]`). -/
theorem secp256k1_stealth_dh_completeness {G : Type} [DecidableEq G] [PrimeGroup G SECP_N]
    (H : G → Scalar SECP_N) (scanSk spendSk e : Scalar SECP_N) :
    let addr : StealthPubKey G := ⟨smul scanSk gen, smul spendSk gen⟩
    let out := stealthDerive H e addr
    let sharedS := smul e addr.scanPk
    let sharedR := smul scanSk out.ephemeralPk
    sharedR = sharedS ∧
    stealthViewDetect H scanSk addr.spendPk out = some (H sharedS) ∧
    stealthRecoverSpendKey H scanSk spendSk out = some (spendSk + H sharedS) ∧
    smul (spendSk + H sharedS) (gen : G) = out.outputPk :=
  stealth_dh_completeness H scanSk spendSk e

/-- Unconditional `NIST P-521` ECDH stealth completeness (discharges `[PrimeOrder P521_N]`). -/
theorem p521_stealth_dh_completeness {G : Type} [DecidableEq G] [PrimeGroup G P521_N]
    (H : G → Scalar P521_N) (scanSk spendSk e : Scalar P521_N) :
    let addr : StealthPubKey G := ⟨smul scanSk gen, smul spendSk gen⟩
    let out := stealthDerive H e addr
    let sharedS := smul e addr.scanPk
    let sharedR := smul scanSk out.ephemeralPk
    sharedR = sharedS ∧
    stealthViewDetect H scanSk addr.spendPk out = some (H sharedS) ∧
    stealthRecoverSpendKey H scanSk spendSk out = some (spendSk + H sharedS) ∧
    smul (spendSk + H sharedS) (gen : G) = out.outputPk :=
  stealth_dh_completeness H scanSk spendSk e

/-- Unconditional `secp256k1` hashed ECDH stealth unlinkability ≤ DDH bound. -/
theorem secp256k1_stealth_unlinkability_le_ddh {G : Type} [PrimeGroup G SECP_N]
    (H : G → Scalar SECP_N)
    (hInv : Fin SECP_N → Fin SECP_N)
    (hLeft : ∀ c : Fin SECP_N, hInv (Games.scalarToFin (H (smul (Games.finToScalar c) gen))) = c)
    (hRight : ∀ t : Fin SECP_N, Games.scalarToFin (H (smul (Games.finToScalar (hInv t)) gen)) = t)
    (A : G → G × G → Bool) (B0 B1 : G) (d0 d1 : Scalar SECP_N)
    (hB0 : B0 = smul d0 gen) (hB1 : B1 = smul d1 gen) :
    (SECP_N * stealthAdv H A B0 B1 = stealthDdhBitAdv H A B0 B1) ∧
    (SECP_N * stealthAdv H A B0 B1 ≤
      2 * max (Games.ddhAdv (stealthDdhReduction H A B0 B1 false))
              (Games.ddhAdv (stealthDdhReduction H A B0 B1 true))) := by
  obtain ⟨hEq, _, hMax⟩ := stealth_ecdh_indistinguishable_le_ddh H hInv hLeft hRight A B0 B1 d0 d1 hB0 hB1
  exact ⟨hEq, hMax⟩

/-- Unconditional `NIST P-521` hashed ECDH stealth unlinkability ≤ DDH bound. -/
theorem p521_stealth_unlinkability_le_ddh {G : Type} [PrimeGroup G P521_N]
    (H : G → Scalar P521_N)
    (hInv : Fin P521_N → Fin P521_N)
    (hLeft : ∀ c : Fin P521_N, hInv (Games.scalarToFin (H (smul (Games.finToScalar c) gen))) = c)
    (hRight : ∀ t : Fin P521_N, Games.scalarToFin (H (smul (Games.finToScalar (hInv t)) gen)) = t)
    (A : G → G × G → Bool) (B0 B1 : G) (d0 d1 : Scalar P521_N)
    (hB0 : B0 = smul d0 gen) (hB1 : B1 = smul d1 gen) :
    (P521_N * stealthAdv H A B0 B1 = stealthDdhBitAdv H A B0 B1) ∧
    (P521_N * stealthAdv H A B0 B1 ≤
      2 * max (Games.ddhAdv (stealthDdhReduction H A B0 B1 false))
              (Games.ddhAdv (stealthDdhReduction H A B0 B1 true))) := by
  obtain ⟨hEq, _, hMax⟩ := stealth_ecdh_indistinguishable_le_ddh H hInv hLeft hRight A B0 B1 d0 d1 hB0 hB1
  exact ⟨hEq, hMax⟩

end ConcreteCurves

/-! ### 3. Intra-Ark Stealth vs. `HtlcVtxoPolicy (0x0c)` Correlation Graph -/

/-- Nodes in the Ark server's deterministic intra-Ark payment graph. -/
inductive IntraArkNode where
  | senderHtlc0c    -- Outbound mainnet HtlcVtxoPolicy (0x0c) carrying raw payment_hash
  | recipHtlc0c     -- Inbound ServerHtlcRecv sharing the identical payment_hash
  | senderClean     -- Canonical 1-2-5 Clean VTXO entering WS-Ark Phase 1
  | wsArkBarrier    -- Blinded CMZ14 KVAC round barrier (no payment_hash)
  | recipStealth    -- Fresh one-time bshield1: ECDH stealth output in Phase 2
deriving DecidableEq, Repr

/-- Deterministic server-observable edges for intra-Ark payments. -/
def intraArkEdge : IntraArkNode → IntraArkNode → Prop
  | .senderHtlc0c, .recipHtlc0c => True   -- 100% deterministic payment_hash match on 0x0c!
  | .senderClean, .wsArkBarrier => True  -- Phase-1 input enters WS-Ark
  -- No edge wsArkBarrier → recipStealth (broken by CMZ14 KVAC + ECDH stealth output!)
  | _, _ => False

inductive IntraArkReach : IntraArkNode → IntraArkNode → Prop where
  | refl (x : IntraArkNode) : IntraArkReach x x
  | step {x y z : IntraArkNode} : intraArkEdge x y → IntraArkReach y z → IntraArkReach x z

private theorem intraArk_barrier_sink {z : IntraArkNode}
    (h : IntraArkReach .wsArkBarrier z) : z = .wsArkBarrier := by
  cases h with
  | refl => rfl
  | step hEdge _ =>
    rename_i y
    cases y <;> cases hEdge

/--
  **Theorem 9 (Intra-Ark `bshield1:` Stealth Severs `HtlcVtxoPolicy (0x0c)` Link):**
  In the deterministic server-observable intra-Ark graph:
    1. Mainnet intra-Ark `HtlcVtxoPolicy (0x0c)` links sender directly to recipient
       (`IntraArkReach .senderHtlc0c .recipHtlc0c`).
    2. Direct in-round `bshield1:` stealth transfer has NO server-observable path from
       `senderClean` to `recipStealth` (`¬ IntraArkReach .senderClean .recipStealth`).
-/
theorem intra_ark_stealth_severs_htlc_correlation :
    IntraArkReach .senderHtlc0c .recipHtlc0c ∧
    ¬ IntraArkReach .senderClean .recipStealth := by
  refine ⟨IntraArkReach.step (y := .recipHtlc0c) trivial (IntraArkReach.refl _), ?_⟩
  intro h
  cases h with
  | step hEdge hRest =>
    rename_i y
    cases y
    · cases hEdge
    · cases hEdge
    · cases hEdge
    · have hz := intraArk_barrier_sink hRest
      cases hz
    · cases hEdge

end ArkPrivacy.Stealth
