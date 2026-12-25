/-
  ArkPrivacy.Oafe.Adaptor
  =======================
  Formal proofs of Bitcoin Taproot BIP-340 / BIP-327 adaptor atomicity for `[H1]` OAFE:
    1. Single-signer BIP-340 `HarkAdaptorLeaf` adaptor completion (both parity branches `b ∈ {+1, -1}`).
    2. Multi-hop affine secret preservation (`T = α·Y + β·G`, `t = α·y + β`) across
       re-randomization, splitting, and weighted merging.
    3. BIP-327 2-party tweaked MuSig2 ASP-first adaptor forfeit completion and exact on-chain
       extraction `y = b · (s_final - s_tilde)` matching `ptlc.rs` / `oafe/round.rs` verbatim.
    4. `OAFE-Expiry-Guard` strict fair-exchange timing partition.

  Pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`).
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.ForkingLemma
import ArkPrivacyLean.OafeHaKvac

namespace ArkPrivacy.Oafe.Adaptor

open ArkPrivacy
open ArkPrivacy.PrimeGroup
open ArkPrivacy.Forking (scalarInv)
open ArkPrivacy.Oafe.HaKvac (one_ne_zero_s neg_zero_s inv_mul_mul_cancel_s g_add_left_comm)

variable {G : Type} {q : Nat} [PrimeOrder q] [PrimeGroup G q]

/-- BIP-340 even-y parity sign (`+1` or `-1` in `Scalar q`). -/
def isParitySign (b : Scalar q) : Prop := b = 1 ∨ b = -1

theorem parity_sq {b : Scalar q} (hb : isParitySign b) : b * b = 1 := by
  rcases hb with rfl | rfl
  · exact Scalar.one_mul 1
  · exact Scalar.neg_one_sq

/--
  **Theorem 1 (`oafe_leaf_adaptor_complete_exact`):**
  For single-signer BIP-340 `HarkAdaptorLeaf` adaptor pre-signature
  `s_tilde · G = b · R + e · P` (where `b ∈ {+1, -1}` normalizes `R + T` to even `y`),
  completing with `t` (`t · G = T`) produces a valid BIP-340 Schnorr signature
  `s = s_tilde + b · t` satisfying `s · G = b · (R + T) + e · P`.
-/
theorem oafe_leaf_adaptor_complete_exact
    (R T P : G) (s_tilde t e b : Scalar q)
    (hT : T = smul t (gen (G := G)))
    (hPre : smul s_tilde (gen (G := G)) = add (smul b R) (smul e P)) :
    let s := s_tilde + b * t
    smul s (gen (G := G)) = add (smul b (add R T)) (smul e P) := by
  intro s
  simp only [s, hT, smul_add_scalar, smul_add_point, smul_mul, hPre]
  rw [add_assoc (smul b R), add_comm (smul e P), ← add_assoc]

/--
  **Theorem 2 (`oafe_multi_hop_affine_secret_exact`):**
  Affine tracking `(α, β)` for `T = α·Y + β·G` and `t = α·y + β` is closed under:
    - re-randomization / splitting `(z, δ)`, and
    - weighted merging with challenge weights `(c1, c2)`.
-/
theorem oafe_multi_hop_affine_secret_exact
    (y : Scalar q)
    (a1 b1 a2 b2 z d c1 c2 : Scalar q) :
    let Y := smul y (gen (G := G))
    let T1 := add (smul a1 Y) (smul b1 gen)
    let T2 := add (smul a2 Y) (smul b2 gen)
    let t1 := a1 * y + b1
    let t2 := a2 * y + b2
    (add (smul z T1) (smul d gen) =
      add (smul (z * a1) Y) (smul (z * b1 + d) gen) ∧
     smul (z * t1 + d) (gen (G := G)) =
      add (smul (z * a1) Y) (smul (z * b1 + d) gen)) ∧
    (add (smul c1 T1) (smul c2 T2) =
      add (smul (c1 * a1 + c2 * a2) Y) (smul (c1 * b1 + c2 * b2) gen) ∧
     smul (c1 * t1 + c2 * t2) (gen (G := G)) =
      add (smul (c1 * a1 + c2 * a2) Y) (smul (c1 * b1 + c2 * b2) gen)) := by
  intro Y T1 T2 t1 t2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [T1, smul_add_point, smul_add_scalar, smul_mul, add_assoc]
  · simp only [t1, Y, smul_add_scalar, smul_mul, Scalar.left_distrib, add_assoc]
  · simp only [T1, T2, smul_add_point, smul_add_scalar, smul_mul]
    rw [add_assoc, g_add_left_comm (smul c1 (smul b1 gen)), ← add_assoc]
  · simp only [t1, t2, Y, smul_add_scalar, smul_mul, Scalar.left_distrib]
    rw [add_assoc, g_add_left_comm (smul c1 (smul b1 gen)), ← add_assoc]

/--
  **Theorem 3 (`oafe_forfeit_musig2_extract_exact`):**
  Exact BIP-327 2-party tweaked MuSig2 adaptor verification & extraction matching
  `ptlc::adaptor_partial_sign` / `adaptor_partial_agg` / `adaptor_complete` / `adaptor_extract`:
  given
    - `s_asp · G = b · R_a + e · Q_a_signed`,
    - `s_user · G = b · R_u + e · Q_u_signed`,
    - `Q_tw_even = Q_a_signed + Q_u_signed + t_tw_eff · G`,
    - `s_tilde = s_asp + s_user + e · t_tw_eff`,
    - `s_final = s_tilde + b · y` with `b ∈ {+1, -1}` and `Y = y · G`,
  we prove:
    1. `s_final · G = b · (R_u + R_a + Y) + e · Q_tw_even` (BIP-340 consensus valid),
    2. `scalarInv b · (s_final - s_tilde) = y`, and
    3. `b · (s_final - s_tilde) = y`.
-/
theorem oafe_forfeit_musig2_extract_exact
    (R_u R_a Y Q_a_signed Q_u_signed Q_tw_even : G)
    (s_user s_asp t_tw_eff y e b : Scalar q)
    (hb : isParitySign b)
    (hY : Y = smul y (gen (G := G)))
    (hAsp : smul s_asp (gen (G := G)) = add (smul b R_a) (smul e Q_a_signed))
    (hUser : smul s_user (gen (G := G)) = add (smul b R_u) (smul e Q_u_signed))
    (hTw : Q_tw_even = add (add Q_a_signed Q_u_signed) (smul t_tw_eff (gen (G := G)))) :
    let s_tilde := s_asp + s_user + e * t_tw_eff
    let s_final := s_tilde + b * y
    smul s_final (gen (G := G)) = add (smul b (add (add R_u R_a) Y)) (smul e Q_tw_even) ∧
    scalarInv b * (s_final - s_tilde) = y ∧
    b * (s_final - s_tilde) = y := by
  intro s_tilde s_final
  have hb_ne : b ≠ 0 := by
    rcases hb with rfl | rfl
    · exact one_ne_zero_s
    · intro h0
      have h1 : (1 : Scalar q) = 0 := by
        rw [← Scalar.neg_neg 1, h0, neg_zero_s]
      exact one_ne_zero_s h1
  have hDiff : s_final - s_tilde = b * y := by
    simp only [s_final]
    rw [Scalar.add_comm s_tilde (b * y), Scalar.add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · simp only [s_final, s_tilde, hY, hTw, smul_add_scalar, smul_add_point, smul_mul, hAsp, hUser]
    simp only [add_assoc, g_add_left_comm, add_comm]
  · rw [hDiff, inv_mul_mul_cancel_s hb_ne]
  · rw [hDiff, ← Scalar.mul_assoc, parity_sq hb, Scalar.one_mul]

/--
  **Theorem 4 (`oafe_expiry_guard_fair_exchange`):**
  If a client enforces `OAFE-Expiry-Guard` with BIP-65 height-domain separation before signing
  Phase-4 adaptor forfeits:
    - `curHeight + exitDelta + safetyMargin < expiryOld`,
    - `expiryOld + exitDelta < expiryNew`, AND
    - `expiryNew < 500000000` (strictly below Bitcoin's BIP-65 timestamp threshold),
  then:
    1. All three locktimes lie strictly in the BIP-65 block-height domain (`< 500000000`).
    2. Unilateral exit of the old VTXO finishes strictly before `expiryOld`.
    3. `expiryOld < expiryNew`.
    4. For every `sweepHeight ≤ expiryOld`, claiming the new `HarkAdaptorLeaf` finishes
       strictly before `expiryNew`.
-/
theorem oafe_expiry_guard_fair_exchange
    (curHeight exitDelta safetyMargin expiryOld expiryNew : Nat)
    (hOld : curHeight + exitDelta + safetyMargin < expiryOld)
    (hNew : expiryOld + exitDelta < expiryNew)
    (hHeight : expiryNew < 500000000) :
    curHeight < 500000000 ∧
    expiryOld < 500000000 ∧
    expiryNew < 500000000 ∧
    curHeight + exitDelta < expiryOld ∧
    expiryOld < expiryNew ∧
    ∀ sweepHeight : Nat, sweepHeight ≤ expiryOld →
      sweepHeight + exitDelta < expiryNew := by
  refine ⟨by omega, by omega, hHeight, by omega, by omega, ?_⟩
  intro sweepHeight hSw
  omega

end ArkPrivacy.Oafe.Adaptor
