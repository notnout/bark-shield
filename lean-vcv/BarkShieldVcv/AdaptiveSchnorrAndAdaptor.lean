import Mathlib.Algebra.Field.ZMod
import VCVio.Foundations
import VCVio.Schemes.Schnorr.Signature
import ArkPrivacyLean.Group
import ArkPrivacyLean.P521OrderPrimeCert
import ArkPrivacyLean.SecpOrderPrimeCert

/-!
  BarkShieldVcv.AdaptiveSchnorrAndAdaptor
  =======================================
  Upgrades Bark-Shield's idealized fixed-statement proofs in `lean/` with genuine
  **VCV-io adaptive ROM security reductions** (adopting `BlockstreamResearch/calla`'s
  `FS/` replay-forking bar and `Roasbeef/libp521`'s `AdaptorPair.lean` &
  `NormalizedSchnorr.lean` patterns):

  1. **Zero-Reproof Bridge from Pure-Lean `P521OrderPrimeCert` → Mathlib `Nat.Prime`:**
     Transfers `ArkPrivacy.P521Cert.p521_n_prime` directly into Mathlib's
     `Fact (Nat.Prime ArkPrivacy.P521_N)` so `ZMod ArkPrivacy.P521_N` is a `Field`!
  1. **Adaptive Pointcheval–Stern ROM EUF-CMA for Bark-Shield Schnorr:**
     Instantiates `VCVio.Schemes.Schnorr.signature_euf_cma` with adaptive signing queries
     `qS`, adaptive RO queries `qH`, managed RO programming, and replay forking — both
     generically and concretely on `ZMod ArkPrivacy.P521_N` (exact for packed66 full-point
     commitments, giving `β = 1 / |F|`) and `ZMod ArkPrivacy.SECP_N` (idealized full-point
     model; BIP-340 x-only parity on Bitcoin L1 uses `β = 2 / |F|`).
  2. **Single-Shot Adaptor Signature Witness Extraction & Zero-Loss DLog Reduction (`AdaptorPair`):**
     Proves in VCV-io's `ProbComp` game framework that any adversary completing a single
     verified full-point adaptor pre-signature `(R', s̃)` under static deterministic `chal`
     and uniform `$ᵗ F` (no pre-signing oracle) yields a concrete `DiffieHellman.DLogAdversary`
     winning `dlogExperiment g` with probability at least the adversary's completion probability.
-/

namespace BarkShieldVcv.AdaptiveSchnorrAndAdaptor

open MeasureTheory OracleComp OracleSpec DiffieHellman
open scoped ENNReal

/-! ### 1. Pure-Lean Primality Bridge (`ArkPrivacy.P521Cert.IsPrime` → `Nat.Prime`) -/

/-- Bridges pure-Lean `ArkPrivacy.P521Cert.IsPrime` directly to Mathlib's `Nat.Prime`. -/
theorem natPrime_of_cert {p : Nat} (hp : ArkPrivacy.P521Cert.IsPrime p) : Nat.Prime p := by
  rw [Nat.prime_def_lt']
  refine ⟨hp.1, fun m hm2 hmlt hdvd => ?_⟩
  rcases hp.2 m hdvd with h1 | hEq
  · omega
  · omega

/-- Unconditional Mathlib `Fact (Nat.Prime ArkPrivacy.P521_N)` discharged directly from
    our 63-node pure-Lean Pratt/Lucas certificate (`srcDir = "../lean"`). -/
instance fact_prime_p521_n : Fact (Nat.Prime ArkPrivacy.P521_N) :=
  ⟨natPrime_of_cert ArkPrivacy.P521Cert.p521_n_prime⟩

/-- Unconditional Mathlib `Fact (Nat.Prime ArkPrivacy.SECP_N)` discharged directly from
    our 13-node pure-Lean Pratt/Lucas certificate (`srcDir = "../lean"`). -/
instance fact_prime_secp_n : Fact (Nat.Prime ArkPrivacy.SECP_N) :=
  ⟨natPrime_of_cert ArkPrivacy.SecpCert.secp_n_prime⟩

/-- Noncomputable uniform sampler for `ZMod n` (`n ≠ 0`) that avoids reducing large moduli `n`
    during typeclass synthesis. -/
noncomputable instance instSampleableTypeZMod (n : ℕ) [NeZero n] : SampleableType (ZMod n) :=
  SampleableType.ofFintype (ZMod n)

/-! ### 2. Full Adaptive ROM Pointcheval–Stern EUF-CMA for Bark-Shield Schnorr -/

/-- **Adaptive ROM EUF-CMA for Bark-Shield Schnorr (Generic Prime-Order Group):**
    For ANY prime-order group `(F, G, g)` and ANY adaptive EUF-CMA adversary making at most
    `qS` signing queries and `qH` random-oracle queries, EUF-CMA forgery reduces to
    `DiffieHellman.dlogExperiment g` via managed RO programming and replay forking, with
    tight injective-commitment collision loss `qS * (qS + qH) / |F|` (packed66 full-point
    commitments halve x-only's `2 * qS * (qS + qH) / |F|` term). -/
theorem barkShield_schnorr_adaptive_euf_cma
    {F G : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G] [SampleableType G]
    (g : G) (hg : Function.Bijective (· • g : F → G))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (Schnorr.signature F G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := F)
      (S' := G × F) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := F) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← dlogExperiment g (Schnorr.dlogReduction F G g M adv qH)}[x = true] :=
  Schnorr.signature_euf_cma F G g hg M adv qS qH hQ

/-- **Concrete NIST P-521 Adaptive ROM EUF-CMA (`ZMod ArkPrivacy.P521_N`):**
    Instantiates `barkShield_schnorr_adaptive_euf_cma` over the concrete 521-bit prime field
    `ZMod ArkPrivacy.P521_N` using `fact_prime_p521_n` (discharged by the 63-node pure-Lean cert!). -/
theorem p521_schnorr_adaptive_euf_cma
    {G : Type} [AddCommGroup G] [Module (ZMod ArkPrivacy.P521_N) G]
    [DecidableEq G] [SampleableType G]
    (g : G) (hg : Function.Bijective (· • g : ZMod ArkPrivacy.P521_N → G))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (Schnorr.signature (ZMod ArkPrivacy.P521_N) G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G)
      (Chal := ZMod ArkPrivacy.P521_N) (S' := G × ZMod ArkPrivacy.P521_N)
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := G) (Chal := ZMod ArkPrivacy.P521_N) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((Fintype.card (ZMod ArkPrivacy.P521_N) : ℝ≥0∞)⁻¹))
    let red := Schnorr.dlogReduction (ZMod ArkPrivacy.P521_N) G g M adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod ArkPrivacy.P521_N)) ≤
      Pr{let x ← dlogExperiment g red}[x = true] :=
  barkShield_schnorr_adaptive_euf_cma g hg M adv qS qH hQ

/-- **Concrete Bitcoin `secp256k1` Full-Point Adaptive ROM EUF-CMA (`ZMod ArkPrivacy.SECP_N`):**
    Instantiates `barkShield_schnorr_adaptive_euf_cma` over `ZMod ArkPrivacy.SECP_N` using
    `fact_prime_secp_n` (discharged by the 13-node pure-Lean cert). Note: uses full-point
    commitments (`β = 1/|F|`), abstracting BIP-340 x-only parity (`β = 2/|F|`) on L1. -/
theorem secp256k1_schnorr_adaptive_euf_cma
    {G : Type} [AddCommGroup G] [Module (ZMod ArkPrivacy.SECP_N) G]
    [DecidableEq G] [SampleableType G]
    (g : G) (hg : Function.Bijective (· • g : ZMod ArkPrivacy.SECP_N → G))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (Schnorr.signature (ZMod ArkPrivacy.SECP_N) G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G)
      (Chal := ZMod ArkPrivacy.SECP_N) (S' := G × ZMod ArkPrivacy.SECP_N)
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := G) (Chal := ZMod ArkPrivacy.SECP_N) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((Fintype.card (ZMod ArkPrivacy.SECP_N) : ℝ≥0∞)⁻¹))
    let red := Schnorr.dlogReduction (ZMod ArkPrivacy.SECP_N) G g M adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod ArkPrivacy.SECP_N)) ≤
      Pr{let x ← dlogExperiment g red}[x = true] :=
  barkShield_schnorr_adaptive_euf_cma g hg M adv qS qH hQ

/-! ### 3. VCV-io Adaptor Signature Witness Extraction & Zero-Loss DLog Reduction (`AdaptorPair`) -/

section AdaptorSecurity

variable {F G : Type} [Field F] [DecidableEq F] [SampleableType F]
variable [AddCommGroup G] [Module F G] [DecidableEq G]

omit [DecidableEq F] [SampleableType F] [DecidableEq G] in
/-- Algebraic adaptor witness extraction: given a verified pre-signature `sTilde • g = R' + e • pk`
    and a valid completed signature `s • g = (R' + T) + e • pk`, `s - sTilde` is the exact
    discrete logarithm of `T` (`(s - sTilde) • g = T`). -/
theorem adaptor_extract_exact (g pk R' T : G) (e sTilde s : F)
    (hPre : sTilde • g = R' + e • pk)
    (hComp : s • g = (R' + T) + e • pk) :
    (s - sTilde) • g = T := by
  rw [sub_smul, hComp, hPre]
  abel

/-- An adaptor completion adversary receives `(g, T, pk, R', e, sTilde)` for a freshly
    sampled valid pre-signature under adaptor point `T` and tries to output a valid
    completed signature scalar `s` satisfying `s • g = (R' + T) + e • pk`. -/
abbrev AdaptorCompleteAdversary (F G : Type) := G → G → G → G → F → F → ProbComp F

/-- Game modeling an adversary trying to complete an adaptor pre-signature without knowing `t`. -/
def adaptorCompleteExperiment (g : G) (chal : G → G → F)
    (adv : AdaptorCompleteAdversary F G) : ProbComp Bool := do
  let t ← $ᵗ F
  let d ← $ᵗ F
  let k ← $ᵗ F
  let T := t • g
  let pk := d • g
  let R' := k • g
  let e := chal (R' + T) pk
  let sTilde := k + e * d
  let s ← adv g T pk R' e sTilde
  return decide (s • g = (R' + T) + e • pk)

/-- Explicit VCV-io DLog reduction from an adaptor completion adversary (`libp521/AdaptorPair`). -/
def adaptorToDLogReduction (chal : G → G → F)
    (adv : AdaptorCompleteAdversary F G) : DLogAdversary F G := fun g T => do
  let d ← $ᵗ F
  let k ← $ᵗ F
  let pk := d • g
  let R' := k • g
  let e := chal (R' + T) pk
  let sTilde := k + e * d
  let s ← adv g T pk R' e sTilde
  return (s - sTilde)

/-- **Zero-Loss VCV-io Reduction: Adaptor Pre-Signature Completion ≤ DLog (`AdaptorPair`):**
    Any adversary completing a parity-free packed adaptor pre-signature without knowing `t`
    solves `DiffieHellman.dlogExperiment g` with AT LEAST the same probability! -/
theorem adaptor_complete_le_dlog (g : G) (hg : Function.Injective (· • g : F → G))
    (chal : G → G → F) (adv : AdaptorCompleteAdversary F G) :
    Pr{let b ← adaptorCompleteExperiment g chal adv}[b = true] ≤
      Pr{let b ← dlogExperiment g (adaptorToDLogReduction chal adv)}[b = true] := by
  let base : ProbComp (F × F × F × F) := do
    let t ← $ᵗ F
    let d ← $ᵗ F
    let k ← $ᵗ F
    let s ← adv g (t • g) (d • g) (k • g) (chal (k • g + t • g) (d • g))
      (k + chal (k • g + t • g) (d • g) * d)
    return (t, d, k, s)
  have hAd :
      adaptorCompleteExperiment g chal adv =
        (fun z : F × F × F × F =>
          decide (z.2.2.2 • g = (z.2.2.1 • g + z.1 • g) +
            chal (z.2.2.1 • g + z.1 • g) (z.2.1 • g) • (z.2.1 • g))) <$> base := by
    simp [adaptorCompleteExperiment, base, map_eq_bind_pure_comp]
  have hDl :
      dlogExperiment g (adaptorToDLogReduction chal adv) =
        (fun z : F × F × F × F =>
          decide (z.2.2.2 - (z.2.2.1 + chal (z.2.2.1 • g + z.1 • g) (z.2.1 • g) * z.2.1) = z.1)) <$> base := by
    simp [dlogExperiment, adaptorToDLogReduction, base, map_eq_bind_pure_comp]
  rw [hAd, hDl, prEvent_map, prEvent_map]
  refine prEvent_mono base _ _ ?_
  rintro ⟨t, d, k, s⟩ hWin
  simp only [decide_eq_true_eq] at hWin ⊢
  apply hg
  have hPre : (k + chal (k • g + t • g) (d • g) * d) • g =
      k • g + chal (k • g + t • g) (d • g) • (d • g) := by
    rw [add_smul, mul_smul]
  exact adaptor_extract_exact g (d • g) (k • g) (t • g)
    (chal (k • g + t • g) (d • g)) (k + chal (k • g + t • g) (d • g) * d) s hPre hWin

end AdaptorSecurity

end BarkShieldVcv.AdaptiveSchnorrAndAdaptor
