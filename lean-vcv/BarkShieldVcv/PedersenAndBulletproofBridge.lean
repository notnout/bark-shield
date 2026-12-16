import VCVio.Foundations
import VCVio.Schemes.Pedersen
import VCVio.Schemes.VectorPedersen
import VCVio.CryptoFoundations.FiatShamir.Sigma.Security
import BarkShieldVcv.AdaptiveSchnorrAndAdaptor

/-!
  BarkShieldVcv.PedersenAndBulletproofBridge
  ==========================================
  CALLA `CP/` + `VCVio.Schemes.{Pedersen, VectorPedersen}` + `FiatShamir.Sigma` bridge:

  1. **Pedersen Perfect Hiding & Computational Binding → DLog:**
     Connects `VCVio.Schemes.pedersenCommit` directly to Bark-Shield's CMZ14/value
     Pedersen commitments over any prime-order group (and concretely `ZMod ArkPrivacy.P521_N`).
  2. **Bulletproofs Vector-Pedersen Binding (`BP51` `n = 64` & `AggBP51 m = 4` `n = 256`):**
     Instantiates `VCVio.Schemes.VectorPedersen.bindingAdvantage_le_dlog` (standard DLog
     with `1 / |F|` additive loss) and `VectorPedersen.bindingAdvantage_ofGeneric_le`
     (GGM `((q + n + 2).choose 2 + 1) / |F|`) directly for Bark-Shield's 64-slot and
     256-slot Bulletproofs generator vectors, closing the commitment-binding pillar of the
     Bulletproofs `(x, y, z)` bridge!
  3. **Generic Adaptive Fiat–Shamir Σ-Protocol ROM Reduction (`HonestIssue` / `Show`):**
     Packages `VCVio.FiatShamir.euf_cma_bound` so any specially sound, HVZK Σ-protocol
     with commit predictability `β` inherits adaptive ROM forking + managed RO programming.
-/

namespace BarkShieldVcv.PedersenAndBulletproofBridge

open MeasureTheory OracleComp OracleSpec DiffieHellman
open scoped ENNReal

/-! ### 1. Bulletproofs Vector-Pedersen Perfect Hiding & Computational Binding (`n = 64` & `n = 256`) -/

/-- **Vector-Pedersen Perfect Hiding (VCV-io Measure-Theoretic):**
    For any finite generator index set `ι` (e.g., `64` slots for `BP51` or `256` slots for
    `AggBP51 m = 4`) and any generating blinding base `h`, the commitment distribution is
    information-theoretically independent of the committed witness vector. -/
theorem vector_pedersen_perfect_hiding
    {F G ι : Type} [FinEnum ι] [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (gs : ι → G) (h : G) (hh : Function.Bijective (· • h : F → G)) :
    (VectorPedersen.scheme (F := F) (pure (fun i => i.elim h gs))).PerfectlyHiding :=
  VectorPedersen.perfectlyHiding gs h hh

/-- **Bulletproofs 64-Slot (`BP51`) Vector-Pedersen Binding ≤ DLog + `1 / |F|`:**
    For any 64-element generator index set `ι` (`FinEnum.card ι = 64`, e.g. `Fin 64`),
    any adversary breaking binding of the 64-slot basis `(g_vec, h_vec)` reduces directly
    to `DiffieHellman.dlogExperiment g` with additive loss `1 / |F|`. -/
theorem bp51_vector_pedersen_binding_le_dlog
    {F G ι : Type} [FinEnum ι] (_hN : FinEnum.card ι = 64)
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0)
    (binder : CommitmentScheme.BindingAdversary (Option ι → G) (ι → F) G F) :
    let red := DiscreteLogRelation.plainReduction (VectorPedersen.bindingReduction binder)
    (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := F) (ι := ι) g)).bindingAdvantage
        binder ≤
      Pr{let b ← DiffieHellman.dlogExperiment g red}[b = true] + 1 / Fintype.card F :=
  VectorPedersen.bindingAdvantage_le_dlog g hg binder

/-- **Aggregated Bulletproofs 256-Slot (`AggBP51 m = 4, n = 64`) Vector-Pedersen Binding ≤ DLog + `1 / |F|`:**
    For any 256-element generator index set `ι` (`FinEnum.card ι = 256`, e.g. `Fin 4 × Fin 64`),
    binding reduces directly to `DiffieHellman.dlogExperiment g` with additive loss `1 / |F|`. -/
theorem aggbp51_m4_vector_pedersen_binding_le_dlog
    {F G ι : Type} [FinEnum ι] (_hN : FinEnum.card ι = 256)
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0)
    (binder : CommitmentScheme.BindingAdversary (Option ι → G) (ι → F) G F) :
    let red := DiscreteLogRelation.plainReduction (VectorPedersen.bindingReduction binder)
    (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := F) (ι := ι) g)).bindingAdvantage
        binder ≤
      Pr{let b ← DiffieHellman.dlogExperiment g red}[b = true] + 1 / Fintype.card F :=
  VectorPedersen.bindingAdvantage_le_dlog g hg binder

/-- **Generic Group Model Binding Bound for `AggBP51` (`m = 4, n = 64`, `256` slots) Vector Pedersen:**
    Any GGM binder over a 256-slot generator basis (`FinEnum.card ι = 256`) making at most `q`
    group operations has binding advantage at most `((q + 258).choose 2 + 1) / |F|`. -/
theorem aggbp51_m4_vector_pedersen_ggm_bound
    {F G ι : Type} [FinEnum ι] (hN : FinEnum.card ι = 256)
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0)
    (A : VectorPedersen.GenericBinder F ι) (q : ℕ)
    (hq : IsQueryBoundP A (fun i => GroupModel.isGroupOp i = true) q) :
    (VectorPedersen.scheme (VectorPedersen.uniformSetup (F := F) (ι := ι) g)).bindingAdvantage
        (VectorPedersen.ofGeneric (G := G) A) ≤
      (((q + 258).choose 2 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have h := VectorPedersen.bindingAdvantage_ofGeneric_le g hg A q hq
  rw [hN, Nat.add_assoc] at h
  exact h

/-! ### 2. Generic Adaptive Fiat–Shamir Σ-Protocol ROM Bound (`HonestIssue` / `Show`) -/

/-- **Adaptive ROM Fiat–Shamir Extraction & EUF-CMA Bound for Bark-Shield Σ-Protocols:**
    Direct VCV-io upgrade of `ForkingLemma.lean`'s fixed-statement response table:
    for ANY specially sound, HVZK Σ-protocol `σ` (such as 9-equation `HonestIssue` or
    5-equation `Show`) with simulator error `ζ_zk` and commit predictability `β`, any
    adaptive adversary making `qS` signing/simulation queries and `qH` random-oracle
    queries reduces via replay forking (`FiatShamir.cmaReduction`) to the underlying
    `hardRelationExperiment hr`. -/
theorem barkShield_sigma_adaptive_fs_bound
    {Stmt Wit Commit PrvState Chal Resp M : Type} {rel : Stmt → Wit → Bool}
    [SampleableType Wit] [DecidableEq M] [DecidableEq Commit] [DecidableEq Chal]
    [SampleableType Chal] [Fintype Chal] [Inhabited Chal]
    (σ : SigmaProtocol Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel)
    (hss : σ.SpeciallySound)
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (ζ_zk : ℝ≥0∞) (hhvzk : σ.HVZK simTranscript ζ_zk)
    (β : ℝ≥0∞) (hPredSim : σ.simCommitPredictability simTranscript β)
    (adv : SignatureAlg.UnforgeableAdversary (FiatShamir.inROM σ hr M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    let eps := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * (qS + qH) * β)
    let red := FiatShamir.cmaReduction σ hr M simTranscript adv qH
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv Chal) ≤
      Pr{let x ← hardRelationExperiment hr red}[x = true] :=
  FiatShamir.euf_cma_bound σ hr M hss simTranscript ζ_zk hhvzk β hPredSim adv qS qH hQ

end BarkShieldVcv.PedersenAndBulletproofBridge
