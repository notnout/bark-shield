import VCVio.Foundations
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import BarkShieldVcv.Core.Oracle

/-!
  BarkShieldVcv.TwoRoleOracle
  ===========================
  `Roasbeef/libp521` `TwoRoleOracle.lean` pattern inside `bark-shield/lean-vcv`:

  Separates private signer/issuer random-oracle queries (`specPriv`) from public
  adversary random-oracle queries (`specPub`) running behind uncached private coins
  `unifSpec`. Because `ArkPrivacyLean.TranscriptFraming.domain_inj` partitions Bark-Shield's
  domain-separated tags (`BarkShield/P521Schnorr/Packed66/v2`, `BarkShield/CMZ14/HonestIssue/v3`,
  `BarkShield/WS-Ark/RoundParams/v5`, etc.) into disjoint subspaces, one shared lazy
  random oracle on the sum signature `specPriv + specPub` is **distributionally identical**
  to two independent lazy random oracles with separate caches!
-/

namespace BarkShieldVcv.TwoRoleOracle

open OracleComp OracleSpec

/-- **Two-Role Shared-vs-Split Random Oracle Equivalence:**
    For any computation `oa` making uncached coin flips (`unifSpec`), private-role
    queries (`specPriv`, e.g., signer/issuer nonce or tag subspace), and public-role
    queries (`specPub`, e.g., adversary challenge probes), running two independently
    cached lazy random oracles is identical (up to `QueryCache.addEquiv`) to running a
    single shared lazy random oracle on `specPriv + specPub`. -/
theorem two_role_split_eq_shared
    {ι₁ ι₂ : Type}
    {specPriv : OracleSpec.{0, 0} ι₁}
    {specPub : OracleSpec.{0, 0} ι₂}
    [DecidableEq ι₁] [DecidableEq ι₂]
    [∀ t : specPriv.Domain, SampleableType (specPriv.Range t)]
    [∀ t : specPub.Domain, SampleableType (specPub.Range t)]
    {α : Type}
    (oa : OracleComp (unifSpec + (specPriv + specPub)) α)
    (p : specPriv.QueryCache × specPub.QueryCache) :
    Prod.map id (QueryCache.addEquiv specPriv specPub) <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (specPriv.QueryCache × specPub.QueryCache) ProbComp) +
            QueryImpl.parallelStateT specPriv.randomOracle specPub.randomOracle) oa).run p =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (specPriv + specPub).QueryCache ProbComp) +
          (specPriv + specPub).randomOracle) oa).run (QueryCache.addEquiv specPriv specPub p) :=
  OracleComp.map_run_simulateQ_add_parallelStateT_randomOracle
    (QueryImpl.ofLift unifSpec ProbComp) oa p

/-- **Output Marginal Equality for Two-Role Split vs. Shared Random Oracles:**
    Discarding the final cache, the return-value distribution of `oa` under two
    independent role-separated random oracles equals its return-value distribution under
    one joint random oracle on `specPriv + specPub`. -/
theorem two_role_split_output_eq_shared
    {ι₁ ι₂ : Type}
    {specPriv : OracleSpec.{0, 0} ι₁}
    {specPub : OracleSpec.{0, 0} ι₂}
    [DecidableEq ι₁] [DecidableEq ι₂]
    [∀ t : specPriv.Domain, SampleableType (specPriv.Range t)]
    [∀ t : specPub.Domain, SampleableType (specPub.Range t)]
    {α : Type}
    (oa : OracleComp (unifSpec + (specPriv + specPub)) α)
    (p : specPriv.QueryCache × specPub.QueryCache) :
    Prod.fst <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (specPriv.QueryCache × specPub.QueryCache) ProbComp) +
            QueryImpl.parallelStateT specPriv.randomOracle specPub.randomOracle) oa).run p =
      Prod.fst <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (specPriv + specPub).QueryCache ProbComp) +
          (specPriv + specPub).randomOracle) oa).run (QueryCache.addEquiv specPriv specPub p) := by
  have h := congrArg (Prod.fst <$> ·) (two_role_split_eq_shared oa p)
  simpa [Functor.map_map, Function.comp_def, Prod.map] using h

end BarkShieldVcv.TwoRoleOracle
