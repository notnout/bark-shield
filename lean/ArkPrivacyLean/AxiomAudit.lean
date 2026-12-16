import Lean

/-!
  ArkPrivacyLean.AxiomAudit
  =========================
  Compile-time metaprogramming axiom gate ported from `Toolkit.AxiomAudit`
  (`Roasbeef/libp521` + `BlockstreamResearch/calla` pattern).

  Unlike `#print axioms` alone (which succeeds during `lake build` and relies on an
  external log parser), `assertStandardAxioms` / `assertConstructiveAxioms` run inside
  `run_cmd` during elaboration and immediately fail `lake build` if any audited
  declaration transitively depends on `sorryAx`, `Lean.ofReduceBool` (`native_decide`),
  `Lean.trustCompiler`, or any custom project axiom.
-/

namespace ArkPrivacy.AxiomAudit

open Lean Elab Command

/-- Standard Lean 4 foundational axioms permitted for classical cryptographic proofs. -/
def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Constructive axioms (no `Classical.choice`) for computable / kernel-verified cores. -/
def constructiveAxioms : List Name :=
  [``propext, ``Quot.sound]

/-- Fail elaboration (`lake build`) if any declaration in `names` depends on an axiom outside `allowed`. -/
def assertAxiomsIn (allowed : List Name) (names : List Name) : CommandElabM Unit := do
  if names.isEmpty then
    throwError "AxiomAudit: empty declaration list"
  for name in names do
    let env ← getEnv
    unless env.contains name do
      throwError "AxiomAudit: unknown declaration `{name}`"
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "AxiomAudit: `{name}` depends on forbidden axioms: {extra.toList}"

/-- Enforce standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). -/
def assertStandardAxioms (names : List Name) : CommandElabM Unit :=
  assertAxiomsIn standardAxioms names

/-- Enforce constructive axioms only (`propext`, `Quot.sound` — also bans `Classical.choice`). -/
def assertConstructiveAxioms (names : List Name) : CommandElabM Unit :=
  assertAxiomsIn constructiveAxioms names

end ArkPrivacy.AxiomAudit
