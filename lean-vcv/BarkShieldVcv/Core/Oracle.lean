import VCVio.Foundations
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import ArkPrivacyLean.TranscriptFraming

/-!
  BarkShieldVcv.Core.Oracle
  =========================
  CALLA `Core/Oracle.lean` random-oracle wiring pattern inside the split `lean-vcv/`
  workspace (reusing `ArkPrivacyLean.TranscriptFraming` via `srcDir = "../lean"`).

  Key invariants:
  1. `roSpec X Y = unifSpec + (X →ₒ Y)` and `roImpl = OracleSpec.romImpl (X →ₒ Y)`
     (`unifFwdImpl + randomOracle`), NEVER applying `randomOracle` directly over `unifSpec`
     (which would erroneously cache coin flips!).
  2. `game_liftComp`: proves that simulating any lifted `ProbComp` computation through
     `roImpl` leaves the RO cache untouched and preserves its exact distribution (uncached coins).
  3. `framed_ro_domain_disjoint`: bridges `ArkPrivacyLean.TranscriptFraming.domain_inj`
     directly into `roSpec` queries so distinct Bark-Shield domain labels or XOF output lengths
     hit strictly disjoint random-oracle addresses.
-/

namespace BarkShieldVcv.Core

open OracleComp OracleSpec

/-- Standard ROM oracle specification: uncached uniform sampling `unifSpec` plus a
    lazy random oracle `X →ₒ Y`. -/
abbrev roSpec (X Y : Type) : OracleSpec (ℕ ⊕ X) :=
  unifSpec + (X →ₒ Y)

/-- Standard ROM handler: forwards `unifSpec` unchanged via `unifFwdImpl` and answers
    `X →ₒ Y` via lazy `randomOracle` caching. -/
abbrev roImpl (X Y : Type) [DecidableEq X] [SampleableType Y] :
    QueryImpl (roSpec X Y) (StateT (X →ₒ Y).QueryCache ProbComp) :=
  OracleSpec.romImpl (X →ₒ Y)

/-- **CALLA Uncached-Coin Sanity Lemma (`game_liftComp`):**
    Running a lifted `ProbComp` coin-flip computation inside `roImpl` leaves the
    random-oracle cache completely unchanged and returns the exact original distribution.
    This guarantees `unifSpec` coins are never accidentally cached by `randomOracle`. -/
theorem game_liftComp {X Y α : Type} [DecidableEq X] [SampleableType Y]
    (oa : ProbComp α) (cache : (X →ₒ Y).QueryCache) :
    (simulateQ (roImpl X Y) (oa : OracleComp (roSpec X Y) α)).run cache =
      (fun x => (x, cache)) <$> oa :=
  roSim.run_liftM (hashSpec := (X →ₒ Y)) (X →ₒ Y).randomOracle oa cache

/-- Framed Bark-Shield ROM query helper built from `ArkPrivacyLean.TranscriptFraming.query`. -/
def framedQuery (outLen : Nat) (label : String)
    (inputs : List ArkPrivacy.TranscriptFraming.Bytes) :
    ArkPrivacy.TranscriptFraming.Bytes :=
  ArkPrivacy.TranscriptFraming.query
    ArkPrivacy.TranscriptFraming.BARK_SHIELD_PROTOCOL_ID outLen label inputs

/-- **Framed ROM Domain & Output-Length Disjointness:**
    Distinct domain labels or distinct XOF output lengths always produce distinct ROM
    addresses in `roSpec ArkPrivacy.TranscriptFraming.Bytes Y`. -/
theorem framed_ro_domain_disjoint {l r : String} {w v : Nat}
    {xs ys : List ArkPrivacy.TranscriptFraming.Bytes}
    (hl : (ArkPrivacy.TranscriptFraming.textBytes l).size < 2 ^ 64)
    (hr : (ArkPrivacy.TranscriptFraming.textBytes r).size < 2 ^ 64)
    (hw : w < 2 ^ 64) (hv : v < 2 ^ 64)
    (hne : l ≠ r ∨ w ≠ v) :
    framedQuery w l xs ≠ framedQuery v r ys := by
  intro hEq
  have hDom := ArkPrivacy.TranscriptFraming.domain_inj hl hr hw hv hEq
  rcases hne with hL | hW
  · exact hL hDom.1
  · exact hW hDom.2

end BarkShieldVcv.Core
