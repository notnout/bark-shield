import ArkPrivacyLean.AxiomAudit
import BarkShieldVcv.Core.Oracle
import BarkShieldVcv.TwoRoleOracle
import BarkShieldVcv.AdaptiveSchnorrAndAdaptor
import BarkShieldVcv.PedersenAndBulletproofBridge

/-!
  BarkShieldVcv.Audit
  ===================
  Compile-time `run_cmd` axiom gate + `#print axioms` audit for the split `lean-vcv/`
  VCV-io security workspace. Reuses `ArkPrivacyLean.AxiomAudit` directly via
  `srcDir = "../lean"` so `lake build` fails immediately on any `sorryAx`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axiom.
-/

#print axioms BarkShieldVcv.Core.game_liftComp
#print axioms BarkShieldVcv.Core.framed_ro_domain_disjoint
#print axioms BarkShieldVcv.TwoRoleOracle.two_role_split_eq_shared
#print axioms BarkShieldVcv.TwoRoleOracle.two_role_split_output_eq_shared
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.natPrime_of_cert
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.fact_prime_p521_n
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.barkShield_schnorr_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.p521_schnorr_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_extract_exact
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_complete_le_dlog
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.vector_pedersen_perfect_hiding
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.bp51_vector_pedersen_binding_le_dlog
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.aggbp51_m4_vector_pedersen_binding_le_dlog
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.aggbp51_m4_vector_pedersen_ggm_bound
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.barkShield_sigma_adaptive_fs_bound

open Lean Elab Command in
run_cmd ArkPrivacy.AxiomAudit.assertStandardAxioms [
  ``BarkShieldVcv.Core.game_liftComp,
  ``BarkShieldVcv.Core.framed_ro_domain_disjoint,
  ``BarkShieldVcv.TwoRoleOracle.two_role_split_eq_shared,
  ``BarkShieldVcv.TwoRoleOracle.two_role_split_output_eq_shared,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.natPrime_of_cert,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.fact_prime_p521_n,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.barkShield_schnorr_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.p521_schnorr_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_extract_exact,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_complete_le_dlog,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.vector_pedersen_perfect_hiding,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.bp51_vector_pedersen_binding_le_dlog,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.aggbp51_m4_vector_pedersen_binding_le_dlog,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.aggbp51_m4_vector_pedersen_ggm_bound,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.barkShield_sigma_adaptive_fs_bound
]
