import ArkPrivacyLean.AxiomAudit
import BarkShieldVcv.Core.Oracle
import BarkShieldVcv.TwoRoleOracle
import BarkShieldVcv.AdaptiveSchnorrAndAdaptor
import BarkShieldVcv.PedersenAndBulletproofBridge
import BarkShieldVcv.AdaptiveSigmaProtocols
import BarkShieldVcv.BulletproofMiddleFork
import BarkShieldVcv.AdaptiveKvacAgmRom
import BarkShieldVcv.MuSig2ConcurrentSecurity
import BarkShieldVcv.AdaptiveStealthGapDh
import BarkShieldVcv.WhirMdsMaskFoundation

/-!
  BarkShieldVcv.Audit
  ===================
  Compile-time `run_cmd` axiom gate + `#print axioms` audit for the split `lean-vcv/`
  VCV-io security workspace (92 audited declarations across 10 proof modules).
  Reuses `ArkPrivacyLean.AxiomAudit` directly via `srcDir = "../lean"` so `lake build`
  fails immediately on any `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axiom.
-/

-- 1. Core/Oracle (2)
#print axioms BarkShieldVcv.Core.game_liftComp
#print axioms BarkShieldVcv.Core.framed_ro_domain_disjoint
-- 2. TwoRoleOracle (2)
#print axioms BarkShieldVcv.TwoRoleOracle.two_role_split_eq_shared
#print axioms BarkShieldVcv.TwoRoleOracle.two_role_split_output_eq_shared
-- 3. AdaptiveSchnorrAndAdaptor (8)
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.natPrime_of_cert
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.fact_prime_p521_n
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.fact_prime_secp_n
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.barkShield_schnorr_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.p521_schnorr_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.secp256k1_schnorr_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_extract_exact
#print axioms BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_complete_le_dlog
-- 4. PedersenAndBulletproofBridge (5)
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.vector_pedersen_perfect_hiding
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.bp51_vector_pedersen_binding_le_dlog
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.aggbp51_m4_vector_pedersen_binding_le_dlog
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.aggbp51_m4_vector_pedersen_ggm_bound
#print axioms BarkShieldVcv.PedersenAndBulletproofBridge.barkShield_sigma_adaptive_fs_bound
-- 5. AdaptiveSigmaProtocols (17)
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_complete
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_speciallySound
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_hvzk
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_simCommitPredictability
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_knowledge_extraction
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.blindReq_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.honestIssue_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.showDirectLocked_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.showDirectUnlocked_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.showHidden_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.ct1PedBind_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.reissueBalance_adaptive_euf_cma
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.secp256k1_showHidden_knowledge_extraction
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.p521_showHidden_knowledge_extraction
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.secp256k1_honestIssue_knowledge_extraction
#print axioms BarkShieldVcv.AdaptiveSigmaProtocols.p521_honestIssue_knowledge_extraction
-- 6. BulletproofMiddleFork (19)
#print axioms BarkShieldVcv.BulletproofMiddleFork.deg2_poly_zero_of_three_roots
#print axioms BarkShieldVcv.BulletproofMiddleFork.poly_coeffs_zero_of_distinct_roots
#print axioms BarkShieldVcv.BulletproofMiddleFork.eight_distinct_has_four_nonzero_distinct_squares
#print axioms BarkShieldVcv.BulletproofMiddleFork.bp_x_fork_to_constant_term
#print axioms BarkShieldVcv.BulletproofMiddleFork.bp_z_fork_extract
#print axioms BarkShieldVcv.BulletproofMiddleFork.bp_agg4_z_fork_extract
#print axioms BarkShieldVcv.BulletproofMiddleFork.bp_y_fork_extract_boolean
#print axioms BarkShieldVcv.BulletproofMiddleFork.evalBits51_lt_pow51
#print axioms BarkShieldVcv.BulletproofMiddleFork.bp51_middle_fork_range_bound
#print axioms BarkShieldVcv.BulletproofMiddleFork.aggbp51_m4_middle_fork_range_bound
#print axioms BarkShieldVcv.BulletproofMiddleFork.thresholdError_le_sum
#print axioms BarkShieldVcv.BulletproofMiddleFork.bp51_rewinding_knowledge_error_le
#print axioms BarkShieldVcv.BulletproofMiddleFork.aggbp51_m4_rewinding_knowledge_error_le
#print axioms BarkShieldVcv.BulletproofMiddleFork.secp256k1_bp51_rewinding_knowledge_error_le
#print axioms BarkShieldVcv.BulletproofMiddleFork.p521_bp51_rewinding_knowledge_error_le
#print axioms BarkShieldVcv.BulletproofMiddleFork.secp256k1_aggbp51_m4_rewinding_knowledge_error_le
#print axioms BarkShieldVcv.BulletproofMiddleFork.p521_aggbp51_m4_rewinding_knowledge_error_le
#print axioms BarkShieldVcv.BulletproofMiddleFork.bp51_full_xyz_fork_range_bound
#print axioms BarkShieldVcv.BulletproofMiddleFork.aggbp51_m4_full_xyz_fork_range_bound
-- 7. AdaptiveKvacAgmRom (9)
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.haKvacInitList_length
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.haKvacInitTbl_degreeLE
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.runGen_tableInSpan
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.haKvac_fresh_forgery_poly_nonzero
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.haKvac_static_ggm_unforgeability_bound
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.cmz14_unlocked_static_ggm_unforgeability_bound
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.secp256k1_haKvac_static_ggm_unforgeability_bound
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.p521_haKvac_static_ggm_unforgeability_bound
#print axioms BarkShieldVcv.AdaptiveKvacAgmRom.haKvac_show_presentation_extraction_bound
-- 8. MuSig2ConcurrentSecurity (12)
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_tweaked_adaptor_complete
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_tweaked_adaptor_extract
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_tweaked_adaptor_complete_le_dlog
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_rogue_key_collapse_prob
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_bip327_second_distinct_collapse_prob
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_rogue_key_sum_bound
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_forked_linear_dlog_algebra
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.secp256k1_musig2_tweaked_adaptor_complete_le_dlog
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.p521_musig2_tweaked_adaptor_complete_le_dlog
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_aggregated_fs_extraction_bound
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.secp256k1_musig2_aggregated_fs_extraction_bound
#print axioms BarkShieldVcv.MuSig2ConcurrentSecurity.p521_musig2_aggregated_fs_extraction_bound
-- 9. AdaptiveStealthGapDh (13)
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.measureETVDist_unif_vs_nonzero_le
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.stealth_nonzero_sample_adv_le
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.stealth_nonzero_k_samples_tvd_le
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.evalDist_simulateQ_idealStealthRO_eq
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_ideal_zero_adv
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_real_sub_ideal_le_bad
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.evalDist_twoAddr_symm
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_rom_le_gapdh
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_rom_le_cdh
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.stealthToGapDhRed_ddhQueryBound
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_nonzero_rust_bridge
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.secp256k1_stealthTwoAddr_nonzero_le_gapdh
#print axioms BarkShieldVcv.AdaptiveStealthGapDh.p521_stealthTwoAddr_nonzero_le_gapdh
-- 10. WhirMdsMaskFoundation (5)
#print axioms BarkShieldVcv.WhirMdsMaskFoundation.vandermonde_mds_det_ne_zero
#print axioms BarkShieldVcv.WhirMdsMaskFoundation.vandermonde_mds_mulVec_bijective
#print axioms BarkShieldVcv.WhirMdsMaskFoundation.whir_mds_mask_unconditional_hvzk
#print axioms BarkShieldVcv.WhirMdsMaskFoundation.instFactPrimeKoalaP
#print axioms BarkShieldVcv.WhirMdsMaskFoundation.koala_whir_mds_mask_unconditional_hvzk

open Lean Elab Command in
run_cmd ArkPrivacy.AxiomAudit.assertStandardAxioms [
  -- 1. Core/Oracle (2)
  ``BarkShieldVcv.Core.game_liftComp,
  ``BarkShieldVcv.Core.framed_ro_domain_disjoint,
  -- 2. TwoRoleOracle (2)
  ``BarkShieldVcv.TwoRoleOracle.two_role_split_eq_shared,
  ``BarkShieldVcv.TwoRoleOracle.two_role_split_output_eq_shared,
  -- 3. AdaptiveSchnorrAndAdaptor (8)
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.natPrime_of_cert,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.fact_prime_p521_n,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.fact_prime_secp_n,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.barkShield_schnorr_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.p521_schnorr_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.secp256k1_schnorr_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_extract_exact,
  ``BarkShieldVcv.AdaptiveSchnorrAndAdaptor.adaptor_complete_le_dlog,
  -- 4. PedersenAndBulletproofBridge (5)
  ``BarkShieldVcv.PedersenAndBulletproofBridge.vector_pedersen_perfect_hiding,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.bp51_vector_pedersen_binding_le_dlog,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.aggbp51_m4_vector_pedersen_binding_le_dlog,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.aggbp51_m4_vector_pedersen_ggm_bound,
  ``BarkShieldVcv.PedersenAndBulletproofBridge.barkShield_sigma_adaptive_fs_bound,
  -- 5. AdaptiveSigmaProtocols (17)
  ``BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_complete,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_speciallySound,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_hvzk,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_simCommitPredictability,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_knowledge_extraction,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.linearEqSigma_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.blindReq_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.honestIssue_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.showDirectLocked_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.showDirectUnlocked_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.showHidden_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.ct1PedBind_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.reissueBalance_adaptive_euf_cma,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.secp256k1_showHidden_knowledge_extraction,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.p521_showHidden_knowledge_extraction,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.secp256k1_honestIssue_knowledge_extraction,
  ``BarkShieldVcv.AdaptiveSigmaProtocols.p521_honestIssue_knowledge_extraction,
  -- 6. BulletproofMiddleFork (19)
  ``BarkShieldVcv.BulletproofMiddleFork.deg2_poly_zero_of_three_roots,
  ``BarkShieldVcv.BulletproofMiddleFork.poly_coeffs_zero_of_distinct_roots,
  ``BarkShieldVcv.BulletproofMiddleFork.eight_distinct_has_four_nonzero_distinct_squares,
  ``BarkShieldVcv.BulletproofMiddleFork.bp_x_fork_to_constant_term,
  ``BarkShieldVcv.BulletproofMiddleFork.bp_z_fork_extract,
  ``BarkShieldVcv.BulletproofMiddleFork.bp_agg4_z_fork_extract,
  ``BarkShieldVcv.BulletproofMiddleFork.bp_y_fork_extract_boolean,
  ``BarkShieldVcv.BulletproofMiddleFork.evalBits51_lt_pow51,
  ``BarkShieldVcv.BulletproofMiddleFork.bp51_middle_fork_range_bound,
  ``BarkShieldVcv.BulletproofMiddleFork.aggbp51_m4_middle_fork_range_bound,
  ``BarkShieldVcv.BulletproofMiddleFork.thresholdError_le_sum,
  ``BarkShieldVcv.BulletproofMiddleFork.bp51_rewinding_knowledge_error_le,
  ``BarkShieldVcv.BulletproofMiddleFork.aggbp51_m4_rewinding_knowledge_error_le,
  ``BarkShieldVcv.BulletproofMiddleFork.secp256k1_bp51_rewinding_knowledge_error_le,
  ``BarkShieldVcv.BulletproofMiddleFork.p521_bp51_rewinding_knowledge_error_le,
  ``BarkShieldVcv.BulletproofMiddleFork.secp256k1_aggbp51_m4_rewinding_knowledge_error_le,
  ``BarkShieldVcv.BulletproofMiddleFork.p521_aggbp51_m4_rewinding_knowledge_error_le,
  ``BarkShieldVcv.BulletproofMiddleFork.bp51_full_xyz_fork_range_bound,
  ``BarkShieldVcv.BulletproofMiddleFork.aggbp51_m4_full_xyz_fork_range_bound,
  -- 7. AdaptiveKvacAgmRom (9)
  ``BarkShieldVcv.AdaptiveKvacAgmRom.haKvacInitList_length,
  ``BarkShieldVcv.AdaptiveKvacAgmRom.haKvacInitTbl_degreeLE,
  ``BarkShieldVcv.AdaptiveKvacAgmRom.runGen_tableInSpan,
  ``BarkShieldVcv.AdaptiveKvacAgmRom.haKvac_fresh_forgery_poly_nonzero,
  ``BarkShieldVcv.AdaptiveKvacAgmRom.haKvac_static_ggm_unforgeability_bound,
  ``BarkShieldVcv.AdaptiveKvacAgmRom.cmz14_unlocked_static_ggm_unforgeability_bound,
  ``BarkShieldVcv.AdaptiveKvacAgmRom.secp256k1_haKvac_static_ggm_unforgeability_bound,
  ``BarkShieldVcv.AdaptiveKvacAgmRom.p521_haKvac_static_ggm_unforgeability_bound,
  ``BarkShieldVcv.AdaptiveKvacAgmRom.haKvac_show_presentation_extraction_bound,
  -- 8. MuSig2ConcurrentSecurity (12)
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_tweaked_adaptor_complete,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_tweaked_adaptor_extract,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_tweaked_adaptor_complete_le_dlog,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_rogue_key_collapse_prob,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_bip327_second_distinct_collapse_prob,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_rogue_key_sum_bound,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_forked_linear_dlog_algebra,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.secp256k1_musig2_tweaked_adaptor_complete_le_dlog,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.p521_musig2_tweaked_adaptor_complete_le_dlog,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.musig2_aggregated_fs_extraction_bound,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.secp256k1_musig2_aggregated_fs_extraction_bound,
  ``BarkShieldVcv.MuSig2ConcurrentSecurity.p521_musig2_aggregated_fs_extraction_bound,
  -- 9. AdaptiveStealthGapDh (13)
  ``BarkShieldVcv.AdaptiveStealthGapDh.measureETVDist_unif_vs_nonzero_le,
  ``BarkShieldVcv.AdaptiveStealthGapDh.stealth_nonzero_sample_adv_le,
  ``BarkShieldVcv.AdaptiveStealthGapDh.stealth_nonzero_k_samples_tvd_le,
  ``BarkShieldVcv.AdaptiveStealthGapDh.evalDist_simulateQ_idealStealthRO_eq,
  ``BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_ideal_zero_adv,
  ``BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_real_sub_ideal_le_bad,
  ``BarkShieldVcv.AdaptiveStealthGapDh.evalDist_twoAddr_symm,
  ``BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_rom_le_gapdh,
  ``BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_rom_le_cdh,
  ``BarkShieldVcv.AdaptiveStealthGapDh.stealthToGapDhRed_ddhQueryBound,
  ``BarkShieldVcv.AdaptiveStealthGapDh.stealthTwoAddr_nonzero_rust_bridge,
  ``BarkShieldVcv.AdaptiveStealthGapDh.secp256k1_stealthTwoAddr_nonzero_le_gapdh,
  ``BarkShieldVcv.AdaptiveStealthGapDh.p521_stealthTwoAddr_nonzero_le_gapdh,
  -- 10. WhirMdsMaskFoundation (5)
  ``BarkShieldVcv.WhirMdsMaskFoundation.vandermonde_mds_det_ne_zero,
  ``BarkShieldVcv.WhirMdsMaskFoundation.vandermonde_mds_mulVec_bijective,
  ``BarkShieldVcv.WhirMdsMaskFoundation.whir_mds_mask_unconditional_hvzk,
  ``BarkShieldVcv.WhirMdsMaskFoundation.instFactPrimeKoalaP,
  ``BarkShieldVcv.WhirMdsMaskFoundation.koala_whir_mds_mask_unconditional_hvzk
]
