/-
  ArkPrivacyLean.AxiomCheck
  =========================
  Strict soundness gate: imports EVERY formal proof module in `ArkPrivacyLean`
  and prints the exact Lean axiom footprint of every core theorem (generic over
  `PrimeGroup G q`, instantiated for `secp256k1` and `NIST P-521`, plus pure-hash
  PQ vouchers, Bulletproofs, SHRINCS, and hArk/ConnectorChain session safety).

  Passing criteria: ONLY standard Lean foundations (`propext`, `Classical.choice`,
  `Quot.sound`) — ZERO `sorryAx`, ZERO `Lean.ofReduceBool` (`native_decide`).
-/

import ArkPrivacyLean.Group
import ArkPrivacyLean.KvacSoundness
import ArkPrivacyLean.PtlcBridge
import ArkPrivacyLean.WsArkAtomicity
import ArkPrivacyLean.StateMachinePrivacy
import ArkPrivacyLean.PqVoucherSoundness
import ArkPrivacyLean.BulletproofSoundness
import ArkPrivacyLean.SessionSafety
import ArkPrivacyLean.GameHopping
import ArkPrivacyLean.ForkingLemma
import ArkPrivacyLean.CollisionReduction
import ArkPrivacyLean.IpaExtraction
import ArkPrivacyLean.CmzAgmUnforgeability
import ArkPrivacyLean.WhirSoundnessComposition
import ArkPrivacyLean.RustRefinement
import ArkPrivacyLean.LucasPrimality
import ArkPrivacyLean.ZeroKnowledgeSimulation
import ArkPrivacyLean.CompositionSecurity
import ArkPrivacyLean.P521OrderPrimeCert
import ArkPrivacyLean.SecpOrderPrimeCert
import ArkPrivacyLean.TranscriptFraming
import ArkPrivacyLean.WideScalarBias
import ArkPrivacyLean.StealthAddress
import ArkPrivacyLean.ArbitraryAmountPrivacy
import ArkPrivacyLean.ToyNonVacuity
import ArkPrivacyLean.OafeHaKvac
import ArkPrivacyLean.OafeAdaptor
import ArkPrivacyLean.OafeRoundSafety
import ArkPrivacyLean.AxiomAudit

#print axioms ArkPrivacy.mod_q_balance_implies_exact_nat_balance
#print axioms ArkPrivacy.Scalar.mul_eq_zero_iff
#print axioms ArkPrivacy.Scalar.bit_eq_zero_or_one_mod
#print axioms ArkPrivacy.Kvac.blind_issue_decrypt_exact
#print axioms ArkPrivacy.Kvac.rerandomize_preserves_mac
#print axioms ArkPrivacy.Kvac.kvac_show_exact_iff
#print axioms ArkPrivacy.Kvac.pedersen_sum_homomorphic
#print axioms ArkPrivacy.Kvac.ws_ark_pedersen_balance_exact_nat
#print axioms ArkPrivacy.Kvac.secp256k1_kvac_balance
#print axioms ArkPrivacy.Kvac.p521_kvac_balance
#print axioms ArkPrivacy.Kvac.nullifier_prevents_double_spend
#print axioms ArkPrivacy.Kvac.pedersen_perfect_hiding_equiv
#print axioms ArkPrivacy.Kvac.show_blinding_injective
#print axioms ArkPrivacy.Kvac.honest_issue_sigma_9eq_complete
#print axioms ArkPrivacy.Kvac.honest_issue_nizk_binds_issuer_keys
#print axioms ArkPrivacy.Kvac.honest_issue_extracted_mac_exact
#print axioms ArkPrivacy.Ptlc.preSign_verifies
#print axioms ArkPrivacy.Ptlc.adaptor_complete_verifies
#print axioms ArkPrivacy.Ptlc.adaptor_extract_exact
#print axioms ArkPrivacy.Ptlc.adaptor_extract_scalar_eq
#print axioms ArkPrivacy.Ptlc.musig2_taproot_adaptor_complete_verifies
#print axioms ArkPrivacy.Ptlc.musig2_2nonce_adaptor_complete_verifies
#print axioms ArkPrivacy.Ptlc.ParitySign.unique
#print axioms ArkPrivacy.Ptlc.ptlc_3of3_presigned_keypath_adaptor_complete_verifies
#print axioms ArkPrivacy.Ptlc.ptlc_three_regime_timelock_partition
#print axioms ArkPrivacy.Ptlc.ptlc_gateway_ln_cltv_margin_safe
#print axioms ArkPrivacy.Ptlc.ptlc_leaf1_with_csv_enables_post_expiry_theft
#print axioms ArkPrivacy.Ptlc.hop_blind_exact_surjective
#print axioms ArkPrivacy.WsArk.vtxo_safety_1_of_n_input_cosigner
#print axioms ArkPrivacy.WsArk.operator_balance_non_negative
#print axioms ArkPrivacy.WsArk.blame_attribution_complete
#print axioms ArkPrivacy.WsArk.simultaneous_unlock_zero_timing_oracle
#print axioms ArkPrivacy.WsArk.equivocation_fraud_proof_sound
#print axioms ArkPrivacy.WsArk.honest_asp_immune_to_fraud_proof
#print axioms ArkPrivacy.WsArk.phase2_output_binding_blocks_hijack
#print axioms ArkPrivacy.WsArk.asp_derived_forfeit_key_blocks_forgery
#print axioms ArkPrivacy.StateMachine.quarantine_severs_wallet_linkage
#print axioms ArkPrivacy.StateMachine.quarantine_never_links_two_ln_sessions
#print axioms ArkPrivacy.StateMachine.nonce_step_preserves_safe
#print axioms ArkPrivacy.StateMachine.crash_retry_trace_never_reuses_nonce
#print axioms ArkPrivacy.StateMachine.prefix_bucket_capacity
#print axioms ArkPrivacy.StateMachine.wakeup_12bit_concrete
#print axioms ArkPrivacy.StateMachine.wakeup_adaptive_6bit_concrete
#print axioms ArkPrivacy.Pq.pq_voucher_value_conserved
#print axioms ArkPrivacy.Pq.pq_voucher_nullifier_unique
#print axioms ArkPrivacy.Pq.shrincs_advance_preserves_safe
#print axioms ArkPrivacy.Pq.layered_privacy_holds_for_both_lock_modes
#print axioms ArkPrivacy.Pq.koala_51bit_bytes_bound
#print axioms ArkPrivacy.Pq.koala_51bit_limb_conservation_exact
#print axioms ArkPrivacy.Pq.merkle_cond_swap_sound
#print axioms ArkPrivacy.Pq.merkle_depth10_capacity
#print axioms ArkPrivacy.Pq.pq_domain_ivs_pairwise_distinct
#print axioms ArkPrivacy.Pq.pq_domain_ivs_4way_distinct
#print axioms ArkPrivacy.Bulletproof.bit_zero_or_one
#print axioms ArkPrivacy.Bulletproof.evalBits_lt_pow
#print axioms ArkPrivacy.Bulletproof.evalBits51_lt_value_bound
#print axioms ArkPrivacy.Bulletproof.evalBitsPadded64_eq_51
#print axioms ArkPrivacy.Bulletproof.evalBitsPadded64_lt_value_bound
#print axioms ArkPrivacy.Bulletproof.bulletproof_poly_constant_term_exact
#print axioms ArkPrivacy.Bulletproof.ipa_fold_step_exact
#print axioms ArkPrivacy.Bulletproof.bulletproof_range51_exact_conservation
#print axioms ArkPrivacy.Bulletproof.secp256k1_bulletproof_range51_conservation
#print axioms ArkPrivacy.Bulletproof.p521_bulletproof_range51_conservation
#print axioms ArkPrivacy.Bulletproof.bulletproof_padded64_mod_q_conservation
#print axioms ArkPrivacy.Session.wal_step_preserves_safe
#print axioms ArkPrivacy.Session.wal_crash_trace_never_reuses_nonce
#print axioms ArkPrivacy.Session.shrincs_wal_step_preserves_safe
#print axioms ArkPrivacy.Session.shrincs_wal_crash_never_reuses_leaf
#print axioms ArkPrivacy.Session.shrincs_wal_fors_at_most_once
#print axioms ArkPrivacy.Session.hark_simultaneous_unlock_zero_leak
#print axioms ArkPrivacy.Session.hark_per_user_unlock_leaks_permutation
#print axioms ArkPrivacy.Session.post_confirm_shared_unlock_deadlock
#print axioms ArkPrivacy.Session.connector_forfeit_pre_broadcast_safe
-- Computational Security Reductions (Part 1)
#print axioms ArkPrivacy.Games.advNum_triangle
#print axioms ArkPrivacy.Games.countTrue_bijection
#print axioms ArkPrivacy.Games.indcpa_real_eq_ddh_real
#print axioms ArkPrivacy.Games.elgamal_otp_mask_uniform
#print axioms ArkPrivacy.Games.elgamal_indcpa_le_ddh
#print axioms ArkPrivacy.Forking.cauchy_schwarz_nat
#print axioms ArkPrivacy.Forking.totalForks_eq_ordered_distinct_pairs
#print axioms ArkPrivacy.Forking.general_forking_lemma_exact
#print axioms ArkPrivacy.Forking.multi_query_forking_lemma_exact
#print axioms ArkPrivacy.Forking.mul_scalarInv
#print axioms ArkPrivacy.Forking.schnorr_special_soundness_extract
#print axioms ArkPrivacy.Forking.honest_issue_fork_extracts_issuer_keys
#print axioms ArkPrivacy.Forking.sigma_rom_extraction_bound
#print axioms ArkPrivacy.Forking.honest_issue_rom_extraction_bound
#print axioms ArkPrivacy.Collision.merkle_depth10_leaf_count
#print axioms ArkPrivacy.Collision.merkle_root_collision_extracts_compress_collision
#print axioms ArkPrivacy.Collision.pq_voucher_merkle_collision_reduces_to_sha256_compress
#print axioms ArkPrivacy.Collision.pq_voucher_witness_depth10_reduces_to_compress
#print axioms ArkPrivacy.Collision.pq_4way_cross_domain_disjoint
#print axioms ArkPrivacy.Collision.pq_cross_domain_iv_disjoint
#print axioms ArkPrivacy.IpaExt.vandermonde3_inv_exists
#print axioms ArkPrivacy.IpaExt.ipa_step_extract_or_dlog
#print axioms ArkPrivacy.IpaExt.ipa_k_round_tree_extraction
#print axioms ArkPrivacy.IpaExt.ipa_6round_bp51_extraction
#print axioms ArkPrivacy.IpaExt.ipa_7round_agg2_extraction
#print axioms ArkPrivacy.IpaExt.ipa_8round_agg4_extraction
#print axioms ArkPrivacy.CmzAgm.univariate_root_count_le_deg
#print axioms ArkPrivacy.CmzAgm.schwartz_zippel_deg2
#print axioms ArkPrivacy.CmzAgm.agm_forgery_group_eq_iff
#print axioms ArkPrivacy.CmzAgm.cmz14_forgery_poly_nonzero
#print axioms ArkPrivacy.CmzAgm.cmz14_agm_euf_cma_bound
#print axioms ArkPrivacy.CmzAgm.cmz14_agm_euf_cma_bound_deg2
#print axioms ArkPrivacy.CmzAgm.cmz14_missing_r_iss_forgery_exists
#print axioms ArkPrivacy.CmzAgm.cmz14_full_blind_issue_agm_bridge
#print axioms ArkPrivacy.CmzAgm.cmz14_full_blind_issue_forgery_poly_nonzero
#print axioms ArkPrivacy.CmzAgm.cmz14_full_blind_issue_agm_euf_cma_bound
#print axioms ArkPrivacy.WhirComp.sumcheck_error_bound
#print axioms ArkPrivacy.WhirComp.ood_error_bound
#print axioms ArkPrivacy.WhirComp.whir_round_query_bound_classical
#print axioms ArkPrivacy.WhirComp.whir_round_query_bound_qrom_joint_grover
#print axioms ArkPrivacy.WhirComp.qromJointGrover_exp_eq
#print axioms ArkPrivacy.WhirComp.spartan_whir_f5_field_soundness_exact
#print axioms ArkPrivacy.WhirComp.whir_stir_query_rounds_joint_grover_100bit
#print axioms ArkPrivacy.WhirComp.whir_f5_sumcheck_qrom_grover_bottleneck
#print axioms ArkPrivacy.WhirComp.bciks20JohnsonErrWithSlack_num_eq
#print axioms ArkPrivacy.WhirComp.bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling
#print axioms ArkPrivacy.WhirComp.bciks20_with_eta_slack_f7_vs_f8
#print axioms ArkPrivacy.WhirComp.sha256_bht_quantum_collision_bound
#print axioms ArkPrivacy.WhirComp.domainBciks130_impossible_f5
#print axioms ArkPrivacy.WhirComp.domainBciks130_impossible_f6
#print axioms ArkPrivacy.WhirComp.domainBciks130_f7
#print axioms ArkPrivacy.WhirComp.domainBciks131_r0_f7
#print axioms ArkPrivacy.WhirComp.domainBciks131_r1_f7
#print axioms ArkPrivacy.WhirComp.domainBciks204_f9
#print axioms ArkPrivacy.WhirComp.domainBciks204_r1_f9
#print axioms ArkPrivacy.WhirComp.whir_cl128_classical_field_and_query_bound
#print axioms ArkPrivacy.WhirComp.whir_cl128_f7_classical_soundness_unconditional
-- Concrete Rust-to-Lean Simulation Refinement (Part 2)
#print axioms ArkPrivacy.RustRefinement.rust_nonce_wal_refines_abstract_safety
#print axioms ArkPrivacy.RustRefinement.rust_shrincs_wal_refines_abstract_safety
#print axioms ArkPrivacy.RustRefinement.rust_connector_gate_refines_abstract_safety
#print axioms ArkPrivacy.RustRefinement.rust_canonical_denoms_exact_conservation
#print axioms ArkPrivacy.RustRefinement.rust_pr1_stock_refresh_exact_conservation_and_bounds
#print axioms ArkPrivacy.RustRefinement.rust_koala_limb_refines_exact_conservation
#print axioms ArkPrivacy.RustRefinement.rust_koala_limb_no_overflow_8in_8out
#print axioms ArkPrivacy.RustRefinement.rust_merkle_cond_swap_refines_exact
#print axioms ArkPrivacy.RustRefinement.rust_wire_header_bounds_safe
-- Kernel-Checked Lucas & Lucas-Lehmer Primality + Concrete Curve Instantiations
#print axioms ArkPrivacy.Primality.isPrime_dvd_mul
#print axioms ArkPrivacy.Primality.isPrime_of_smallPrimeOk
#print axioms ArkPrivacy.Primality.powModGo_eq
#print axioms ArkPrivacy.Primality.fin_inj_surj
#print axioms ArkPrivacy.Primality.prime_of_lucasOk
#print axioms ArkPrivacy.Primality.primeOrder_of_isPrime
#print axioms ArkPrivacy.Primality.prime_of_lucasLehmerOk
#print axioms ArkPrivacy.Primality.koala_p_prime
#print axioms ArkPrivacy.Primality.secp_n_prime
#print axioms ArkPrivacy.Primality.instPrimeSecpN
#print axioms ArkPrivacy.Primality.secp_p_prime
#print axioms ArkPrivacy.Primality.p521_p_prime
#print axioms ArkPrivacy.Primality.p521_n_sub_one_partial_factor
#print axioms ArkPrivacy.Primality.secp256k1_bit_eq_zero_or_one
#print axioms ArkPrivacy.Primality.secp256k1_bulletproof_padded64_conservation
#print axioms ArkPrivacy.Primality.secp256k1_honest_issue_rom_extraction
#print axioms ArkPrivacy.Primality.secp256k1_ipa_6round_bp51_extraction
#print axioms ArkPrivacy.Primality.secp256k1_ipa_8round_agg4_extraction
#print axioms ArkPrivacy.Primality.secp256k1_cmz14_agm_euf_cma_bound
#print axioms ArkPrivacy.Primality.secp256k1_elgamal_indcpa_le_ddh
#print axioms ArkPrivacy.Primality.p521_bit_eq_zero_or_one
#print axioms ArkPrivacy.Primality.p521_bulletproof_padded64_conservation
#print axioms ArkPrivacy.Primality.p521_honest_issue_rom_extraction
#print axioms ArkPrivacy.Primality.p521_ipa_6round_bp51_extraction
#print axioms ArkPrivacy.Primality.p521_ipa_8round_agg4_extraction
#print axioms ArkPrivacy.Primality.p521_cmz14_agm_euf_cma_bound
#print axioms ArkPrivacy.Primality.secp256k1_cmz14_full_blind_issue_agm_euf_cma_bound
#print axioms ArkPrivacy.Primality.p521_cmz14_full_blind_issue_agm_euf_cma_bound
#print axioms ArkPrivacy.Primality.p521_elgamal_indcpa_le_ddh
-- Exact SHVZK & WHIR-STARK Linear Mask-Oracle HVZK Simulators
#print axioms ArkPrivacy.ZK.exactDistEq_advNum_zero
#print axioms ArkPrivacy.ZK.exactDistEq_prod
#print axioms ArkPrivacy.ZK.exactDistEq_bind
#print axioms ArkPrivacy.ZK.schnorrSim_verifies
#print axioms ArkPrivacy.ZK.schnorr_shvzk_perfect
#print axioms ArkPrivacy.ZK.ptlcPreSignSim_verifies
#print axioms ArkPrivacy.ZK.ptlc_presig_shvzk_perfect
#print axioms ArkPrivacy.ZK.kvacShow_pedersen_shvzk_perfect
#print axioms ArkPrivacy.ZK.kvacShow5EqSim_verifies
#print axioms ArkPrivacy.ZK.kvacShow5EqSim_verifies_5eq
#print axioms ArkPrivacy.ZK.kvacShow_5eq_shvzk_perfect
#print axioms ArkPrivacy.ZK.kvacShow_presentation_blindness_perfect
#print axioms ArkPrivacy.ZK.kvacShow_full_issuer_unlinkability_perfect
#print axioms ArkPrivacy.ZK.kvacShow_full_issuer_unlinkability_two_creds
#print axioms ArkPrivacy.ZK.kvacShowRevealM1Sim_verifies
#print axioms ArkPrivacy.ZK.kvacShowRevealM1Sim_verifies_eqs
#print axioms ArkPrivacy.ZK.kvacShow_revealM1_shvzk_perfect
#print axioms ArkPrivacy.ZK.honestIssueSim_verifies
#print axioms ArkPrivacy.ZK.honestIssueSim_verifies_9eq
#print axioms ArkPrivacy.ZK.honestIssue_shvzk_perfect
#print axioms ArkPrivacy.ZK.bulletproof_poly_blinding_shvzk
#print axioms ArkPrivacy.ZK.bulletproof_poly_sim_verifies
#print axioms ArkPrivacy.ZK.bulletproof_poly_transcript_shvzk_perfect
#print axioms ArkPrivacy.ZK.whir_hvzk_mask_perfect_hiding
#print axioms ArkPrivacy.ZK.whir_full_rank_mask_perfect_hiding
#print axioms ArkPrivacy.ZK.whir_koala_hvzk_mask_perfect_hiding
#print axioms ArkPrivacy.ZK.whir_koala_ext5_hvzk_mask_perfect_hiding
#print axioms ArkPrivacy.ZK.whir_cfs17_mask_perfect_hiding
#print axioms ArkPrivacy.ZK.whir_cfs17_witness_indistinguishable
#print axioms ArkPrivacy.ZK.secp256k1_kvacShow_5eq_shvzk_perfect
#print axioms ArkPrivacy.ZK.secp256k1_kvacShow_full_issuer_unlinkability_perfect
#print axioms ArkPrivacy.ZK.secp256k1_kvacShow_revealM1_shvzk_perfect
#print axioms ArkPrivacy.ZK.secp256k1_honest_issue_shvzk_perfect
#print axioms ArkPrivacy.ZK.secp256k1_bulletproof_poly_transcript_shvzk_perfect
#print axioms ArkPrivacy.ZK.p521_kvacShow_5eq_shvzk_perfect
#print axioms ArkPrivacy.ZK.p521_kvacShow_full_issuer_unlinkability_perfect
#print axioms ArkPrivacy.ZK.p521_kvacShow_revealM1_shvzk_perfect
#print axioms ArkPrivacy.ZK.p521_honest_issue_shvzk_perfect
-- End-to-End Multi-Component Composition, Frozen-Heart, ROS Barrier & Sybil Bounds
#print axioms ArkPrivacy.Composition.shoup_difference_lemma
#print axioms ArkPrivacy.Composition.hybrid_chain_triangle
#print axioms ArkPrivacy.Composition.hybrid_chain_games
#print axioms ArkPrivacy.Composition.bad_event_union_bound
#print axioms ArkPrivacy.Composition.multi_elgamal_indcpa_le_ddh
#print axioms ArkPrivacy.Composition.multi_elgamal_real_vs_masked_le_ddh
#print axioms ArkPrivacy.Composition.multi_elgamal_masked_message_indist
#print axioms ArkPrivacy.Composition.honest_issue_cheating_soundness_bound
#print axioms ArkPrivacy.Composition.ws_ark_classical_soundness_composed
#print axioms ArkPrivacy.Composition.secp256k1_ws_ark_classical_soundness_composed
#print axioms ArkPrivacy.Composition.ws_ark_pq_soundness_composed
#print axioms ArkPrivacy.Composition.connectorUnlockViewIndexed_nonuniform_leaks
#print axioms ArkPrivacy.Composition.ws_ark_end_to_end_privacy_composed
#print axioms ArkPrivacy.Composition.sybil_stuffing_anonymity_bound
#print axioms ArkPrivacy.Composition.frozen_heart_omit_R_universal_forgery
#print axioms ArkPrivacy.Composition.frozen_heart_omit_pk_statement_forgery
#print axioms ArkPrivacy.Composition.frozen_heart_omission_enables_forgery
#print axioms ArkPrivacy.Composition.domain_separated_transcript_injective
#print axioms ArkPrivacy.Composition.ros_parallel_attack_solvable
#print axioms ArkPrivacy.Composition.secp256k1_gt_pow255
#print axioms ArkPrivacy.Composition.p521_gt_pow520
#print axioms ArkPrivacy.Composition.bllor21_polytime_threshold_exact
#print axioms ArkPrivacy.Composition.wagner_ktree_breaks_16_concurrent_sessions

-- Unconditional P521_N Primality, Transcript Framing, Wide-Scalar / Packed66 & Toy Non-Vacuity
#print axioms ArkPrivacy.P521Cert.p521_n_prime
#print axioms ArkPrivacy.Primality.p521_n_sub_one_complete_factor
#print axioms ArkPrivacy.Primality.p521_n_prime
#print axioms ArkPrivacy.Primality.instPrimeP521N
#print axioms ArkPrivacy.Composition.p521_ws_ark_classical_soundness_composed
#print axioms ArkPrivacy.TranscriptFraming.num_be
#print axioms ArkPrivacy.TranscriptFraming.drop_frame
#print axioms ArkPrivacy.TranscriptFraming.frames_inj
#print axioms ArkPrivacy.TranscriptFraming.domain_inj
#print axioms ArkPrivacy.TranscriptFraming.query_inj
#print axioms ArkPrivacy.TranscriptFraming.barkShield_domain_registry_pairwise_distinct
#print axioms ArkPrivacy.TranscriptFraming.barkShield_xof_outlen_disjoint
#print axioms ArkPrivacy.WideScalarBias.residue_hits
#print axioms ArkPrivacy.WideScalarBias.wide_tv_exact
#print axioms ArkPrivacy.WideScalarBias.curve_wide_draw_tv_bounds
#print axioms ArkPrivacy.WideScalarBias.p521_seven_spare_bits_127_malleable_multiples
#print axioms ArkPrivacy.WideScalarBias.p521_strict_canonical_scalar_unique
#print axioms ArkPrivacy.WideScalarBias.p521_pack66_roundtrip
#print axioms ArkPrivacy.WideScalarBias.p521_unpack66_rejects_reserved_bits
#print axioms ArkPrivacy.WideScalarBias.p521_pack66_inj
#print axioms ArkPrivacy.WideScalarBias.p521_packed_adaptor_complete_and_extract
#print axioms ArkPrivacy.ToyNonVacuity.toy_secp256k1_kvac_unlinkability_nonvacuous
#print axioms ArkPrivacy.ToyNonVacuity.toy_p521_kvac_unlinkability_nonvacuous
#print axioms ArkPrivacy.ToyNonVacuity.toy_secp256k1_end_to_end_privacy_nonvacuous
#print axioms ArkPrivacy.ToyNonVacuity.toy_p521_end_to_end_privacy_nonvacuous
#print axioms ArkPrivacy.ToyNonVacuity.toy_ptlc_three_regime_nonvacuous
#print axioms ArkPrivacy.ToyNonVacuity.toy_p521_packed_adaptor_nonvacuous
#print axioms ArkPrivacy.ToyNonVacuity.toy_secp256k1_stealth_ddh_nonvacuous
#print axioms ArkPrivacy.ToyNonVacuity.toy_p521_stealth_ddh_nonvacuous
-- ECDH Stealth Addresses (`bshield1:...`), Mod-500 Complement Law & Arbitrary Send Refinement
#print axioms ArkPrivacy.Stealth.stealth_dh_completeness
#print axioms ArkPrivacy.Stealth.stealth_view_only_detection
#print axioms ArkPrivacy.Stealth.stealth_unlinkability_random_tweak_uniform
#print axioms ArkPrivacy.Stealth.stealth_ecdh_indistinguishable_le_ddh
#print axioms ArkPrivacy.Stealth.secp256k1_stealth_dh_completeness
#print axioms ArkPrivacy.Stealth.p521_stealth_dh_completeness
#print axioms ArkPrivacy.Stealth.secp256k1_stealth_unlinkability_le_ddh
#print axioms ArkPrivacy.Stealth.p521_stealth_unlinkability_le_ddh
#print axioms ArkPrivacy.Stealth.intra_ark_stealth_severs_htlc_correlation
#print axioms ArkPrivacy.ArbitraryAmount.clean_inputs_exact_arbitrary_send_forces_mod500_complement
#print axioms ArkPrivacy.ArbitraryAmount.phase1_fee_burn_leaks_mod500_to_phase2
#print axioms ArkPrivacy.ArbitraryAmount.phase2_unredeemed_burn_eliminates_sender_odd_leaf
#print axioms ArkPrivacy.ArbitraryAmount.canonical_amount_zero_odd_zero_burn
#print axioms ArkPrivacy.RustRefinement.rust_arbitrary_send_conservation_and_policy
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_honest_issue_completeness
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_honest_issue_extract_binds_keys
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_show_exact_iff
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_show_direct_exact_iff
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_show_direct_shvzk_perfect
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_post_extraction_unlinkability_bijection
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_sibling_split_unlinkability
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_unforgeability_with_e1_tilde
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_poly_identity_implies_collapsed
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_unforgeability_from_poly_identity
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_merge_non_cancellation_unique_root
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_nullifier_collision_bound
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_antidos_reduces_to_cmz14
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_antidos_shvzk_verifies
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_antidos_shvzk
#print axioms ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_agm_unforgeable
#print axioms ArkPrivacy.Oafe.Adaptor.oafe_leaf_adaptor_complete_exact
#print axioms ArkPrivacy.Oafe.Adaptor.oafe_multi_hop_affine_secret_exact
#print axioms ArkPrivacy.Oafe.Adaptor.oafe_forfeit_musig2_extract_exact
#print axioms ArkPrivacy.Oafe.Adaptor.oafe_expiry_guard_fair_exchange
#print axioms ArkPrivacy.Oafe.RoundSafety.oafe_breaks_post_confirm_deadlock
#print axioms ArkPrivacy.Oafe.RoundSafety.oafe_partial_merge_hazard_counterexample
#print axioms ArkPrivacy.Oafe.RoundSafety.oafe_single_y_batch_eliminates_partial_merge
#print axioms ArkPrivacy.Oafe.RoundSafety.oafe_toy_nonvacuity
#print axioms ArkPrivacy.Oafe.RoundSafety.oafe_secp256k1_agm_unforgeability_raw
#print axioms ArkPrivacy.Oafe.RoundSafety.oafe_p521_agm_unforgeability_raw
#print axioms ArkPrivacy.Oafe.RoundSafety.oafe_equivocation_fraud_proof_sound
#print axioms ArkPrivacy.Oafe.RoundSafety.oafe_omission_detected_by_fraud_proof
#print axioms ArkPrivacy.SecpCert.secp_n_prime
#print axioms ArkPrivacy.WhirComp.koala_ext10_size_pos
#print axioms ArkPrivacy.WhirComp.bciks20_f10_with_18bit_eta_slack
#print axioms ArkPrivacy.WhirComp.sha384_bht_quantum_collision_bound
#print axioms ArkPrivacy.WhirComp.whir_qrom100_f10_sha384_shrincs26_blueprint

-- Compile-Time Axiom Gate (`lake build` fails immediately on sorryAx / native_decide / custom axioms)
open Lean Elab Command in
run_cmd ArkPrivacy.AxiomAudit.assertStandardAxioms [
  ``ArkPrivacy.mod_q_balance_implies_exact_nat_balance,
  ``ArkPrivacy.Scalar.mul_eq_zero_iff,
  ``ArkPrivacy.Scalar.bit_eq_zero_or_one_mod,
  ``ArkPrivacy.Kvac.blind_issue_decrypt_exact,
  ``ArkPrivacy.Kvac.rerandomize_preserves_mac,
  ``ArkPrivacy.Kvac.kvac_show_exact_iff,
  ``ArkPrivacy.Kvac.pedersen_sum_homomorphic,
  ``ArkPrivacy.Kvac.ws_ark_pedersen_balance_exact_nat,
  ``ArkPrivacy.Kvac.secp256k1_kvac_balance,
  ``ArkPrivacy.Kvac.p521_kvac_balance,
  ``ArkPrivacy.Kvac.nullifier_prevents_double_spend,
  ``ArkPrivacy.Kvac.pedersen_perfect_hiding_equiv,
  ``ArkPrivacy.Kvac.show_blinding_injective,
  ``ArkPrivacy.Kvac.honest_issue_sigma_9eq_complete,
  ``ArkPrivacy.Kvac.honest_issue_nizk_binds_issuer_keys,
  ``ArkPrivacy.Kvac.honest_issue_extracted_mac_exact,
  ``ArkPrivacy.Ptlc.preSign_verifies,
  ``ArkPrivacy.Ptlc.adaptor_complete_verifies,
  ``ArkPrivacy.Ptlc.adaptor_extract_exact,
  ``ArkPrivacy.Ptlc.adaptor_extract_scalar_eq,
  ``ArkPrivacy.Ptlc.musig2_taproot_adaptor_complete_verifies,
  ``ArkPrivacy.Ptlc.musig2_2nonce_adaptor_complete_verifies,
  ``ArkPrivacy.Ptlc.ParitySign.unique,
  ``ArkPrivacy.Ptlc.ptlc_3of3_presigned_keypath_adaptor_complete_verifies,
  ``ArkPrivacy.Ptlc.ptlc_three_regime_timelock_partition,
  ``ArkPrivacy.Ptlc.ptlc_gateway_ln_cltv_margin_safe,
  ``ArkPrivacy.Ptlc.ptlc_leaf1_with_csv_enables_post_expiry_theft,
  ``ArkPrivacy.Ptlc.hop_blind_exact_surjective,
  ``ArkPrivacy.WsArk.vtxo_safety_1_of_n_input_cosigner,
  ``ArkPrivacy.WsArk.operator_balance_non_negative,
  ``ArkPrivacy.WsArk.blame_attribution_complete,
  ``ArkPrivacy.WsArk.simultaneous_unlock_zero_timing_oracle,
  ``ArkPrivacy.WsArk.equivocation_fraud_proof_sound,
  ``ArkPrivacy.WsArk.honest_asp_immune_to_fraud_proof,
  ``ArkPrivacy.WsArk.phase2_output_binding_blocks_hijack,
  ``ArkPrivacy.WsArk.asp_derived_forfeit_key_blocks_forgery,
  ``ArkPrivacy.StateMachine.quarantine_severs_wallet_linkage,
  ``ArkPrivacy.StateMachine.quarantine_never_links_two_ln_sessions,
  ``ArkPrivacy.StateMachine.nonce_step_preserves_safe,
  ``ArkPrivacy.StateMachine.crash_retry_trace_never_reuses_nonce,
  ``ArkPrivacy.StateMachine.prefix_bucket_capacity,
  ``ArkPrivacy.StateMachine.wakeup_12bit_concrete,
  ``ArkPrivacy.StateMachine.wakeup_adaptive_6bit_concrete,
  ``ArkPrivacy.Pq.pq_voucher_value_conserved,
  ``ArkPrivacy.Pq.pq_voucher_nullifier_unique,
  ``ArkPrivacy.Pq.shrincs_advance_preserves_safe,
  ``ArkPrivacy.Pq.layered_privacy_holds_for_both_lock_modes,
  ``ArkPrivacy.Pq.koala_51bit_bytes_bound,
  ``ArkPrivacy.Pq.koala_51bit_limb_conservation_exact,
  ``ArkPrivacy.Pq.merkle_cond_swap_sound,
  ``ArkPrivacy.Pq.merkle_depth10_capacity,
  ``ArkPrivacy.Pq.pq_domain_ivs_pairwise_distinct,
  ``ArkPrivacy.Pq.pq_domain_ivs_4way_distinct,
  ``ArkPrivacy.Bulletproof.bit_zero_or_one,
  ``ArkPrivacy.Bulletproof.evalBits_lt_pow,
  ``ArkPrivacy.Bulletproof.evalBits51_lt_value_bound,
  ``ArkPrivacy.Bulletproof.evalBitsPadded64_eq_51,
  ``ArkPrivacy.Bulletproof.evalBitsPadded64_lt_value_bound,
  ``ArkPrivacy.Bulletproof.bulletproof_poly_constant_term_exact,
  ``ArkPrivacy.Bulletproof.ipa_fold_step_exact,
  ``ArkPrivacy.Bulletproof.bulletproof_range51_exact_conservation,
  ``ArkPrivacy.Bulletproof.secp256k1_bulletproof_range51_conservation,
  ``ArkPrivacy.Bulletproof.p521_bulletproof_range51_conservation,
  ``ArkPrivacy.Bulletproof.bulletproof_padded64_mod_q_conservation,
  ``ArkPrivacy.Session.wal_step_preserves_safe,
  ``ArkPrivacy.Session.wal_crash_trace_never_reuses_nonce,
  ``ArkPrivacy.Session.shrincs_wal_step_preserves_safe,
  ``ArkPrivacy.Session.shrincs_wal_crash_never_reuses_leaf,
  ``ArkPrivacy.Session.shrincs_wal_fors_at_most_once,
  ``ArkPrivacy.Session.hark_simultaneous_unlock_zero_leak,
  ``ArkPrivacy.Session.hark_per_user_unlock_leaks_permutation,
  ``ArkPrivacy.Session.post_confirm_shared_unlock_deadlock,
  ``ArkPrivacy.Session.connector_forfeit_pre_broadcast_safe,
  ``ArkPrivacy.Games.advNum_triangle,
  ``ArkPrivacy.Games.countTrue_bijection,
  ``ArkPrivacy.Games.indcpa_real_eq_ddh_real,
  ``ArkPrivacy.Games.elgamal_otp_mask_uniform,
  ``ArkPrivacy.Games.elgamal_indcpa_le_ddh,
  ``ArkPrivacy.Forking.cauchy_schwarz_nat,
  ``ArkPrivacy.Forking.totalForks_eq_ordered_distinct_pairs,
  ``ArkPrivacy.Forking.general_forking_lemma_exact,
  ``ArkPrivacy.Forking.multi_query_forking_lemma_exact,
  ``ArkPrivacy.Forking.mul_scalarInv,
  ``ArkPrivacy.Forking.schnorr_special_soundness_extract,
  ``ArkPrivacy.Forking.honest_issue_fork_extracts_issuer_keys,
  ``ArkPrivacy.Forking.sigma_rom_extraction_bound,
  ``ArkPrivacy.Forking.honest_issue_rom_extraction_bound,
  ``ArkPrivacy.Collision.merkle_depth10_leaf_count,
  ``ArkPrivacy.Collision.merkle_root_collision_extracts_compress_collision,
  ``ArkPrivacy.Collision.pq_voucher_merkle_collision_reduces_to_sha256_compress,
  ``ArkPrivacy.Collision.pq_voucher_witness_depth10_reduces_to_compress,
  ``ArkPrivacy.Collision.pq_4way_cross_domain_disjoint,
  ``ArkPrivacy.Collision.pq_cross_domain_iv_disjoint,
  ``ArkPrivacy.IpaExt.vandermonde3_inv_exists,
  ``ArkPrivacy.IpaExt.ipa_step_extract_or_dlog,
  ``ArkPrivacy.IpaExt.ipa_k_round_tree_extraction,
  ``ArkPrivacy.IpaExt.ipa_6round_bp51_extraction,
  ``ArkPrivacy.IpaExt.ipa_7round_agg2_extraction,
  ``ArkPrivacy.IpaExt.ipa_8round_agg4_extraction,
  ``ArkPrivacy.CmzAgm.univariate_root_count_le_deg,
  ``ArkPrivacy.CmzAgm.schwartz_zippel_deg2,
  ``ArkPrivacy.CmzAgm.agm_forgery_group_eq_iff,
  ``ArkPrivacy.CmzAgm.cmz14_forgery_poly_nonzero,
  ``ArkPrivacy.CmzAgm.cmz14_agm_euf_cma_bound,
  ``ArkPrivacy.CmzAgm.cmz14_agm_euf_cma_bound_deg2,
  ``ArkPrivacy.CmzAgm.cmz14_missing_r_iss_forgery_exists,
  ``ArkPrivacy.CmzAgm.cmz14_full_blind_issue_agm_bridge,
  ``ArkPrivacy.CmzAgm.cmz14_full_blind_issue_forgery_poly_nonzero,
  ``ArkPrivacy.CmzAgm.cmz14_full_blind_issue_agm_euf_cma_bound,
  ``ArkPrivacy.WhirComp.sumcheck_error_bound,
  ``ArkPrivacy.WhirComp.ood_error_bound,
  ``ArkPrivacy.WhirComp.whir_round_query_bound_classical,
  ``ArkPrivacy.WhirComp.whir_round_query_bound_qrom_joint_grover,
  ``ArkPrivacy.WhirComp.qromJointGrover_exp_eq,
  ``ArkPrivacy.WhirComp.spartan_whir_f5_field_soundness_exact,
  ``ArkPrivacy.WhirComp.whir_stir_query_rounds_joint_grover_100bit,
  ``ArkPrivacy.WhirComp.whir_f5_sumcheck_qrom_grover_bottleneck,
  ``ArkPrivacy.WhirComp.bciks20JohnsonErrWithSlack_num_eq,
  ``ArkPrivacy.WhirComp.bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling,
  ``ArkPrivacy.WhirComp.bciks20_with_eta_slack_f7_vs_f8,
  ``ArkPrivacy.WhirComp.sha256_bht_quantum_collision_bound,
  ``ArkPrivacy.WhirComp.domainBciks130_impossible_f5,
  ``ArkPrivacy.WhirComp.domainBciks130_impossible_f6,
  ``ArkPrivacy.WhirComp.domainBciks130_f7,
  ``ArkPrivacy.WhirComp.domainBciks131_r0_f7,
  ``ArkPrivacy.WhirComp.domainBciks131_r1_f7,
  ``ArkPrivacy.WhirComp.domainBciks204_f9,
  ``ArkPrivacy.WhirComp.domainBciks204_r1_f9,
  ``ArkPrivacy.WhirComp.whir_cl128_classical_field_and_query_bound,
  ``ArkPrivacy.WhirComp.whir_cl128_f7_classical_soundness_unconditional,
  ``ArkPrivacy.RustRefinement.rust_nonce_wal_refines_abstract_safety,
  ``ArkPrivacy.RustRefinement.rust_shrincs_wal_refines_abstract_safety,
  ``ArkPrivacy.RustRefinement.rust_connector_gate_refines_abstract_safety,
  ``ArkPrivacy.RustRefinement.rust_canonical_denoms_exact_conservation,
  ``ArkPrivacy.RustRefinement.rust_pr1_stock_refresh_exact_conservation_and_bounds,
  ``ArkPrivacy.RustRefinement.rust_koala_limb_refines_exact_conservation,
  ``ArkPrivacy.RustRefinement.rust_koala_limb_no_overflow_8in_8out,
  ``ArkPrivacy.RustRefinement.rust_merkle_cond_swap_refines_exact,
  ``ArkPrivacy.RustRefinement.rust_wire_header_bounds_safe,
  ``ArkPrivacy.Primality.isPrime_dvd_mul,
  ``ArkPrivacy.Primality.isPrime_of_smallPrimeOk,
  ``ArkPrivacy.Primality.powModGo_eq,
  ``ArkPrivacy.Primality.fin_inj_surj,
  ``ArkPrivacy.Primality.prime_of_lucasOk,
  ``ArkPrivacy.Primality.primeOrder_of_isPrime,
  ``ArkPrivacy.Primality.prime_of_lucasLehmerOk,
  ``ArkPrivacy.Primality.koala_p_prime,
  ``ArkPrivacy.Primality.secp_n_prime,
  ``ArkPrivacy.Primality.instPrimeSecpN,
  ``ArkPrivacy.Primality.secp_p_prime,
  ``ArkPrivacy.Primality.p521_p_prime,
  ``ArkPrivacy.Primality.p521_n_sub_one_partial_factor,
  ``ArkPrivacy.Primality.secp256k1_bit_eq_zero_or_one,
  ``ArkPrivacy.Primality.secp256k1_bulletproof_padded64_conservation,
  ``ArkPrivacy.Primality.secp256k1_honest_issue_rom_extraction,
  ``ArkPrivacy.Primality.secp256k1_ipa_6round_bp51_extraction,
  ``ArkPrivacy.Primality.secp256k1_ipa_8round_agg4_extraction,
  ``ArkPrivacy.Primality.secp256k1_cmz14_agm_euf_cma_bound,
  ``ArkPrivacy.Primality.secp256k1_elgamal_indcpa_le_ddh,
  ``ArkPrivacy.Primality.p521_bit_eq_zero_or_one,
  ``ArkPrivacy.Primality.p521_bulletproof_padded64_conservation,
  ``ArkPrivacy.Primality.p521_honest_issue_rom_extraction,
  ``ArkPrivacy.Primality.p521_ipa_6round_bp51_extraction,
  ``ArkPrivacy.Primality.p521_ipa_8round_agg4_extraction,
  ``ArkPrivacy.Primality.p521_cmz14_agm_euf_cma_bound,
  ``ArkPrivacy.Primality.secp256k1_cmz14_full_blind_issue_agm_euf_cma_bound,
  ``ArkPrivacy.Primality.p521_cmz14_full_blind_issue_agm_euf_cma_bound,
  ``ArkPrivacy.Primality.p521_elgamal_indcpa_le_ddh,
  ``ArkPrivacy.ZK.exactDistEq_advNum_zero,
  ``ArkPrivacy.ZK.exactDistEq_prod,
  ``ArkPrivacy.ZK.exactDistEq_bind,
  ``ArkPrivacy.ZK.schnorrSim_verifies,
  ``ArkPrivacy.ZK.schnorr_shvzk_perfect,
  ``ArkPrivacy.ZK.ptlcPreSignSim_verifies,
  ``ArkPrivacy.ZK.ptlc_presig_shvzk_perfect,
  ``ArkPrivacy.ZK.kvacShow_pedersen_shvzk_perfect,
  ``ArkPrivacy.ZK.kvacShow5EqSim_verifies,
  ``ArkPrivacy.ZK.kvacShow5EqSim_verifies_5eq,
  ``ArkPrivacy.ZK.kvacShow_5eq_shvzk_perfect,
  ``ArkPrivacy.ZK.kvacShow_presentation_blindness_perfect,
  ``ArkPrivacy.ZK.kvacShow_full_issuer_unlinkability_perfect,
  ``ArkPrivacy.ZK.kvacShow_full_issuer_unlinkability_two_creds,
  ``ArkPrivacy.ZK.kvacShowRevealM1Sim_verifies,
  ``ArkPrivacy.ZK.kvacShowRevealM1Sim_verifies_eqs,
  ``ArkPrivacy.ZK.kvacShow_revealM1_shvzk_perfect,
  ``ArkPrivacy.ZK.honestIssueSim_verifies,
  ``ArkPrivacy.ZK.honestIssueSim_verifies_9eq,
  ``ArkPrivacy.ZK.honestIssue_shvzk_perfect,
  ``ArkPrivacy.ZK.bulletproof_poly_blinding_shvzk,
  ``ArkPrivacy.ZK.bulletproof_poly_sim_verifies,
  ``ArkPrivacy.ZK.bulletproof_poly_transcript_shvzk_perfect,
  ``ArkPrivacy.ZK.whir_hvzk_mask_perfect_hiding,
  ``ArkPrivacy.ZK.whir_full_rank_mask_perfect_hiding,
  ``ArkPrivacy.ZK.whir_koala_hvzk_mask_perfect_hiding,
  ``ArkPrivacy.ZK.whir_koala_ext5_hvzk_mask_perfect_hiding,
  ``ArkPrivacy.ZK.whir_cfs17_mask_perfect_hiding,
  ``ArkPrivacy.ZK.whir_cfs17_witness_indistinguishable,
  ``ArkPrivacy.ZK.secp256k1_kvacShow_5eq_shvzk_perfect,
  ``ArkPrivacy.ZK.secp256k1_kvacShow_full_issuer_unlinkability_perfect,
  ``ArkPrivacy.ZK.secp256k1_kvacShow_revealM1_shvzk_perfect,
  ``ArkPrivacy.ZK.secp256k1_honest_issue_shvzk_perfect,
  ``ArkPrivacy.ZK.secp256k1_bulletproof_poly_transcript_shvzk_perfect,
  ``ArkPrivacy.ZK.p521_kvacShow_5eq_shvzk_perfect,
  ``ArkPrivacy.ZK.p521_kvacShow_full_issuer_unlinkability_perfect,
  ``ArkPrivacy.ZK.p521_kvacShow_revealM1_shvzk_perfect,
  ``ArkPrivacy.ZK.p521_honest_issue_shvzk_perfect,
  ``ArkPrivacy.Composition.shoup_difference_lemma,
  ``ArkPrivacy.Composition.hybrid_chain_triangle,
  ``ArkPrivacy.Composition.hybrid_chain_games,
  ``ArkPrivacy.Composition.bad_event_union_bound,
  ``ArkPrivacy.Composition.multi_elgamal_indcpa_le_ddh,
  ``ArkPrivacy.Composition.multi_elgamal_real_vs_masked_le_ddh,
  ``ArkPrivacy.Composition.multi_elgamal_masked_message_indist,
  ``ArkPrivacy.Composition.honest_issue_cheating_soundness_bound,
  ``ArkPrivacy.Composition.ws_ark_classical_soundness_composed,
  ``ArkPrivacy.Composition.secp256k1_ws_ark_classical_soundness_composed,
  ``ArkPrivacy.Composition.ws_ark_pq_soundness_composed,
  ``ArkPrivacy.Composition.connectorUnlockViewIndexed_nonuniform_leaks,
  ``ArkPrivacy.Composition.ws_ark_end_to_end_privacy_composed,
  ``ArkPrivacy.Composition.sybil_stuffing_anonymity_bound,
  ``ArkPrivacy.Composition.frozen_heart_omit_R_universal_forgery,
  ``ArkPrivacy.Composition.frozen_heart_omit_pk_statement_forgery,
  ``ArkPrivacy.Composition.frozen_heart_omission_enables_forgery,
  ``ArkPrivacy.Composition.domain_separated_transcript_injective,
  ``ArkPrivacy.Composition.ros_parallel_attack_solvable,
  ``ArkPrivacy.Composition.secp256k1_gt_pow255,
  ``ArkPrivacy.Composition.p521_gt_pow520,
  ``ArkPrivacy.Composition.bllor21_polytime_threshold_exact,
  ``ArkPrivacy.Composition.wagner_ktree_breaks_16_concurrent_sessions,
  ``ArkPrivacy.P521Cert.p521_n_prime,
  ``ArkPrivacy.Primality.p521_n_sub_one_complete_factor,
  ``ArkPrivacy.Primality.p521_n_prime,
  ``ArkPrivacy.Primality.instPrimeP521N,
  ``ArkPrivacy.Composition.p521_ws_ark_classical_soundness_composed,
  ``ArkPrivacy.TranscriptFraming.num_be,
  ``ArkPrivacy.TranscriptFraming.drop_frame,
  ``ArkPrivacy.TranscriptFraming.frames_inj,
  ``ArkPrivacy.TranscriptFraming.domain_inj,
  ``ArkPrivacy.TranscriptFraming.query_inj,
  ``ArkPrivacy.TranscriptFraming.barkShield_domain_registry_pairwise_distinct,
  ``ArkPrivacy.TranscriptFraming.barkShield_xof_outlen_disjoint,
  ``ArkPrivacy.WideScalarBias.residue_hits,
  ``ArkPrivacy.WideScalarBias.wide_tv_exact,
  ``ArkPrivacy.WideScalarBias.curve_wide_draw_tv_bounds,
  ``ArkPrivacy.WideScalarBias.p521_seven_spare_bits_127_malleable_multiples,
  ``ArkPrivacy.WideScalarBias.p521_strict_canonical_scalar_unique,
  ``ArkPrivacy.WideScalarBias.p521_pack66_roundtrip,
  ``ArkPrivacy.WideScalarBias.p521_unpack66_rejects_reserved_bits,
  ``ArkPrivacy.WideScalarBias.p521_pack66_inj,
  ``ArkPrivacy.WideScalarBias.p521_packed_adaptor_complete_and_extract,
  ``ArkPrivacy.ToyNonVacuity.toy_secp256k1_kvac_unlinkability_nonvacuous,
  ``ArkPrivacy.ToyNonVacuity.toy_p521_kvac_unlinkability_nonvacuous,
  ``ArkPrivacy.ToyNonVacuity.toy_secp256k1_end_to_end_privacy_nonvacuous,
  ``ArkPrivacy.ToyNonVacuity.toy_p521_end_to_end_privacy_nonvacuous,
  ``ArkPrivacy.ToyNonVacuity.toy_ptlc_three_regime_nonvacuous,
  ``ArkPrivacy.ToyNonVacuity.toy_p521_packed_adaptor_nonvacuous,
  ``ArkPrivacy.ToyNonVacuity.toy_secp256k1_stealth_ddh_nonvacuous,
  ``ArkPrivacy.ToyNonVacuity.toy_p521_stealth_ddh_nonvacuous,
  ``ArkPrivacy.Stealth.stealth_dh_completeness,
  ``ArkPrivacy.Stealth.stealth_view_only_detection,
  ``ArkPrivacy.Stealth.stealth_unlinkability_random_tweak_uniform,
  ``ArkPrivacy.Stealth.stealth_ecdh_indistinguishable_le_ddh,
  ``ArkPrivacy.Stealth.secp256k1_stealth_dh_completeness,
  ``ArkPrivacy.Stealth.p521_stealth_dh_completeness,
  ``ArkPrivacy.Stealth.secp256k1_stealth_unlinkability_le_ddh,
  ``ArkPrivacy.Stealth.p521_stealth_unlinkability_le_ddh,
  ``ArkPrivacy.Stealth.intra_ark_stealth_severs_htlc_correlation,
  ``ArkPrivacy.ArbitraryAmount.clean_inputs_exact_arbitrary_send_forces_mod500_complement,
  ``ArkPrivacy.ArbitraryAmount.phase1_fee_burn_leaks_mod500_to_phase2,
  ``ArkPrivacy.ArbitraryAmount.phase2_unredeemed_burn_eliminates_sender_odd_leaf,
  ``ArkPrivacy.ArbitraryAmount.canonical_amount_zero_odd_zero_burn,
  ``ArkPrivacy.RustRefinement.rust_arbitrary_send_conservation_and_policy,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_honest_issue_completeness,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_honest_issue_extract_binds_keys,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_show_exact_iff,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_show_direct_exact_iff,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_show_direct_shvzk_perfect,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_post_extraction_unlinkability_bijection,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_sibling_split_unlinkability,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_unforgeability_with_e1_tilde,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_poly_identity_implies_collapsed,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_unforgeability_from_poly_identity,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_merge_non_cancellation_unique_root,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_nullifier_collision_bound,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_antidos_reduces_to_cmz14,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_antidos_shvzk_verifies,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_antidos_shvzk,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_agm_unforgeable,
  ``ArkPrivacy.Oafe.Adaptor.oafe_leaf_adaptor_complete_exact,
  ``ArkPrivacy.Oafe.Adaptor.oafe_multi_hop_affine_secret_exact,
  ``ArkPrivacy.Oafe.Adaptor.oafe_forfeit_musig2_extract_exact,
  ``ArkPrivacy.Oafe.Adaptor.oafe_expiry_guard_fair_exchange,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_breaks_post_confirm_deadlock,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_partial_merge_hazard_counterexample,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_single_y_batch_eliminates_partial_merge,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_toy_nonvacuity,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_secp256k1_agm_unforgeability_raw,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_p521_agm_unforgeability_raw,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_equivocation_fraud_proof_sound,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_omission_detected_by_fraud_proof,
  ``ArkPrivacy.SecpCert.secp_n_prime,
  ``ArkPrivacy.WhirComp.koala_ext10_size_pos,
  ``ArkPrivacy.WhirComp.bciks20_f10_with_18bit_eta_slack,
  ``ArkPrivacy.WhirComp.sha384_bht_quantum_collision_bound,
  ``ArkPrivacy.WhirComp.whir_qrom100_f10_sha384_shrincs26_blueprint
]

open Lean Elab Command in
run_cmd ArkPrivacy.AxiomAudit.assertConstructiveAxioms [
  ``ArkPrivacy.P521Cert.p521_n_prime,
  ``ArkPrivacy.Primality.koala_p_prime,
  ``ArkPrivacy.Primality.secp_n_prime,
  ``ArkPrivacy.Primality.instPrimeSecpN,
  ``ArkPrivacy.Primality.secp_p_prime,
  ``ArkPrivacy.Primality.p521_n_sub_one_partial_factor,
  ``ArkPrivacy.Primality.p521_n_sub_one_complete_factor,
  ``ArkPrivacy.Primality.p521_n_prime,
  ``ArkPrivacy.Primality.instPrimeP521N,
  ``ArkPrivacy.Collision.merkle_root_collision_extracts_compress_collision,
  ``ArkPrivacy.Collision.pq_4way_cross_domain_disjoint,
  ``ArkPrivacy.TranscriptFraming.barkShield_domain_registry_pairwise_distinct,
  ``ArkPrivacy.WideScalarBias.residue_hits,
  ``ArkPrivacy.WideScalarBias.wide_tv_exact,
  ``ArkPrivacy.WideScalarBias.curve_wide_draw_tv_bounds,
  ``ArkPrivacy.WideScalarBias.p521_seven_spare_bits_127_malleable_multiples,
  ``ArkPrivacy.WideScalarBias.p521_strict_canonical_scalar_unique,
  ``ArkPrivacy.WideScalarBias.p521_pack66_roundtrip,
  ``ArkPrivacy.WideScalarBias.p521_unpack66_rejects_reserved_bits,
  ``ArkPrivacy.WideScalarBias.p521_pack66_inj,
  ``ArkPrivacy.WideScalarBias.p521_packed_adaptor_complete_and_extract,
  ``ArkPrivacy.ToyNonVacuity.toy_ptlc_three_regime_nonvacuous,
  ``ArkPrivacy.ToyNonVacuity.toy_p521_packed_adaptor_nonvacuous,
  ``ArkPrivacy.Stealth.stealth_dh_completeness,
  ``ArkPrivacy.Stealth.stealth_view_only_detection,
  ``ArkPrivacy.Stealth.secp256k1_stealth_dh_completeness,
  ``ArkPrivacy.Stealth.p521_stealth_dh_completeness,
  ``ArkPrivacy.Stealth.intra_ark_stealth_severs_htlc_correlation,
  ``ArkPrivacy.ArbitraryAmount.clean_inputs_exact_arbitrary_send_forces_mod500_complement,
  ``ArkPrivacy.ArbitraryAmount.phase1_fee_burn_leaks_mod500_to_phase2,
  ``ArkPrivacy.ArbitraryAmount.phase2_unredeemed_burn_eliminates_sender_odd_leaf,
  ``ArkPrivacy.ArbitraryAmount.canonical_amount_zero_odd_zero_burn,
  ``ArkPrivacy.CmzAgm.cmz14_missing_r_iss_forgery_exists,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_honest_issue_completeness,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_show_exact_iff,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_show_direct_exact_iff,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_show_direct_shvzk_perfect,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_post_extraction_unlinkability_bijection,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_sibling_split_unlinkability,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_unforgeability_with_e1_tilde,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_poly_identity_implies_collapsed,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_agm_unforgeability_from_poly_identity,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_merge_non_cancellation_unique_root,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_nullifier_collision_bound,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_antidos_reduces_to_cmz14,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_antidos_shvzk_verifies,
  ``ArkPrivacy.Oafe.HaKvac.ha_kvac_unlocked_agm_unforgeable,
  ``ArkPrivacy.Oafe.Adaptor.oafe_leaf_adaptor_complete_exact,
  ``ArkPrivacy.Oafe.Adaptor.oafe_multi_hop_affine_secret_exact,
  ``ArkPrivacy.Oafe.Adaptor.oafe_forfeit_musig2_extract_exact,
  ``ArkPrivacy.Oafe.Adaptor.oafe_expiry_guard_fair_exchange,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_breaks_post_confirm_deadlock,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_partial_merge_hazard_counterexample,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_single_y_batch_eliminates_partial_merge,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_toy_nonvacuity,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_secp256k1_agm_unforgeability_raw,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_p521_agm_unforgeability_raw,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_equivocation_fraud_proof_sound,
  ``ArkPrivacy.Oafe.RoundSafety.oafe_omission_detected_by_fraud_proof,
  ``ArkPrivacy.SecpCert.secp_n_prime,
  ``ArkPrivacy.WhirComp.koala_ext10_size_pos,
  ``ArkPrivacy.WhirComp.sha384_bht_quantum_collision_bound
]
