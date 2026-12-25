//! `[H1]` Oblivious Adaptor-for-Forfeit Exchange (`HA-KVAC` OAFE).
//!
//! Eliminates flat `1 + N` connector outputs on `tx_round` (`154 vB` constant regardless of `N`)
//! and removes interactive Phase-3 mobile dropout (`100%` async post-confirmation completion)
//! with `O(1)` per-user bandwidth and zero new cryptographic assumptions beyond CMZ14 AGM + DDH +
//! BIP-340 / MuSig2 ROM.
//!
//! Submodules:
//! - [`tx`]: Zero-connector TRUC v3 Taproot `tx_round`, `HarkAdaptorLeafPolicy`, and `OldVtxo`
//! - [`round`]: `OafeCoordinator`, `OAFE-Expiry-Guard`, `ForfeitWalEntry`, and Phase 1–4 helpers
//!
//! All `HA-KVAC` cryptographic primitives live in the unified [`crate::kvac`] module and are
//! re-exported here for convenience.

pub mod round;
pub mod tx;

pub use crate::kvac::{
    check_single_root_batch, ha_build_reissue_request, ha_build_show_direct,
    ha_create_blind_issue_request, ha_issuer_blind_issue, ha_process_reissue,
    ha_reissue_output_ctx, ha_user_verify_and_unblind, ha_verify_blind_issue_request,
    ha_verify_show_direct, merge_weight, AntiDosPresentation, BlindIssueRequestBundle,
    HaBlindIssueRequest, HaBlindIssueResponse, HaBlindIssueUserState, HaCredential,
    HaIssuerPublicParams, HaIssuerSecretKey, HaReissueRequest, HaShowDirect, HaShowHidden,
    OafeReissueRequest, OafeReissueUserState, ReissueResult, ShowDirectBundle,
    MAX_OAFE_REISSUE_INPUTS, MAX_OAFE_REISSUE_OUTPUTS,
};
pub use round::{
    check_expiry_guard, oafe_input_attestation_digest, run_user_phase1_and_2b,
    run_user_phase4_forfeit, BatchState, ForfeitWalEntry, OafeCoordinator, OafePhase, OafeUserRun,
    Phase4ForfeitOutcome,
};
pub use tx::{
    asp_sign_all_leaf_adaptors, build_oafe_round_tx, complete_and_verify_leaf_claim,
    estimate_flat_connector_round_vsize, estimated_signed_vsize, verify_all_leaf_adaptors,
    HarkAdaptorLeafPolicy, OldVtxo, TRUC_V3_MAX_CHILD_VSIZE, TRUC_V3_MAX_PARENT_VSIZE,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
    use crate::secp_group::Secp256k1Group;
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use zeroize::Zeroize;

    fn ha_kvac_smoke_for_group<G: PrimeGroup>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let ctx = b"oafe-unit-smoke";
        let gens = crate::kvac::KvacGens::<G>::standard();
        let sk = HaIssuerSecretKey::<G>::random_locked(&mut rng);
        let pp = sk.public_params(&gens);

        let y = G::Scalar::random(&mut rng);
        let y_pt = G::Point::GENERATOR.smul(y);
        let (req, st, mut r1) =
            ha_create_blind_issue_request::<G, _>(&mut rng, 25_000, true, ctx).unwrap();
        r1.zeroize();
        assert!(ha_verify_blind_issue_request(&req, ctx));
        let resp =
            ha_issuer_blind_issue(&mut rng, &sk, &req, Some(y_pt), Some(y), ctx).unwrap();
        let cred = ha_user_verify_and_unblind(
            &pp,
            &req,
            &resp,
            &st,
            25_000,
            true,
            Some(y_pt),
            G::Scalar::ONE,
            G::Scalar::ZERO,
            Some([0x11; 32]),
            ctx,
        )
        .unwrap();
        let (show, alpha_out, beta_out) = ha_build_show_direct(&mut rng, &pp, &cred, ctx).unwrap();
        assert!(ha_verify_show_direct(&sk, &show, true, ctx));
        let t_secret = alpha_out.mul(y).add(beta_out);
        assert_eq!(G::Point::GENERATOR.smul(t_secret), show.t_pt.unwrap());
    }

    #[test]
    fn ha_kvac_smoke_secp256k1() {
        ha_kvac_smoke_for_group::<Secp256k1Group>(0x0AFE_0001);
    }

    #[cfg(feature = "p521")]
    #[test]
    fn ha_kvac_smoke_p521() {
        ha_kvac_smoke_for_group::<crate::p521_group::P521Group>(0x0AFE_0521);
    }
}
