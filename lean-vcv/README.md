# `lean-vcv/` — Split VCV-io Adaptive ROM Security Workspace

This separate Lake workspace (`leanprover/lean4:v4.36.0`, `VCVio` + Mathlib) proves **adaptive random-oracle, measure-theoretic, Generic Group Model, and VCV-io security reductions** for Bark-Shield while keeping [`../lean/`](../lean/) strictly zero-Mathlib (`< 2 s` incremental hot loop, **305 pure Lean 4 audited theorems**, `62` constructive, across 28 proof modules).

## Why a Split Workspace (`srcDir = "../lean"`)

`lakefile.toml` imports pure-Lean modules directly from `../lean/` (`ArkPrivacyLean.Group`, `ArkPrivacyLean.P521OrderPrimeCert`, `ArkPrivacyLean.SecpOrderPrimeCert`, `ArkPrivacyLean.TranscriptFraming`, `ArkPrivacyLean.AxiomAudit`) without duplicating any definitions or reproving `SECP_N` / `P521_N` primality:

- `BarkShieldVcv/Core/Oracle.lean` (2) — CALLA `Core/Oracle.lean` `game_liftComp` pattern + framed-domain RO disjointness bridged directly from `ArkPrivacy.TranscriptFraming.domain_inj`.
- `BarkShieldVcv/TwoRoleOracle.lean` (2) — `Roasbeef/libp521` two-role split-vs-shared ROM equivalence (`two_role_split_eq_shared`, `two_role_split_output_eq_shared`).
- `BarkShieldVcv/AdaptiveSchnorrAndAdaptor.lean` (8) — Unconditional `Fact (Nat.Prime ArkPrivacy.P521_N)` and `Fact (Nat.Prime ArkPrivacy.SECP_N)` bridged from the pure-Lean Pratt/Lucas certificates (`P521OrderPrimeCert.lean`, `SecpOrderPrimeCert.lean`), adaptive Pointcheval–Stern ROM EUF-CMA for generic, `ZMod P521_N`, and `ZMod SECP_N` Schnorr, and zero-loss VCV-io adaptor pre-signature completion ≤ DLog (`adaptor_complete_le_dlog`).
- `BarkShieldVcv/PedersenAndBulletproofBridge.lean` (5) — Measure-theoretic Vector-Pedersen perfect hiding (`vector_pedersen_perfect_hiding`), computational binding ≤ DLog + `1/|F|` for `BP51` (`64` slots) and `AggBP51` (`m = 4`, `256` slots), GGM binding bound `((q + 258).choose 2 + 1) / |F|`, and generic adaptive Fiat–Shamir Σ-protocol ROM extraction (`barkShield_sigma_adaptive_fs_bound`).
- `BarkShieldVcv/AdaptiveSigmaProtocols.lean` (17) — Generic `linearEqSigma` (`complete`, `speciallySound`, `hvzk`, `simCommitPredictability`, `knowledge_extraction`, `adaptive_euf_cma`) instantiated as fixed-statement/fixed-matrix adaptive-RO Fiat–Shamir across all 7 `kvac.rs` matrices (incl. `12×8` `honestIssueMatrix` with `t_x3_g` and `2×1` `ct1PedBindMatrix`, abstract `GenerableRelation hr`) plus concrete `SECP_N` and `P521_N` corollaries.
- `BarkShieldVcv/BulletproofMiddleFork.lean` (19) — Degree-2 / Vandermonde root extraction, `eight_distinct_has_four_nonzero_distinct_squares` (handling `±u` square collisions), arbitrary-`t0` `x`-fork, `bp_agg4_z_fork_extract` (`k_z = 6`), algebraic `(y, z, x)` middle-fork range extraction binding all 4 `vs : Fin 4 → F` (`bp51ForkSchedule ≤ 109/|F|`, `aggbp51M4ForkSchedule ≤ 318/|F|`).
- `BarkShieldVcv/AdaptiveKvacAgmRom.lean` (9) — Static non-adaptive KMA Pedersen-committed 7-entry `HA-KVAC` base table, 12-step non-circular monomial elimination (`haKvac_fresh_forgery_poly_nonzero`), VCV-io static GGM unforgeability bounds (`haKvac_static_ggm_unforgeability_bound`, `cmz14_unlocked_static_ggm_unforgeability_bound`, `secp256k1_`/`p521_` corollaries; full adaptive `P_cx0/P_x1/P_x2/E1_tilde/E2_tilde/s_asp` basis stays open).
- `BarkShieldVcv/MuSig2ConcurrentSecurity.lean` (12) — Tweaked MuSig2 adaptor completeness/extraction ≤ DLog (generic, `SECP_N`, `P521_N`), BIP-327 second-distinct weight collapse (`1/|F|`), rogue-key sum bound (`musig2_rogue_key_sum_bound`), forked linear DLog algebra (`musig2_forked_linear_dlog_algebra`; concurrent 2-nonce `O_MUSIG` OMDL stays open), and fixed-statement aggregated FS extraction bounds.
- `BarkShieldVcv/AdaptiveStealthGapDh.lean` (13) — Adaptive two-address stealth unlinkability in the lazy ROM: ideal zero advantage (`stealthTwoAddr_ideal_zero_adv`), identical-until-bad (`stealthTwoAddr_real_sub_ideal_le_bad`), explicit Gap-DH reduction with proved `≤ qH` DDH query bound (`stealthToGapDhRed_ddhQueryBound`), explicit `qH`-loss CDH reduction, and 6-scalar nonzero-sampling bridge (`+ 6/|F|` for `(s₀, b₀, s₁, b₁, r, t)` via `PrimeScalar::random` + `is_zero()`, noting `P ≠ O` adds `≤ 1/|F|` and `G →ₒ F` abstracts the framed RO input).
- `BarkShieldVcv/WhirMdsMaskFoundation.lean` (5) — Standalone base-field `F_p` Vandermonde MDS matrix invertibility and unconditional mask-oracle HVZK (`whir_mds_mask_unconditional_hvzk`), unconditional `Fact (Nat.Prime 2130706433)`, and KoalaBear specialization (live Rust `spartan_whir.rs` still uses empirical 3.125% subcube blinding; multi-round `F_p5` WHIR opening masking stays open).
- `BarkShieldVcv/Audit.lean` — `#print axioms` + compile-time `run_cmd ArkPrivacy.AxiomAudit.assertStandardAxioms` gate across all **92 audited declarations** (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` warnings).

## Building & Auditing

`ci.yml` runs a fast static audit of `Audit.lean` (verifying all 10 modules, zero forbidden tokens, and exact `92` `#print axioms` / `assertStandardAxioms` entries), while `scripts/verify_all.sh` runs full `lake build BarkShieldVcv` + `Audit.lean` compilation whenever `.lake/packages` is cached.

If you are on a fresh clone (without `.lake/packages` pre-seeded), fetch Mathlib's precompiled `.olean` cache first so builds take seconds instead of compiling Mathlib from source:

```bash
cd lean-vcv
lake exe cache get
lake build BarkShieldVcv
lake env lean -DwarningAsError=true BarkShieldVcv/Audit.lean
```

On machines with an existing local `VCVio` / Mathlib cache matching `lake-manifest.json`, seed `.lake/packages` with APFS/reflink copy-on-write before running `lake build BarkShieldVcv`.
