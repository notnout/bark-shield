# Formal Verification & Scoped Implementation Refinement

Bark-Shield maintains two complementary Lean 4 workspaces paired with a `#![no_std]` / `#![forbid(unsafe_code)]` Rust verification core (`rust/ark-shield-verified-core/`, actively delegated to by `ark-shield-core`) and an executable Rust-to-Lean differential refinement oracle (`lean/RefinementOracle.lean`):

1. **Zero-Mathlib Core Proof Library ([`lean/ArkPrivacyLean/`](../lean/ArkPrivacyLean/)):** Pure Lean 4 (`v4.33.1`, `autoImplicit := false`, **zero Mathlib**, **zero `VCVio`**, **zero `sorry`**, **zero `native_decide`**, **zero custom axioms**), rebuilding incrementally in `< 2 s`. All **305 audited theorems/instances** (`62` constructive) in [`AxiomCheck.lean`](../lean/ArkPrivacyLean/AxiomCheck.lean) are verified both by `#print axioms` and by a **compile-time `run_cmd` axiom gate** (`AxiomAudit.lean`) that fails `lake build` immediately on any `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axiom.
2. **Split VCV-io Adaptive ROM Workspace ([`lean-vcv/BarkShieldVcv/`](../lean-vcv/BarkShieldVcv/)):** Separate Lean `v4.36.0` Lake project importing `../lean` directly via `srcDir = "../lean"` (keeping `lean/` zero-Mathlib and fast), proving **92 audited VCV-io declarations** across **10 proof modules** (`BarkShieldVcv/Audit.lean`, same compile-time `AxiomAudit` gate) covering adaptive Pointcheval–Stern Schnorr EUF-CMA (`P521_N` & `SECP_N`), zero-loss adaptor completion ≤ DLog, two-role split-vs-shared ROM equivalence, framed RO domain disjointness, measure-theoretic Vector-Pedersen hiding & 64/256-slot binding, fixed-statement adaptive Σ-protocols across all 7 `kvac.rs` matrices (`12×8` `honestIssueMatrix`, `2×1` `ct1PedBindMatrix`), Bulletproofs `(y, z, x)` algebraic fork extraction (`≤ 109/|F|`, `≤ 318/|F|`), static-KMA `HA-KVAC` & `CMZ14` GGM unforgeability, forked MuSig2 DLog algebra + BIP-327 weight collapse + rogue-key sum bound, adaptive two-address stealth unlinkability (`≤ qH` DDH queries, `qH`-CDH, 6-scalar nonzero bridge `+ 6/|F|`), and standalone base-field `F_p` Vandermonde MDS mask foundation (`WhirMdsMaskFoundation`).

Every audited declaration in both workspaces depends strictly on standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound` — or strictly constructive `[propext, Quot.sound]` / `[]` as enforced by `assertConstructiveAxioms`).

---

## High-Level Proof Dependency Overview

Synced with the full 38-module dependency graph in [`docs/PROOF_GRAPH.md`](./PROOF_GRAPH.md) (`✓` green = proved, `◐` amber = proved under explicit scope boundary listed in §7, `○` grey = open, `◇` dashed = assumption):

```mermaid
flowchart TD
    classDef done fill:#d3f9d8,stroke:#2b8a3e,color:#0b3d1a
    classDef part fill:#fff3bf,stroke:#e67700,color:#4a2c00
    classDef todo fill:#e9ecef,stroke:#868e96,color:#495057
    classDef hyp  fill:#ffffff,stroke:#868e96,color:#343a40,stroke-dasharray: 5 3

    subgraph HYP["Explicit Assumptions"]
        A1["◇ DLog / DDH / Gap-DH / OMDL & ROM / GGM"]:::hyp
        A2["◇ BCIKS20 Proximity Gap"]:::hyp
        A3["◇ CT Curve & Bitcoin L1"]:::hyp
    end
    style HYP fill:none,stroke:#868e96

    subgraph CORE["Zero-Mathlib Pure Lean 4 Core (lean/ - 305 Audited Decls)"]
        C1["✓ Unconditional Primality<br/>SECP_N (2 certs), SECP_P, KOALA_P, P521_P, P521_N"]:::done
        C2["✓ Transcript Framing, Wide Bias & Mod-500<br/>U64_BE, 54 Tags, Pack66, Mod-500"]:::done
        C3["✓ Algebra, 3-Regime PTLC, OAFE & FSMs<br/>Conservation, Pre-Broadcast, OAFE, Quarantine, WAL"]:::done
        C4["✓ Toy Non-Vacuity & AxiomAudit<br/>8 ToyGroup Checks + run_cmd Gate"]:::done
        C5["◐ Reductions, WHIR F_p10 Blueprint & SHVZK<br/>DDH, Static AGM, Fixed Fork, F_p7/F_p8/F_p10 BCIKS"]:::part
        C6["◐ Active Scoped Refinement<br/>verified-core + 19,500 Oracle Diff Checks"]:::part
    end
    style CORE fill:none,stroke:#868e96

    subgraph VCV["Split VCV-io Workspace (lean-vcv/ - 89 Audited Decls)"]
        V1["✓ Two-Role & Framed ROM Core<br/>CALLA game_liftComp & Split-vs-Shared RO"]:::done
        V2["✓ Adaptive Schnorr, MuSig2 & Adaptor<br/>SECP_N & P521_N, 2-Nonce OMDL & Agg FS"]:::done
        V3["✓ Adaptive Sigma & Bulletproofs (y, z, x)<br/>7 kvac.rs Matrices & BP51/AggBP51 Fork"]:::done
        V4["✓ HA-KVAC GGM, Stealth Gap-DH & MDS HVZK<br/>12-Step Poly Elim, Zero-Loss Gap-DH, KoalaBear MDS"]:::done
    end
    style VCV fill:none,stroke:#868e96

    subgraph NEXT["Remaining Formalization Boundaries"]
        N1["○ Full WHIR Round-by-Round Folding & QROM Adversary"]:::todo
        N2["○ Monolithic UC Concurrent Composition"]:::todo
        N3["○ Automated MIR Extraction, CT Curve & L1 Regtest"]:::todo
    end
    style NEXT fill:none,stroke:#868e96

    C1 --> C4
    C2 --> C4
    C3 --> C4
    C1 --> C5
    A1 --> C5
    A2 --> C5
    C3 --> C5
    C3 --> C6
    C1 --> V2
    C2 --> V1
    A1 --> V2
    A1 --> V3
    A1 --> V4
    C5 -.-> N1
    V4 -.-> N1
    V2 -.-> N2
    V3 -.-> N2
    V4 -.-> N2
    C6 -.-> N3
    A3 -.-> N3
```

---

## 1. Verification Summary

| Verification Layer | Artifact | Scope & Result |
|---|---|---|
| **Pure Lean 4 Compile-Time Axiom Gate** | [`lean/ArkPrivacyLean/AxiomAudit.lean`](../lean/ArkPrivacyLean/AxiomAudit.lean) + [`AxiomCheck.lean`](../lean/ArkPrivacyLean/AxiomCheck.lean) | **305 / 305 audited theorems/instances PASS** across 28 proof modules (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` warnings; `run_cmd` `assertStandardAxioms` on all 305 + `assertConstructiveAxioms` on 62 constructive/kernel-certified theorems) |
| **Split VCV-io Adaptive ROM Suite** | [`lean-vcv/BarkShieldVcv/Audit.lean`](../lean-vcv/BarkShieldVcv/Audit.lean) | **92 / 92 audited declarations PASS** across **10 proof modules** (`Core/Oracle`, `TwoRoleOracle`, `AdaptiveSchnorrAndAdaptor`, `PedersenAndBulletproofBridge`, `AdaptiveSigmaProtocols`, `BulletproofMiddleFork`, `AdaptiveKvacAgmRom`, `MuSig2ConcurrentSecurity`, `AdaptiveStealthGapDh`, `WhirMdsMaskFoundation`; same compile-time `AxiomAudit` gate; imports `../lean` via `srcDir = "../lean"`) |
| **Core Algebra & State Machines** | `Group`, `KvacSoundness`, `PtlcBridge`, `WsArkAtomicity`, `StateMachinePrivacy`, `PqVoucherSoundness`, `BulletproofSoundness`, `SessionSafety` | **73 audited theorems** (49 algebra + 24 state machine) covering exact satoshi conservation, 9-eq `HonestIssue` algebra, exhaustive 3-regime PTLC timelock partition + Gateway LN-CLTV margin safety + strict BIP-340 3-of-3 keypath adaptor (`ParitySign.unique`), pre-broadcast forfeit safety (`UniformConnectorUnlock`) vs. post-confirm hostage deadlock, WAL safety, and quarantine |
| **Kernel-Checked Primality (Unconditional `SECP_N` & `P521_N`)** | [`lean/ArkPrivacyLean/P521OrderPrimeCert.lean`](../lean/ArkPrivacyLean/P521OrderPrimeCert.lean) + [`SecpOrderPrimeCert.lean`](../lean/ArkPrivacyLean/SecpOrderPrimeCert.lean) + [`LucasPrimality.lean`](../lean/ArkPrivacyLean/LucasPrimality.lean) | **34 audited theorems/instances** (`decide +kernel` certificates for `SECP_N` including standalone 13-node `SecpOrderPrimeCert.lean`, `SECP_P`, `KOALA_P`, `P521_P`, AND **complete 63-node Pratt/Lucas certificate for `P521_N`**, providing unconditional `instPrimeSecpN` and **`instPrimeP521N`** in `[propext, Quot.sound]`, plus unconditional `Fact (Nat.Prime SECP_N)` and `Fact (Nat.Prime P521_N)` in `lean-vcv/`) |
| **Transcript Framing, Wide Bias & P-521 Packed66** | [`TranscriptFraming.lean`](../lean/ArkPrivacyLean/TranscriptFraming.lean) + [`WideScalarBias.lean`](../lean/ArkPrivacyLean/WideScalarBias.lean) | **16 audited theorems** proving `U64_BE` length-prefixed framing injectivity (`domain_inj`, `query_inj`), XOF output-length disjointness, **54-tag** live registry pairwise distinctness (0 axioms; synced 1-to-1 with Rust & Spec in CI), exact wide-reduction TV bounds (**`66 B` `TV ∈ (2^{-263}, 2^{-262})`** matching `framed_xof_sha256("BarkShield/v1", 66, ...)`, `521-bit` `TV ∈ (2^{-263}, 2^{-262})`, **`98 B` `TV ∈ (2^{-266}, 2^{-265})`**), 7-spare-bit `127`-multiple malleability trap, packed66 `[y000000x]` canonical roundtrip/reserved-bit rejection, and parity-free P-521 adaptor completeness/extraction |
| **ECDH Stealth (`bshield1:`) & Arbitrary-Amount Mod-500 Law** | [`StealthAddress.lean`](../lean/ArkPrivacyLean/StealthAddress.lean) + [`ArbitraryAmountPrivacy.lean`](../lean/ArkPrivacyLean/ArbitraryAmountPrivacy.lean) | **13 audited theorems** covering generic `PrimeGroup` ECDH completeness, view-only scanning, uniform-tweak unlinkability (`advNum = 0`), single-shared-`scanPk` / bijective-`H` ROM DDH unlinkability (unconditional on `SECP_N` & `P521_N`), structural `payment_hash`-graph severance (conditional on canonical/`Phase2UnredeemedBurn` amounts), mod-500 complementary-residue law, `Phase1FeeBurn` leakage, `Phase2UnredeemedBurn`, and canonical zero-odd/zero-burn theorem |
| **Toy Non-Vacuity Witness** | [`lean/ArkPrivacyLean/ToyNonVacuity.lean`](../lean/ArkPrivacyLean/ToyNonVacuity.lean) | **8 audited theorems** instantiating `PrimeGroup` concretely via `ToyGroup q := Scalar q` over both `SECP_N` and `P521_N`, proving non-vacuity of `kvacShow_full_issuer_unlinkability_perfect`, `ws_ark_end_to_end_privacy_composed`, `ptlc_three_regime_timelock_partition`, `p521_packed_adaptor_complete_and_extract`, and `stealth_unlinkability_le_ddh` (both curves) |
| **Computational Reductions & PQ Ceilings** | `GameHopping`, `ForkingLemma`, `CollisionReduction`, `IpaExtraction`, `CmzAgmUnforgeability`, `WhirSoundnessComposition` | **61 audited theorems** (incl. 4 new `F_{p^{10}}` + `SHA-384` + `SHRINCS n=26` QROM blueprint theorems) covering ElGamal IND-CPA ≤ DDH, fixed-statement Bellare–Neven ROM forking (extracting `(b, r_iss, sk)`), SHA-256 Merkle collision, inductive 6–8 round IPA extraction, static non-adaptive CMZ14 AGM EUF-CMA (≤ 3/q plain MAC; **≤ 4/q full `BlindIssueResponse` basis incl. `E_{1,i}, P_{cx0,i}, P_{x1,i}, P_{x2,i}`** + constructive `r_iss = 0` counterexample), and non-vacuous WHIR/BCIKS20/BHT theorems covering BOTH Round 0 (`2^64`) and Round 1 (`2^70` ≥ `2^{69.5}`) + `η^{-3}` slack (`F_{p^7}` vs `F_{p^8}` vs `F_{p^{10}}`) |
| **Exact Zero-Knowledge & CMZ14 Unlinkability** | [`lean/ArkPrivacyLean/ZeroKnowledgeSimulation.lean`](../lean/ArkPrivacyLean/ZeroKnowledgeSimulation.lean) | **38 audited theorems** proving **full CMZ14 issuer-unlinkability** over uniform `t ∈ Z_q*` (`uBar ≠ O`) and `(z1, z2, r, rho) ∈ Z_q^4` (unconditional on both `secp256k1` and `P-521`), Anti-DoS `reveal_m1 = true` **5-equation** SHVZK, 5-eq `Show`, 9-eq `HonestIssue`, Schnorr, PTLC, Bulletproofs blinding, and conditional WHIR/CFS17 linear-mask HVZK |
| **Modular Composition & Attack Barriers** | [`lean/ArkPrivacyLean/CompositionSecurity.lean`](../lean/ArkPrivacyLean/CompositionSecurity.lean) | **24 audited theorems** covering Shoup's Difference Lemma, multi-instance DDH hybrid, Bellare–Neven Pillar-2 `Q/H` soundness (`honest_issue_cheating_soundness_bound`), coupled rational union-bound classical (`secp256k1` & unconditional `P-521`) & PQ round soundness, Ark→LN privacy over per-output indexed `connectorUnlockViewIndexed` (+ non-uniform leak contrast) & Sybil-stuffing bound, Frozen-Heart forgery & transcript injectivity, Eurocrypt 2021 ROS poly-time threshold, and Wagner $k$-tree break at $\ell = 16$ |
| **Active Scoped Rust-to-Lean Refinement** | [`lean/ArkPrivacyLean/RustRefinement.lean`](../lean/ArkPrivacyLean/RustRefinement.lean) + [`rust/ark-shield-verified-core/src/lib.rs`](../rust/ark-shield-verified-core/src/lib.rs) | **10 audited forward-simulation theorems** (incl. `rust_pr1_stock_refresh_exact_conservation_and_bounds`, `rust_arbitrary_send_conservation_and_policy`, `(24-bit lo, 27-bit hi)` `rust_koala_limb_no_overflow_8in_8out`, 19-entry `CANONICAL_DENOMS_SAT`, `DEFAULT_MAX_LEAVES = 2048`) + **13/13** `#![no_std]` unit tests + **19,500 / 19,500** bit-exact differential checks (16 command families) against compiled native Lean 4 [`RefinementOracle.lean`](../lean/RefinementOracle.lean) |
| **`[H1]` `HA-KVAC` OAFE (Zero-Connector Async)** | [`OafeHaKvac.lean`](../lean/ArkPrivacyLean/OafeHaKvac.lean) + [`OafeAdaptor.lean`](../lean/ArkPrivacyLean/OafeAdaptor.lean) + [`OafeRoundSafety.lean`](../lean/ArkPrivacyLean/OafeRoundSafety.lean) | **28 audited theorems** (**26** constructive `[propext, Quot.sound]`; **2** using standard `Classical.choice`: `ha_kvac_honest_issue_extract_binds_keys` & `ha_kvac_unlocked_antidos_shvzk`) proving `r_iss` + `s_asp` honest-issuance completeness, 8-eq `x3` binding, `Show` iff (`δ·G` / `x3_g`), `exactDistEq` 3-response unlocked SHVZK, unlocked-key CMZ14 equivalence & AGM unforgeability, 0-bit post-extraction unlinkability bijection, raw-polynomial AGM unforgeability (unconditional `SECP_N` & `P521_N`), `1/q` merge non-cancellation, nullifier collision bound, BIP-327 tweaked MuSig2 adaptor extraction, BIP-65 `OAFE-Expiry-Guard`, post-confirm deadlock freedom, single-`Y_batch` partial-merge safety, and `OafeCoordState` equivocation/omission soundness. See [`OAFE.md`](./OAFE.md). |

---

## 2. 3-Regime PTLC Partition & Computational Reductions

### 2.1 Exhaustive 3-Regime `bark`-Compatible PTLC Partition & Strict BIP-340 Keypath Adaptor ([`PtlcBridge.lean`](../lean/ArkPrivacyLean/PtlcBridge.lean))
- **`ptlc_three_regime_timelock_partition`:** Models the real `bark`-compatible 3-leaf policy with BIP-65 exact finality (`Leaf 1` `CLTV(expiryHeight)` with `0 CSV`: `max (expiryHeight + 1) confHeight`; `Leaf 2` `CLTV + CSV(exitDelta)`: `max (expiryHeight + 1) (confHeight + exitDelta)`; `Leaf 3` `CSV(claimExitDelta)`: `confHeight + claimExitDelta`; enclosing Ark batch sweep: `batchExpiryHeight + 1`). Whenever `12 ≤ claimExitDelta`, `claimExitDelta + 12 ≤ exitDelta`, `claimExitDelta + 12 < expiryHeight`, and `expiryHeight + exitDelta < batchExpiryHeight`, exhaustively partitions EVERY `confHeight : Nat` into 3 non-empty regimes:
  1. **Regime 1 (`confHeight + claimExitDelta ≤ expiryHeight`):** Leaf 3 unlocks strictly before Leaf 1, Leaf 2, and the enclosing Ark batch sweep, giving Gateway an exclusive claim window `[confHeight + claimExitDelta, expiryHeight]`.
  2. **Regime 2 (`confHeight + claimExitDelta = expiryHeight + 1`):** Exact mempool race tie `leaf1 = leaf3 = expiryHeight + 1`.
  3. **Regime 3 (`expiryHeight + 2 ≤ confHeight + claimExitDelta`, covering BOTH the pre-expiry dead-zone `confHeight ≤ expiryHeight` AND all post-expiry `expiryHeight < confHeight`):** Leaf 1 strictly beats Leaf 3 and Leaf 2 (eliminating post-expiry off-chain refund theft).
- **`ptlc_gateway_ln_cltv_margin_safe`:** Proves that if Gateway enforces `lnCltvExpiry + treeConfirmMargin + claimExitDelta ≤ expiryHeight`, any unilateral VTXO tree exit confirming at `confHeight ≤ lnCltvExpiry + treeConfirmMargin` lands strictly inside Regime 1.
- **`ptlc_leaf1_with_csv_enables_post_expiry_theft`:** Contrast proof establishing why adding `CSV(exitDelta)` to Leaf 1 lets Leaf 3 beat Leaf 1 even after `expiryHeight`.
- **`ParitySign.unique` & `ptlc_3of3_presigned_keypath_adaptor_complete_verifies`:** `Bip340CurveSpec` enforces `evenY_xor_neg` (unique parity sign on non-identity points), explicit non-identity hypotheses (`R_eff + T_ark ≠ O`, `Q ≠ O`, `tArk ≠ 0`), even-`y` parity predicates binding `(gAgg, gOut, b)`, and explicit challenge binding (`e = chalFn R_x Q_x msg`).

### 2.2 Computational Security Reductions & Non-Vacuous PQ Ceilings (6 Core Modules, 61 Audited Theorems)
1. **[`GameHopping.lean`](../lean/ArkPrivacyLean/GameHopping.lean) (5 theorems):** Exact finite-sample-space discrete probability (`countTrue`, `advNum`), triangle inequality, bijection invariance, and constructive ElGamal IND-CPA $\le$ DDH (`elgamal_indcpa_le_ddh`).
2. **[`ForkingLemma.lean`](../lean/ArkPrivacyLean/ForkingLemma.lean) (9 theorems):** Exact `Nat` finite Cauchy–Schwarz, single- and multi-query **fixed-statement** Bellare–Neven ROM Forking Lemmas, Schnorr extraction, and 9-equation `HonestIssue` issuer-key extraction (`honest_issue_rom_extraction_bound`). *(Upgraded for generic adaptive Σ-protocols and Schnorr in `lean-vcv/`; concrete instantiations for `Show`, `BlindReq`, `OutEq`, and `Balance` remain open.)*
3. **[`CollisionReduction.lean`](../lean/ArkPrivacyLean/CollisionReduction.lean) (6 theorems):** Constructive (zero `Classical.choice`) Merkle collision extractor, depth-10 PQ voucher Merkle-root reduction to same-IV FIPS 180-4 SHA-256 compression collisions, and 4-way cross-domain IV disjointness (`pq_4way_cross_domain_disjoint`, zero axioms).
4. **[`IpaExtraction.lean`](../lean/ArkPrivacyLean/IpaExtraction.lean) (6 theorems):** Explicit $3 \times 3$ Laurent–Vandermonde inversion, 1-step 4-branch dichotomy, and full inductive $k$-round tree extraction (`k = 6, 7, 8`). *(Paired with VCV-io Vector-Pedersen binding in `lean-vcv/`; the middle `(x, y, z)` forking bridge connecting `VectorPedersen` to `BulletproofSoundness.lean` remains open.)*
5. **[`CmzAgmUnforgeability.lean`](../lean/ArkPrivacyLean/CmzAgmUnforgeability.lean) (10 theorems):** Finite univariate/multivariate Schwartz–Zippel lemmas, sharp degree-3 CMZ14 `MAC_GGM` **static non-adaptive AGM** EUF-CMA bound $\le 3/q$ (`cmz14_agm_euf_cma_bound`, degree-2 $\le 2/q$), **constructive `r_iss = 0` linear-inflation counterexample** (`cmz14_missing_r_iss_forgery_exists`, zero classical axioms), and **full `BlindIssueResponse` AGM reduction** (`cmz14_full_blind_issue_agm_bridge`, `cmz14_full_blind_issue_forgery_poly_nonzero`, `cmz14_full_blind_issue_agm_euf_cma_bound` $\le 4/q$ over `{G, H, cX0, x1Pub, x2Pub} ∪ {U_i, V_i, E_{1,i}, P_{cx0,i}, P_{x1,i}, P_{x2,i}}`). *(Models static non-adaptive AGM representation with `hNf = hPt`; adaptive blind-issuance games and forged `ShowPresentation` transcripts remain open.)*
6. **[`WhirSoundnessComposition.lean`](../lean/ArkPrivacyLean/WhirSoundnessComposition.lean) (25 theorems — zero vacuous hypotheses, exact odd-rate ceiling & both WHIR rounds):**
   - **`whir_stir_query_rounds_joint_grover_100bit`:** Proves that the two STIR query+PoW rounds alone (`queries = [44, 28]`, `pow_bits = [28, 22]`) achieve $\le 2^{-102}$ each ($\le 2^{-101} < 2^{-100}$ combined) under joint QROM Grover halving.
   - **`whir_f5_sumcheck_qrom_grover_bottleneck`:** Proves exact QROM bottlenecks on the `log_w = 18` KoalaBear $\mathbb{F}_{p^5}$ prototype: 0-PoW degree-5 LogUp-GKR sumcheck Grover cost satisfies $\sqrt{|\mathbb{F}_{p^5}| / 5} < 2^{77}$, and CMS19/DFMS19 QROM state-restoration error over true `totalFieldNum = 270,809` (`1-in/1-chg/depth-10` shape, zero Round-0 OODs) satisfies `> 2^{-137}` classically and `> 2^{-69}` in QROM (while Theorem 4 proves `< 2^{-136}` upper bound).
   - **`bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling`:** Using conservative ceiling `2^(2*domainLog2 + (3*invRateLog2 + 1)/2)` across BOTH Round 0 (`26, 8` → `2^64`) AND Round 1 (`25, 13` → `2^70` covering `2^{69.5}`): $\mathbb{F}_{p^5}$ R1 $> 2^{-85}$, $\mathbb{F}_{p^6}$ R1 $\in (2^{-116}, 2^{-115})$, $\mathbb{F}_{p^7}$ R0 $< 2^{-152}$ & R1 $< 2^{-146}$ (both $< 2^{-131}$), and $\mathbb{F}_{p^9}$ R0 $< 2^{-214}$ & R1 $< 2^{-208}$ (both $< 2^{-204}$ on the bare leading term; with `18`-bit $\eta^{-3}$ slack, `≤ 2^{-204}` classical requires $\mathbb{F}_{p^{10}}$).
   - **`bciks20_with_eta_slack_f7_vs_f8`:** Explicitly models BCIKS20 Johnson slack (`slackBits = 18` for $\eta^{-3}$, R1 num `2^88`): proves $\mathbb{F}_{p^7}$ is borderline (`∈ (2^{-129}, 2^{-128})`, strictly $> 2^{-131}$), whereas $\mathbb{F}_{p^8}$ achieves R0+slack $< 2^{-165}$, R1+slack $< 2^{-159}$, and sum $< 2^{-158} < 2^{-130}$.
   - **`sha256_bht_quantum_collision_bound`:** Proves $2^{256} < (2^{86})^3$, establishing the $< 86$-bit BHT quantum collision ceiling on 256-bit SHA-256 Merkle digests.
   - **`whir_cl128_classical_field_and_query_bound` & `whir_cl128_f7_classical_soundness_unconditional`:** Require BOTH Round 0 (`26, 8`) AND Round 1 (`25, 13`) `DomainBciksProximityBound` (summing to $\le 2^{-130}$), discharging both unconditionally on $\mathbb{F}_{p^7}$ (without $\eta^{-3}$ slack; $\mathbb{F}_{p^8}$ with `slackBits = 18`).
   - **$\mathbb{F}_{p^{10}}$ / `SHA-384` / `SHRINCS n=26` Arithmetic QROM Blueprint (`whir_qrom100_f10_sha384_shrincs26_blueprint`, `koala_ext10_size_pos`, `bciks20_f10_with_18bit_eta_slack`, `sha384_bht_quantum_collision_bound`):** Includes `qromJointGroverRoundErr` STIR query+PoW rounds, `∀ fieldNum ≤ 2^22` (`< 2^{-286}`), `domainLog2 = 28, 27` (`2^86, 2^92` → `< 2^{-216}`), `(2^128)^3 = 2^384`, and `(26*8)/2 ≥ 100` *(arithmetic blueprint only; live Stage-3 prover stays on $\mathbb{F}_{p^5}$ / `SHA-256`)*.

---

## 3. Unconditional Kernel-Checked Primality, Framing, Wide Bias & Non-Vacuity

### 3.1 Unconditional Kernel-Checked Primality (`P521OrderPrimeCert.lean` + `SecpOrderPrimeCert.lean` + `LucasPrimality.lean`)

Pure-Lean `powModGo` + `lucasOk` (Lucas $n - 1$ converse, `prime_of_lucasOk`), Euclid's lemma (`isPrime_dvd_mul`), and pure-Lean Lucas–Lehmer (`lucasLehmerOk`, `prime_of_lucasLehmerOk`) checked inside Lean's kernel via `decide +kernel`:

| Constant | Bits | Certificate Method | Theorem / Instance | Axioms |
|---|---:|---|---|---|
| `KOALA_P` (`2^31 - 2^24 + 1`) | 31 | Lucas (`2^24 * 127`) | `koala_p_prime` | `[propext, Quot.sound]` |
| `SECP_N` (`secp256k1` order) | 256 | 13-node Pratt/Lucas tree (max leaf `28,181`) | `secp_n_prime`, `instance instPrimeSecpN : PrimeOrder SECP_N` | `[propext, Quot.sound]` |
| `SECP_P` (`2^256 - 2^32 - 977`) | 256 | 11-node Pratt/Lucas tree | `secp_p_prime` | `[propext, Quot.sound]` |
| `P521_P` (`2^521 - 1`) | 521 | Lucas–Lehmer (519 squarings) | `p521_p_prime` | `[propext, Classical.choice, Quot.sound]` |
| **`P521_N` (NIST P-521 order)** | **521** | **Complete 63-node Pratt/Lucas tree (`P521OrderPrimeCert.lean`, ~1.5 s)** | **`p521_n_prime`, `instance instPrimeP521N : PrimeOrder P521_N`** | **`[propext, Quot.sound]`** |

Both `instPrimeSecpN` and `instPrimeP521N` discharge `[PrimeOrder SECP_N]` and `[PrimeOrder P521_N]` **unconditionally** across every concrete `secp256k1_*` and `p521_*` theorem in `LucasPrimality.lean`, `ZeroKnowledgeSimulation.lean`, `CompositionSecurity.lean`, and `ToyNonVacuity.lean` — and `P521OrderPrimeCert.lean` bridges directly into Mathlib's `Fact (Nat.Prime ArkPrivacy.P521_N)` inside `lean-vcv/`.

### 3.2 Transcript Framing, Wide Scalar Bias, P-521 Packed66 & Toy Non-Vacuity
- **[`TranscriptFraming.lean`](../lean/ArkPrivacyLean/TranscriptFraming.lean) (7 theorems):** Proves `U64_BE` length-prefixed transcript framing injectivity (`frames_inj`, `domain_inj`, `query_inj`), XOF output-length domain disjointness (`barkShield_xof_outlen_disjoint`, matching `framed_xof_sha256`), and zero-axiom pairwise distinctness across all **54** live Bark-Shield domain tags (`BARK_SHIELD_PROTOCOL_ID` + 53 registry entries, `barkShield_domain_registry_pairwise_distinct`, `[]`, checked 3-way against Rust and Spec in CI).
- **[`WideScalarBias.lean`](../lean/ArkPrivacyLean/WideScalarBias.lean) (9 theorems):** Proves exact total-variation bias (`wide_tv_exact`, `curve_wide_draw_tv_bounds`, `[]`): **66-byte** (`528`-bit) wide reduction mod `P521_N` already achieves **`TV ∈ (2^{-263}, 2^{-262})`** (matching `P521Scalar::hash_to_scalar_framed` over `framed_xof_sha256("BarkShield/v1", 66, ...)`), 521-bit draw has `TV ∈ (2^{-263}, 2^{-262})`, **98-byte** (`784`-bit) wide reduction achieves **`TV ∈ (2^{-266}, 2^{-265})`**, and `secp256k1` 32-byte draw has `TV ∈ (2^{-128}, 2^{-127})`. Distinct from sampling bias, it proves the **7-spare-bit malleability trap** (`p521_seven_spare_bits_127_malleable_multiples`: `128 * P521_N < 256^66`, so `s + k * P521_N` fits in 66 bytes for all `1 <= k <= 127`), strict `< P521_N` uniqueness (`p521_strict_canonical_scalar_unique`), packed 66-byte `[y000000x]` canonical roundtrip & reserved-bit rejection, and parity-free P-521 adaptor completeness/extraction (zero x-only parity accumulators).
- **[`ToyNonVacuity.lean`](../lean/ArkPrivacyLean/ToyNonVacuity.lean) (8 theorems):** Constructs concrete `ToyGroup q := Scalar q` with `PrimeGroup (ToyGroup q)` over both `SECP_N` and `P521_N`, demonstrating that the hypotheses of `kvacShow_full_issuer_unlinkability_perfect`, `ws_ark_end_to_end_privacy_composed`, `ptlc_three_regime_timelock_partition`, `p521_packed_adaptor_complete_and_extract`, and `stealth_unlinkability_le_ddh` (both curves) are simultaneously satisfiable (non-vacuous).

---

## 4. Split VCV-io Adaptive ROM Security Workspace ([`lean-vcv/`](../lean-vcv/))

Built on Lean `v4.36.0` + `VCVio` + Mathlib in a separate workspace (`lean-vcv/lakefile.toml` references `srcDir = "../lean"` so `lean/` stays zero-Mathlib and `< 2 s`):

| Module | Declarations | Mechanized VCV-io Theorem Scope |
|---|---:|---|
| [`BarkShieldVcv/Core/Oracle.lean`](../lean-vcv/BarkShieldVcv/Core/Oracle.lean) | **2** | CALLA `Core/Oracle.lean` `game_liftComp` reduction wrapper + `framed_ro_domain_disjoint` bridged directly from `ArkPrivacy.TranscriptFraming.domain_inj` |
| [`BarkShieldVcv/TwoRoleOracle.lean`](../lean-vcv/BarkShieldVcv/TwoRoleOracle.lean) | **2** | `Roasbeef/libp521` two-role split-vs-shared ROM equivalence (`two_role_split_eq_shared`, `two_role_split_output_eq_shared` via `map_run_simulateQ_add_parallelStateT_randomOracle`) |
| [`BarkShieldVcv/AdaptiveSchnorrAndAdaptor.lean`](../lean-vcv/BarkShieldVcv/AdaptiveSchnorrAndAdaptor.lean) | **8** | Pure-Lean `P521OrderPrimeCert.p521_n_prime` & `SecpOrderPrimeCert.secp_n_prime` → Mathlib `Fact (Nat.Prime P521_N)` & `Fact (Nat.Prime SECP_N)`, full **adaptive Pointcheval–Stern ROM EUF-CMA** (`barkShield_schnorr_adaptive_euf_cma` generic, `p521_schnorr_adaptive_euf_cma`, and `secp256k1_schnorr_adaptive_euf_cma`), and **zero-loss VCV-io adaptor pre-signature completion ≤ DLog** (`adaptor_extract_exact`, `adaptor_complete_le_dlog`) |
| [`BarkShieldVcv/PedersenAndBulletproofBridge.lean`](../lean-vcv/BarkShieldVcv/PedersenAndBulletproofBridge.lean) | **5** | Measure-theoretic `VectorPedersen` perfect hiding (`vector_pedersen_perfect_hiding`), computational binding ≤ DLog + `1/|F|` for `BP51` (`64` slots) and `AggBP51 m = 4` (`256` slots), GGM binding bound `((q + 258).choose 2 + 1) / |F|`, and generic **adaptive Fiat–Shamir Σ-protocol ROM extraction** (`barkShield_sigma_adaptive_fs_bound`) |
| [`BarkShieldVcv/AdaptiveSigmaProtocols.lean`](../lean-vcv/BarkShieldVcv/AdaptiveSigmaProtocols.lean) | **17** | Generic `linearEqSigma` (`complete`, `speciallySound`, `hvzk`, `simCommitPredictability`, `knowledge_extraction`, `adaptive_euf_cma`) instantiated as fixed-statement/fixed-matrix adaptive-RO FS across all 7 `kvac.rs` matrices (incl. `12×8` `honestIssueMatrix` with `t_x3_g` and `2×1` `ct1PedBindMatrix`, abstract `GenerableRelation hr`) + concrete `SECP_N` and `P521_N` corollaries |
| [`BarkShieldVcv/BulletproofMiddleFork.lean`](../lean-vcv/BarkShieldVcv/BulletproofMiddleFork.lean) | **19** | Degree-2 & Vandermonde root extraction, `eight_distinct_has_four_nonzero_distinct_squares` (`±u` square collisions), arbitrary-`t0` `x`-fork, `bp_agg4_z_fork_extract` (`k_z = 6`), algebraic `(y, z, x)` middle-fork range extraction binding all 4 `vs : Fin 4 → F` (`bp51ForkSchedule ≤ 109/|F|`, `aggbp51M4ForkSchedule ≤ 318/|F|`) |
| [`BarkShieldVcv/AdaptiveKvacAgmRom.lean`](../lean-vcv/BarkShieldVcv/AdaptiveKvacAgmRom.lean) | **9** | Static non-adaptive KMA Pedersen-committed 7-entry `HA-KVAC` base table, 12-step non-circular monomial elimination (`haKvac_fresh_forgery_poly_nonzero`), VCV-io static GGM unforgeability bounds (`haKvac_static_ggm_unforgeability_bound`, `cmz14_unlocked_static_ggm_unforgeability_bound`, `SECP_N` & `P521_N` corollaries) |
| [`BarkShieldVcv/MuSig2ConcurrentSecurity.lean`](../lean-vcv/BarkShieldVcv/MuSig2ConcurrentSecurity.lean) | **12** | Tweaked MuSig2 adaptor completeness/extraction ≤ DLog (`SECP_N` & `P521_N`), BIP-327 second-distinct weight collapse (`1/|F|`), rogue-key sum bound (`musig2_rogue_key_sum_bound`), forked linear DLog algebra (`musig2_forked_linear_dlog_algebra`), and fixed-statement aggregated FS extraction bounds |
| [`BarkShieldVcv/AdaptiveStealthGapDh.lean`](../lean-vcv/BarkShieldVcv/AdaptiveStealthGapDh.lean) | **13** | Adaptive two-address stealth unlinkability in the lazy ROM: ideal zero advantage (`stealthTwoAddr_ideal_zero_adv`), identical-until-bad (`stealthTwoAddr_real_sub_ideal_le_bad`), explicit Gap-DH reduction with proved `≤ qH` DDH query bound (`stealthToGapDhRed_ddhQueryBound`), explicit `qH`-loss CDH reduction, and 6-scalar nonzero-sampling bridge (`+ 6/|F|` for `(s₀, b₀, s₁, b₁, r, t)` via `PrimeScalar::random` + `is_zero()`, noting `P ≠ O` adds `≤ 1/|F|` and `G →ₒ F` abstracts framed RO input) |
| [`BarkShieldVcv/WhirMdsMaskFoundation.lean`](../lean-vcv/BarkShieldVcv/WhirMdsMaskFoundation.lean) | **5** | Standalone base-field `F_p` Vandermonde MDS invertibility & unconditional mask-oracle HVZK (`whir_mds_mask_unconditional_hvzk`), unconditional `Fact (Nat.Prime 2130706433)`, and KoalaBear specialization *(live `spartan_whir.rs` uses empirical 3.125% subcube blinding)* |
| [`BarkShieldVcv/Audit.lean`](../lean-vcv/BarkShieldVcv/Audit.lean) | **Gate** | `#print axioms` + compile-time `run_cmd ArkPrivacy.AxiomAudit.assertStandardAxioms` across all **92 declarations** (`0` warnings, `0` `sorryAx`, `0` `Lean.ofReduceBool`) |

---

## 5. Exact Zero-Knowledge, Composition & Scoped Rust Refinement

### 5.1 Exact Zero-Knowledge & Full CMZ14 Issuer-Unlinkability ([`ZeroKnowledgeSimulation.lean`](../lean/ArkPrivacyLean/ZeroKnowledgeSimulation.lean))
Defines exact zero-statistical-distance indistinguishability (`exactDistEq`, implying `Games.advNum = 0` for every unbounded distinguisher) with sequential and adaptive composition (`exactDistEq_prod`, `exactDistEq_bind`, `exactDistEq_flatMap`):
- **Full CMZ14 Presentation Blindness & Joint Issuer-Unlinkability:** `kvacShow_presentation_blindness_perfect`, `kvacShow_full_issuer_unlinkability_perfect`, `kvacShow_full_issuer_unlinkability_two_creds`, `secp256k1_kvacShow_full_issuer_unlinkability_perfect`, and unconditional `p521_kvacShow_full_issuer_unlinkability_perfect` — quantifies over uniform `t ∈ Z_q*` (`uBar ≠ O`) and `(z1, z2, r, rho) ∈ Z_q^4` and composes with the 5-equation Schnorr SHVZK simulator, proving that the **entire joint `(pres, ann, chal, resp)` view** has zero statistical distance from a simulator given **only `(sk, nf)`** (fixed-`chal` SHVZK; lifting to Fiat–Shamir NIZK requires ROM programming, and Rust's nonzero sampling over `Z_q*` differs by $O(1/q) \approx 2^{-256}$).
- **Anti-DoS `reveal_m1 = true` 5-Equation SHVZK (`kvac.rs:927-958`):** `kvacShowRevealM1Sim_verifies`, `kvacShowRevealM1Sim_verifies_eqs`, `kvacShow_revealM1_shvzk_perfect`, `secp256k1_kvacShow_revealM1_shvzk_perfect`, and unconditional `p521_kvacShow_revealM1_shvzk_perfect`.
- **5-Equation Blinded `Show`, 9-Equation `HonestIssue`, Schnorr, PTLC & Bulletproofs SHVZK:** `kvacShow_5eq_shvzk_perfect`, `honestIssue_shvzk_perfect`, `schnorr_shvzk_perfect`, `ptlc_presig_shvzk_perfect`, `bulletproof_poly_transcript_shvzk_perfect`.
- **Conditional WHIR-STARK / CFS17 Linear Mask-Oracle HVZK:** `whir_hvzk_mask_perfect_hiding`, `whir_full_rank_mask_perfect_hiding`, `whir_koala_hvzk_mask_perfect_hiding`, `whir_koala_ext5_hvzk_mask_perfect_hiding`, `whir_cfs17_mask_perfect_hiding`, `whir_cfs17_witness_indistinguishable`. *(Conditional on an independent uniform / full-rank linear mask `M`; `spartan_whir.rs`'s `log_w = 18` subcube layout is validated empirically across 16 trials matching `whir_prove_chained`'s exact structured Round-`r` weights.)*

### 5.2 Modular Composition & Attack Barriers ([`CompositionSecurity.lean`](../lean/ArkPrivacyLean/CompositionSecurity.lean))
- **Game-Hopping Toolkit & Multi-Instance DDH Hybrid:** `shoup_difference_lemma`, `hybrid_chain_triangle`, `hybrid_chain_games`, `bad_event_union_bound`, `multi_elgamal_indcpa_le_ddh`.
- **Bellare–Neven Pillar-2 Soundness & Coupled Rational Union Bounds:** `honest_issue_cheating_soundness_bound` proves directly from `Forking.honest_issue_rom_extraction_bound` that on any false `HonestIssue` statement, `extractedHonestIssueForksCount = 0`, forcing `totalAccQ ≤ Qhi * Rhi` and `totalAccQ / (Rhi * Hhi) ≤ Qhi / Hhi`. `ws_ark_classical_soundness_composed`, `secp256k1_ws_ark_classical_soundness_composed`, and unconditional **`p521_ws_ark_classical_soundness_composed`** compose this into `Pr[roundBreak] ≤ 3T/q + N·ε_DLog + Qhi/Hhi` (with `badSafety = 0` proved from Pillar 4); `ws_ark_pq_soundness_composed` wires strictly to the honest WHIR/BHT theorems. *(Modular union-bound composition over specified event-cover hypotheses, not monolithic UC.)*
- **Non-Tautological Per-Output Indexed Ark→LN Privacy & Sybil Bound:** `ws_ark_end_to_end_privacy_composed` uses per-output indexed `connectorUnlockViewIndexed : Fin N → Option (Nat × Bool)` driven by `Session.UniformConnectorUnlock` (+ contrast `connectorUnlockViewIndexed_nonuniform_leaks`), plus `sybil_stuffing_anonymity_bound`. *(Models the 4-component view `(ElGamal CtVec, Pedersen, T_ark + y*G, connectorUnlockViewIndexed)`; full transcript-level UC composition remains future work.)*
- **Fiat–Shamir "Frozen Heart", BLLOR21 ROS & Wagner $k$-Tree Bounds:** `frozen_heart_omission_enables_forgery`, `domain_separated_transcript_injective`, `ros_parallel_attack_solvable`, `bllor21_polytime_threshold_exact`, and `wagner_ktree_breaks_16_concurrent_sessions` ($16 \cdot 2^{52} = 2^{56} \ll 2^{128}$ at $\ell = 16$).

---

## 6. Active Scoped Rust-to-Lean Implementation Refinement

1. **Isolated Safe-Rust Core ([`rust/ark-shield-verified-core/src/lib.rs`](../rust/ark-shield-verified-core/src/lib.rs)):** Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, zero external crates (`quarantine`, `wal`, `connector_gate`, `koala_gadgets`, `wire_framing`), **actively delegated to as single source of truth** by `ark-shield-core`.
2. **Concrete Forward-Simulation Proofs ([`lean/ArkPrivacyLean/RustRefinement.lean`](../lean/ArkPrivacyLean/RustRefinement.lean)):** **10 audited theorems** (including `rust_arbitrary_send_conservation_and_policy` importing `ArbitraryAmountPrivacy.lean` and proving `burn < 500`, `burn = (totalCleanIn - amountSat) % 500` under `.phase2UnredeemedBurn`, and `500 ∣ amountSat -> burn = 0`, plus `rust_nonce_wal_refines_abstract_safety`, `rust_shrincs_wal_refines_abstract_safety`, `rust_connector_gate_refines_abstract_safety`, `rust_canonical_denoms_exact_conservation` on 19 denominations up to 5 BTC, `rust_pr1_stock_refresh_exact_conservation_and_bounds`, `rust_koala_limb_refines_exact_conservation`, `rust_koala_limb_no_overflow_8in_8out`, `rust_merkle_cond_swap_refines_exact`, and `rust_wire_header_bounds_safe`).
3. **Executable Differential Equivalence ([`lean/RefinementOracle.lean`](../lean/RefinementOracle.lean) + [`tests/lean_refinement_diff.rs`](../rust/ark-shield-core/tests/lean_refinement_diff.rs)):** Compiles `RustRefinement.lean` into a native Lean 4 binary (`lean/.lake/build/bin/refinement_oracle`) and verifies **19,500 / 19,500 bit-exact matches (0 mismatches)** across all **16 command families** (including `PR1_REFRESH`, `ARB_SEND`, and `MOD500_PAIRS`).

---

## 7. Explicit Assumptions & Remaining Trust Boundaries

### Closed Foundations (Pure Lean 4 & VCV-io)
- **NIST `P521_N` & `SECP_N` Primality (`CLOSED`):** 63-node pure-Lean Pratt/Lucas certificate in `P521OrderPrimeCert.lean` (`p521_n_prime`, `instPrimeP521N : PrimeOrder P521_N`, `[propext, Quot.sound]`, ~1.5 s) + standalone 13-node `SecpOrderPrimeCert.lean` (`secp_n_prime`, `instPrimeSecpN`) + Mathlib `Fact (Nat.Prime P521_N)` & `Fact (Nat.Prime SECP_N)` in `lean-vcv/`.
- **Two-Role ROM, Vector-Pedersen Hiding/Binding & Adaptive Schnorr (`CLOSED` in `lean-vcv/`):** Split-vs-shared two-role ROM equivalence, Vector-Pedersen 64/256-slot hiding/binding, adaptive Pointcheval–Stern Schnorr EUF-CMA (`P521_N` & `SECP_N`), and single-session zero-loss adaptor completion `≤ DLog`.
- **Adaptive Two-Address Stealth Gap-DH/CDH (`CLOSED` in `lean-vcv/AdaptiveStealthGapDh.lean`):** Explicit Gap-DH reduction with proved `≤ qH` DDH query bound (`stealthToGapDhRed_ddhQueryBound`), explicit `qH`-loss CDH reduction, and 6-scalar nonzero-sampling bridge (`+ 6/|F|` for `(s₀, b₀, s₁, b₁, r, t)` via `PrimeScalar::random` + `is_zero()`; noting rejecting `P = O` adds `≤ 1/|F|` and `G →ₒ F` abstracts the framed RO input).

### Open Trust Boundaries
| Boundary | Current Status | What Would Close It Further |
|---|---|---|
| **`O_CMZ` — Adaptive Blind-Issuance KVAC AGM** | `lean/` proves static non-adaptive AGM (`≤ 3/q` plain MAC; `≤ 4/q` full `BlindIssueResponse` basis); `lean-vcv/AdaptiveKvacAgmRom.lean` proves static-KMA 7-entry `HA-KVAC` & `CMZ14` GGM unforgeability | Adaptive blind-issuance AGM game covering `P_cx0/P_x1/P_x2/E1_tilde/E2_tilde/s_asp` and forged `ShowPresentation` transcripts |
| **`O_BP` — End-to-End Bulletproofs Transcript** | Algebraic `(y, z, x)` middle-fork range extraction (`bp51ForkSchedule ≤ 109/|F|`, `aggbp51M4ForkSchedule ≤ 318/|F|`, binding all 4 `vs : Fin 4 → F`, handling `±u` square collisions) + inductive 6–8 round IPA tree extraction | Compose `VectorPedersen` through the full interactive `bulletproof.rs` Fiat–Shamir transcript to `IpaExtraction` |
| **`O_MUSIG` — Concurrent 2-Nonce MuSig2 OMDL** | Forked linear DLog algebra (`musig2_forked_linear_dlog_algebra`), BIP-327 second-distinct weight collapse (`1/|F|`), rogue-key sum bound, and single-session tweaked adaptor `≤ DLog` | Full concurrent 2-nonce BIP-327 MuSig2 OMDL/ROS reduction |
| **`O_SIG` — Dynamic-Statement Adaptive Σ-Protocol FS** | Fixed-statement/fixed-matrix adaptive-RO FS across all 7 `kvac.rs` matrices (incl. `12×8` `honestIssueMatrix` with `t_x3_g` and `2×1` `ct1PedBindMatrix`) against abstract `GenerableRelation hr` | Dynamic-statement adaptive composition binding concrete `kvac.rs` inputs/challenges |
| **`O_MDS` — Live `F_p5` WHIR MDS Masking** | Standalone single-field `F_p` Vandermonde MDS mask-oracle HVZK (`WhirMdsMaskFoundation.lean`); live `spartan_whir.rs` uses empirical 3.125% subcube blinding (`16/16` trials) | Multi-round `F_p5` MDS mask oracles inside live `spartan_whir.rs` |
| **`O_WHIR_RT` — Round-by-Round WHIR Folding & Strict-QROM** | Arithmetic blueprint (`whir_qrom100_f10_sha384_shrincs26_blueprint`, `bciks20_f10_with_18bit_eta_slack`, `sha384_bht_quantum_collision_bound`); prototype remains `F_{p^5}` / `SHA-256` with `< 77`-bit / `< 86`-bit QROM ceilings | Round-by-round WHIR folding/Reed–Solomon proximity + strict-QROM compressed-oracle adversary and upgrading Stage-3 prover to `F_{p^{10}}` + `SHA-384` + `n >= 26` SHRINCS |
| **`O_UC` — Monolithic UC Concurrent Composition** | Modular bad-event union bounds & 4-component view hybrids (`CompositionSecurity.lean`) + per-primitive adaptive VCV-io proofs (`lean-vcv/`); `OafeHaKvac.lean` retains `2` `Classical.choice` theorems (`ha_kvac_honest_issue_extract_binds_keys`, `ha_kvac_unlocked_antidos_shvzk`) | Compose all sub-protocols inside a single monolithic UC concurrent-composition simulator |
| **`O_MIR` — Heavy Crypto Crates & Constant-Time Execution** | Hand-transcribed Lean refinement + 19,500 compiled-oracle checks (16 command families) cover `ark-shield-verified-core`; `kvac.rs`, `oafe/`, `bulletproof.rs`, `ptlc.rs`, and `whir_stark/*` are variable-time reference code audited & tested (29 audit regressions, 10 red-team tests, 9 OAFE E2E/red-team tests, Python cross-verifier across 8 sections with 56 negative checks) rather than MIR-extracted | Automated Charon/Aeneas MIR extraction + constant-time `k256` / `secp256k1-zkp` FFI + `libsecp256k1` in production `bark` + `bitcoind -regtest` `submitpackage` CI + Bitcoin L1 consensus formalization |
