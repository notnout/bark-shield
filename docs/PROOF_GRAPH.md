# Bark-Shield Proof Dependency Graph

Machine-checked dependency map across both Lean 4 workspaces — the zero-Mathlib core library [`lean/ArkPrivacyLean/`](../lean/ArkPrivacyLean/) (**305 audited theorems/instances**, `62` constructive, across 28 proof modules + `AxiomAudit` + `AxiomCheck`, Lean `v4.33.1`, compile-time `run_cmd` axiom gate) and the split VCV-io workspace [`lean-vcv/BarkShieldVcv/`](../lean-vcv/BarkShieldVcv/) (**92 audited declarations** across 10 proof modules + `Audit`, Lean `v4.36.0`, importing `../lean` directly via `srcDir = "../lean"`).

Companion verification inventory: [`FORMAL_VERIFICATION.md`](./FORMAL_VERIFICATION.md)

---

## Legend

| Node Style | Status | Meaning |
| :--- | :--- | :--- |
| Green solid (`✓`) | **Done (`done`)** | Fully proved in Lean 4 with zero `sorry`, zero `native_decide`, zero custom axioms, checked by compile-time `AxiomAudit` |
| Amber solid (`◐`) | **Partial (`part`)** | Proved under an explicit narrower scope or idealized boundary; every amber node is listed in the **What Is Open** table below |
| Grey solid (`○`) | **Todo (`todo`)** | Not yet mechanized in Lean 4; tracked as an explicit future upgrade |
| Dashed white (`◇`) | **Hypothesis (`hyp`)** | Explicit cryptographic hardness assumption or runtime boundary input to the theorem |

---

## Full Acyclic Proof Dependency Graph

```mermaid
flowchart TD
    classDef done fill:#d3f9d8,stroke:#2b8a3e,color:#0b3d1a
    classDef part fill:#fff3bf,stroke:#e67700,color:#4a2c00
    classDef todo fill:#e9ecef,stroke:#868e96,color:#495057
    classDef hyp  fill:#ffffff,stroke:#868e96,color:#343a40,stroke-dasharray: 5 3

    subgraph ASSUMP["Cryptographic Assumptions & External Boundaries"]
        H_DLOG["◇ DLog / DDH / Gap-DH / OMDL<br/>secp256k1 & NIST P-521"]:::hyp
        H_ROM["◇ Random Oracle & GGM / AGM<br/>SHA-256 / BIP-340 / XOF"]:::hyp
        H_BCIKS["◇ BCIKS20 Proximity Gap<br/>Johnson Bound Axiom Input"]:::hyp
        H_L1["◇ Bitcoin L1 Consensus & CT Curve<br/>libsecp256k1 / k256 / bitcoind"]:::hyp
    end
    style ASSUMP fill:none,stroke:#868e96

    subgraph CERT["Pure-Lean Primality, Framing, Bias & Non-Vacuity (lean/)"]
        M_GRP["✓ Group.lean (3)<br/>PrimeOrder, PrimeGroup, mod-q Balance"]:::done
        M_P521C["✓ P521OrderPrimeCert.lean (1)<br/>63-Node Pratt/Lucas Cert for P521_N"]:::done
        M_SECPC["✓ SecpOrderPrimeCert.lean (1)<br/>13-Node Pratt/Lucas Cert for SECP_N"]:::done
        M_LUC["✓ LucasPrimality.lean (32)<br/>SECP_N, SECP_P, KOALA_P, P521_P, P521_N"]:::done
        M_FRAM["✓ TranscriptFraming.lean (7)<br/>U64_BE Injectivity, 54 Tags, XOF OutLen"]:::done
        M_BIAS["✓ WideScalarBias.lean (9)<br/>66B vs 98B TV, 7-Spare-Bit Trap, Pack66"]:::done
        M_ST["◐ StealthAddress.lean (9)<br/>bshield1 ECDH, Shared-Scan DDH, Intra-Ark"]:::part
        M_ARB["✓ ArbitraryAmountPrivacy.lean (4)<br/>Mod-500 Law, Fee Leak, Phase2 Burn"]:::done
        M_TOY["✓ ToyNonVacuity.lean (8)<br/>ToyGroup Instantiations (SECP_N & P521_N)"]:::done
        M_AUD["✓ AxiomAudit.lean & AxiomCheck.lean<br/>Compile-Time run_cmd Gate (305 Decls)"]:::done
    end
    style CERT fill:none,stroke:#868e96

    subgraph ALG["Algebra, State Machines & Rust Refinement (lean/)"]
        M_KVAC["✓ KvacSoundness.lean (13)<br/>CMZ14 Conservation & 9-Eq HonestIssue"]:::done
        M_PTLC["✓ PtlcBridge.lean (12)<br/>3-Regime Timelocks, 0-CSV L1, 3-of-3 Keypath"]:::done
        M_BP["✓ BulletproofSoundness.lean (11)<br/>51-Bit Padded Conservation & Bounds"]:::done
        M_PQV["✓ PqVoucherSoundness.lean (10)<br/>KoalaBear Limbs & 4-Way Custom IVs"]:::done
        M_WS["✓ WsArkAtomicity.lean (8)<br/>1-of-N Cosigner, Blame, Equivocation"]:::done
        M_SESS["✓ SessionSafety.lean (9)<br/>Pre-Broadcast Forfeit vs hArk Deadlock, WALs"]:::done
        M_PRIV["✓ StateMachinePrivacy.lean (7)<br/>3-State Quarantine & Wakeup Density"]:::done
        M_REF["◐ RustRefinement.lean (10) + Oracle<br/>19,500 Diff Checks on verified-core Only"]:::part
        M_OHK["◐ OafeHaKvac.lean (16)<br/>r_iss, s_asp, delta*G, exactDistEq, AGM"]:::part
        M_OAD["✓ OafeAdaptor.lean (4)<br/>Leaf, Affine, Tweaked MuSig2, BIP-65"]:::done
        M_ORS["✓ OafeRoundSafety.lean (8)<br/>Deadlock-Free, Single-Root, SECP & P521"]:::done
    end
    style ALG fill:none,stroke:#868e96

    subgraph RED["Idealized Reductions, SHVZK & Composition (lean/)"]
        M_GAME["✓ GameHopping.lean (5)<br/>ElGamal IND-CPA <= DDH"]:::done
        M_COLL["✓ CollisionReduction.lean (6)<br/>Depth-10 Merkle -> SHA-256 Collision"]:::done
        M_FORK["◐ ForkingLemma.lean (9)<br/>Fixed-Stmt Bellare-Neven ROM Forking"]:::part
        M_IPA["◐ IpaExtraction.lean (6)<br/>6-8 Round Tree Extraction (Fixed P, x)"]:::part
        M_AGM["◐ CmzAgmUnforgeability.lean (10)<br/>CMZ14 AGM <= 3/q & Full BlindIssue <= 4/q"]:::part
        M_WHIR["◐ WhirSoundnessComposition.lean (25)<br/>STIR QROM, F_p7/F_p8, F_p10 + SHA-384 Blueprint"]:::part
        M_ZK["◐ ZeroKnowledgeSimulation.lean (38)<br/>CMZ14 Unlinkability & Conditional WHIR HVZK"]:::part
        M_COMP["◐ CompositionSecurity.lean (24)<br/>Union-Bound Round Soundness & View Hybrids"]:::part
    end
    style RED fill:none,stroke:#868e96

    subgraph VCV["Split VCV-io Adaptive ROM Workspace (lean-vcv/ - 92 Decls)"]
        V_CORE["✓ Core/Oracle.lean (2)<br/>CALLA game_liftComp & Framed RO Disjoint"]:::done
        V_TWO["✓ TwoRoleOracle.lean (2)<br/>Split-vs-Shared Two-Role ROM Equivalence"]:::done
        V_SCH["✓ AdaptiveSchnorrAndAdaptor.lean (8)<br/>SECP_N & P521_N EUF-CMA & Adaptor <= DLog"]:::done
        V_PED["✓ PedersenAndBulletproofBridge.lean (5)<br/>Vector-Pedersen 64/256 & Adaptive Sigma FS"]:::done
        V_SIG["◐ AdaptiveSigmaProtocols.lean (17)<br/>Fixed-Stmt 7 kvac.rs Matrices (12x8 & 2x1)"]:::part
        V_BPF["◐ BulletproofMiddleFork.lean (19)<br/>(y, z, x) Middle Fork (<=109/q, <=318/q)"]:::part
        V_KVC["◐ AdaptiveKvacAgmRom.lean (9)<br/>Static-KMA 7-Entry HA-KVAC & CMZ14 GGM"]:::part
        V_MUS["◐ MuSig2ConcurrentSecurity.lean (12)<br/>Fork Algebra, BIP-327 Collapse, Rogue-Key"]:::part
        V_STL["✓ AdaptiveStealthGapDh.lean (13)<br/>Gap-DH (<=qH), qH-CDH, 6-Scalar Bridge"]:::done
        V_MDS["◐ WhirMdsMaskFoundation.lean (5)<br/>Base-Field F_p MDS Mask Foundation"]:::part
        V_AUD["✓ Audit.lean<br/>Compile-Time run_cmd Gate (92 Decls)"]:::done
    end
    style VCV fill:none,stroke:#868e96

    subgraph OPEN["Remaining Open Formalization Boundaries"]
        O_CMZ["○ Adaptive Blind-Issuance KVAC AGM<br/>Full BlindIssue Basis + Forged Show Transcript"]:::todo
        O_BP["○ End-to-End Bulletproofs Transcript<br/>Full Interactive-to-IPA Binding Composition"]:::todo
        O_MUSIG["○ Concurrent 2-Nonce MuSig2 OMDL<br/>Interactive ROS / OMDL Extraction Reduction"]:::todo
        O_SIG["○ Dynamic-Stmt Adaptive Sigma FS<br/>Full Round Transcripts & Challenge Binding"]:::todo
        O_MDS["○ Live F_p5 WHIR MDS Masking<br/>Replacing Empirical 3.125% Subcube Blinding"]:::todo
        O_WHIR_RT["○ Full WHIR Folding & Strict-QROM<br/>Round-by-Round RS Proximity + Compressed Oracle"]:::todo
        O_UC["○ Monolithic UC Composition<br/>Concurrent Cross-Subprotocol Simulator"]:::todo
        O_MIR["○ MIR Extraction & CT Curve / L1 Regtest<br/>Charon/Aeneas + k256/zkp + bitcoind"]:::todo
    end
    style OPEN fill:none,stroke:#868e96

    M_P521C --> M_LUC
    M_SECPC --> M_LUC
    M_GRP --> M_LUC
    M_GRP --> M_KVAC
    M_GRP --> M_PTLC
    M_GRP --> M_BP
    M_GRP --> M_BIAS
    M_LUC --> M_TOY
    M_KVAC --> M_TOY
    M_PTLC --> M_TOY
    M_BIAS --> M_TOY

    M_KVAC --> M_FORK
    M_BP --> M_IPA
    M_PQV --> M_COLL
    M_PQV --> M_WHIR
    M_WS --> M_COMP
    M_SESS --> M_COMP
    M_PRIV --> M_COMP
    M_SESS --> M_REF
    M_PRIV --> M_REF
    M_PQV --> M_REF
    M_GRP --> M_OHK
    M_FORK --> M_OHK
    M_GRP --> M_OAD
    M_OHK --> M_ORS
    M_OAD --> M_ORS
    M_SESS --> M_ORS
    M_LUC --> M_ORS
    M_TOY --> M_ORS
    M_ORS --> M_AUD

    H_DLOG --> M_GAME
    H_ROM --> M_FORK
    H_ROM --> M_AGM
    H_BCIKS --> M_WHIR
    M_GAME --> M_COMP
    M_FORK --> M_COMP
    M_AGM --> M_COMP
    M_COLL --> M_COMP
    M_WHIR --> M_COMP
    M_ZK --> M_COMP
    M_LUC --> M_COMP
    M_COMP --> M_TOY

    M_P521C --> V_SCH
    M_SECPC --> V_SCH
    M_FRAM --> V_CORE
    H_DLOG --> V_SCH
    H_ROM --> V_SCH
    H_DLOG --> V_PED
    H_ROM --> V_PED
    V_PED --> V_SIG
    V_PED --> V_BPF
    H_ROM --> V_KVC
    V_SCH --> V_MUS
    H_DLOG --> V_STL
    H_ROM --> V_STL
    V_CORE --> V_AUD
    V_TWO --> V_AUD
    V_SCH --> V_AUD
    V_PED --> V_AUD
    V_SIG --> V_AUD
    V_BPF --> V_AUD
    V_KVC --> V_AUD
    V_MUS --> V_AUD
    V_STL --> V_AUD
    V_MDS --> V_AUD

    M_FRAM --> M_AUD
    M_ST --> M_AUD
    M_ARB --> M_AUD
    M_REF --> M_AUD
    M_GRP --> M_ST
    M_GAME --> M_ST
    M_LUC --> M_ST
    H_DLOG --> M_ST
    H_ROM --> M_ST
    M_ARB --> M_REF
    M_ST --> M_TOY
    M_AUD --> V_AUD

    M_ST -.-> O_UC
    M_AGM -.-> O_CMZ
    V_KVC -.-> O_CMZ
    V_SIG -.-> O_SIG
    M_IPA -.-> O_BP
    V_BPF -.-> O_BP
    V_MUS -.-> O_MUSIG
    V_MDS -.-> O_MDS
    M_WHIR -.-> O_WHIR_RT
    V_MDS -.-> O_WHIR_RT
    M_COMP -.-> O_UC
    V_KVC -.-> O_UC
    V_MUS -.-> O_UC
    V_STL -.-> O_UC
    M_REF -.-> O_MIR
    H_L1 -.-> O_MIR
```

---

## What Is Open (Every `◐` Partial & `○` Todo Node)

Every amber (`◐`) and grey (`○`) node in the graph above corresponds to an explicit engineering or cryptographic boundary tracked in [`FORMAL_VERIFICATION.md`](./FORMAL_VERIFICATION.md) §7:

| Node | Status | Exact Proved Scope Today | What Remains Open |
| :--- | :---: | :--- | :--- |
| **`O_CMZ` (`CmzAgmUnforgeability.lean`, `AdaptiveKvacAgmRom.lean`)** | `◐` / `○` | Static non-adaptive AGM (`≤ 3/q` plain MAC; `≤ 4/q` full `BlindIssueResponse` basis) and static-KMA 7-entry `HA-KVAC` & `CMZ14` GGM unforgeability | Adaptive blind-issuance KVAC AGM game including `P_cx0/P_x1/P_x2/E1_tilde/E2_tilde/s_asp` and forged `ShowPresentation` transcripts |
| **`O_BP` (`IpaExtraction.lean`, `BulletproofMiddleFork.lean`)** | `◐` / `○` | Inductive 6–8 round IPA tree extraction plus algebraic `(y, z, x)` middle-fork range extraction (`bp51ForkSchedule ≤ 109/|F|`, `aggbp51M4ForkSchedule ≤ 318/|F|`, binding all 4 `vs : Fin 4 → F`, handling `±u` square collisions) | End-to-end interactive Bulletproofs transcript composition linking `VectorPedersen` directly to the live `bulletproof.rs` Fiat–Shamir schedule |
| **`O_MUSIG` (`MuSig2ConcurrentSecurity.lean`)** | `◐` / `○` | Forked linear DLog algebra (`musig2_forked_linear_dlog_algebra`), BIP-327 second-distinct weight collapse (`1/|F|`), rogue-key sum bound, and single-session tweaked adaptor extraction `≤ DLog` | Full concurrent 2-nonce MuSig2 OMDL/ROS reduction matching BIP-327 interactive nonce sessions |
| **`O_SIG` (`AdaptiveSigmaProtocols.lean`, `ForkingLemma.lean`)** | `◐` / `○` | Fixed-statement/fixed-matrix adaptive-RO Fiat–Shamir across all 7 `kvac.rs` matrices (incl. `12×8` `honestIssueMatrix` with `t_x3_g` and `2×1` `ct1PedBindMatrix`) against abstract `GenerableRelation hr` | Dynamic-statement adaptive Σ-protocol composition binding real `kvac.rs` public inputs and challenges |
| **`O_MDS` (`WhirMdsMaskFoundation.lean`)** | `◐` / `○` | Standalone single-field `F_p` KoalaBear Vandermonde MDS mask-oracle HVZK | Multi-round `F_p5` WHIR opening MDS masking in live `spartan_whir.rs` (currently uses empirical 3.125% subcube blinding, `16/16` trials) |
| **`O_WHIR_RT` (`WhirSoundnessComposition.lean`, `ZeroKnowledgeSimulation.lean`)** | `◐` / `○` | Non-vacuous Round-0 (`2^64`) + Round-1 (`2^70`) + `18`-bit $\eta^{-3}$ slack BCIKS20 arithmetic bounds, `F_p10` + `SHA-384` + `SHRINCS n=26` arithmetic QROM blueprint (incl. `qromJointGroverRoundErr`, `fieldNum ≤ 2^22`, `domainLog2 = 28, 27`), and `F_p5` / `SHA-256` ceilings | Round-by-round WHIR folding / Reed–Solomon proximity (BCIKS20) + strict-QROM compressed-oracle adversary, and upgrading the Stage-3 research prover from `F_p5` / `SHA-256` to `F_p10` + `SHA-384` + `n >= 26` SHRINCS |
| **`O_UC` (`CompositionSecurity.lean`, `StealthAddress.lean`, `OafeHaKvac.lean`)** | `◐` / `○` | Modular union-bound composition in `lean/`, adaptive two-address stealth (`AdaptiveStealthGapDh.lean`: `≤ qH` DDH queries, `qH`-CDH, 6-scalar nonzero bridge `+ 6/|F|`, noting `G →ₒ F` & `P ≠ O` `+ 1/|F|`), and `OafeHaKvac` (`14` constructive, `2` `Classical.choice`) | Monolithic UC concurrent-composition simulator combining all sub-protocols inside a single ideal functionality |
| **`O_MIR` (`RustRefinement.lean`)** | `◐` / `○` | Hand-transcribed forward simulation (importing `ArbitraryAmountPrivacy.lean`) + `19,500` bit-exact compiled-oracle checks across `ark-shield-verified-core` (`quarantine`, `arb_send`, `mod500_pairs`, `wal`, `connector_gate`, `koala_gadgets`, `wire_framing`) | Automated MIR extraction (Charon/Aeneas) covering `kvac.rs`, `bulletproof.rs`, `ptlc.rs`, and `whir_stark/*`, plus constant-time `k256` / `secp256k1-zkp` FFI and `bitcoind -regtest` `submitpackage` CI |
