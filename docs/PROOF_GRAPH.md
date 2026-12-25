# Bark-Shield Proof Dependency Graph

Machine-checked dependency map across both Lean 4 workspaces — the zero-Mathlib core library [`lean/ArkPrivacyLean/`](../lean/ArkPrivacyLean/) (**300 audited theorems/instances**, `59` constructive, across 27 proof modules + `AxiomAudit` + `AxiomCheck`, Lean `v4.33.1`, compile-time `run_cmd` axiom gate) and the split VCV-io workspace [`lean-vcv/BarkShieldVcv/`](../lean-vcv/BarkShieldVcv/) (**15 audited declarations** across 4 proof modules + `Audit`, Lean `v4.36.0`, importing `../lean` directly via `srcDir = "../lean"`).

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
        H_DLOG["◇ DLog / DDH Hardness<br/>secp256k1 & NIST P-521"]:::hyp
        H_ROM["◇ Random Oracle & AGM<br/>SHA-256 / BIP-340 / XOF"]:::hyp
        H_BCIKS["◇ BCIKS20 Proximity Gap<br/>Johnson Bound Axiom Input"]:::hyp
        H_L1["◇ Bitcoin L1 Consensus & CT Curve<br/>libsecp256k1 / k256 / bitcoind"]:::hyp
    end
    style ASSUMP fill:none,stroke:#868e96

    subgraph CERT["Pure-Lean Primality, Framing, Bias & Non-Vacuity (lean/)"]
        M_GRP["✓ Group.lean (3)<br/>PrimeOrder, PrimeGroup, mod-q Balance"]:::done
        M_P521C["✓ P521OrderPrimeCert.lean (1)<br/>63-Node Pratt/Lucas Cert for P521_N"]:::done
        M_LUC["✓ LucasPrimality.lean (32)<br/>SECP_N, SECP_P, KOALA_P, P521_P, P521_N"]:::done
        M_FRAM["✓ TranscriptFraming.lean (7)<br/>U64_BE Injectivity, 54 Tags, XOF OutLen"]:::done
        M_BIAS["✓ WideScalarBias.lean (9)<br/>66B vs 98B TV, 7-Spare-Bit Trap, Pack66"]:::done
        M_ST["◐ StealthAddress.lean (9)<br/>bshield1 ECDH, Shared-Scan DDH, Intra-Ark"]:::part
        M_ARB["✓ ArbitraryAmountPrivacy.lean (4)<br/>Mod-500 Law, Fee Leak, Phase2 Burn"]:::done
        M_TOY["✓ ToyNonVacuity.lean (8)<br/>ToyGroup Instantiations (SECP_N & P521_N)"]:::done
        M_AUD["✓ AxiomAudit.lean & AxiomCheck.lean<br/>Compile-Time run_cmd Gate (300 Decls)"]:::done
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
        M_ORS["✓ OafeRoundSafety.lean (6)<br/>Deadlock-Free, Single-Root, SECP & P521"]:::done
    end
    style ALG fill:none,stroke:#868e96

    subgraph RED["Idealized Reductions, SHVZK & Composition (lean/)"]
        M_GAME["✓ GameHopping.lean (5)<br/>ElGamal IND-CPA <= DDH"]:::done
        M_COLL["✓ CollisionReduction.lean (6)<br/>Depth-10 Merkle -> SHA-256 Collision"]:::done
        M_FORK["◐ ForkingLemma.lean (9)<br/>Fixed-Stmt Bellare-Neven ROM Forking"]:::part
        M_IPA["◐ IpaExtraction.lean (6)<br/>6-8 Round Tree Extraction (Fixed P, x)"]:::part
        M_AGM["◐ CmzAgmUnforgeability.lean (10)<br/>CMZ14 AGM <= 3/q & Full BlindIssue <= 4/q"]:::part
        M_WHIR["◐ WhirSoundnessComposition.lean (21)<br/>STIR QROM, F_p5 Bottleneck, F_p7/F_p8 BCIKS"]:::part
        M_ZK["◐ ZeroKnowledgeSimulation.lean (38)<br/>CMZ14 Unlinkability & Conditional WHIR HVZK"]:::part
        M_COMP["◐ CompositionSecurity.lean (24)<br/>Union-Bound Round Soundness & View Hybrids"]:::part
    end
    style RED fill:none,stroke:#868e96

    subgraph VCV["Split VCV-io Adaptive ROM Workspace (lean-vcv/)"]
        V_CORE["✓ Core/Oracle.lean (2)<br/>CALLA game_liftComp & Framed RO Disjoint"]:::done
        V_TWO["✓ TwoRoleOracle.lean (2)<br/>Split-vs-Shared Two-Role ROM Equivalence"]:::done
        V_SCH["✓ AdaptiveSchnorrAndAdaptor.lean (6)<br/>Adaptive P-521 EUF-CMA & Adaptor <= DLog"]:::done
        V_PED["✓ PedersenAndBulletproofBridge.lean (5)<br/>Vector-Pedersen 64/256 & Adaptive Sigma FS"]:::done
        V_AUD["✓ Audit.lean<br/>Compile-Time run_cmd Gate (15 Decls)"]:::done
    end
    style VCV fill:none,stroke:#868e96

    subgraph OPEN["Open Research & Production Formalization Targets"]
        O_CMZ["○ Adaptive CMZ14 AGM/ROM<br/>Blind Issuance & Forged Show"]:::todo
        O_BP["○ Bulletproofs Middle (x, y, z) Fork<br/>Bridging VectorPedersen -> IpaExtraction"]:::todo
        O_MUSIG["○ Concurrent MuSig2 Adaptive EUF-CMA<br/>2-Nonce ROS & Key-Agg Security"]:::todo
        O_MDS["○ Algebraic MDS Mask Oracle & BCIKS20<br/>Full WHIR Soundness + QROM F_p10"]:::todo
        O_MIR["○ MIR Extraction & CT Curve / L1 Regtest<br/>Charon/Aeneas + k256/zkp + bitcoind"]:::todo
    end
    style OPEN fill:none,stroke:#868e96

    M_P521C --> M_LUC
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
    M_FRAM --> V_CORE
    H_DLOG --> V_SCH
    H_ROM --> V_SCH
    H_DLOG --> V_PED
    H_ROM --> V_PED
    V_CORE --> V_AUD
    V_TWO --> V_AUD
    V_SCH --> V_AUD
    V_PED --> V_AUD

    M_TOY --> M_AUD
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

    M_AGM -.-> O_CMZ
    V_PED -.-> O_CMZ
    M_IPA -.-> O_BP
    V_PED -.-> O_BP
    V_SCH -.-> O_MUSIG
    M_WHIR -.-> O_MDS
    M_ZK -.-> O_MDS
    M_REF -.-> O_MIR
    H_L1 -.-> O_MIR
```

---

## What Is Open (Every `◐` Partial & `○` Todo Node)

Every amber (`◐`) and grey (`○`) node in the graph above corresponds to an explicit engineering or cryptographic boundary tracked in [`FORMAL_VERIFICATION.md`](./FORMAL_VERIFICATION.md) §7:

| Node | Status | Exact Proved Scope Today | What Remains Open |
| :--- | :---: | :--- | :--- |
| **`ForkingLemma.lean`** | `◐` | Fixed-statement Bellare–Neven ROM forking for Schnorr & 9-eq `HonestIssue` (`lean/`); generic adaptive Σ-protocol ROM forking is now proved in `lean-vcv/BarkShieldVcv/PedersenAndBulletproofBridge.lean` (`barkShield_sigma_adaptive_fs_bound`) | Instantiate `barkShield_sigma_adaptive_fs_bound` concretely for the 5-equation `Show`, `BlindReq`, `OutEq`, and `Balance` Σ-protocols |
| **`CmzAgmUnforgeability.lean`** | `◐` | Static non-adaptive plain-MAC AGM EUF-CMA bound `<= 3/q` and full `BlindIssueResponse` AGM `<= 4/q` (`lean/`) | Adaptive blind-issuance AGM/ROM unforgeability covering forged `ShowPresentation` transcripts (`O_CMZ`) |
| **`IpaExtraction.lean`** | `◐` | Inductive 6/7/8-round 4-ary tree extraction for fixed `(P, x)` (`lean/`) plus VCV-io Vector-Pedersen 64/256-slot binding `<= DLog + 1/|F|` (`lean-vcv/`) | Middle `(x, y, z)` Fiat–Shamir fork bridging `VectorPedersen` binding directly into `BulletproofSoundness.lean` (`O_BP`) |
| **`WhirSoundnessComposition.lean`** | `◐` | Non-vacuous Round-0 (`2^64`) + Round-1 (`2^70`) + `18`-bit $\eta^{-3}$ slack BCIKS20 arithmetic bounds, `F_p5` Grover/CMS19 bottleneck, 85.3-bit BHT SHA-256 ceiling, and unconditional classical `Cl128` over `F_p7` (without slack) / `F_p8` (with slack) | Mechanizing BCIKS20 list-decoding itself in Lean 4 and upgrading the Stage-3 research prover to `F_p8`–`F_p10` + SHA-384 + `n >= 24` SHRINCS (`O_MDS`) |
| **`ZeroKnowledgeSimulation.lean`** | `◐` | Exact zero-statistical-distance SHVZK for full CMZ14 issuer-unlinkability, legacy 5-eq `reveal_m1 = true`, 5-eq `Show`, 9-eq `HonestIssue`, Schnorr, PTLC, Bulletproofs; WHIR/CFS17 HVZK proved conditional on an independent uniform / full-rank linear mask `M` | Replacing `spartan_whir.rs`'s empirically tested (`16/16` trials) structured subcube blinding with an algebraically proved MDS mask oracle (`O_MDS`) |
| **`CompositionSecurity.lean`** | `◐` | Modular bad-event union-bound round soundness (`secp256k1` & unconditional `P-521`), 5-hybrid Ark→LN privacy over 4-component views, Sybil/ROS/Wagner/Frozen-Heart barriers | Monolithic UC transcript-level composition over full `(nf, Bulletproofs, pre-sigs, BlameAbort)` views (`O_CMZ`, `O_MUSIG`) |
| **`StealthAddress.lean`** | `◐` | ECDH completeness, view-only detection, uniform-tweak unlinkability, constructive DDH reduction (`SECP_N` & `P521_N`, non-vacuous in `ToyNonVacuity.lean`), and `payment_hash`-graph severance lemma conditional on canonical/`Phase2UnredeemedBurn` amounts | Models a single shared `scanPk` under a bijective-`H` ROM idealization (NOT adaptive two-address Gap-DH) and omits the $O(1/q)$ zero-scalar rejection-sampling gap vs. Rust |
| **`RustRefinement.lean`** | `◐` | Hand-transcribed forward simulation (genuinely importing `ArbitraryAmountPrivacy.lean`, proving `burn < 500`, `burn = chg % 500`, and `500 ∣ amt -> burn = 0`) + `19,500` bit-exact compiled-oracle checks across `ark-shield-verified-core` (`quarantine`, `arb_send`, `mod500_pairs`, `wal`, `connector_gate`, `koala_gadgets`, `wire_framing`) | Automated MIR extraction (Charon/Aeneas) covering `kvac.rs`, `bulletproof.rs`, `ptlc.rs`, and `whir_stark/*`, plus constant-time `k256` / `secp256k1-zkp` FFI and `bitcoind -regtest` `submitpackage` CI (`O_MIR`) |
| **`O_MUSIG` (Concurrent MuSig2)** | `○` | Single-session BIP-327/BIP-340 2-nonce & 3-of-3 keypath adaptor algebra (`PtlcBridge.lean`) and VCV-io single-party adaptive Schnorr + adaptor `<= DLog` (`lean-vcv/`) | Full multi-party concurrent adaptive 2-nonce MuSig2 / adaptor EUF-CMA proof in `lean-vcv/` |
| **`OafeHaKvac.lean`** | `◐` | Completeness (`r_iss` + `s_asp`), 8-eq `x3` binding, `Show` iff (`δ·G`/`x3_g`), `exactDistEq` 3-response unlocked SHVZK, unlocked-key CMZ14 equivalence & AGM unforgeability, 0-bit post-extraction bijection, raw-polynomial AGM collapse & unforgeability (`SECP_N` & `P521_N`), `1/q` merge non-cancellation, nullifier collision bound | Static non-adaptive AGM model; adaptive blind-issuance AGM/ROM remains open (`O_CMZ`) |
