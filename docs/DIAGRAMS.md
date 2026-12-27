# Bark-Shield Visual Architecture Suite

Self-contained engineering diagrams illustrating Bark-Shield's protocol layers, round state machine, Taproot PTLC bridge, wallet taint quarantine, and benchmark profiles.

Companion engineering roadmap: [`BARK_INTEGRATION.md`](./BARK_INTEGRATION.md) · Architecture reference: [`ARCHITECTURE.md`](./ARCHITECTURE.md) · Proof dependency graph: [`PROOF_GRAPH.md`](./PROOF_GRAPH.md)

---

## Diagram 1: Bark-Shield 4-Layer Crypto-Agile Architecture

Separates the **Layer-4 cryptographic trait boundary** (`PrimeGroup`, `ReceiptSigner`, `AnonCredentialBackend`) from the three protocol layers (Blinded Rounds / WabiSabi-Ark + 2-Step Pre-Broadcast Connector Forfeits, Wallet Quarantine & Anti-DoS, and Client-Onion LN Bridge), allowing immediate Bitcoin mainnet deployment with `HtlcVtxoPolicy` (`0x0c`) today (hiding external LN invoices from `captaind`, while retaining intra-Ark `payment_hash` correlation until PTLCs deploy) and clean transitions to 3-leaf `PtlcVtxoPolicy` (`0x0d`), off-chain `NIST P-521`, or optional pure-SHA-256 post-quantum research suites with zero wallet-state rewrite.

```mermaid
flowchart TD
    subgraph L4["Layer 4 - Crypto-Agile Trait Boundary"]
        direction LR
        T1["PrimeGroup<br/>secp256k1 or NIST P-521"]
        T2["ReceiptSigner<br/>BIP-340 / P-521 / SHRINCS"]
        T3["AnonCredentialBackend<br/>CMZ14 or WHIR-STARK"]
    end

    subgraph L1["Layer 1 - Blinded Rounds & 2-Step Pre-Broadcast Connector Forfeits"]
        direction LR
        W1["Phase 0<br/>Signed RoundParams/v6"]
        W2["Phase 1 (Tor #1)<br/>InputAttest/v4 + cosigner_pk<br/>8-Eq NIZK + RefreshFees"]
        W3["Phase 2 (Tor #2)<br/>Show + AggBP51<br/>820 B (m=4)"]
        W4["Phase 3a (TreeSigned)<br/>Radix-4 All Nodes + 0 sat P2A<br/>Proposal/v4 / Aborted Blame"]
        W5["Phase 3b (Finalized)<br/>0-Fee P2A Forfeits (v29+)<br/>Fraud Proof / Burn Audit"]
        W1 --> W2 --> W3 --> W4 --> W5
    end

    subgraph L2["Layer 2 - Wallet Quarantine & Anonymous Anti-DoS"]
        direction LR
        Q1["3-State VtxoTaint<br/>PreMix / Clean / Quarantined"]
        Q2["19-Entry 1-2-5 Denoms<br/>PR-1 Backtracking <= 3+1"]
        Q3["Stealth Mailbox m/350'/1'/k<br/>Committed Wakeup / generate_in_bucket"]
        Q4["KVAC Anti-DoS (314 B, 3-Resp)<br/>MPP Anti-Hash-Link Guard"]
        Q5["RAM Nonces (bark) / WALs<br/>2,048-Leaf SHRINCS WAL"]
    end

    subgraph L3["Layer 3 - Private LN Bridge"]
        direction LR
        N1["Client LDK + RGS Onion<br/>Hides External Invoices"]
        N2["Mainnet Today<br/>HtlcVtxoPolicy (0x0c)<br/>(100% Intra-Ark Hash Link)"]
        N3["Future PTLCs<br/>3-Leaf Zero-Hash PTLC (0x0d)<br/>3-Regime + 0-CSV L1 + 0 sat P2A"]
    end

    subgraph BE["Pluggable Cryptographic Backends"]
        direction LR
        S1["Stage 1 (Mainnet)<br/>secp256k1 CMZ14 + AggBP51<br/>BIP-340 64 B (CT k256/zkp MSM)"]
        S2["Stage 2 (Off-Chain)<br/>NIST P-521 CMZ14 + AggBP51<br/>P-521 Packed66 132 B or SHRINCS"]
        S3["Stage 3 (PQ Research)<br/>log_w=18 WHIR (~66.3 KB)<br/>SHRINCS Node/v3 + FORS/v3 (64b PQ)"]
    end

    style L4 fill:none,stroke:#868e96
    style L1 fill:none,stroke:#868e96
    style L2 fill:none,stroke:#868e96
    style L3 fill:none,stroke:#868e96
    style BE fill:none,stroke:#868e96

    L4 --> L1
    L4 --> L2
    L4 --> L3
    L1 --> BE
    L2 --> BE
    L3 --> BE
```

---

## Diagram 2: Blinded Round (WabiSabi-Ark) + Strict 2-Step Pre-Broadcast Connector Forfeit Sequence (Phases 0–3)

Illustrates dual-Tor stream isolation (`IsolateSOCKSAuth`), signed `RoundParams/v6` (`500 B` BIP-340 / `942 B` P-521 packed66 / `1,913 B` SHRINCS) committing `ppm_per_1000_blocks`, `vtxo_exit_delta`, cohort-wide `wakeup_prefix_bits`, epoch-scoped Anti-DoS keys, and homogeneous `InputAttest/v4` committing `(input_exit_delta, remaining_blocks)` (blocking Phase-1 MITM false-blame bans) with per-input expiry-weighted `RefreshFees`, the 8-equation Issuer Honest-Issuance NIZK (`OAFE/HonestIssue/v2`), the strict 2-step Phase-3 `RoundPhase` barrier (`CollectingInputs -> CollectingOutputs -> SigningTree -> TreeSigned -> Finalized`, plus `Aborted` on `BlameAbort`), `fee_sats == 0` with `AggregatedBulletproof51` (`820 B` for `m = 4`), `amount_sat >= P2TR_DUST_SAT (330 sat)` receipt enforcement (`reissue_credentials_only` emits no receipt for `0`-sat splits), **input-cosigned** multi-level bottom-up radix-4 TRUC v3 VTXO trees (`build_radix4_vtxo_tree`, signing **ALL internal nodes `nodes[0..]`**, attaching witnesses to every `signed_nodes[k]`, `<= 4` child P2TR + `0 sat` BIP-433 P2A ephemeral anchor per node, `vsize <= 1,000 vB` per node & `tx_round.vsize() <= 10,000 vB`) under `Proposal/v4` (committing `tx_round_txid` + `vtxo_tree_root_txid`) with stateful ASP-last nonce locking (`lock_user_tree_nonces_and_reveal_asp_nonce` rejecting `raw_r_eff.is_identity()` before partials), `finalize_tree_signing` delivering `SignedVtxoTree` in `TreeSigned` verified client-side via `verify_proposal_and_signed_tree` strictly before `submit_forfeits_and_broadcast`, `NonceAgg` (`0x00*33` sentinel + `R = G` fallback, `NonceCancellationRetry`), hedged `NonceGen`, `ApplyTweak`, signed `BlameAbort` (`RoundPhase::Aborted`) + `restart_blame_round` (requiring `Aborted`, non-empty culprits, `attempt_seq < MAX_BLAME_ROUNDS = 2`, rotating `kvac_value_sk`, rejecting prior `output_pubkey`s, signing fresh `RoundParams/v6`), RAM-only `RoundSecretNonces` in production `bark`, `EquivocationFraudProof`, and **pre-broadcast flat `1 + N` connector forfeits** (`InteractiveConnectorForfeitGate` delegated to `ark-shield-verified-core`, `connector_forfeit_pre_broadcast_safe`, Bitcoin Core v29+ Ephemeral Dust compliant: `output[0] = vtxo_amount_sat + 330 sat`, `output[1] = 0 sat` P2A, strict `fee == 0 sat`, CPFP via 1P1C; flat-connector L1 footprint `43 * N` vB/round on `tx_round`, e.g., `~2,752 vB` at `N = 64`, ~7× stock `bark`, explicit `unredeemed_dust_burn_sat` reporting) eliminating the post-confirmation `hArk` 1-of-N hostage vs. server-theft dilemma (`post_confirm_shared_unlock_deadlock`). Blinded Rounds are interactive-only (`AutoRefreshStrategy::Delegated` remains the non-private offline expiry fallback).

```mermaid
sequenceDiagram
    participant S as Ark Server
    participant C1 as Client (Tor #1)
    participant C2 as Client (Tor #2)
    participant L1 as Bitcoin L1

    Note over S,C2: Phase 0 - Signed RoundParams/v6
    S->>C1: Signed RoundParams/v6 (KVAC + Anti-DoS + ppm + exit_delta + wakeup_bits)
    S->>C2: RoundParams/v6 (cross-checked identical digest)

    Note over S,C1: Phase 1 - Input Registration (Tor #1)
    C1->>S: InputAttest/v4 (exit_delta, rem_blocks) + cosigner_pk + BlindReq
    S->>S: Verify ownership, unique cosigner_pk, RefreshFees net_sat
    S->>C1: BlindIssueResp + 8-Eq Honest-Issuance NIZK (v2)
    C1->>C1: Verify 8-Eq NIZK and unblind credentials

    Note over S,C2: Phase Barrier (CollectingInputs -> CollectingOutputs)
    C2->>S: Fresh output key (>= 330 sat) + Show + AggBP51
    S->>S: Verify context bind, balance, unique nullifiers, fresh pk
    S->>C2: Signed OutputInclusionReceipt

    Note over S,L1: Phase 3a (SigningTree -> TreeSigned) & 3b (TreeSigned -> Finalized)
    S->>C1: Signed Proposal/v4 + Multi-Level Radix-4 All Nodes (0 sat P2A)
    S->>C2: Signed Proposal/v4 (same output list & txids)

    alt Server omitted a receipted output
        C2->>L1: Publish EquivocationFraudProof
        C1->>C1: Abort signing and refuse forfeit
    else All receipted outputs present
        C1->>S: Lock BIP-327 MuSig2PubNonces across all nodes (RAM nonces)
        S->>C1: Reveal hedged ASP nonces (lock_user_tree_nonces_and_reveal_asp_nonce)
        C1->>S: Phase-1 cosigner partial sigs (all internal nodes)

        opt Cosigner stalls or sends bad partial
            S->>C1: Signed BlameAbort (Aborted) -> restart_blame_round (cap <= 2)
        end

        S->>C1: Verified SignedVtxoTree (RoundPhase::TreeSigned)
        C1->>C1: verify_proposal_and_signed_tree before signing forfeit
        C1->>S: Pre-Broadcast 0-Fee P2A Connector Forfeit (v29+ Ephemeral Dust)
        S->>S: submit_forfeits_and_broadcast (verified-core gate)

        alt Any holdout withholds forfeit
            S->>C1: Pre-Broadcast BlameAbort (Aborted; tx withheld)
        else 100% valid forfeits received in TreeSigned
            S->>L1: Broadcast funding_tx (Finalized + unredeemed_dust_burn_sat)
            L1-->>C2: All N outputs unlock simultaneously
        end
    end
```

---

## Diagram 3: 3-State Wallet Quarantine, `SpendPolicy`, & Crash-Safe WAL State Machine

Shows mechanically proved client invariants from `StateMachinePrivacy.lean`, `SessionSafety.lean`, and `RustRefinement.lean`:
1. **3-State VTXO Quarantine & `SpendPolicy` (`quarantine_severs_wallet_linkage`, `quarantine_never_links_two_ln_sessions`):** Under default `SpendPolicy::StrictSingleClean`, `PreMix` and `Quarantined` VTXOs never fund outbound Lightning sends or merge across sessions (`AllowMultiClean` and `ExplicitUrgentOverride` remain explicit opt-ins). Every outbound LN send enforces fresh change keys (`change_pk != htlc_pk`), disabling `m/350'/2'` recovery mailbox uploads (`post_recovery_vtxo_ids`) and `RecoverVtxosByXpub` is explicitly **staged** behind `GetRoundFilters` RPC (`pver = 7`) + a versioned, crash-atomic seed-encrypted backup (`m/350'/99'/0'`) so off-round `arkoor`/LN VTXOs are never lost on device loss, and PR-1 stock `captaind` planning uses cliff-free backtracking `plan_pr1_stock_refresh_outputs` (19-entry `CANONICAL_DENOMS_SAT` emitting `<= 3` canonical `Clean` outputs + `1` explicit `Quarantined` remainder within `max_round_participation_outputs = 4`, backtracking on `D + r` when `1 <= r < 330` so e.g. `1_000_200 -> [500_000, 200_000, 200_000]` clean + `100_200` quarantined, proved in Lean `rust_pr1_stock_refresh_exact_conservation_and_bounds`, conserving 100% of satoshis with zero KVAC). Mobile push wakeups use single-bucket key grinding (`EphemeralMailbox::from_keypair_with_prefix_bits` rejecting `Point::IDENTITY` + `generate_in_bucket`, globally committed via `RoundParams/v6.wakeup_prefix_bits`, avoiding the $\binom{64}{4} = 635{,}376$ multi-bucket subset fingerprint) or Tor/OHTTP polling.
2. **Crash-Safe WAL Signing Persistence (`wal_crash_trace_never_reuses_nonce`, `shrincs_wal_crash_never_reuses_leaf`, `shrincs_wal_fors_at_most_once`):** Production `bark` keeps ephemeral `secp256k1` `RoundSecretNonces` strictly in volatile RAM (`PersistentNonceWal` / `CrashSafeNonceStore` using `MuSig2SecNonce::generate_hedged` applies only to custom signers persisting sessions across restarts). Stateful height-11 `2,048`-leaf `SHRINCS` WOTS+C leaves (`1,461 B` sig, `Node/v3`)—and the single-use `fors_spent` bit for the strictly one-time emergency FORS fallback (`2,369 B`, `FORS/Node/v3`)—both providing **128-bit classical / 64-bit Grover PQ** at `n = 16`, `fsync` to durable WAL (with strict parent-directory `sync_all()` error propagation) before any signature leaves the device. After power loss, volatile RAM is wiped and post-crash resume reloads strictly from `walNextId`, `walNextLeaf`, and `fors_spent` with zero reuse.

```mermaid
stateDiagram-v2
    state "VTXO 3-State Quarantine" as QuarantineSM {
        [*] --> PreMix : Board or unmixed VTXO
        PreMix --> Clean : Blinded Round (19-entry 1-2-5)
        PreMix --> PreMix : Blocked from direct LN send
        Clean --> SpentLN : Single-VTXO LN send
        SpentLN --> Quarantined : Fresh change pubkey
        [*] --> Quarantined : LN receive / PR-1 remainder
        Quarantined --> Clean : Isolated 1-input wash
        Quarantined --> Quarantined : Blocked from merge/LN
    }

    state "Crash-Safe WAL Persistence" as WalSM {
        [*] --> WalIdle : Load WAL counters
        WalIdle --> WalAllocated : Alloc hedged nonce (fsync)
        WalAllocated --> WalFsyncSpent : fsync spent hash before send
        WalFsyncSpent --> WalIdle : Zeroize secret nonce
        WalAllocated --> CrashResume : Crash / power loss
        WalFsyncSpent --> CrashResume : Crash / power loss
        CrashResume --> WalIdle : Drop volatile RAM; reload WAL
        WalIdle --> ShrincsFors : 2,048 XMSS leaves spent
        ShrincsFors --> KeyRotated : fsync fors_spent=true
        KeyRotated --> WalIdle : Rotate SHRINCS keypair
    }

    QuarantineSM --> WalSM : Phase-3 signing
```

---

## Diagram 4: Hardened 3-Leaf Taproot `PtlcVtxoPolicy` (`0x0d`, Zero `OP_SHA256`) & Exact 3-Regime Timelock Partition

Mainstream Lightning (`BOLT11`/`BOLT12`) uses SHA-256 HTLCs today, so immediate mainnet private LN uses `bark`'s neutral `HtlcVtxoPolicy` (`0x0c`) + external LSPs paired with client-side onion routing, quarantine, anonymous Anti-DoS tickets, and the MPP Anti-Hash-Link Guard (hiding plaintext invoices on external LN sends, while retaining **100% intra-Ark `payment_hash` correlation** until PTLCs deploy). Once Lightning PTLCs deploy, Bark-Shield activates the hardened **non-custodial 3-leaf `PtlcVtxoPolicy` (`0x0d`)** shown below—eliminating every `OP_SHA256`/`OP_HASH160`/`OP_HASH256` opcode, omitting any unguarded `MuSig2(gateway, server)` leaf, enforcing **`MIN_CLAIM_WINDOW = 12`** (`claim_exit_delta >= 12`, `exit_delta >= claim_exit_delta + 12`, `expiry_height > claim_exit_delta + 12`, `expiry_height < 500_000_000`, plus `validate_with_batch_expiry`: `batch_expiry > expiry_height + exit_delta`), and restoring **Leaf 1 to 5 instructions (`40 B`, `CLTV(exp)`, `0 CSV`)** matching `bark` `0x0c` so the **exact 3-regime timelock partition** (`ptlc_three_regime_timelock_partition`) holds exhaustively over every `confHeight`: **Regime 1** (`confHeight + claim_exit_delta <= expiry_height`: Leaf 3 wins, operationally guaranteed via `gateway_safe_ln_cltv_max` / Lean `ptlc_gateway_ln_cltv_margin_safe`: `lnCltvExpiry + treeConfirmMargin + claimExitDelta <= expiryHeight`), **Regime 2** (`confHeight + claim_exit_delta == expiry_height + 1`: exact mempool tie), and **Regime 3** (`expiry_height + 2 <= confHeight + claim_exit_delta`: Leaf 1 beats Leaf 3 and Leaf 2 across both the pre-expiry dead-zone and all post-expiry heights; contrast `ptlc_leaf1_with_csv_enables_post_expiry_theft`). Both `build_adaptor_claim_tx` (`107 B`, paired with `build_leaf3_tapscript_witness` constructing the full `[sig, leaf3_script, control_block]` witness) and `build_3of3_keypath_claim_tx` (`107 B`, targeting Ark `PubkeyVtxoPolicy(gateway, server, exit_delta)`) enforce `amount_sats >= P2TR_DUST_SAT (330)` and `fee == 0 sat` with a **`0 sat` BIP-433 P2A ephemeral anchor** (`OP_1 0x4e73`) for CPFP fee bumping. Standard non-custodial flow uses cooperative online 3-of-3 keypath settlement + Leaf-3 2-of-2 adaptor fallback; the opt-in **genuine split 3-party interactive 3-of-3 keypath adaptor** (`pre_sign_3of3_keypath_adaptor_partial` / `verify_3of3_keypath_adaptor_partial` / `aggregate_3of3_keypath_adaptor_presig`, with `complete_3of3_keypath_adaptor_claim` independently recomputing the BIP-341 sighash; Lean `ParitySign.unique` + `ptlc_3of3_presigned_keypath_adaptor_complete_verifies`) enforces via `PtlcRefundGuard` that `captaind` MUST NOT grant an off-chain Leaf-1 refund without Gateway revocation—paired with split BIP-327 adaptors (`BarkShield/MuSig2Adaptor/noncecoef/v1` `T`-binding) and AMHL hop blinding (`T_ln = T_ark + y * G`).

```mermaid
flowchart TD
    subgraph PTLC["3-Leaf PtlcVtxoPolicy Taproot Tree (0x0d, Zero Hash Opcodes, 3-Regime Timelocks)"]
        ROOT["P2TR Key Q = P_int + t_tap * G<br/>Leaf Depths: 1, 2, 2 · MIN_CLAIM_WINDOW = 12<br/>batch_expiry > expiry_height + exit_delta"]
        KP["Internal Keypath<br/>Online 3-of-3 MuSig2(payer, gw, srv)<br/>Opt-In Split Adaptor + PtlcRefundGuard"]
        L1["Leaf 1 (Depth 1, 40 B)<br/>CLTV(exp), 0 CSV<br/>MuSig2(payer, srv) — Regime 3 Refund"]
        L2["Leaf 2 (Depth 2, 45 B)<br/>CLTV(exp) + CSV(exit) + payer"]
        L3["Leaf 3 (Depth 2, 38 B)<br/>CSV(claim >= 12) + MuSig2(payer, gw)<br/>Regime 1 Claim + Leaf-3 Witness + 0 sat P2A"]
        ROOT --> KP
        ROOT --> L1
        ROOT --> L2
        ROOT --> L3
    end

    subgraph AMHL["AMHL Hop Blinding (Future LN PTLCs)"]
        direction LR
        P["Payer Wallet<br/>Clean VTXO"]
        G["Swap Gateway<br/>Ark -> LN"]
        R["LN Routers<br/>Blinded Path"]
        M["LN Receiver<br/>Holds t_ln"]

        P -->|"1. Lock T_ark"| G
        G -->|"2. T_ln = T_ark + y*G"| R
        R -->|"3. Onion PTLC"| M
        M -->|"4. Reveal t_ln"| G
        G -->|"5. Extract t_ark"| P
    end

    style PTLC fill:none,stroke:#868e96
    style AMHL fill:none,stroke:#868e96

    KP -.->|"3-of-3 Keypath (107 B + 0 sat P2A)"| G
    L3 -.->|"Leaf-3 Adaptor (107 B + 0 sat P2A)"| G
```

---

## Diagram 5: 3-Stage Post-Quantum Migration Roadmap

Demonstrates Bark-Shield's zero-flag-day upgrade path aligned with Bitcoin's hash-based post-quantum roadmap (BIP-360 `P2MR` + `NIST P-521` / `SHRINCS`), moving from mainnet Taproot today through immediate off-chain HNDL hardening to pure-SHA-256 post-quantum research prototypes (with explicit $\mathbb{F}_{p^5} \to \mathbb{F}_{p^7}/\mathbb{F}_{p^8}/\mathbb{F}_{p^9}/\mathbb{F}_{p^{10}}$ + SHA-384 + `n=24/32` SHRINCS upgrade path for classical `Cl128` w/ slack and true end-to-end 100-bit QROM).

```mermaid
flowchart LR
    subgraph ST1["Stage 1 - Mainnet Today"]
        S1A["KVAC: secp256k1 CMZ14<br/>688 B BP51 / 820 B AggBP51"]
        S1B["Receipts: BIP-340 (64 B)"]
        S1C["Tree: Radix-4 All Nodes + 0 sat P2A<br/>0-Fee P2A Pre-Broadcast Forfeits"]
        S1D["LN: Htlc (0x0c) Today<br/>3-Leaf PTLC (0x0d) Later"]
    end

    subgraph ST2["Stage 2 - Off-Chain P-521"]
        S2A["KVAC: NIST P-521 CMZ14<br/>1,402 B BP51 / 1,670 B AggBP51"]
        S2B["Receipts: P-521 Packed66 (132 B)<br/>or 2,048-Leaf SHRINCS"]
        S2C["Tree: Mainnet L1 MuSig2<br/>+ Pre-Broadcast Forfeits"]
        S2D["HNDL: ~260-bit Classical<br/>Off-Chain Transcript"]
    end

    subgraph ST3["Stage 3 - PQ Research (SHA-256)"]
        S3A["Vouchers: WHIR F_p^5 Prototype<br/>~66.3 KB Vector, 265-293 MiB"]
        S3B["Receipts: SHRINCS Node/v3 (1,461 B)<br/>+ 1-Time FORS/v3 (2,369 B), 64b PQ"]
        S3C["Tree: L1 Covenants + P2MR"]
        S3D["Upgrade Path:<br/>F_p^8 (Cl128+Slack) · F_p^9/F_p^10 + SHA-384 + n=24/32"]
    end

    style ST1 fill:none,stroke:#868e96
    style ST2 fill:none,stroke:#868e96
    style ST3 fill:none,stroke:#868e96

    ST1 -->|"Config Flip"| ST2
    ST2 -->|"PQ + P2MR"| ST3
```

---

## Diagram 6: Verified Cryptographic Performance & Wire-Size Reductions

All data points below come directly from unmocked release benchmarks in `rust/ark-shield-core` (`rust-bitcoin 0.32`, `libsecp256k1`, **96/96** release tests = `13` `#![no_std]` `ark-shield-verified-core` actively delegated to by `ark-shield-core` + `83` `ark-shield-core` under `-D warnings`, incl. `9` OAFE E2E/red-team, `29` audit regressions, `10` red-team regressions, and `19,500` Rust↔Lean oracle checks across `16` command families incl. `PR1_REFRESH`, `ARB_SEND`, and `MOD500_PAIRS`, plus Cargo `--no-default-features` `secp256k1`-only `20/20` tests [`12` lib + `8` OAFE] truly excluding `P-521`, `WHIR-STARK`, `SHRINCS`, `simulator`, `FileWal`, and `17,339` zero-panic fuzz trials).

### 6A. Multi-Output `AggregatedBulletproof51` vs. Individual `BulletproofRange51` (`secp256k1`, Bytes)

```mermaid
xychart-beta
    title "Multi-Output 51-Bit Range Proof Size on secp256k1 (Bytes, m=4 is 3.36x Smaller)"
    x-axis ["m=1 BP51", "m=2 AggBP51", "m=2 Individual", "m=4 AggBP51", "m=4 Individual"]
    y-axis "Raw Range Proof Size (Bytes)" 0 --> 3000
    bar [688, 754, 1376, 820, 2752]
```

### 6B. 2-to-3 `HaReissueRequest` Range-Proof Bytes & Verification Latency (`secp256k1`)

```mermaid
xychart-beta
    title "2-to-3 HaReissueRequest Verification Latency on secp256k1 (ms)"
    x-axis ["AggBP51 (820 B range)", "BP51 (2,064 B range)", "AOS51 (19,737 B range)"]
    y-axis "Full Reissue Verify Latency (ms)" 0 --> 36
    bar [11.38, 11.74, 31.80]
```

### 6C. Stage-3 Full-PQ Isolated Client Prover Peak RAM (`log_w = 19` vs. `log_w = 18` + L2 Streaming)

```mermaid
xychart-beta
    title "Stage-3 Full-PQ Isolated Client Prover Peak RAM (MiB)"
    x-axis ["log_w=19 Baseline (2-in/1-chg)", "log_w=18 + L2 Stream (2-in/1-chg)", "log_w=18 + L2 Stream (1-in/1-chg)"]
    y-axis "Peak Resident RAM (MiB)" 0 --> 1200
    bar [1100, 293, 265]
```

### Accompanying Verified Benchmark & Size Tables

#### Table 6.1: `AggregatedBulletproof51` (`m ∈ {1, 2, 4}`) & 2-to-3 `HaReissueRequest` Benchmarks

| Construction / Mode | `secp256k1` Size | `secp256k1` Verify | `NIST P-521` Size | Notes |
| :--- | ---: | ---: | ---: | :--- |
| **`AggregatedBulletproof51` (`m = 1`)** | **`688 B`** | **`2.47 ms`** | **`1,402 B`** | Identical to single `BulletproofRange51` (`6` IPA rounds) |
| **`AggregatedBulletproof51` (`m = 2`)** | **`754 B`** | **`4.00 ms`** | **`1,536 B`** | `1.82×` smaller than `2 × 688 = 1,376 B` (`7` IPA rounds) |
| **`AggregatedBulletproof51` (`m = 4`)** | **`820 B`** | **`6.78 ms`** | **`1,670 B`** | **`3.36×` smaller** than `4 × 688 = 2,752 B` (`8` IPA rounds) |
| **2-to-3 `HaReissueRequest` (`AggBP51`)** | **`820 B`** range (`3,165 B` wire) | **`11.38 ms`** | `1,670 B` range | Pads `k = 3` to `m = 4` in one single-MSM IPA proof |
| **2-to-3 `HaReissueRequest` (`BP51`)** | `2,064 B` range (`4,564 B` wire) | `11.74 ms` | `4,206 B` range | 3 independent 6-round `BulletproofRange51` proofs |
| **2-to-3 `HaReissueRequest` (`AOS51`)** | `19,737 B` range (`22,249 B` wire) | `31.80 ms` | `40,545 B` range | Legacy zero-setup OR-ring fallback (removed in Option B unification) |

#### Table 6.2: Classical, Off-Chain `P-521`, and Full-PQ Primitive Wire Sizes

| Primitive / Artifact | Stage 1 (`secp256k1`) | Stage 2 (`NIST P-521`) | Stage 3 (Pure SHA-256 PQ) | Notes |
| :--- | ---: | ---: | ---: | :--- |
| **51-Bit Range Proof (`Aos51` Legacy)** | `6,579 B` | `13,515 B` | *Inside STARK* | Zero-setup OR-ring fallback |
| **51-Bit Range Proof (`BP51` / `AggBP51` `m=4`)** | **`688 B`** / **`820 B`** | **`1,402 B`** / **`1,670 B`** | *Inside STARK* | `9.56×` vs AOS51; `3.36×` vs `4×BP51` |
| **CMZ14 `HaShowDirect` (GGM/AGM + ROM)** | **`274 B` unlocked / `339 B` locked** | **`546 B` / `679 B`** | *Inside STARK* | Unlinkable re-randomized MAC presentation + nullifier |
| **Compact 1-in / 1-chg `HaReissueRequest` Wire** | **`1,700 B`** | **`3,400 B`** | **`~66.3 KB`** *(`Pq100` STIR-round profile)* | Includes `agg_bulletproof` tag; `fee_sats == 0` |
| **Ark Server Receipt Signature (`ReceiptSigner`)** | **`64 B`** (`BIP-340`) | **`132 B`** (`P-521` packed66; `66 B` pk) | **`1,461 B`** stateful / **`2,369 B`** 1-time FORS | Height-11 `2,048`-leaf `SHRINCS` (`Node/v3` & `FORS/Node/v3`; **both 128-bit classical / 64-bit Grover PQ** at `n = 16`) |
| **Framed `RoundParams/v6` / `OutputInclusionReceipt`** | **`500 B`** / `195 B` (`WsArk`) · `196 B` (`OAFE`) (`BIP-340`) | **`942 B`** / `263–264 B` (`P-521` packed66) | **`1,913 B`** / **`1,593 B`** (`SHRINCS`) | `RoundParams/v6` commits `ppm_per_1000_blocks`, `vtxo_exit_delta`, `wakeup_prefix_bits`, `antidos_kvac_params`, & `lock_mode` |

#### Table 6.3: Stage-3 PQ Research KoalaBear $\mathbb{F}_{p^5}$ `WHIR-STARK` Mobile Optimization (Depth-10, 1,024 Leaves)

| Configuration | Private Witness Wires | `Pq100` STIR Profile (`queries=[44,28]`) | `Cap128` Proof Size | Client Prove | Server Verify | Isolated Client Peak RSS |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **`log_w = 19` Unfused Baseline (`2-in/1-chg`)** | `376,195` | `~47.0 KB` *(pre-joint-Grover baseline)* | `~30.0 KB` | `~1,930 ms` | `~5 ms` | `~1,100 MiB` |
| **`log_w = 18` + Fused Tables + L2 Stream (`2-in/1-chg`)** | **`169,299`** *(-55.0%)* | **`~66.1 KB`** | **`30.0 KB`** | **`296 ms`** | **`4.16 ms`** | **`292.9 MiB`** *(-3.76×)* |
| **`log_w = 18` + Fused Tables + L2 Stream (`1-in/1-chg`)** | **`87,719`** | **`~66.3 KB`** *(`~65.5–66.7 KB` across runs)* | **`30.0 KB`** | **`263 ms`** | **`4.08 ms`** | **`265.1 MiB`** *(-4.15×)* |

*Stage-3 PQ Soundness & ZK Scope Note:* `Pq100` (`pow_bits = [28, 22]`, `queries = [44, 28]`) achieves 100-bit joint-Grover QROM **ONLY for the two STIR query+PoW rounds** (`whir_stir_query_rounds_joint_grover_100bit`, $\le 2^{-101}$). End-to-end QROM on the current $\mathbb{F}_{p^5}$ + 256-bit SHA-256 prototype is bounded by ~76-bit Grover (`< 2^{77}`) on 0-PoW degree-5 $\mathbb{F}_{p^5}$ sumchecks / ~68.5-bit (`> 2^{-69}`, true `totalFieldNum = 270,809`, zero Round-0 OODs; `< 2^{-136}` classical upper bound) CMS19 state-restoration (`whir_f5_sumcheck_qrom_grover_bottleneck`), the BOTH-round BCIKS20 $\mathbb{F}_{p^5}$ proximity ceiling using odd-`invRateLog2` ceiling across Round 0 (`2^64`) and Round 1 (`2^70` covering `2^{69.5}`: $\mathbb{F}_{p^5}$ R1 `> 2^{-85}` classical / `> 2^{-42.5}` QROM; `bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling`, `domainBciks130_impossible_f5` / `_f6`), and 85.3-bit BHT SHA-256 Merkle collisions (`sha256_bht_quantum_collision_bound`). Upgrading to $\mathbb{F}_{p^7}$ gives unconditional BOTH-round classical `Cl128` without slack (`whir_cl128_f7_classical_soundness_unconditional`), whereas with `18`-bit $\eta^{-3}$ slack (`bciks20_with_eta_slack_f7_vs_f8`) $\mathbb{F}_{p^7}$ is borderline ($\approx 2^{-128.9}$) and $\mathbb{F}_{p^8}$ achieves `< 2^{-158}`; $\mathbb{F}_{p^9}$ (`domainBciks204_f9`, covering bare `2^70`, while `18`-bit $\eta^{-3}$ slack requires $\mathbb{F}_{p^{10}}$ for `≤ 2^{-204}` classical) + SHA-384 + `n = 24/32` SHRINCS reaches true end-to-end 100-bit QROM. `spartan_whir.rs` Layer-2 WHIR ZK joint rank checks `whir_prove_chained`'s exact structured Round-`r` `cur_weight` (zero fake Round-0 OODs, including `extra_sparse` at `sc3_mask_start = 163,689`; `16/16 FULL RANK`: `Pq100` `865/1024`, `Cl128` `613/1024`, `Cap128` `443/1024`), which remains empirical rather than an unconditional MDS proof.

#### Table 6.4: 500-User × 12-Round Adversarial Simulator — Synthetic Model (`5%` Simultaneous Stallers, `0%` / `1%` Tor E2E)

| Protocol Mode | Denom Entropy | P1→P2 Link (`0%` / `1%` Tor) | External LN→Ark Link (`0%` / `1%` Tor) | 3-Shard MPP Link (`0%` / `1%` Tor) | Cross-Session Cluster | Tree-DoS Finalized |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock `bark` (Baseline)** | `0.00 b` | `100.00%` / `100.00%` | `100.00%` / `100.00%` | `100.00%` / `100.00%` | `100.00%` | `100.0%` |
| ***Dog Pack* (2026 Proposal)** | `0.00 b` | `100.00%` / `100.00%` | `58.38%` / `58.38%` | `100.00%` / `100.00%` | `84.60%` | **`0.0%`** |
| **Bark-Shield Mainnet HTLC (`0x0c`) / Stage 3 PQ** | **`6.97 b`** | **`1.08%`** / **`1.97%`** | **`4.61%`** / **`5.92%`** *(100% intra-Ark)* | **`10.10%`** / **`11.55%`** | **`0.00%`** | **`100.0%`** |
| **Bark-Shield Future PTLC (`0x0d`, Stage 1/2)** | **`6.96–6.97 b`** | **`1.07%`** / **`2.11%`** | **`0.73%`** / **`2.05%`** | **`0.00%`** / **`0.32%`** | **`0.00%`** | **`100.0%`** |

*Radix-4 `VtxoTreeSpec` Phase-3 Cosigning Budget (`Radix4TreeCosignBudget` for 500 users × 2 outputs, fanout `4`) & Flat-Connector L1 Footprint:* `ws_ark.rs` signs **ALL** bottom-up internal tree nodes matching `estimate_radix4_cosign_budget` (e.g., `17` leaves = `8` nodes; `1,000` leaves = depth `5`, `334` internal nodes [`250 + 63 + 16 + 4 + 1`], each TRUC v3 node `<= 4` child P2TR + `0 sat` P2A anchor ≈ `254 vB <= 1,000 vB`), yielding **`32,732 B`** upload (`334 × 98 B`) and **`22,044 B`** download (`334 × 66 B`) per cosigner, **`27.39 MB`** aggregate Ark server traffic per round. Flat `1 + N` P2TR connectors add `43 * N` vB/round on `tx_round` (e.g., `~2,752 vB` at `N = 64`, ~7× stock `bark`, hitting `10,000 vB` around `~230` inputs).

---

## Diagram 7: 4-PR `bark` Upstreaming Pipeline (`pver = 6 -> 7 -> 8 -> 9`)

Shows the incremental, backwards-compatible deployment sequence across `bark-wallet`, `ark-lib`, `bark-server-rpc`, and `bark-server` (`captaind`), keeping `MIN_PROTOCOL_VERSION = 4` intact throughout so legacy clients never break.

```mermaid
flowchart LR
    BASE["Baseline bark<br/>pver 4..6<br/>HtlcVtxoPolicy 0x0c"]
    PR1["PR 1: Client Hygiene<br/>pver 6 (Ready to Upstream)<br/>Quarantine + Backtracking <= 3+1<br/>generate_in_bucket + Tor"]
    PR2["PR 2: Blinded Anti-DoS<br/>pver 7 (Prototype; CT Backend)<br/>HaShowDirect (274/339 B) + 3-Resp SHVZK<br/>BP51/AggBP51 + GetRoundFilters"]
    PR3["PR 3: Blinded Rounds<br/>pver 8 (Prototype; Regtest + CT)<br/>RoundParams/v6 + Radix-4 All Nodes<br/>TreeSigned + 0-Fee P2A Forfeits"]
    PR4["PR 4: Private LN & PQ<br/>pver 9 (Future / Research)<br/>Client Onion 0x0c (Ext. LN)<br/>3-Regime 0x0d (0-CSV L1) / PQ"]

    BASE --> PR1 --> PR2 --> PR3 --> PR4
```
