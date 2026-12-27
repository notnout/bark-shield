# Bark-Shield

**End-to-end payment privacy for Ark and Lightning on Bitcoin Taproot (`secp256k1`, zero soft forks, but aligned with future updates), with a spec, reference Rust implementation, Lean 4 proofs of specific subproblems, and independent pure-Python cross-verifier.**

_Note: AI has been used heavily for bark-shield with thorough human guidance, oversight and many iterations._

![Bark-Shield: Four Parallel Privacy Pillars](docs/assets/bark-shield-overview.jpg)

---

## Core Protocol Design (`secp256k1` Mainnet)

Bark-Shield addresses Ark round linkage, Phase-3 signing DoS, forfeit relinking, and wallet/Lightning correlation using **four parallel mechanisms**:

1. **Accountable Blinded Rounds (WabiSabi-Ark + Unified `HA-KVAC` OAFE):** Phase-1 inputs receive ROS-resistant lock-optional `HA-KVAC` credentials (GGM/AGM + ROM, unified in `src/kvac.rs`) + an 8-equation `HonestIssue/v2` NIZK under globally signed `RoundParams/v6`. Phase-2 anonymous outputs redeem credentials on Tor Circuit #2 with structurally zero Phase-2 fees and `AggregatedBulletproof51` (sole range proof: `688 B` single / `820 B` `m = 4`) into canonical `1-2-5` denominations and collect signed `OutputInclusionReceipt`s (`>= 330 sat`). The **OAFE-first primary path (`OafeCoordinator`)** eliminates flat connectors (`154 vB` constant `tx_round`) and catches server omission via `EquivocationFraudProof` (`Proposal/v4`); the interactive radix-4 `WsArkCoordinator` remains available as an optional zero-`cosignerd` fallback.
2. **Oblivious Adaptor-for-Forfeit Exchange (OAFE) & Zero-`cosignerd` Fallback:** Per-user `hArk` `unlock_hash` values re-link inputs to outputs at forfeit time, while a post-confirmation shared unlock hits a 1-of-N hostage vs. server-theft deadlock (`post_confirm_shared_unlock_deadlock`). `HA-KVAC` OAFE ([docs/OAFE.md](docs/OAFE.md)) resolves both post-confirmation with `154 vB` constant `tx_round` (`-21,500 vB` at `N = 500`), `100%` holdout completion, and zero connectors. The optional interactive `WsArkCoordinator` fallback delivers verified signed VTXO tree nodes (`TreeSigned`) *before* collecting `fee == 0 sat` / `0 sat` P2A connector forfeits (`connector_forfeit_pre_broadcast_safe`).
3. **Private Lightning Bridge (`0x0c` Today -> 3-Leaf `0x0d` for PTLCs):** Moves external LN invoice visibility off `captaind` over neutral `HtlcVtxoPolicy` (`0x0c`) today, upgrading to non-custodial 3-leaf zero-hash `PtlcVtxoPolicy` (`0x0d`, 3-of-3 keypath, `40 B` `0-CSV` Leaf 1, `45 B` Leaf 2, `38 B` Leaf 3 + `0 sat` P2A, AMHL hop blinding) once Lightning PTLCs deploy.
4. **3-State Wallet Quarantine, `SpendPolicy` & Stealth Mailboxes:** Isolates `PreMix -> Clean -> Quarantined` VTXOs with fresh change/claim keys, cliff-free PR-1 splitting (`plan_pr1_stock_refresh_outputs`), committed `RoundParams.wakeup_prefix_bits` + single-bucket grinding (`generate_in_bucket`), and unlinkable unlocked `HA-KVAC` Anti-DoS tickets (`314 B` wire).

For detailed protocol sequence, state-machine, and Taproot tree diagrams, see [docs/DIAGRAMS.md](docs/DIAGRAMS.md).

---

## Verified Measurements (`secp256k1` Default)

### 1. Measured Cryptographic Primitives & Verification Suite

All measurements come from unmocked release builds (`rust-bitcoin 0.32`, `libsecp256k1`, pure Lean 4 `v4.33.1`, independent pure-Python 3 cross-verifier):

| Cryptographic Primitive / Gate | Measured `secp256k1` Result | Notes & Scope |
| :--- | :--- | :--- |
| **51-Bit Range Proof (`m=1` / `m=2` / `m=4`)** | **`688 B`** (`2.47 ms`) / **`754 B`** (`4.00 ms`) / **`820 B`** (`6.78 ms`) | `AggregatedBulletproof51` (`m=4` is `3.36×` smaller than `2,752 B`) |
| **Unified `HA-KVAC` Reissue & Round Frames** | **`1,700 B`** unlocked reissue · **`2,286 B`** OAFE `1->2` · **`500 B`** `RoundParams/v6` (`1,913 B` SHRINCS) · **`196 B`** `Receipt/v3` (`1,593 B` SHRINCS) · **`314 B`** Anti-DoS | Pure `secp256k1` + `64 B` BIP-340 signatures (`AggregatedBulletproof51` sole range proof; zero Phase-2 fees; `HonestIssue/v2` includes fresh ElGamal `r_iss` & `x3` binding) |
| **3-Leaf `PtlcVtxoPolicy` (`0x0d`)** | **3 leaves (`40 B`, `45 B`, `38 B`), `0` hash opcodes**, `112 B` policy / `103 B` pre-sig / `107 B` claim tx (`fee == 0`, `0 sat` P2A) | Exact 3-regime timelock partition (`Leaf 1` `0 CSV`); Leaf-3 control-block witness + split 3-party keypath adaptor; `libsecp256k1` & BIP-341 sighash verified in Python |
| **Multi-Node Radix-4 & v29+ Policy Checks** | **10-output depth-2 tree (4 internal nodes)** signed across all nodes, witnesses attached, `vsize <= 1,000 vB` / `tx_round <= 10,000 vB`, `fee == 0` w/ `0 sat` P2A | Automated Rust Bitcoin Core v29+ TRUC/ephemeral-dust policy test + `libsecp256k1` verification (`bitcoind -regtest` `submitpackage` remains a pre-merge integration step) |
| **`HA-KVAC` OAFE (Zero-Connector Async Rounds)** | **`154 vB`** constant `tx_round` (`-21,500 vB` at `N=500`), **`1,454 B/user`** direct `1->1` (`2,286 B` `1->2` reissue), `10.84–11.79 ms/user` ref Rust | `100%` holdout completion, `0` connectors, `OafePhase` barriers, `RoundParams/v6` + `EquivocationFraudProof`, `BSHW\x01` codecs (`secp256k1` + `P-521`), `28` Lean proofs, Python §8 ([docs/OAFE.md](docs/OAFE.md)) |
| **Formal & Automated Verification** | **305 pure Lean 4** (`62` constructive) + **89 VCV-io** audited declarations (`0` `sorry`, `0` `native_decide`, compile-time `AxiomAudit` gate, unconditional `SECP_N` & `P521_N`), **96 Rust tests** (`13` `#![no_std]` core + `9` OAFE E2E/red-team + `29` audit + `10` red-team + **19,500** Lean oracle checks + `--no-default-features` `20` tests), **Python 3 cross-verifier** (8 sections + **56** negative checks) | Reproduced in one command via `./scripts/verify_all.sh` |

### 2. Synthetic 500-User Simulator Model & Honest Liveness / DoS Stress

> **Synthetic Model Note:** `rust/ark-shield-core/src/simulator.rs` models 500 users × 12 rounds under synthetic fixed `10,000 sat` sends, 4 non-colluding LSPs, `0%` intra-Ark sends, and a colluding adversary (`Ark server + 20% LN routers + wakeup server`). On real mainnet `HtlcVtxoPolicy (0x0c)`, LN-routed payments link directly to the Ark HTLC VTXO `~48.8%` of the time (`100%` for LN-routed intra-Ark HTLCs; direct intra-Ark transfers bypass `0x0c` via PR 3 `bshield1:` Blinded Rounds), real LN amounts are power-law skewed, and CLTV deltas leak hop metadata.

| Modeled Scenario (`simulator.rs`) | Stock `bark` | *Dog Pack* (2026) | **Bark-Shield (`secp256k1`)** |
| :--- | :---: | :---: | :--- |
| **Canonical Denom Entropy (Synthetic)** | `0.00 b` | `0.00 b` | **`6.97 bits`** (`~125×` crowd/denom) |
| **Simultaneous `5%` (25) Sybil Stallers** | `100.0%` (not anon) | **`0.0%` finalized** | **`100.0%` finalized** (all 25 banned in 1 `BlameAbort`) |
| **Sequential 3-Sybil Stallers (1/attempt)** | N/A | `0.0%` finalized | **Aborts round** (3 Sybils banned; hits `MAX_BLAME_ROUNDS = 2` cap) |
| **Honest Mobile Dropout (`1%` per user)** | Async `hArk` | Interactive | **`N=32`: `72.50%` (1-try) / `98.11%` (<=2 retries)** · **`N=500`: `0.66%` / `2.06%`** |
| **LN -> Ark Collusion Link (External LN, 0% Tor e2e)** | `100.00%` | `58.38%` | **`4.61%`** external HTLC (`0x0c`; `100%` intra-Ark) / **`0.73%`** PTLC (`0x0d`) |
| **3-Shard MPP / Cross-Session Clustering** | `100%` / `100%` | `100%` / `84.60%` | **`0.00%` / `0.00%`** PTLC (`10.10%` / `0.00%` HTLC multi-GW) |

---

## Project Readiness & Scope Boundaries

Bark-Shield is structured into three explicit maturity tiers so `bark` maintainers and cryptographers can separate immediately upstreamable fixes from reference protocol prototypes and future research:

1. **Ready to Upstream Now (`bark` PR 1 — Client-Only Hygiene, Zero Server Changes):**
   - Closes three verified `bark` (`02ccef15`, `v0.9.3+`) pubkey-reuse paths (`pay.rs`, `arkoor.rs`, `receive.rs`), blocks static `m/350'/1'` 33-byte `MailboxIdentifier` values (and negations/ephemeral reuse) in interactive rounds (`SubmitPaymentRequest` / `fetch_finished_round`, MR `!2978`) and pre-blinding `RegisterBoard` (`board.rs:240-255`; `board.rs:222` recovery upload gated, polling via `sync_pending_boards()` at `daemon/mod.rs:522`), gates `Wallet::flush_refresh_schedule*` background delegated consolidation (`refresh/mod.rs:310-359`), stages gating daemon `catchup_recovery_vtxos` (MR `!2986`), wires Tor `IsolateSOCKSAuth` (`server-rpc/src/client.rs` + Esplora), adds 3-state coin quarantine (`PreMix -> Clean -> Quarantined`) + `SpendPolicy`, and ships cliff-free `plan_pr1_stock_refresh_outputs` (19-entry `1-2-5` palette up to 5 BTC + explicit `Quarantined` remainder conserving 100% of satoshis on stock `captaind` with zero KVAC). Note `watchmand` runs as a separate daemon with its own `data_dir`, a copy of `captaind`'s mnemonic, and the shared Postgres DB.
2. **Reference Protocol Prototype (`bark` PR 2–3 — Requires Constant-Time Curve Backend & `bitcoind -regtest` Validation):**
   - **Blinded Anti-DoS & Compact Bulletproofs (PR 2):** Epoch-scoped unlocked `HA-KVAC` credentials (`314 B` wire, `HaKeyMode::Unlocked`), 8-equation `HonestIssue/v2` NIZK, and `AggregatedBulletproof51` (`688 B` single / `820 B` aggregated `m = 4`, `3.36×` smaller than `2,752 B`).
   - **OAFE-First Blinded Rounds (PR 3, with Optional Interactive Fallback):** `OafeCoordinator` delivers non-interactive zero-connector rounds (`154 vB` constant `tx_round`, `-21,500 vB` at `N = 500`, `100%` holdout completion) using unified `HA-KVAC` (`HaKeyMode::Locked`), strict `OafePhase` barriers, `BarkShield/OAFE/InputAttest/v1` ownership attestations, `phase2b_context_for_output` output binding, signed `RoundParams/v6`, `OutputReceipt/v3`, and `EquivocationFraudProof` (`Proposal/v4`). The interactive flat-connector `WsArkCoordinator` (multi-level `Radix4VtxoTree` signing, `TreeSigned -> Finalized`, `BlameAbort`, `fee == 0 sat` / `0 sat` P2A forfeits) remains as an optional zero-`cosignerd` fallback.
   - **Production Gaps & Open Ark Trade-Offs:**
     - *Constant-time backend & regtest:* `rust/ark-shield-core` is variable-time reference code (`Drop`-zeroized); because `bark`'s `bitcoin::secp256k1` / `ark::musig` lacks constant-time arbitrary-generator NUMS MSM (`H`, `H_nf`, `BpGens[256]`), production PR 2–3 require `k256` or `secp256k1-zkp` FFI plus `bitcoind -regtest` `submitpackage` validation.
     - *Interactive liveness & cohort size:* Pre-broadcast forfeits avoid the post-confirm shared-unlock hostage/theft deadlock (`post_confirm_shared_unlock_deadlock`) at the cost of interactive Phase 3 (`AutoRefreshStrategy::Delegated` remains the non-private offline fallback). Under `1%` mobile dropout, `N = 32` completes `72.50%` single-try / `98.11%` (`<= 2` retries) vs. `N = 500` at `0.66%` / `2.06%`; blame aborts require full Phase 1–3 restarts (`restart_blame_round`); 3 sequential 1-per-attempt Sybils exhaust `MAX_BLAME_ROUNDS = 2`; and an active malicious `captaind` can attempt 1-abort fake-timeout denomination diffing. Realistic interactive cohorts are `32–64` users. The integrated `[H1]` `HA-KVAC` OAFE module ([docs/OAFE.md](docs/OAFE.md)) provides an async post-confirmation alternative with constant **`154 vB`** `tx_round` (`-21,500 vB` at `N = 500`) and `100%` holdout completion.
     - *L1 connector footprint, residuals & recovery:* Flat `1 + N` P2TR connectors on `tx_round` add `43 * N` vB/round on L1 (`~2,752 vB` at `N = 64`, ~7× stock `bark`) and face BIP-431 1P1C limits while unconfirmed; fresh `RefreshFees` price out `< 656 sat` change and unredeemed `< 500 sat` remainders under round-rotated `kvac_value_sk` are explicitly accounted as `unredeemed_dust_burn_sat`; disabling `m/350'/2'` recovery is staged behind a `GetRoundFilters` RPC + versioned encrypted backup (`m/350'/99'/0'`); and mobile push wallets use single-bucket key grinding (`EphemeralMailbox::generate_in_bucket`) or Tor/OHTTP polling to avoid APNs/FCM multi-bucket fingerprinting ($\binom{64}{4} = 635{,}376$).
3. **Future Upgrades & Optional Research (`bark` PR 4 PTLC `0x0d` & PQ Research Appendix):**
   - *Mainnet LN (`0x0c`) & Intra-Ark `bshield1:` Stealth vs. Future PTLC (`0x0d`):* Direct **intra-Ark** payments bypass `HtlcVtxoPolicy (0x0c)` today via reusable `bshield1:<scan_pk>:<spend_pk>` ECDH stealth addresses inside Blinded Rounds (zero `payment_hash`, zero soft forks), and arbitrary `>= 330 sat` sends document the mod-500 complementary-residue law (`Phase2UnredeemedBurn` eliminates sender odd leaves without Phase-1 fee leakage). For **external LN**, neutral `HtlcVtxoPolicy` (`0x0c`) hides invoices from `captaind` (external-LSP swap RPCs and RGS/onion pathfinding are not yet in `bark`), while LN-routed intra-Ark HTLCs retain `payment_hash` correlation until LN PTLCs deploy. The 3-leaf zero-hash `PtlcVtxoPolicy` (`0x0d`) uses a `40 B` `0-CSV` Leaf 1 matching `bark` `0x0c` refund safety, an exact 3-regime timelock partition (`ptlc_three_regime_timelock_partition` + `gateway_safe_ln_cltv_max`), `0 sat` P2A claim txs + Leaf-3 control-block witnesses, and an opt-in split 3-party keypath adaptor (`PtlcRefundGuard`; `BarkShield/MuSig2Adaptor/noncecoef/v1` `T`-binding vs. `ℓ = 1` serialization under standard `MuSig/noncecoef`).
   - *Optional PQ Research Appendix:* Excluded from `bark` PRs 1–4 and feature-gated behind `p521` / `pq-research` (`--no-default-features` compiles a pure `secp256k1` build excluding `P-521`, `WHIR-STARK`, `SHRINCS`, `simulator`, and `FileWal`). See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) §4 and [docs/FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md) §2.2 for exact benchmarks and honest QROM / BCIKS20 / BHT / `n = 16` SHRINCS security ceilings.

---

## Deeper Documentation

| Document | Focus |
| :--- | :--- |
| **[docs/DESIGN.md](docs/DESIGN.md)** | Focused `secp256k1` Taproot design walkthrough: 4 mechanisms, 2-step Phase-3 sequence, mainnet `0x0c` vs. future 3-leaf `0x0d` 3-regime timelocks, and open trade-offs |
| **[docs/JUST_WALLET.md](docs/JUST_WALLET.md)** | Practical privacy steps for wallet apps consuming the unmodified upstream `bark` SDK (`02ccef15`) today (multi-seed compartments, `change_vtxo_split_factor = 1`, manual `join_next_round` splits, external HTLC swaps, Tor/chain-source hygiene) plus explicit SDK vs. server boundaries |
| **[docs/OAFE.md](docs/OAFE.md)** | `[H1]` Unified `HA-KVAC` OAFE: zero-connector TRUC v3 `154 vB` `tx_round`, async ASP-first MuSig2 forfeits, `BSHW\x01` wire sizes, 9-attack threat matrix, and 28 Lean 4 proofs |
| **[spec/BARK-SHIELD-SPEC.md](spec/BARK-SHIELD-SPEC.md)** | Normative protocol specification: 54-tag domain-separation registry (`RoundParams/v6`, `InputAttest/v4`, `OutputReceipt/v3`, `Proposal/v4`, `ReissueFp/v3`, `Stealth/v2`, `OAFE/*` incl. `OAFE/InputAttest/v1`, `FORS/Node/v3`), `BSHW\x01` / `BSPQ\x01` wire formats, `RoundPhase` / `OafePhase` state machines, WAL rules, and security bounds |
| **[docs/BARK_INTEGRATION.md](docs/BARK_INTEGRATION.md)** | File-and-line 4-PR integration plan for Second's `bark` (`pver 6 -> 9`), OAFE-first PR-3 architecture + optional interactive fallback, Phase-3 protobuf RPCs, SQLite/`IndexedDB`/Postgres migrations, CT `k256` / `secp256k1-zkp` requirement, and operational limits |
| **[docs/ARCHITECTURE.md](docs/ARCHITECTURE.md)** | Full technical architecture: feature-gated crate layout, optional post-quantum research appendix (`NIST P-521`, `WHIR-STARK`, `SHRINCS` with exact QROM/BCIKS20/BHT ceilings), benchmarks, synthetic simulator, and Lean 4 map |
| **[docs/FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md)** | Machine-checked Lean 4 verification inventory (**305** pure-Lean audited theorems, `62` constructive, across 28 modules with compile-time `AxiomAudit` gate + **89** split `lean-vcv/` VCV-io declarations across 10 modules), unconditional `SECP_N` & `P521_N` primality, unified `HA-KVAC` OAFE (`28` decls), transcript framing & wide-scalar bias (`66 B` `< 2^{-262}`), `bshield1:` stealth & mod-500 law, 8 Toy non-vacuity checks, active refinement (`19,500` checks), and trust boundaries |
| **[docs/PROOF_GRAPH.md](docs/PROOF_GRAPH.md)** | CALLA-style semantic Mermaid proof dependency graph across all 38 Lean modules (`lean/` + `lean-vcv/`) with explicit `done` / `part` / `todo` / `hyp` status tracking |
| **[docs/DIAGRAMS.md](docs/DIAGRAMS.md)** | Mermaid diagram suite (architecture, 2-step Blinded Round sequence, Quarantine FSM, 3-leaf PTLC Taproot tree w/ `0 sat` P2A, rollout pipeline, benchmark charts) |
| **[JOURNAL.md](JOURNAL.md)** | Chronological engineering, proof & benchmark log: all 305 pure-Lean + 89 VCV-io proved declarations, formal negative results, and verified performance evolution |

---

## Repository Layout & Verification

```text
bark-shield/
├── docs/                          # Core design, architecture, formal verification, proof graph, bark integration plan, diagrams
├── spec/                          # Normative specification (BARK-SHIELD-SPEC.md) + test_vectors.json
├── lean/ArkPrivacyLean/           # Pure Lean 4 (v4.33.1) formal proofs — 305 audited theorems, zero Mathlib, compile-time AxiomAudit + RefinementOracle
├── lean-vcv/BarkShieldVcv/        # Split VCV-io (v4.36.0) adaptive ROM, GGM & MDS proofs — 92 audited declarations across 10 modules (srcDir = "../lean")
├── rust/ark-shield-verified-core/ # #![no_std] / #![forbid(unsafe_code)] single-source-of-truth core (13 tests, refined by RustRefinement.lean)
├── rust/ark-shield-core/          # Feature-gated reference Rust crate (-D warnings, 83 tests incl. OAFE, 29 audit regressions & 19,500 Lean diff checks)
├── scripts/                       # verify_vectors.py (pure Python 3 stdlib verifier, 8 sections + 56 negative checks) + verify_all.sh
└── .github/workflows/             # Reproducible CI pipeline
```

### Reproduce Everything in One Command

```bash
./scripts/verify_all.sh
```

Or run individual stages directly:

```bash
# 1. Pure Lean 4 formal proofs, native oracle & compile-time axiom gate (305 theorems across 28 modules, 0 sorry, 0 native_decide)
cd lean && lake build && lake build refinement_oracle && lake env lean -DwarningAsError=true ArkPrivacyLean/AxiomCheck.lean

# 2. Standalone #![no_std] verified core + minimal secp256k1-only (--no-default-features) + full Rust release suite
cd ../rust/ark-shield-verified-core && RUSTFLAGS="-D warnings" cargo test --release
cd ../ark-shield-core && RUSTFLAGS="-D warnings" cargo test --locked --no-default-features --release && RUSTFLAGS="-D warnings" cargo test --release -- --test-threads=1 --nocapture

# 3. Independent zero-dependency pure-Python 3 cross-verifier on spec/test_vectors.json (56 negative checks)
python3 ../../scripts/verify_vectors.py ../../spec/test_vectors.json

# 4. (Optional) Split VCV-io adaptive ROM workspace (92 audited declarations; fetch Mathlib oleans once via `lake exe cache get`)
cd ../../lean-vcv && lake build BarkShieldVcv && lake env lean -DwarningAsError=true BarkShieldVcv/Audit.lean
```

---

## Formally Verified Properties (`305` Pure Lean 4 + `92` VCV-io Audited Declarations)

Core proofs live in pure Lean 4 (`v4.33.1`, zero Mathlib, zero `VCVio`, zero `sorry`, zero `native_decide`, zero custom axioms) with a compile-time `run_cmd` axiom gate in [`lean/ArkPrivacyLean/AxiomCheck.lean`](lean/ArkPrivacyLean/AxiomCheck.lean); adaptive ROM and measure-theoretic Vector-Pedersen reductions live in the split [`lean-vcv/`](lean-vcv/) workspace (`v4.36.0`, `srcDir = "../lean"`). Full dependency graph in [docs/PROOF_GRAPH.md](docs/PROOF_GRAPH.md) and explicit trust boundaries in [docs/FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md):

| Category | Modules | Formally Proved Properties (Exact Scope) |
| :--- | :--- | :--- |
| **1. Value Conservation, Group Algebra & 3-Regime PTLC** | `Group`, `KvacSoundness`, `PtlcBridge`, `BulletproofSoundness`, `PqVoucherSoundness` | Exact `Nat` satoshi conservation with zero `mod q` wraparound across Pedersen/CMZ14, 51-bit padded Bulletproofs, and `(24-bit lo, 27-bit hi)` KoalaBear PQ vouchers; 9-equation `HonestIssue` algebra; strict BIP-340 parity/non-identity/challenge-bound 3-of-3 keypath adaptor (`ParitySign.unique`, `ptlc_3of3_presigned_keypath_adaptor_complete_verifies`), exhaustive 3-regime PTLC timelock partition (`ptlc_three_regime_timelock_partition`), and Gateway LN-CLTV margin safety (`ptlc_gateway_ln_cltv_margin_safe`). |
| **2. Unconditional Kernel-Checked Primality** | `P521OrderPrimeCert`, `SecpOrderPrimeCert`, `LucasPrimality` | `decide +kernel` Pratt/Lucas ($n - 1$) and Lucas–Lehmer ($2^p - 1$) primality proofs for `SECP_N` (`instPrimeSecpN`, standalone 13-node `SecpOrderPrimeCert`), `SECP_P`, `KOALA_P`, 521-bit `P521_P`, AND **63-node unconditional `P521_N` (`instPrimeP521N : PrimeOrder P521_N`, `[propext, Quot.sound]`)**, discharging `[PrimeOrder]` on all concrete `secp256k1_*` and `p521_*` theorems. |
| **3. Transcript Framing, Wide Bias, Stealth, Mod-500 & Non-Vacuity** | `TranscriptFraming`, `WideScalarBias`, `StealthAddress`, `ArbitraryAmountPrivacy`, `ToyNonVacuity`, `AxiomAudit` | `U64_BE` length-prefixed framing injectivity (`domain_inj`, `query_inj`), XOF output-length disjointness, **54-tag** live registry distinctness (`[]`, incl. `BarkShield/Stealth/v2` & `BarkShield/OAFE/*`), wide-reduction TV bounds (**`66 B` `< 2^{-262}`**, `98 B` `< 2^{-265}`), packed66 `[y000000x]` canonicality, `bshield1:` ECDH stealth completeness & shared-`scanPk` bijective-`H` ROM DDH unlinkability + conditional intra-Ark `0x0c` correlation severance, mod-500 complementary-residue law & fail-closed `Phase2UnredeemedBurn` (`< 500 sat`), 8 concrete `ToyGroup` non-vacuity checks, and compile-time `AxiomAudit` gate. |
| **4. Split VCV-io Adaptive ROM, GGM & MDS Reductions (`lean-vcv/`, 10 modules)** | `Core/Oracle`, `TwoRoleOracle`, `AdaptiveSchnorrAndAdaptor`, `PedersenAndBulletproofBridge`, `AdaptiveSigmaProtocols`, `BulletproofMiddleFork`, `AdaptiveKvacAgmRom`, `MuSig2ConcurrentSecurity`, `AdaptiveStealthGapDh`, `WhirMdsMaskFoundation` | CALLA `game_liftComp` + framed RO domain disjointness, two-role split-vs-shared ROM equivalence, unconditional `Fact (Nat.Prime P521_N)` & `Fact (Nat.Prime SECP_N)`, adaptive Pointcheval–Stern ROM EUF-CMA (`P521_N` & `SECP_N`), zero-loss adaptor completion ≤ DLog, fixed-statement adaptive Σ-protocols (`12×8` `HonestIssue` & `2×1` `Ct1PedBind`), Bulletproofs `(y, z, x)` algebraic fork extraction (`≤ 109/|F|`, `≤ 318/|F|`, `±u` square collisions), static-KMA 7-entry `HA-KVAC` & `CMZ14` GGM unforgeability, forked MuSig2 DLog algebra + BIP-327 weight collapse + rogue-key sum bound, adaptive two-address stealth (`≤ qH` DDH queries, `qH`-CDH, 6-scalar nonzero bridge `+ 6/|F|`), and standalone base-field `F_p` Vandermonde MDS mask foundation (`WhirMdsMaskFoundation`). |
| **5. Core Computational Reductions & PQ Ceilings** | `GameHopping`, `ForkingLemma`, `CollisionReduction`, `IpaExtraction`, `CmzAgmUnforgeability`, `WhirSoundnessComposition` | ElGamal IND-CPA $\le$ DDH; fixed-statement Bellare–Neven ROM forking (`honest_issue_rom_extraction_bound`); constructive depth-10 Merkle collision → SHA-256 compression + 4-way IV disjointness; inductive 6/7/8-round IPA 4-ary tree extraction; static non-adaptive CMZ14 `MAC_GGM` AGM EUF-CMA ($\le 3/q$); non-vacuous WHIR/BCIKS20/BHT theorems covering BOTH Round 0 (`2^64`) and Round 1 (`2^70` ≥ `2^{69.5}`) + `η^{-3}` slack (`bciks20_with_eta_slack_f7_vs_f8`, `whir_stir_query_rounds_joint_grover_100bit`, `whir_f5_sumcheck_qrom_grover_bottleneck`, `sha256_bht_quantum_collision_bound`, `whir_cl128_f7_classical_soundness_unconditional`). |
| **6. Exact Zero-Knowledge & Full CMZ14 Unlinkability** | `ZeroKnowledgeSimulation` | **Full CMZ14 issuer-unlinkability** over uniform `t ∈ Z_q*` (`uBar ≠ O`) and `(z1, z2, r, rho) ∈ Z_q^4` (unconditional on both `secp256k1` and `P-521`); legacy `reveal_m1 = true` 5-eq SHVZK (superseded in live code by unified `HA-KVAC` 3-response `exactDistEq` SHVZK); 5-eq `Show` & 9-eq `HonestIssue` SHVZK; Schnorr, PTLC & Bulletproofs SHVZK; and conditional WHIR/CFS17 linear-mask HVZK. |
| **7. Modular Composition & Attack Barriers** | `CompositionSecurity` | Finite Shoup's Difference Lemma, multi-instance ElGamal DDH hybrid, coupled rational union-bound round soundness with Bellare–Neven Pillar-2 `Q/H` bound (`secp256k1_ws_ark_classical_soundness_composed`, unconditional `p521_ws_ark_classical_soundness_composed`, `ws_ark_pq_soundness_composed`), 5-hybrid Ark→LN privacy over per-output indexed `connectorUnlockViewIndexed` (+ non-uniform leak contrast) & Sybil-stuffing bound, Frozen-Heart forgery + transcript injectivity, Eurocrypt 2021 ROS poly-time threshold, and Wagner $k$-tree break at $\ell = 16$. |
| **8. Protocol, WAL, Privacy FSMs & Active Rust Refinement** | `WsArkAtomicity`, `SessionSafety`, `StateMachinePrivacy`, `RustRefinement`, `RefinementOracle` | 1-of-N input cosigner VTXO safety, blame attribution, equivocation fraud-proof soundness, pre-broadcast forfeit safety vs. post-confirm shared-unlock deadlock, crash-safe MuSig2 & SHRINCS WALs, 3-state quarantine separation, adaptive wakeup density, and 10 forward-simulation theorems bridging `rust/ark-shield-verified-core` (actively delegated to by `ark-shield-core`) cross-checked across **19,500 / 19,500** bit-exact differential cases (16 command families) against the compiled native Lean 4 oracle. |
| **9. `[H1]` `HA-KVAC` OAFE (28 Decls)** | `OafeHaKvac`, `OafeAdaptor`, `OafeRoundSafety` | Honest-issuance completeness with `r_iss` & `s_asp`, 8-eq `HonestIssue` extraction binding global `x3`, `Show` iff (`δ·G` / `x3_g`) & `exactDistEq` 3-response unlocked SHVZK, unlocked-key CMZ14 equivalence & AGM unforgeability, 0-bit post-extraction unlinkability bijection, raw-polynomial AGM unforgeability (unconditional `SECP_N` & `P521_N`), `1/q` merge non-cancellation, BIP-327 tweaked MuSig2 adaptor extraction, BIP-65 `OAFE-Expiry-Guard`, post-confirm deadlock freedom, single-`Y_batch` partial-merge safety, and `OafeCoordState` equivocation/omission soundness. |

---

## License

MIT — see [LICENSE](LICENSE).
