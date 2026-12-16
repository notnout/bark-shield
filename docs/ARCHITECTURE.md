# Bark-Shield: End-to-End Lightning & Ark Privacy Architecture

Reference technical architecture for Bark-Shield: blinded Ark rounds with accountable MuSig2 tree signing, pre-broadcast connector forfeits, wallet quarantine with stealth wakeup mailboxes, anonymous anti-DoS credentials, and a private Lightning bridge on Bitcoin Taproot (`secp256k1`), plus an optional crypto-agile post-quantum research layer. See [FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md) for the Lean 4 proof inventory and [BARK_INTEGRATION.md](BARK_INTEGRATION.md) for the incremental `bark` integration plan.

---

## 1. The Problem: Why Ark + Lightning Leaks End-to-End Privacy Today

Ark addresses Bitcoin's on-chain scaling and inbound liquidity bottlenecks by letting users hold off-chain **Virtual TXOs (VTXOs)** anchored inside shared Taproot transaction trees coordinated by an **Ark server** (`captaind`). In implementations like Second's **`bark`**, Ark also acts as an instant Lightning bridge.

A source-level audit of Second's `bark` (`a706c9c`, detailed in [BARK_INTEGRATION.md](BARK_INTEGRATION.md)) revealed **nine compounding privacy leaks** where an honest-but-curious Ark server — or a colluding Ark server + Lightning routing node — can reconstruct a user's social and financial graph:

1. **Direct Input-to-Output Round Linking:** In standard Ark refresh rounds, the user submits input VTXOs and destination output keys on the same stateful session, exposing exact input-output links and balance flows.
2. **Permanent Wallet-Wide Mailboxes (`m/350'/1'` & `m/350'/2'`) + Xpub Recovery (`m/350'/0'`):** A static `MailboxIdentifier` (`m/350'/1'`) and static recovery mailbox (`m/350'/2'`, `post_recovery_vtxo_ids`) link every round, refresh, and receive belonging to a wallet across time, while `RecoverVtxosByXpub` hands `m/350'/0'` directly to `captaind`.
3. **Three Explicit Pubkey-Reuse Paths (`pay.rs:77-79`, `arkoor.rs:255-262`, `receive.rs:90-92`):** Out-of-round Lightning sends reuse `htlc_key` on change outputs, split `arkoor` change outputs share one `change_pubkey`, and LN receive claims reuse the `ServerHtlcRecv` key — while privacy-blind coin selection co-spends tainted VTXOs with unrelated balance.
4. **Plaintext Invoice & Destination Disclosure:** `InitiateLightningPayment`, `FetchBolt12Invoice`, and `is_self_payment()` expose BOLT11/BOLT12 invoices, destinations, exact amounts, and intra-Ark payer/claimer pairs directly to `captaind`.
5. **Global HTLC `payment_hash` Correlation:** Standard SHA-256 HTLCs embed the identical `payment_hash` inside both the Ark VTXO script (`OP_SHA256`) and every Lightning hop, allowing a colluding Ark server and intermediate LN router to link Ark inputs to merchants.
6. **Multi-Path Payment (MPP) Shard Correlation:** Splitting one HTLC payment across multiple shards with the same `payment_hash` through the same gateway links previously separate VTXOs.
7. **Non-Canonical Amount & Fee Fingerprinting:** Arbitrary satoshi outputs (`73,419 sat`, `26,581 sat`) and visible per-VTXO expiry-based fee residuals uniquely identify inputs and outputs even across anonymous refresh rounds.
8. **Anonymous Tree-Signing DoS (The *Dog Pack* Gap) & `hArk` Forfeit Deadlock:** Prior privacy proposals (*Dog Park* / *Dog Pack*, 2026) let anonymous output registrants cosign the Phase-3 MuSig2 tree, eliminating staller accountability (`0.0%` completion at `5%` stallers). Meanwhile, `bark`'s post-confirmation `hArk` forfeits leak permutations under per-user `unlock_hash`, while sharing one post-confirm `round_unlock_preimage` creates a 1-of-N hostage/theft deadlock (`post_confirm_shared_unlock_deadlock`).
9. **Ark Server Rogue-Key Tagging, Equivocation & Blame-Loop Intersection:** Without globally committed issuer keys (for both value and Anti-DoS credentials), signed inclusion receipts, and a blame-round retry cap, a malicious Ark server can tag victims with rogue keys, silently omit receipted outputs, or loop forced aborts for intersection attacks.

---

## 2. How Bark-Shield Solves It: The 4-Layer Architecture

Bark-Shield combines **four cleanly separated protocol and cryptographic layers**. For production `bark` integration (`PRs 1–4`, see [BARK_INTEGRATION.md](BARK_INTEGRATION.md)), deployment is scoped **strictly to `secp256k1`** (`libsecp256k1` / `secp256k1_musig` / `ark::musig`). The Layer-4 trait boundary additionally hosts optional post-quantum research tracks (`NIST P-521` and pure-hash `WHIR-STARK` + `SHRINCS`) without complicating the `secp256k1` mainnet protocol.

### 2.0 Explicit 3-Tier Readiness Boundary (Matching `README.md`)

| Readiness Tier | What Is Included | Honest Engineering / Cryptographic Boundary |
| :--- | :--- | :--- |
| **Tier 1 — Ready to Upstream Now (`bark` PR 1, Client-Only Hygiene)** | Fixes all 3 `bark` (`a706c9c`) pubkey-reuse leaks (G1–G3: `pay.rs`, `arkoor.rs`, `receive.rs`), wires Tor `IsolateSOCKSAuth` (`captaind` + Esplora), adds 3-state quarantine + `SpendPolicy`, ships cliff-free `plan_pr1_stock_refresh_outputs` (19-entry `CANONICAL_DENOMS_SAT` + explicit `Quarantined` remainder conserving 100% of satoshis on stock `captaind` with zero KVAC, proved in `rust_pr1_stock_refresh_exact_conservation_and_bounds`, plus `plan_pr1_stock_refresh_outputs_with_fees`), and ephemeral stealth mailboxes with single-bucket grinding (`EphemeralMailbox::generate_in_bucket`, ~64 trials = `< 1 ms` for 6-bit buckets to avoid APNs/FCM multi-bucket fingerprinting). | Zero server changes; disabling `m/350'/2'` & `RecoverVtxosByXpub` is staged behind PR 2's `GetRoundFilters` RPC + versioned crash-atomic seed-encrypted backup (`m/350'/99'/0'`). Static reusable `ark1p...` addresses stay linkable without BIP-352 Silent Payments / ECDH scanning, and greedy `1-2-5` quarantine temporarily freezes small odd-sat change until refreshed. |
| **Tier 2 — Reference Protocol Prototype (`bark` PR 2–3, Requires CT Backend & `bitcoind -regtest` Validation)** | PR 2 blinded Anti-DoS CMZ14 KVAC (`9`-eq `HonestIssue/v2` NIZK, 5-eq `kvacShow_revealM1_shvzk_perfect`, `GetRoundFilters` RPC) + `AggBP51` (`820 B` `m = 4`); PR 3 interactive Blinded Rounds (`RoundParams/v5` committing `ppm_per_1000_blocks`, `InputAttest/v4`, `Proposal/v3`, multi-level `Radix4VtxoTree` signing across ALL internal nodes `nodes[0..]` with witnesses attached to every `signed_nodes[k]`, `vsize <= 1,000 vB` per node & `tx_round.vsize() <= 10,000 vB`, DFS-verified via `verify_proposal_and_signed_tree`, strict `SigningTree -> TreeSigned -> Finalized` + `RoundPhase::Aborted` on `BlameAbort`, stateful ASP-last nonces + `NonceCancellationRetry`, full `restart_blame_round`, Bitcoin Core v29+ PR #30239 ephemeral-dust-compliant `fee == 0 sat` forfeits with `0 sat` P2A). | `ark-shield-core` pure-Rust `BigUint`/field/Jacobian arithmetic is **variable-time** (`--no-default-features` builds a pure `secp256k1` crate truly excluding `P-521`, `WHIR-STARK`, `SHRINCS`, `simulator`, `FileWal`; `#![no_std]`/`wasm32`-clean policy lives in `ark-shield-verified-core`, while `ark-shield-core` needs `wasm32` feature work before browser use). Production `bark` delegates BIP-340/MuSig2 to `libsecp256k1` / `ark::musig`, **but `bitcoin::secp256k1` / `ark::musig` does NOT expose constant-time arbitrary-generator MSM over NUMS generators (`H`, `H_nf`, `BpGens[256]`)** — PR 2–3 require `k256` or `secp256k1-zkp` FFI plus `bitcoind -regtest` `submitpackage` validation. Open Ark trade-offs: interactive `32–64` user cohorts (`N = 500` drops to `0.66%` single-try / `2.06%` 3-try at `1%` dropout; `AutoRefreshStrategy::Delegated` remains non-private offline fallback; async OAFE rounds remain open research), 3 sequential Sybils exhausting `MAX_BLAME_ROUNDS = 2` + 1-abort fake-timeout denom diffing; **flat-connector L1 footprint** (`1 + N` P2TR outputs on `tx_round` add `43 * N` vB/round on L1, e.g., `~2,752 vB` at `N = 64`, ~7× stock `bark`, hitting `10 kvB` at ~230 inputs, needing server connector capital and subject to BIP-431 1P1C rules while `tx_round` is unconfirmed — explaining why production `bark` uses off-chain v2 connector chains or future non-interactive designs); round-rotated `kvac_value_sk` burns unredeemed `< 500 sat` remainders (`unredeemed_dust_burn_sat`), fresh `RefreshFees` price out single-input `< 656 sat` quarantined change; and Tor `GetRoundFilters` recovers **round VTXOs only**. |
| **Tier 3 — Future Upgrades & Optional Research (`bark` PR 4 PTLC `0x0d` & PQ Appendix)** | External-LSP swaps on neutral `HtlcVtxoPolicy` (`0x0c`) today plus future 3-leaf `PtlcVtxoPolicy` (`0x0d`: Leaf 1 `40 B` `CLTV(expiry_height)` ONLY with **zero `CSV`**, Leaf 2 `45 B`, Leaf 3 `38 B` `CSV(claim_exit_delta)` + `0 sat` P2A + `build_leaf3_tapscript_witness`, exact 3-regime timelock partition `ptlc_three_regime_timelock_partition` + `ptlc_gateway_ln_cltv_margin_safe` / `gateway_safe_ln_cltv_max`, opt-in split 3-party 3-of-3 keypath adaptor with `complete_3of3_keypath_adaptor_claim` sighash recomputation + `>= 330 sat` guard + `PtlcRefundGuard`); optional Stage-2 `NIST P-521` and Stage-3 `WHIR-STARK` + height-11 `SHRINCS` (`Node/v3`, `FORS/Node/v3`). | Mainnet `0x0c` retains **100% intra-Ark `payment_hash` correlation** (`48.8%` direct LN→HTLC-VTXO hash linking at 20% colluding routers; external-LSP discovery/swap RPCs not yet in `bark_server.proto`). Future `0x0d` awaits multi-hop LN PTLCs; MuSig2 adaptor `T`-binding (`BarkShield/MuSig2Adaptor/noncecoef/v1`) requires patching `secp256k1-zkp` or serializing adaptor sessions (`ℓ = 1` per key); opt-in 3-of-3 pre-signed claims carry a Gateway-disappearance liveness caveat under `PtlcRefundGuard`. Stage-3 `WHIR-STARK` over $\mathbb{F}_{p^5}$ + 256-bit SHA-256 achieves 100-bit joint-Grover QROM on **STIR query+PoW rounds only** — end-to-end QROM is bounded by ~76-bit Grover (`< 2^{77}`) on 0-PoW $\mathbb{F}_{p^5}$ sumchecks (~68.5-bit / `> 2^{-69}` CMS19 over true `totalFieldNum = 270,809`, zero Round-0 OODs; `< 2^{-136}` classical upper bound), Round-0+Round-1+$\eta^{-3}$ BCIKS20 proximity (`domainBciks130_impossible_f5/f6`, $\mathbb{F}_{p^7}$ unconditional without slack / borderline `≈ 2^{-128.9}` with `slackBits = 18` vs. $\mathbb{F}_{p^8}$ `< 2^{-158}`, $\mathbb{F}_{p^9}$ for bare `2^70` `Pq100` vs. $\mathbb{F}_{p^{10}}$ with `18`-bit $\eta^{-3}$ slack for `≤ 2^{-204}` classical), and 85.3-bit BHT 256-bit Merkle; empirical exact `whir_prove_chained` rank check (`16/16 FULL RANK`) is not an unconditional MDS proof; **both** stateful `n = 16` WOTS+C and 1-time FORS in `SHRINCS` are 128-bit classical / 64-bit Grover PQ; PQ L1 exits require Bitcoin soft forks. |

```text
+------------------------------------------------------------------------------+
| LAYER 4: CRYPTO-AGILE TRAIT BOUNDARY (bark PRs 1-4 = secp256k1 only!)        |
|  - `PrimeGroup`           : secp256k1 (mainnet)  |  NIST P-521 (PQ appendix) |
|  - `ReceiptSigner`        : BIP-340 Schnorr      |  P-521 | SHRINCS (2048-lf)|
|  - `AnonCredentialBackend`: CMZ14 KVAC (GGM/AGM) |  Hash-Merkle + WHIR-STARK |
+------------------------------------------------------------------------------+
                                      |
          +---------------------------+---------------------------+
          v                           v                           v
+--------------------+    +------------------------+    +----------------------+
| LAYER 1: Blinded   |    | LAYER 2: Wallet State  |    | LAYER 3: Private     |
| Rounds (WabiSabi)  |    | & Anonymous Anti-DoS   |    | LN Bridge            |
|                    |    |                        |    |                      |
| - Phases 0-3 +     |    | - 3-State Quarantine + |    | - Immediate Mainnet: |
|   TreeSigned /     |    |   Pragmatic SpendPolicy|    |   Neutral HtlcVtxo   |
|   Aborted Gate     |    | - 19-Entry 1-2-5 + PR1 |    |   (0x0c) + Ext LSPs  |
| - CMZ14 KVAC +     |    |   Cliff-Free Planner   |    |   (100% intra-Ark    |
|   AggBP51 (820 B)  |    | - Ephemeral Mailbox +  |    |   hash link remains) |
| - 9-Eq Honest-Issue|    |   Single-Bucket Grind  |    | - Future Upgrade:    |
|   NIZK (val + AD)  |    | - Staged No-m/350'/2'  |    |   Hardened 3-Leaf    |
| - All-Node Radix-4 |    |   (GetRoundFilters +   |    |   PtlcVtxo (0x0d,    |
|   Tree + ASP-Last  |    |   Encrypted Backup)    |    |   3-Regime, 0-CSV    |
|   Nonce / Restart  |    | - Blinded Anti-DoS     |    |   Leaf 1, P2A, AMHL) |
| - 0-Fee v29+ P2A   |    | - RAM-Only Hedged Nonce|    | - MPP Anti-Hash-Link |
|   Flat Connectors  |    |                        |    |                      |
+--------------------+    +------------------------+    +----------------------+
```

### 2.1 Layer 1: Interactive Blinded Rounds (WabiSabi-Ark)

Blinded Rounds (`WsArkCoordinator` in `ws_ark.rs`) adapt the WabiSabi keyed-verification anonymous credential (KVAC) model to Ark's VTXO tree while closing every audited attack on blind-signed CoinJoins, anonymous VTXO trees, and post-confirmation forfeits:

```text
Phase 0 (Public Broadcast):
  Ark server publishes signed RoundParams (`BarkShield/WS-Ark/RoundParams/v5`:
  369 B BIP-340 / 675 B P-521 packed66 / 1,782 B SHRINCS):
  round_id, attempt_seq, epoch, antidos_epoch, ppm_per_1000_blocks, expiry,
  vtxo_exit_delta, cohort-wide wakeup_prefix_bits in {6, 8, 10, 12}, min_anon_set,
  lock_mode, homogeneous range_proof_mode, BOTH value kvac_params AND
  antidos_kvac_params, and server receipt pubkey.
  -> Client verifies signature & single global keys (prevents per-victim tagging).

Phase 1 (Input Identity -- Tor Circuit #1):
  User registers existing VTXO input via `InputAttest/v4` committing
  `(input_exit_delta, remaining_blocks)` (paying per-input expiry-weighted
  RefreshFees transparently), binds fresh input-side `cosigner_pk` (NO tree nonces
  yet -- `internal_nodes` is unknown until Phase 2 closes!), and submits blinded
  CMZ14 Value & Anti-DoS Credential requests.
  Ark server checks VTXO ownership, binds `cosigner_pk`, issues MAC_GGM credentials
  + 9-equation **Issuer Honest-Issuance NIZK** (`HonestIssue/v2`) proving exact global Ipar.
  -> Explicit Phase Barrier (`close_input_phase`) seals Phase 1 before Phase 2 opens.

Phase 2 (Anonymous Output Identity -- Tor Circuit #2, UNLINKABLE to Phase 1):
  - Pure credential splits (`public_out_sat == 0`) call `reissue_credentials_only`,
    returning ONLY `Vec<BlindIssueResponse>` (ZERO `OutputInclusionReceipt`!).
  - Public output registration (`amount_sat >= P2TR_DUST_SAT = 330`, `fee_sats == 0`,
    homogeneous `params.range_proof_mode`, `output_pubkey` bound in Fiat-Shamir ctx)
    presents CMZ14 `Show` (423 B) + `AggregatedBulletproof51` (688/754/820 B for
    m = 1/2/4 hidden outputs) and collects a signed `OutputInclusionReceipt`.

Phase 3A (`SigningTree -> TreeSigned`, All-Node Multi-Level Radix-4 Tree):
  Ark server builds `tx_round` (flat `1 + N` P2TR outputs: `1` tree root + `N` `330 sat`
  P2TR connectors; `tx_round.vsize() <= 10,000 vB`) + bottom-up multi-level radix-4
  `Radix4VtxoTree` (`build_radix4_vtxo_tree`: exact parity with
  `estimate_radix4_cosign_budget`, e.g., 17 leaves = 8 nodes; `<= 4` child P2TR outputs
  + `1` `0 sat` BIP-433 P2A anchor, `vsize <= 1,000 vB` per node) committed in signed
  `Proposal/v3` (`tx_round_txid` + `vtxo_tree_root_txid`).
  - Who cosigns ALL internal nodes `nodes[0..]`? **Phase-1 input cosigners (`cosigner_pk`)**,
    NOT anonymous Phase-2 outputs (`vtxo_safety_1_of_n_input_cosigner`, `blame_attribution_complete`).
  - **Stateful ASP-last nonces & false-blame protection:** Users submit hedged tree nonces
    (`MuSig2SecNonce::generate_hedged`) AFTER `RoundProposal` fixes `internal_nodes`; ASP
    locks all user nonces and reveals its one-shot WAL-backed nonce afterward
    (`lock_user_tree_nonces_and_reveal_asp_nonce`). Cancelled `(O, O)` aggregates with
    valid partials return zero-ban `Phase3Outcome::NonceCancellationRetry`.
  - `finalize_tree_signing` verifies all partials across every internal node, attaches
    BIP-340 witnesses to every `signed_nodes[k]`, transitions `SigningTree -> TreeSigned`,
    and delivers the complete `SignedVtxoTree` (DFS-verified by clients via
    `verify_proposal_and_signed_tree`) BEFORE any client forfeits!
  - Blame aborts transition explicitly to **`RoundPhase::Aborted`**; `restart_blame_round`
    requires `Aborted`, non-empty culprits, and `attempt_seq < MAX_BLAME_ROUNDS = 2`
    (wiping Phase-2 outputs/receipts, rotating `kvac_value_sk`, checking `surviving >= min_anon_set`,
    mandating fresh `output_pubkey`s). Omitted receipted outputs (`>= 330 sat`) yield a
    publicly verifiable `EquivocationFraudProof` (`equivocation_fraud_proof_sound`).

Phase 3B (`TreeSigned -> Finalized`, Bitcoin Core v29+ 0-Fee Ephemeral-Dust Forfeits):
  After DFS-verifying `SignedVtxoTree`, every Phase-1 user submits its connector-anchored
  forfeit (`build_connector_forfeit_tx`: `fee == 0 sat`, `output[0] = vtxo_amount_sat + 330`,
  `output[1] = 0 sat` BIP-433 P2A ephemeral anchor, compliant with Bitcoin Core v29+ PR #30239
  Ephemeral Dust and CPFP-bumped via 1P1C) BEFORE `tx_round` is broadcast
  (`submit_forfeits_and_broadcast`). Any holdout transitions to `RoundPhase::Aborted` via
  `PreBroadcastBlameAbort` with exact culprit blame (`connector_forfeit_pre_broadcast_safe`).
  Finalized rounds surface explicit `unredeemed_dust_burn_sat` for unredeemed `< 500 sat` remainders.
```

**Flat-Connector L1 Footprint & BIP-431 TRUC v3 Trade-Offs:**
- Linear TRUC v3 connector chains violate **BIP-431's 1-parent-1-child package limit** while `tx_round` is unconfirmed (unconfirmed chain depth cannot exceed 2). Consequently, `ws_ark.rs` emits **flat `1 + N` P2TR outputs** on `tx_round` (`1` VTXO tree root + `N` `P2TR_DUST_SAT = 330 sat` P2TR connector outputs — NOT a single 1-output connector chain root), paired with Bitcoin Core v29+ PR #30239 ephemeral-dust-compliant **`fee == 0 sat`** forfeits (`output[0] = vtxo_amount_sat + 330`, `output[1] = 0 sat` BIP-433 P2A ephemeral anchor `OP_1 0x4e73`, CPFP-bumped via 1P1C) and a bottom-up multi-level **`Radix4VtxoTree`** where every internal node (`<= 4` child P2TR outputs + `1` `0 sat` P2A anchor) satisfies `vsize <= 1,000 vB` (`~254 vB << 1,000 vB`) and `tx_round.vsize() <= 10,000 vB`.
- **Honest L1 Footprint Trade-Off:** Flat `1 + N` P2TR outputs on `tx_round` add **`43 * N` vB/round** on Bitcoin L1 — e.g., **`~2,752 vB`** at `N = 64` (~7× stock `bark`) — hit BIP-431's **10 kvB parent limit** at **~230 inputs**, require **server-funded connector capital** ($N \times 330\text{ sat}$), and remain subject to BIP-431 1P1C rules while `tx_round` is unconfirmed (multi-level unconfirmed v3 tree chains likewise exceed depth-2 unless internal levels use v2 or spend confirmed parents). This explains why production `bark` uses off-chain v2 connector chains today (or awaits future non-interactive designs such as OAFE) and why live `bitcoind -regtest` `submitpackage` validation is required before PR 3 merges.

**Exact CMZ14 `MAC_GGM` Security Model & Why Not Blind Schnorr:**
- **Exact Security Assumptions:** CMZ14 `MAC_GGM` algebraic MAC unforgeability holds in the **static non-adaptive Generic/Algebraic Group Model (GGM/AGM) + Random Oracle Model (ROM)** (`CmzAgmUnforgeability.lean`) — *not* under standard DDH alone. Standard DDH covers indistinguishability of Phase-1 ElGamal blind-issuance ciphertexts, whereas Pedersen value commitments and Phase-2 `Show` presentations (including full joint `(pres, ann, chal, resp)` issuer unlinkability across two credentials and **5-equation** `reveal_m1 = true` Anti-DoS mode) are **information-theoretically hiding** (`pedersen_perfect_hiding_equiv`, `kvacShow_5eq_shvzk_perfect`, `kvacShow_full_issuer_unlinkability_perfect`, `kvacShow_revealM1_shvzk_perfect`).
- **Resistant to Concurrent ROS & Wagner $k$-Tree Forgery:** Concurrent blind Schnorr signatures are broken in polynomial time at $\ell = 256$ by BLLOR21 ROS (`arXiv:2004.02229`, Lean `bllor21_polytime_threshold_exact`) *and* sub-exponentially at low concurrency by Wagner's $k$-tree generalized birthday attack — at $\ell = 16$ on `secp256k1`, complexity drops to $16 \cdot 2^{52} = 2^{56} \ll 2^{128}$ (`wagner_ktree_breaks_16_concurrent_sessions`). This is why Bark-Shield uses non-linear CMZ14 `MAC_GGM` credentials (and strict serialization $\ell = 1$ wherever linear signing lacks `T`-binding) while supporting arbitrary hidden N-to-M merges and splits.
- **Anti-Tagging via 9-Equation Honest-Issuance NIZK (`HonestIssue/v2`) & Pillar-2 `Q/H` Bound:** Both round-scoped value credentials and epoch-scoped Anti-DoS credentials are committed in signed `RoundParams/v5` (`BarkShield/WS-Ark/RoundParams/v5`) and verified against the 9-equation Honest-Issuance NIZK (algebraic completeness, extracted-witness key binding, fixed-statement ROM forking, and Pillar-2 Bellare–Neven `Q/H` (`Qhi/Hhi`) soundness on false statements proved in `KvacSoundness.lean`, `ForkingLemma.lean`, and `CompositionSecurity.lean`: `honest_issue_sigma_9eq_complete`, `honest_issue_nizk_binds_issuer_keys`, `honest_issue_extracted_mac_exact`, `honest_issue_cheating_soundness_bound`).
- **Exact 51-Bit Range Conservation + Multi-Output Aggregation:** Every hidden output value $v_j$ carries an exact 51-bit range proof ($0 \le v_j < 2^{51}$, covering the entire 21M BTC supply $\approx 2.1 \times 10^{15} < 2^{51}$ satoshis). Our zero-dependency IPA implementation supports both single-output **`BulletproofRange51<G>`** (`688 B` `secp256k1` / `1,402 B` `P-521`) and **`AggregatedBulletproof51<G>`** (`m \in \{1, 2, 4\}`: `688 B` / `754 B` / **`820 B`** on `secp256k1` — **`3.36×` smaller** than `4 × 688 = 2,752 B` — and `1,402 B` / `1,536 B` / `1,670 B` on `P-521`), with `RangeProof51` (`AOS51`) retained as an audit fallback. Lean 4 proves exact modular-to-integer conservation under `[PrimeOrder q]` for both 51-bit and 64-slot zero-padded weight vectors (`bulletproof_poly_constant_term_exact`, `bulletproof_padded64_mod_q_conservation`).

### 2.2 Layer 2: Pragmatic Quarantine Wallet Policy, Ephemeral Mailboxes & Anonymous Anti-DoS

Cryptography alone fails if the wallet merges tainted coins or leaks recovery handles after a round. `ark-shield-verified-core` (actively delegated to as the single source of truth by `wallet_policy.rs` and `session.rs`) enforces five audited invariants:

1. **Three-State Taint Quarantine + Pragmatic `SpendPolicy`:**
   - Newly boarded VTXOs start `PreMix`; post-round canonical outputs are `Clean`; LN change and inbound LN claims land on mandatory fresh keys tagged `Quarantined` (closing all 3 `bark` key-reuse leaks: `pay.rs:77-79`, `arkoor.rs:255-262`, `receive.rs:90-92`).
   - Outbound LN sends default to **`SpendPolicy::StrictSingleClean`** (one `Clean` VTXO, `quarantine_severs_wallet_linkage`), while supporting **`SpendPolicy::AllowMultiClean`** (combines multiple `Clean` VTXOs while still forbidding `PreMix`/`Quarantined`) and **`SpendPolicy::ExplicitUrgentOverride`** (user-confirmed urgent fallback) so wallets never hit UX deadlocks.
   - Refreshes pop at most one `Quarantined` VTXO per isolated Phase-1 identity (`quarantine_never_links_two_ln_sessions`).
2. **Stock `captaind` Output Cap (`4`) With Cliff-Free PR-1 Planning, Dust Burn & Fresh `RefreshFees` / UX Trade-Offs:**
   - `CANONICAL_DENOMS_SAT` spans **19 entries** (`500_000_000` down to `500` sat, up to 5 BTC) so multi-BTC wallets never drop residuals. For PR 1 (`pver = 6`, zero server changes, zero KVAC), cliff-free **`plan_pr1_stock_refresh_outputs`** (proved in Lean `rust_pr1_stock_refresh_exact_conservation_and_bounds`, plus fee-aware **`plan_pr1_stock_refresh_outputs_with_fees`**) respects stock `captaind`'s `max_round_participation_outputs = 4` by emitting up to `3` canonical `Clean` outputs + `1` explicit `Quarantined` remainder output (`>= 330 sat`) while eliminating the `D + r` greedy cliff (`1_000_200` sat → `[500_000, 200_000, 200_000]` `Clean` + `100_200` `Quarantined` = 90% cleaned, conserving 100% of satoshis with zero KVAC).
   - **Honest Dust-Burn / Custodial Boundary (PR 3+):** Under round-rotated `kvac_value_sk`, unredeemed `< 500 sat` remainders (or any unspent hidden value credential not minted into L1-backed outputs inside the round) have **NO backing output in `tx_round`**, cannot spend in subsequent rounds, and are burned/forfeited — explicitly reported as **`unredeemed_dust_burn_sat`** (any server promise to honor them later would be a custodial server IOU, NOT self-custodied).
   - Real per-input expiry-weighted `RefreshFees` (`150 sat` base + `0–8,000 ppm`, committed in `RoundParams/v5` and bound in `InputAttest/v4`) are paid transparently at Phase 1 while Phase 2 enforces `fee_sats == 0`. Honestly, fresh `RefreshFees` (up to `8,000 ppm + 150 sat`) mean a single-input quarantined change VTXO below **`656 sat`** cannot cover refresh fees plus the minimum `500 sat` canonical output, and greedy `1-2-5` quarantine temporarily freezes odd-sat LN change out of `StrictSingleClean` spending until refreshed.
3. **Ephemeral Stealth Mailboxes, Committed `wakeup_prefix_bits` & Single-Bucket Grinding (`EphemeralMailbox::generate_in_bucket`):**
   - Replaces static `m/350'/1'` mailboxes with per-flow `m/350'/1'/k` stealth keys.
   - `active_wakeup_prefixes` returns deduplicated `(wakeup_prefix_bits, wakeup_bucket)` pairs using the actual adaptive prefix width, and `RoundParams/v5` globally commits cohort-wide **`wakeup_prefix_bits`** (`6`-bit / `64` buckets for `<= 1,000` users [`>= 7` avg users/bucket at 500 users; Lean `wakeup_adaptive_6bit_concrete`], `8`-bit for `<= 4,000`, `10`-bit for `<= 16,000`, `12`-bit for `> 16,000`).
   - **Push Multi-Bucket Fingerprinting & Static-Address Limit:** Subscribing a mobile APNs/FCM push token to 4 concurrent 6-bit buckets creates $\binom{64}{4} = 635{,}376$ distinguishable subsets; mobile wallets therefore use **`EphemeralMailbox::generate_in_bucket`** (~64 trials = **`< 1 ms`** for 6-bit buckets) to derive fresh mailboxes inside **1 coarse wakeup bucket** (or use Tor/OHTTP polling), and static reusable `ark1p...` addresses remain linkable across multiple payers without BIP-352 Silent Payments / ECDH scanning.
4. **Staged Disabling of `post_recovery_vtxo_ids` (`m/350'/2'`) & Private Seed-Phrase Recovery Boundary:**
   - Disabling `m/350'/2'` recovery mailbox uploads (`shield_mode_forbids_recovery_mailbox_upload`) and `RecoverVtxosByXpub` (`m/350'/0'`) is explicitly **staged** behind (a) adding `GetRoundFilters(from_round, to_round)` to `bark_server.proto` and (b) specifying and implementing a versioned, crash-atomic seed-encrypted backup (`m/350'/99'/0'`) on oblivious external storage (see [BARK_INTEGRATION.md](BARK_INTEGRATION.md) §3 PR 1 & PR 2). **Honest recovery boundary:** client-side Tor `GetRoundFilters` scanning recovers **round VTXOs only**; off-round `arkoor` and Lightning VTXOs do not appear in public round trees and require the versioned seed-encrypted backup to recover on device loss.
5. **Blinded Anti-DoS Tickets + MPP Anti-Hash-Link Guard + RAM-Only Hedged Production Nonces:**
   - Inbound LN claims use epoch-scoped unlinkable KVAC Anti-DoS tickets (`AntiDosPresentation`: `455 B` `reveal_m1 = true` `ShowPresentation` / `501 B` wire frame, **5-equation** Lean `kvacShow_revealM1_shvzk_perfect`) committed inside signed `RoundParams/v5`.
   - Production `bark` keeps `RoundSecretNonces` strictly RAM-only with key-hedged nonces (`generate_hedged` / `ark::musig`; no SQLite `bark_nonce_wal` needed for ephemeral `secp256k1` nonces).

### 2.3 Layer 3: Private Lightning Bridge (Immediate `HtlcVtxoPolicy` + Future 3-Leaf `PtlcVtxoPolicy`)

- **Immediate Mainnet Path (`LockMode::PureHashHtlc` via `bark`'s Neutral `HtlcVtxoPolicy`, `0x0c`):**
  - Routes outbound Lightning payments through external/competitive swap LSPs over isolated Tor circuits using `bark`'s existing neutral 3-party `HtlcVtxoPolicy` (`0x0c`), removing plaintext `InitiateLightningPayment` and `FetchBolt12Invoice` invoice disclosure from `captaind`.
  - **Honest Mainnet Trade-Offs (Including Intra-Ark HTLC Retraction):**
    1. **100% Intra-Ark Correlation Remains on Mainnet Today:** Even with external LSPs on `HtlcVtxoPolicy (0x0c)`, whenever Alice pays Bob inside the same Ark, `captaind` observes matching SHA-256 `payment_hash`es on Alice's outbound `0x0c` HTLC VTXO and Bob's inbound `ServerHtlcRecv` (**100% intra-Ark link** until multi-hop LN PTLCs deploy).
    2. **External-LSP Protocol & RGS Not Yet Specified:** An interoperable external-LSP discovery/swap protocol is not yet specified in `bark_server.proto`, and `bark`'s `lightning = "0.2.0"` is struct-only today (client-side RGS/onion pathfinding is a standalone addition); moving outbound sends off `captaind` also affects `vtxopool` liquidity symmetry.
    3. **Synthetic Model vs. `48.8%` Direct HTLC-VTXO Hash Linking:** Under `20%` colluding LN routers on a 3-hop path, **`48.8%`** ($1 - 0.8^3$) of payments suffer direct LN→HTLC-VTXO hash linking; `simulator.rs`'s **`4.61%`** (`5.92%` at `1%` Tor) assumes **`0%` intra-Ark sends**, fixed `10,000 sat` sends, and multiplies `48.8%` by round anonymity (`1 / min_anon`), while skewed real-world LN invoice amounts and CLTV deltas remain strong correlation side-channels.
- **Future Upgrade Once Mainstream LN Supports Multi-Hop PTLCs — Hardened Non-Custodial 3-Leaf `PtlcVtxoPolicy` (`0x0d`):**
  - **Taproot Internal Keypath + Opt-In Split 3-Party 3-of-3 Keypath Adaptor (`PtlcRefundGuard`):** 3-of-3 `MuSig2(payer, gateway, server)` for cooperative instant off-chain PTLC settlement (**NO unguarded `MuSig2(gateway, server)` leaf** — that earlier draft leaf was permanently removed as a `gateway + server` theft backdoor). Standard non-custodial `PtlcVtxoPolicy` uses online cooperative 3-of-3 keypath settlement + Leaf-3 2-of-2 adaptor fallback (where `0-CSV` Leaf 1 safely protects `captaind` after `expiry_height`). An opt-in **split 3-party 3-of-3 keypath adaptor** (`pre_sign_3of3_keypath_adaptor_partial` + `complete_3of3_keypath_adaptor_claim` with BIP-341 sighash recomputation and `>= 330 sat` P2TR dust guard, no trusted dealer, targeting an Ark `PubkeyVtxoPolicy(gateway, server, exit_delta)` + **`0 sat` BIP-433 P2A ephemeral anchor**, proved in Lean `ptlc_3of3_presigned_keypath_adaptor_complete_verifies`) is guarded by **`PtlcRefundGuard`**, enforcing that `captaind` MUST NOT grant an off-chain Leaf-1 expired refund if it co-signed a `0-CSV` 3-of-3 keypath claim without Gateway's revocation (with the honest Gateway-disappearance liveness caveat that payers fall back to Leaf-2 unilateral L1 refund if Gateway vanishes permanently without revoking).
  - **3 Balanced Tapscript Leaves (`0` `OP_SHA256`, `OP_HASH160`, or `OP_HASH256` opcodes; `depths [1, 2, 2]`):**
    1. **Leaf 1 (depth 1, `40 B`, ZERO `OP_CSV`):** Cooperative post-expiry refund `<expiry_height> OP_CLTV OP_DROP <xonly(MuSig2(payer, server))> OP_CHECKSIG` — matches `bark`'s `HtlcVtxoPolicy (0x0c)` so after `expiry_height`, `captaind` can immediately sweep at `confHeight + 0` on L1 to safely honor off-chain expired PTLC refunds.
    2. **Leaf 2 (depth 2, `45 B`):** Payer emergency refund `<expiry_height> OP_CLTV OP_DROP <exit_delta> OP_CSV OP_DROP <xonly(payer)> OP_CHECKSIG`.
    3. **Leaf 3 (depth 2, `38 B`):** Gateway emergency adaptor claim `<claim_exit_delta> OP_CSV OP_DROP <xonly(MuSig2(payer, gateway))> OP_CHECKSIG`, pre-signed with a BIP-327 2-nonce MuSig2 BIP-340 adaptor signature anchored to $T_{\text{ark}} = t_{\text{ark}} \cdot G$, spending to Gateway + **`0 sat` BIP-433 P2A ephemeral anchor** (`fee == 0 sat`) with full Tapscript witness & control-block Merkle path construction via **`build_leaf3_tapscript_witness`** for guaranteed CPFP fee-bumping.
  - **Exact 3-Regime Timelock Partition & Gateway LN-CLTV Margin:** Enforces `claim_exit_delta >= MIN_CLAIM_WINDOW` (`12`), `exit_delta >= claim_exit_delta + MIN_CLAIM_WINDOW`, `claim_exit_delta + MIN_CLAIM_WINDOW < expiry_height < 500_000_000`, and `batch_expiry_height > expiry_height + exit_delta` (`validate_with_batch_expiry`). Proved in Lean **`ptlc_three_regime_timelock_partition`** (Regime 1: `confHeight + claimExitDelta ≤ expiryHeight`, Leaf 3 strictly beats Leaf 1, Leaf 2 & enclosing batch sweep; Regime 2: exact mempool tie at `expiryHeight + 1`; Regime 3: `expiryHeight + 2 ≤ confHeight + claimExitDelta`, covering BOTH the pre-expiry dead-zone `confHeight ≤ expiryHeight` AND all post-expiry `expiryHeight < confHeight`, where `0-CSV` Leaf 1 strictly beats Leaf 3 and Leaf 2) alongside **`ptlc_gateway_ln_cltv_margin_safe`** (`lnCltvExpiry + treeConfirmMargin + claimExitDelta ≤ expiryHeight`, Rust **`gateway_safe_ln_cltv_max`**, explicitly budgeting multi-level TRUC v3 exit depth + mempool congestion buffer in LN CLTV budgets) and contrast theorem **`ptlc_leaf1_with_csv_enables_post_expiry_theft`**.
  - **AMHL / A2L Hop Blinding & MuSig2 `T`-Binding Interop:** $T_{\text{ln}} = T_{\text{ark}} + y \cdot G$ (`hop_blind_exact_surjective`) removes all shared hashes/points between Ark and Lightning (including closing intra-Ark `payment_hash` correlation), reducing LN→Ark linkability in the **Synthetic Model** to **`0.73%`** (`2.05%` at `1%` Tor) and 3-shard MPP to **`0.00%`** (real-world skewed amounts & CLTV deltas still correlate). BIP-340 even/odd-$y$ adaptor parity negation is formally proved in `PtlcBridge.lean` (`musig2_2nonce_adaptor_complete_verifies`, `adaptor_extract_exact`) and tested across 200 randomized `libsecp256k1` trials (114 even-$y$, 86 odd-$y$). Note that `ark-shield-core` binds `T` via `BarkShield/MuSig2Adaptor/noncecoef/v1` to block multi-session ROS forgery (consistently rejecting `raw_r_eff.is_identity()` across partial sign/verify/agg); production `bark` using `secp256k1-zkp`'s standard `MuSig/noncecoef` must either add this tag or strictly serialize adaptor sessions (`ℓ = 1` per key).
- **Orthogonal Lock Layering:** Lean theorem `layered_privacy_holds_for_both_lock_modes` confirms that Layer-1 Blinded Rounds, blinded Anti-DoS, and Layer-2 wallet quarantine guarantees hold identically under both `PureHashHtlc` and `PtlcAdaptor`.

---

## 3. Comparison with Existing Proposals

| Dimension | Stock `bark` (Mainnet) | *Dog Park* (Apr 2026) | *Dog Pack* (Sep 2026) | Naive Blind Schnorr / Cashu-Ark | **Bark-Shield (This Work)** |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Input <-> Output Round Unlinkability** | None | Partial | Blinded tokens | Fixed-denom eCash | **N-to-M CMZ14 KVAC (`AggBP51`) + 19-entry canonical denoms** |
| **ROS Forgery Resistance (`arXiv:2004.02229`)** | N/A | N/A | Depends on blind sig | **Vulnerable** (concurrent Schnorr) | **Yes (CMZ14 `MAC_GGM` in GGM/AGM+ROM / PQ STARK)** |
| **Blocks Ark Server Rogue-Key Tagging** | N/A | No | No | Rarely enforced | **Yes (9-eq `HonestIssue/v2` NIZK + `Q/H` Pillar-2 bound + signed `RoundParams/v5` for Value & Anti-DoS)** |
| **Blocks Anonymous VTXO Tree-Signing DoS** | N/A (not anon) | Open | **Open hole** (anon cosigner stall) | Custodial (no tree) | **Input-cosigned all-node radix-4 tree (`0 sat` P2A, `Proposal/v3`) + stateful ASP-last nonces (`NonceCancellationRetry`) + `RoundPhase::Aborted` & full `restart_blame_round` (note: 3 sequential Sybils exhaust `MAX_BLAME_ROUNDS = 2`)** |
| **Forfeit Unlinking Without 1-of-N Deadlock** | Per-user `unlock_hash` relinks | Informal | Informal | None | **Strict `TreeSigned -> Finalized` pre-broadcast `0-Fee` v29+ P2A flat connector forfeits (`InteractiveConnectorForfeitGate`) + `EquivocationFraudProof` (`43 * N` vB/round L1 footprint & BIP-431 1P1C trade-off)** |
| **Eliminates Key Reuse & Recovery-Mailbox Leaks** | **Leaks (`pay.rs`, `arkoor.rs`, `receive.rs`, `m/350'/2'`)** | No | No | No | **3-state Quarantine + `SpendPolicy` + cliff-free `plan_pr1_stock_refresh_outputs` + staged Private Recovery (`GetRoundFilters` = round VTXOs only; versioned snapshot = full)** |
| **Eliminates Permanent `MailboxIdentifier`** | **Permanent ID** | No | No | N/A | **Ephemeral Stealth Mailbox + globally committed `wakeup_prefix_bits` + single-bucket grinding (`generate_in_bucket`)** |
| **LN Bridge Privacy** | **Plaintext invoice + HTLC** | Partial | Partial | Custodial issuer sees invoice | **External LSP `HtlcVtxoPolicy` today (100% intra-Ark hash link remains); 3-leaf `PtlcVtxoPolicy` (exact 3-regime partition, `0-CSV` Leaf 1, `0 sat` P2A, `PtlcRefundGuard`, split 3-of-3 adaptor) future** |
| **Optional PQ Research Track** | `secp256k1` only | `secp256k1` only | `secp256k1` only | `secp256k1` only | **Feature-gated research appendix (`P-521`, height-11 `SHRINCS` `Node/v3` + `FORS/Node/v3`, `WHIR-STARK`)** |
| **Machine-Checked Formal Proofs** | None | None | None | None | **250/250 pure Lean 4 + 15/15 split VCV-io audited declarations (compile-time `AxiomAudit` gate, unconditional `SECP_N` & `P521_N`, 0 `sorryAx`, 0 `Lean.ofReduceBool`) + 17,500 oracle checks (14 command families)** |

---

## 4. Optional Post-Quantum Research Track & Cryptographic Trade-Offs

> **Integration Scope Note:** Production `bark` PRs 1–4 ([BARK_INTEGRATION.md](BARK_INTEGRATION.md)) are scoped **strictly to `secp256k1`** (`ark-shield-core --no-default-features`). Stages 2 and 3 below are **optional post-quantum research extensions** gated behind Cargo features `p521` and `pq-research`, aligned with the Bitcoin post-quantum roadmap (BIP-360 `P2MR` + `SHRINCS` / hash-based signatures, avoiding lattice consensus assumptions).

| Capability / Property | **Stage 1 (`bark` PRs 1–4): Mainnet `secp256k1`** | **Stage 2 (Research Appendix): Off-Chain `NIST P-521`** | **Stage 3 (Research Appendix): Pure-SHA-256 Full PQ** |
| :--- | :--- | :--- | :--- |
| **Bitcoin Soft Fork Needed?** | **None** (Taproot / TRUC v3 today) | **None for KVAC/Receipts** (100% off-chain; `secp256k1` L1) | Requires PQ L1 spend path (`P2MR` + `SHRINCS` / covenants) for L1 emergency exits |
| **Cryptographic Assumptions** | CMZ14 `MAC_GGM` (**GGM/AGM + ROM**), `secp256k1` DLog/DDH, SHA-256 | CMZ14 `MAC_GGM` (**GGM/AGM + ROM**), `P-521` DLog/DDH (off-chain), `secp256k1` (L1), SHA-256 | **Pure SHA-256 ONLY** (zero ECC, zero lattices, zero pairings) |
| **Past-Round Privacy vs. Quantum Adversary (HNDL)** | Pedersen & `Show` are **info-theoretically hiding**; Phase-1 ElGamal ciphertexts are DDH-hiding only (vulnerable to Q-Day Shor if archived) | Raises Q-Day bar immediately (`P-521` ~260-bit classical, >2× Shor logical qubits) for archived Phase-1 ElGamal transcripts | **HNDL-resistant:** salted SHA-256 Merkle commitments + WHIR-STARK proofs avoid ElGamal ciphertexts altogether |
| **Receipt & Credential Signatures** | `BIP-340` (`64 B`) | `P-521` packed66 (`132 B`, `66 B` pk) or `SHRINCS` (`1,461 B` / `2,369 B`) | `SHRINCS` height-11 (`Node/v3` + `FORS/Node/v3`, `2,048` stateful WOTS+C/XMSS leaves, **`1,461 B`**) + **strictly one-time-only** FORS (`2,369 B`) — **BOTH `n = 16` WOTS+C and 1-time FORS are 128-bit classical / 64-bit Grover PQ** (`n = 24/32` needed for 96–128-bit Grover; or **SLH-DSA** for stateless multi-sig); truly gated behind `pq-research` |
| **VTXO Tree Construction** | Interactive N-of-N **MuSig2** (`64 B`/node, all-node radix-4 `0 sat` P2A, input-cosigned + `RoundPhase::Aborted` & full `restart_blame_round`; `32–64` user mobile cohorts) | Same L1 MuSig2 today (or `P2MR` + `CTV` when deployed) | No MuSig2 aggregation → requires Bitcoin covenants (`OP_CTV`/`OP_TXHASH`) or per-leaf PQ trees |
| **LN Bridge Lock Mechanism** | Neutral `HtlcVtxoPolicy` (`0x0c`) today; hardened 3-leaf `PtlcVtxoPolicy` (`0x0d`) future | Same L1 HTLC/PTLC options | `PureHashHtlc` (pure SHA-256 HTLCs; Layer-1/2 privacy preserved via `layered_privacy_holds_for_both_lock_modes`) |
| **Measured Sizes & Latency (Release)** | `Show`: **423 B** (`455 B` `reveal_m1`), `BP51`: **`688 B`**, **`AggBP51` (`m=2`/`4`): `754 B` / `820 B`** (`3.36×` smaller than `2,752 B`), `Sig`: **64 B**, `RoundParams/v5`: **`369 B`**, 2-to-3 Reissue verify: **`11.76 ms`** | `Show`: **865 B** (`931 B` `reveal_m1`), `BP51`: **`1,402 B`**, **`AggBP51` (`m=2`/`4`): `1,536 B` / `1,670 B`**, `Sig`: **132 B** packed66 (`66 B` pk), `RoundParams/v5`: **`675 B`**, 2-to-3 Reissue verify: **`100.43 ms`** | `SHRINCS` (`SHRINCS_TREE_HEIGHT = 11`, `Node/v3` + `FORS/Node/v3`): **`1,461 B`** stateful (`2,048` leaves) / **`2,369 B`** one-time FORS (`48 B` pk; `RoundParams/v5 = 1,782 B`, `Receipt = 1,560 B`); **WHIR-STARK (`log_w = 18`, depth-10, `queries = [44, 28]`, `pow_bits = [28, 22]`)**: **`~65.5–66.7 KB`** (`~66.3 KB` vector in `test_vectors.json`), **`263–296 ms`** prove, **`4.08–4.16 ms`** verify, **`265–293 MiB`** isolated Peak RSS *(100-bit joint-Grover QROM applies to STIR query+PoW rounds only; see §5.3)* |

### 4.1 Critical HNDL Subtlety: Why Pedersen Perfect Hiding Is Not Enough Alone

A recurring folklore claim in anonymous-credential discussions is that *"CMZ14 / WabiSabi is post-quantum private because Pedersen commitments are information-theoretically hiding."* Our formal audit clarifies the exact boundary:

1. **Information-Theoretically Hiding Forever (`pedersen_perfect_hiding_equiv`, `kvacShow_full_issuer_unlinkability_perfect`):** Pedersen value commitments $C = v \cdot G + r \cdot H$ and Phase-2 `Show` randomized MAC commitments ($C_{m_1}, C_{m_2}, C_{\bar{U}'}$) plus their full transcripts have identical distributions for every valid credential under uniform blinding factors — even against an unbounded adversarial issuer holding `sk`.
2. **Computationally (DDH) Hiding Only:** During **Phase-1 blind issuance**, the client encrypts its secret serial $s$ under an ElGamal key $K = k \cdot G$ as $(r_2 G, s G + r_2 K)$. If a nation-state adversary archives Phase-1 ElGamal ciphertexts and Phase-2 nullifiers $\mathsf{nf} = s \cdot H_{\mathsf{nf}}$, a future CRQC running Shor's algorithm on $K$ recovers $k$, decrypts $s G$, solves $s = \text{DLog}_G(s G)$, recomputes $s \cdot H_{\mathsf{nf}}$, and retroactively links Phase-1 inputs to Phase-2 outputs.
3. **Optional Post-Quantum Research Paths:** Switching `PrimeGroup` to `P521Group` lifts archived off-chain ElGamal transcripts from 256-bit `secp256k1` to 521-bit `NIST P-521` without any soft fork, while `HashStarkVoucherBackend` replaces ElGamal blind issuance entirely with salted SHA-256 Merkle leaves and zero-knowledge KoalaBear `WHIR-STARK` proofs.

### 4.2 `SHRINCS` Height-11 Stateful Safety (`Node/v3` & `FORS/Node/v3`) & Honest 64-Bit Grover PQ Boundary

Stateful hash-based signatures (`SHRINCS`, with both `ShrincsHashSigner` and `PersistentShrincsWal` truly gated behind Cargo feature `pq-research` and excluded under `--no-default-features`) combine a compact **stateful WOTS+C / XMSS Merkle tree** with a **FORS emergency fallback** for disaster/backup restore:

- **Height-11 Stateful Capacity (`2,048` Leaves, `Node/v3` + `FORS/Node/v3`, `1,461 B`):** `ShrincsHashSigner` (`src/signer.rs`) uses `SHRINCS_TREE_HEIGHT = 11` (**`2,048` stateful leaves** — covering a full 500-user × 4-output round — **`1,461 B`** stateful signature) with a 16-byte `pk_seed` (multi-target preimage hardening across keys), **`BarkShield/SHRINCS/Node/v3`** Merkle domain separation binding `(tree_height, node_idx)`, **`BarkShield/SHRINCS/FORS/Node/v3`** binding `node_idx` in the FORS fallback trees, and a `48 B` `combined_pk`, yielding `RoundParams/v5` wire = **`1,782 B`** and `OutputInclusionReceipt` wire = **`1,560 B`**. `PersistentShrincsWal` delegates all leaf/FORS state transitions to `ark_shield_verified_core::wal::ShrincsWalCore` and durably `fsync`s `next_leaf + 1` via atomic `FileWal` before releasing any stateful signature (`shrincs_wal_crash_never_reuses_leaf`), and leaf exhaustion returns a clean `Err` via `try_sign_digest` (never panicking or wrapping).
- **Honest 128-Bit Classical / 64-Bit Grover PQ Level for BOTH Stateful WOTS+C & 1-Time FORS:** Because both stateful WOTS+C (`WOTS_HASH_LEN = 16`) and the strictly one-time emergency FORS fallback (`FORS_ELEM_LEN = 16`, `16` trees × `256` leaves, **`2,369 B`**) instantiate NIST Category-1 `n = 16`-byte hash elements, **BOTH stateful WOTS+C and 1-time FORS provide 128-bit classical / 64-bit Grover PQ query security** (upgrading to `n = 24` or `n = 32` byte elements is required for 96–128-bit Grover query security!). FORS additionally degrades rapidly if reused across multiple messages, so `ShrincsWalCore` and `PersistentShrincsWal` enforce **strictly at-most-one FORS signature** per key (`fors_spent: bool`, returning `SHRINCS_FORS_SPENT_ERR` on any second attempt, machine-checked in Lean `SessionSafety.lean::shrincs_wal_fors_at_most_once`).
- **Stateless Multi-Signature Recommendation:** For Ark server receipt signers or any actor needing stateless multi-signature post-quantum signing without managing stateful leaf counters or a one-time emergency sweep, **standard SLH-DSA (FIPS 205 / SPHINCS+)** is recommended over plain FORS.

---

## 5. Measured Rust Benchmarks & Verification Results

All benchmarks below were measured on unmocked release builds (`RUSTFLAGS="-D warnings" cargo test --offline --release -- --test-threads=1 --nocapture`, Apple Silicon, Rust `1.100.1`, `bitcoin 0.32`, `libsecp256k1`):

### 5.1 Cryptographic Primitive Benchmarks

| Component | Curve / Scheme | Proof / Sig Size | Single-Threaded Time | Verification Target |
| :--- | :--- | ---: | ---: | :--- |
| `Secp256k1Group` Arithmetic *(reference crate)* | `secp256k1` (256-bit) | 33 B point / 32 B scalar | 32 trials in `< 20 ms` | **Bit-exact vs. `libsecp256k1`** *(production `bark` delegates BIP-340/MuSig2 to `libsecp256k1` and needs `k256` or `secp256k1-zkp` FFI for arbitrary-generator NUMS MSM)* |
| `P521Group` Arithmetic *(PQ appendix)* | `NIST P-521` ($p = 2^{521}-1$) | 67 B point / 66 B scalar | Curve & order exact (`< 20 ms`) | FIPS 186-4 $G_y^2 = G_x^3 - 3G_x + b$, $(n-1)G = -G$ |
| CMZ14 `Show` Presentation | `secp256k1` / `NIST P-521` | **423 B** (`455 B` `reveal_m1`) / **865 B** (`931 B`) | `< 1 ms` / `~6 ms` | Exact algebraic MAC verification (GGM/AGM + ROM) |
| **Single `BulletproofRange51`** (`m = 1`) | `secp256k1` / `NIST P-521` | **`688 B`** / **`1,402 B`** | **`18.44 ms`** / `151.58 ms` prove · **`2.64 ms`** / `20.54 ms` verify | Exact $[0, 2^{51})$ BTC supply (6-round IPA + Lean 4) |
| **`AggregatedBulletproof51`** (`m = 2`) | `secp256k1` / `NIST P-521` | **`754 B`** / **`1,536 B`** | Single 7-round IPA proof | 2 hidden outputs in one proof (`1.82×` smaller than `2 × 688 B`) |
| **`AggregatedBulletproof51`** (`m = 4`) | `secp256k1` / `NIST P-521` | **`820 B`** / **`1,670 B`** | Single 8-round IPA proof | **4 hidden outputs in one proof (`3.36×` smaller than `2,752 B`)** |
| 51-Bit AOS `RangeProof51` (audit fallback) | `secp256k1` / `NIST P-521` | `6,579 B` / `13,515 B` | `~5 ms` / `~65 ms` | Simple zero-setup fallback |
| **2-to-3 `ValueReissueProof` (BP51 vs AOS51)** | `secp256k1` / `NIST P-521` | `2,064 B` / `4,206 B` (individual) | **`11.76 ms`** / `100.43 ms` verify (`2.56×` / `2.55×` faster) | 2 inputs → 3 range-proved outputs + zero-sum |
| `ReceiptSigner` (`BIP-340` / `P-521` packed66) | `secp256k1` / `NIST P-521` | **64 B** / **132 B** (`66 B` pk) | `< 0.2 ms` / `~5 ms` | **`libsecp256k1` `verify_schnorr`** / `P-521` packed66 Schnorr (`98 B` XOF, strict `< n`, zero parity flips) |
| `ReceiptSigner` (`SHRINCS`, PQ appendix) | Pure SHA-256 (`48 B` pk, height-11 `2,048` leaves, `Node/v3` + `FORS/Node/v3`) | **`1,461 B`** stateful / **`2,369 B`** 1-time FORS | `~2 ms` | WOTS+C/XMSS (`mode = 0x00`, `RoundParams/v5 = 1,782 B`, `Receipt = 1,560 B`, clean `Err` via `try_sign_digest`, gated behind `pq-research`) + strictly 1-time FORS (**both** `n = 16` paths = 128-bit classical / 64-bit Grover PQ) |

### 5.2 End-to-End Round, PTLC, Wire-Boundary & Verification Suite Results (`73/73` Tests)

| End-to-End Scenario | Configuration | Measured Result |
| :--- | :--- | :--- |
| **Blinded Round Config A (`secp256k1` Mainnet)** | `KVAC=secp256k1`, `Signer=BIP340`, `Lock=PtlcAdaptor` | **6 users → 12 anon VTXOs finalized in `261.68 ms`** (key-hedged BIP-327 2-nonce MuSig2, stateful ASP-last nonce revelation, all-node multi-level radix-4 `0 sat` P2A tree, `Proposal/v3`, `fee == 0 sat` v29+ forfeits, strict `SigningTree -> TreeSigned -> Finalized` + `RoundPhase::Aborted`, `verify_proposal_and_signed_tree` + `libsecp256k1` verified) |
| **Compact BP51 / `AggBP51` Wire-Boundary Round** | 4-user Blinded Round (`secp256k1`, `BSHW\x01`, `AggregatedBulletproof51` `m=1..4`) | **4-user round wire = `20,811 B`** (`BP51` vs `44,391 B` AOS51); `AggBP51` compresses `m = 4` range proofs from `2,752 B` to **`820 B` (`3.36×` smaller)** |
| **Research Config B & C (`P-521` & `SHRINCS`)** | `P521` + `P521`/`SHRINCS` (height-11 `2,048`-leaf `Node/v3` + `FORS/Node/v3`, `1,461 B`) + `PureHashHtlc` | **4 users → 8 anon VTXOs finalized in `1.47–1.49 s`** (L1 TRUC v3 & `libsecp256k1` verified) |
| **Hardened 3-Leaf `PtlcVtxoPolicy` Stress** | 200 `secp256k1` + 3-leaf Taproot + split 3-party 3-of-3 keypath adaptor + 20 `P-521` | **114 even-$y$, 86 odd-$y$, 3 leaves (Leaf 1 `40 B` `CLTV`-only / zero `CSV`, Leaf 2 `45 B`, Leaf 3 `38 B` + `0 sat` P2A + `build_leaf3_tapscript_witness`; exact 3-regime timelock partition + `gateway_safe_ln_cltv_max`), 0 hash opcodes, 0 `MuSig2(gateway, server)` leaf, opt-in split 3-party 3-of-3 keypath adaptor (`complete_3of3_keypath_adaptor_claim` sighash recomputation + `>= 330 sat` guard + `PtlcRefundGuard`), 100% `libsecp256k1` verified** |
| **Stage-3 PQ Voucher Backend (Research `WHIR-STARK`)** | `HashStarkVoucherBackend<WhirStarkVoucherVerifier>` (depth-10 `1,024`-leaf tree, **`log_w = 18`**, `queries = [44, 28]`, `pow_bits = [28, 22]`, `MERKLE_NODE_IV`) | **`~65.5–66.7 KB`** proof (`~66.3 KB` vector in `test_vectors.json`), **`263–296 ms`** prove, **`4.08–4.16 ms`** verify (`~256 ms` est. 500 proofs on 8 cores), **`265–293 MiB`** isolated Peak RSS *(100-bit joint-Grover QROM applies to STIR query+PoW rounds only; see §5.3)* |
| **PQ Circuit Soundness & Exact `whir_prove_chained` ZK Rank Check** | `1-in/1-chg` (`87,719` priv vars, `5,902` R1CS, `43,423` lookups) & `2-in/1-chg` (`169,299` priv vars, `11,433` R1CS, `83,778` lookups), `74,425` fused table rows | **0 unconstrained private wires**, 100% witness mutations rejected, **16/16 empirical Layer-2 joint Gaussian-elimination full-rank trials matching `whir_prove_chained` exactly (zero fake Round-0 OODs, exact Round-`r` structured `cur_weight`, including `extra_sparse` at `sc3_mask_start = 163,689`: `Pq100` `865/1024`, `Cl128` `613/1024`, `Cap128` `443/1024`)** *(see empirical vs. MDS & QROM/BCIKS20 caveats in §5.3)* |
| **Canonical Denomination Entropy** | 64-user & 500-user mixed rounds (19-entry `CANONICAL_DENOMS_SAT`) | 64 users: **96 outputs, min anon set `32`, `5.00 bits`** · 500 users: **`6.97 bits` avg entropy (~125× crowd/denom)** |
| **Fuzzing, Chaos, Refinement, Audit & Python Cross-Verifier** | `ark-shield-verified-core` + `tests/{audit_fixes_regression,lean_refinement_diff,fuzz_and_chaos,redteam_mitigations}.rs` + `scripts/verify_vectors.py` | **`73/73` release tests** (`11` `verified-core` actively delegated to + `62` `ark-shield-core`) + `--no-default-features` (`9/9` lib tests truly excluding `P-521`, `WHIR-STARK`, `SHRINCS`, `simulator`, `FileWal`, `0` warnings), **`17,500` Rust↔Lean oracle checks** (14 command families incl. `PR1_REFRESH`), **`17,339` zero-panic fuzz trials**, **`23/23` audit + `10/10` red-team regressions**, 20-reload `FileWal` chaos + **independent pure-Python 3 cross-verification across all 6/6 sections + 36/36 negative tamper checks in `spec/test_vectors.json`** |

### 5.3 Optional Stage-3 KoalaBear $\mathbb{F}_{p^5}$ `WHIR-STARK` Engine (`src/whir_stark/`)

The optional post-quantum research engine behind `StarkVoucherVerifier` (gated behind Cargo feature `pq-research`) implements a zero-external-crate KoalaBear ($p = 2^{31} - 2^{24} + 1$) $\mathbb{F}_{p^5}$ Spartan + LogUp-GKR + CFS17-masked SC3 + WHIR-PCS + Octopus merged-Merkle STARK:

- **Domain-Separated Single-Block SHA-256 & Fused Lookup Tables:** Uses compile-time tag midstates, single-block nothing-up-my-sleeve IVs (`PQ_SER_IV`, `PQ_NODE_IV`, and updated **`MERKLE_NODE_IV = SHA256("BarkShield/WHIR/MerkleNode/IV/v1")`** = `[0x8c0b6ef1, 0xfb612362, 0x432e837a, 0xc2e88d31, 0x809b4482, 0x261277e1, 0xa15128fa, 0xd1e9e163]`, proved 4-way pairwise distinct from `SHA256_IV` in Lean `pq_domain_ivs_4way_distinct`), and algebraically fused `W`-schedule tables (`74,425` rows) — shrinking `2-in/1-chg` private wires by 55.0% (`376,195 -> 169,299`).
- **Exact 51-Bit Two-Limb Conservation (`koala_51bit_limb_conservation_exact`, `rust_koala_limb_no_overflow_8in_8out`):** Proves exact integer satoshi conservation (with zero false rejections across any balanced 8-in/8-out 51-bit spend) over KoalaBear in two R1CS constraints + one `T_u4` carry lookup.
- **L2-Local Sub-Coset Streaming at `log_w = 18`:** Fits both `1-in/1-chg` and `2-in/1-chg` depth-10 circuits in `log_w = 18` (`1,024 × 16 = 16,384` structured subcube blinds) with `queries = [44, 28]`, `pow_bits = [28, 22]`, achieving **`265–293 MiB`** isolated Peak RSS (down from `~1.10 GiB` footprint / `1.38 GiB` RSS at `log_w = 19`), **`263–296 ms`** prove, **`~65.5–66.7 KB`** proof (`~66.3 KB` vector in `spec/test_vectors.json`), and **`4.08–4.16 ms`** single-core verify (`~256 ms` estimated for 500 proofs on an 8-core server).
- **Honest End-to-End QROM, Round-0+Round-1+$\eta^{-3}$ BCIKS20 & BHT Merkle Soundness Boundaries (Lean 4 Machine-Checked):**
  - **100-bit joint-Grover QROM applies ONLY to the two STIR query+PoW rounds (`whir_stir_query_rounds_joint_grover_100bit`):** It is **NOT** end-to-end 100-bit QROM on the current $\mathbb{F}_{p^5}$ + 256-bit SHA-256 prototype!
  - **0-PoW $\mathbb{F}_{p^5}$ Sumcheck Grover Bottleneck (`whir_f5_sumcheck_qrom_grover_bottleneck`):** Over $\mathbb{F}_{p^5}$ ($p^5 < 2^{155}$), a 0-PoW degree-5 LogUp-GKR sumcheck admits a **~76-bit Grover attack** ($\sqrt{|\mathbb{F}_{p^5}| / 5} < 2^{77} \ll 2^{100}$), and CMS19 QROM state-restoration across the interactive field rounds over true `totalFieldNum = 270,809` (zero Round-0 OODs; `< 2^{-136}` classical upper bound) yields error strictly **`> 2^{-69}`** (~68.5 bits).
  - **BCIKS20 Domain Ceiling Across Round 0 + Round 1 + $\eta^{-3}$ Slack (`bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling`, `bciks20_with_eta_slack_f7_vs_f8`, `domainBciks130_impossible_f5/f6`, `whir_cl128_classical_field_and_query_bound`, `whir_cl128_f7_classical_soundness_unconditional`, `domainBciks204_f9`):** Using the fixed odd-`invRateLog2` ceiling `2^(2*domainLog2 + (3*invRateLog2 + 1)/2)` across BOTH Round 0 (`26, 8` → `2^64`) AND Round 1 (`25, 13` → `2^70` covering `2^{69.5}`), `DomainBciksProximityBound` is **uninhabitable** for classical `Cl128` on BOTH $\mathbb{F}_{p^5}$ and $\mathbb{F}_{p^6}$, discharges unconditionally on **$\mathbb{F}_{p^7}$** without $\eta^{-3}$ slack (`whir_cl128_f7_classical_soundness_unconditional`), is borderline on $\mathbb{F}_{p^7}$ (`≈ 2^{-128.9}`) vs. **`< 2^{-158}`** on **$\mathbb{F}_{p^8}$** under `slackBits = 18` ($\eta^{-3}$, proved in `bciks20_with_eta_slack_f7_vs_f8`), and requires **$\mathbb{F}_{p^9}$** (`domainBciks204_f9`) for bare `2^70` `Pq100` (while `18`-bit $\eta^{-3}$ slack requires **$\mathbb{F}_{p^{10}}$** for `≤ 2^{-204}` classical).
  - **85.3-Bit BHT Quantum Collision Bound on 256-Bit SHA-256 (`sha256_bht_quantum_collision_bound`):** Proves $(2^{85})^3 < 2^{256} < (2^{86})^3$, establishing an **85.3-bit** (`< 86`-bit) BHT quantum collision ceiling on 256-bit SHA-256 Merkle digests (true 100-bit PQ Merkle security requires >= 300-bit / 384-bit hashes).
- **Honest Zero-Knowledge Masking Caveat (Exact `whir_prove_chained` Empirical Rank Check vs. Unconditional MDS Masking):** Zero-knowledge of the structured subcube blinding layout at `log_w = 18` (`ZkPolyLayout::subcube_blind_start`) is checked empirically via `verify_whir_zk_joint_rank` (16 randomized query/challenge trials matching `whir_prove_chained` exactly — zero fake Round-0 OODs, exact Round-`r` structured `cur_weight`, including `extra_sparse` at `sc3_mask_start = 163,689` — running exact Layer-1 $\mathbb{F}_p$ and Layer-2 $\mathbb{F}_{p^5}$ Gaussian elimination: **`16/16 FULL RANK`** with `Pq100` **`865/1024`**, `Cl128` **`613/1024`**, and `Cap128` **`443/1024`**). An empirical 16-trial check is still **NOT** an unconditional MDS algebraic proof over every possible adversarial query subset (and Lean's `ZeroKnowledgeSimulation.lean` WHIR HVZK theorems remain conditional on an independent uniform mask / full-rank linear map `M`, not proving full-rankness of `subcube_blind_start`).

### 5.4 Synthetic 500-User Privacy Model & Honest Stress Metrics (`src/simulator.rs`)

> **Synthetic Model Framing:** The comparative anonymity tables below (`cargo run --offline --release --example sim_500_users`) model **500 users × 12 rounds** with **0% intra-Ark sends** and fixed `10,000`-sat Lightning sends solely to isolate cryptographic hash/point unlinkability under a colluding `Ark server + 20% LN Routing Nodes + Push Wakeup Server` adversary. Under `HtlcVtxoPolicy (0x0c)` / `PureHashHtlc`, note that **`48.8%`** ($1 - 0.8^3$) of 3-hop LN payments suffer direct LN→HTLC-VTXO hash linking (masked by `4.61%`, which multiplies `48.8%` by round anonymity `1 / min_anon`), and **100%** of intra-Ark HTLC payments link directly at `captaind`. On real Lightning traffic, **skewed/unique invoice amounts** (e.g., `47,319 sat`) and **narrow CLTV expiry / settlement timing deltas** still leak strong correlation even under AMHL/PTLC point re-randomization unless paired with randomized amount splitting, CLTV padding, and high concurrent gateway volume.

#### Synthetic Model — Scenario A: Uncompromised Tor (`0.0%` Tor guard+exit e2e correlation; 25 simultaneous stallers)

| Protocol Mode | Denom Entropy | P1→P2 Link | Timing Corr ($r$) | LN→Ark Link | 3-Shard MPP Link | Cross-Session Cluster | Tree-DoS Finalized *(25 simul.)* |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock `bark` (Baseline)** | `0.00 b` | `100.00%` | `+1.000` | `100.00%` | `100.00%` | `100.00%` | `100.0%` |
| ***Dog Pack* (2026 Proposal)** | `0.00 b` | `100.00%` | `+0.968` | `58.38%` | `100.00%` | `84.60%` | **`0.0%`** |
| **Bark-Shield (`Blinded Rounds` + Future `PTLC`)** | **`6.96 b`** | **`1.07%`** | **`-0.001`** | **`0.73%`** | **`0.00%`** | **`0.00%`** | **`100.0%`** |
| **Bark-Shield (`Blinded Rounds` + `HTLC` / Stage-3 `PQ-HTLC`)** | **`6.97 b`** | **`1.08%`** | **`+0.002`** | **`4.61%`** | **`10.10%`** | **`0.00%`** | **`100.0%`** |

#### Synthetic Model — Scenario B: Adversary Controls 10% of Tor Bandwidth (`1.0%` Tor guard+exit e2e correlation; 25 simultaneous stallers)

| Protocol Mode | Denom Entropy | P1→P2 Link | Timing Corr ($r$) | LN→Ark Link | 3-Shard MPP Link | Cross-Session Cluster | Tree-DoS Finalized *(25 simul.)* |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Stock `bark` (Baseline)** | `0.00 b` | `100.00%` | `+1.000` | `100.00%` | `100.00%` | `100.00%` | `100.0%` |
| ***Dog Pack* (2026 Proposal)** | `0.00 b` | `100.00%` | `+0.968` | `58.38%` | `100.00%` | `84.60%` | **`0.0%`** |
| **Bark-Shield (`Blinded Rounds` + Future `PTLC`)** | **`6.97 b`** | **`2.11%`** | **`+0.004`** | **`2.05%`** | **`0.32%`** | **`0.00%`** | **`100.0%`** |
| **Bark-Shield (`Blinded Rounds` + `HTLC` / Stage-3 `PQ-HTLC`)** | **`6.97 b`** | **`1.97%`** | **`+0.002`** | **`5.92%`** | **`11.55%`** | **`0.00%`** | **`100.0%`** |

#### Honest Real-World & Adversarial Stress Metrics (`HonestStressMetrics` in `src/simulator.rs`)

| Interactive Cohort ($N$) | Per-Attempt Mobile Dropout ($p_{\text{drop}}$) | Single-Attempt Completion | `<= 2` Blame Retries (3 Tries) |
| ---: | ---: | ---: | ---: |
| **`32`** | `1.0%` | **`72.50%`** | **`98.11%`** |
| **`32`** | `2.0%` | `52.39%` | `90.17%` |
| **`100`** | `1.0%` | `36.60%` | `75.22%` |
| **`100`** | `2.0%` | `13.26%` | `36.19%` |
| **`500`** | `1.0%` | **`0.66%`** | **`2.06%`** |
| **`500`** | `2.0%` | **`0.004%`** | **`0.02%`** |

- **Sequential 3-Sybil Stalling vs. Simultaneous Stallers (`MAX_BLAME_ROUNDS = 2`):** While `25` simultaneous Sybils stalling attempt 0 are all banned in `1` abort (`100%` completion), **3 sequential 1-per-attempt Sybils** exhaust `MAX_BLAME_ROUNDS = 2` (`should_client_join_blame_round(3) == false`) and abort that round (burning 3 banned input VTXOs/fees). Furthermore, even with full `restart_blame_round` wiping Phase-2 outputs and rotating `kvac_value_sk`, an active malicious `captaind` can still attempt **1-abort fake-timeout denomination-multiset diffing** across attempts.
- **Architectural Implication:** Practical interactive mobile cohorts target **`32–64` users** today (retaining `AutoRefreshStrategy::Delegated` as the non-private offline fallback), while **asynchronous OAFE rounds** remain an open research direction for non-interactive mobile privacy.

### 5.5 Reference Rust Variable-Time Boundary, Feature Gating, `libsecp256k1` Gap & Regression Suite (`73/73` Tests)

1. **Honest Variable-Time Boundary, Cargo Feature Gating & `libsecp256k1` API Gap:**
   - Pure-Rust `BigUint`/field/Jacobian arithmetic in `rust/ark-shield-core` (`secp_group.rs`, `p521_group.rs`, `bulletproof.rs`) is **variable-time reference code** (though secret keys, nonces, and credentials implement `Drop` zeroization). It is **NOT** side-channel hardened and MUST NOT be used directly for secret-key operations in production.
   - **Cargo Feature Gating & `wasm32` / `#![no_std]` Split:** `ark-shield-core/Cargo.toml` defines `[features]` (`default = ["p521", "pq-research", "simulator", "file-wal"]`); `--no-default-features` builds a lean `secp256k1`-only crate (`9/9` lib tests, `0` warnings) truly excluding `P-521`, `WHIR-STARK`, `SHRINCS` (`ShrincsHashSigner` / `PersistentShrincsWal`), `simulator`, and `FileWal`. Deterministic `#![no_std]`/`wasm32`-clean policy lives in `ark-shield-verified-core` (which `ark-shield-core` actively delegates to as its single source of truth), whereas `ark-shield-core` itself requires `wasm32` feature work before browser use.
   - **Mandatory Production Curve Backends:** Production `bark` (`PRs 1–4`) delegates BIP-340 Schnorr and BIP-327 MuSig2 signing to `bark`'s audited `libsecp256k1` / `secp256k1_musig` (`ark::musig`) C bindings. Because `bitcoin::secp256k1` / `ark::musig` does **NOT** expose constant-time arbitrary-generator MSM over NUMS generators (`H`, `H_nf`, `BpGens[256]`), production PR 2 & PR 3 require a constant-time curve backend such as **`k256`** or **`secp256k1-zkp` FFI** for CMZ14 and Bulletproofs. For MuSig2 adaptors, `ark-shield-core` binds `T` via `BarkShield/MuSig2Adaptor/noncecoef/v1` to block multi-session ROS forgery; production `bark` using `secp256k1-zkp`'s standard `MuSig/noncecoef` must either add this tag or strictly serialize adaptor sessions (`ℓ = 1` per key).
2. **Automated Regression & Differential Verification Coverage (`73/73` Release Tests + `--no-default-features`):**
   - **`ark-shield-verified-core` (`11/11` unit tests):** `#![no_std]` / `#![forbid(unsafe_code)]` tests actively delegated to by `ark-shield-core` for quarantine, 19-entry canonical denominations & cliff-free `plan_pr1_stock_refresh_outputs`, `NonceWalCore` / `ShrincsWalCore` crash recovery, `ConnectorGateCore`, KoalaBear limb conservation, and `BSHW`/`BSPQ` wire framing.
   - **`tests/lean_refinement_diff.rs` (`17,500 / 17,500` bit-exact checks):** Cross-checks all 14 command families (including `PR1_REFRESH`) and crash traces directly against the compiled native Lean 4 `refinement_oracle`.
   - **`tests/audit_fixes_regression.rs` (`23/23`) & `tests/redteam_mitigations.rs` (`10/10`):** Automated regression coverage enforcing stateful ASP-last nonce revelation (`lock_user_tree_nonces_and_reveal_asp_nonce`), `NonceCancellationRetry` & `abort_nonce_phase_with_blame`, multi-node `Radix4VtxoTree` signing (`nodes[0..]`, `vsize <= 1,000 vB` per node & signed `tx_round.vsize() <= 10,000 vB`, hardened `verify_proposal_and_signed_tree` & `client_sign_tree_node_partial`), Bitcoin Core v29+ PR #30239 `fee == 0 sat` ephemeral-dust forfeits (`output[0] = vtxo_amount_sat + 330`, `output[1] = 0 sat` P2A), `RoundPhase::Aborted` & full `restart_blame_round`, `RoundParams/v5` (`ppm_per_1000_blocks`), `InputAttest/v4`, `Proposal/v3`, expiry-weighted `RefreshFees` & `unredeemed_dust_burn_sat`, cliff-free `plan_pr1_stock_refresh_outputs` / `plan_pr1_stock_refresh_outputs_with_fees`, `EphemeralMailbox::generate_in_bucket`, `ShowPresentation` `reveal_m1` sizing & adaptor identity rejection consistency, `0-CSV` Leaf-1 PTLC + `build_leaf3_tapscript_witness` + `gateway_safe_ln_cltv_max` + `PtlcRefundGuard` + split 3-party 3-of-3 keypath adaptor (`complete_3of3_keypath_adaptor_claim` sighash recomputation + `>= 330 sat` dust guard), P-521 packed66 reserved-bit rejection + 7-spare-bit `s + k*n` malleability checks + parity-free packed66 adaptors + `framed_xof_sha256` output-length/framing disjointness, transcript domain binding, canonical forfeit & Phase-1/2/3 state-machine invariants, WAL overwrite/non-`Clone` guards, height-11 `SHRINCS` `Node/v3` + `FORS/Node/v3` exhaustion `Err`, and `WHIR-STARK` verifier bounds.
   - **`tests/fuzz_and_chaos.rs` (`17,339` trials, 0 panics):** Decoder/verifier panic-freedom fuzzing and 20-reload `FileWal` fault-injection chaos tests.

---

## 6. Lean 4 Formal Verification Suite (`250` Pure-Lean + `15` Split VCV-io Audited Declarations)

Core formal proofs live in [`lean/ArkPrivacyLean/`](../lean/ArkPrivacyLean/) and compile under **pure Lean 4 (`v4.33.1`) with zero Mathlib dependency, zero `sorryAx`, zero `Lean.ofReduceBool`, zero warnings, and zero custom axioms** (**`250/250` audited declarations** across 22 proof modules, enforced both by `#print axioms` and compile-time `run_cmd` `AxiomAudit.lean` inside [`AxiomCheck.lean`](../lean/ArkPrivacyLean/AxiomCheck.lean)). Adaptive ROM and measure-theoretic Vector-Pedersen proofs live in the split [`lean-vcv/BarkShieldVcv/`](../lean-vcv/BarkShieldVcv/) workspace (`v4.36.0`, `srcDir = "../lean"`, **`15/15` audited declarations**). See [FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md) and [PROOF_GRAPH.md](PROOF_GRAPH.md) for the complete module inventory and semantic dependency graph.

| Lean 4 Module | Count | Scope (`AxiomCheck.lean`) | Rust Counterpart |
| :--- | :---: | :--- | :--- |
| [`Group.lean`](../lean/ArkPrivacyLean/Group.lean) | **3** | `mod_q_balance_implies_exact_nat_balance`, `Scalar.mul_eq_zero_iff`, `Scalar.bit_eq_zero_or_one_mod` | `group_trait.rs`, `secp_group.rs`, `p521_group.rs` |
| [`KvacSoundness.lean`](../lean/ArkPrivacyLean/KvacSoundness.lean) | **13** | CMZ14 blind issue, re-randomization, `Show`, Pedersen hiding, 9-eq `HonestIssue` completeness & extraction algebra | `kvac.rs`, `cred_backend.rs` |
| [`PtlcBridge.lean`](../lean/ArkPrivacyLean/PtlcBridge.lean) | **12** | BIP-340 parity adaptor completion/extraction, BIP-327 2-nonce MuSig2 + Taproot tweak, **`ptlc_3of3_presigned_keypath_adaptor_complete_verifies`**, **`ptlc_three_regime_timelock_partition`** (Regime 1 / Regime 2 tie at `expiryHeight + 1` / Regime 3 pre-expiry dead-zone + post-expiry), **`ptlc_gateway_ln_cltv_margin_safe`**, **`ptlc_leaf1_with_csv_enables_post_expiry_theft`**, AMHL hop blinding | `ptlc.rs` |
| [`WsArkAtomicity.lean`](../lean/ArkPrivacyLean/WsArkAtomicity.lean) | **8** | 1-of-N cosigner safety, non-negative server balance, blame attribution, fraud proofs, output & forfeit-key binding | `ws_ark.rs` |
| [`StateMachinePrivacy.lean`](../lean/ArkPrivacyLean/StateMachinePrivacy.lean) | **7** | 3-state quarantine isolation, idealized nonce safety, adaptive wakeup bucket density bounds | `wallet_policy.rs`, `ws_ark.rs` |
| [`PqVoucherSoundness.lean`](../lean/ArkPrivacyLean/PqVoucherSoundness.lean) | **10** | Stage-3 PQ voucher conservation & nullifier uniqueness, KoalaBear limb conservation, Merkle swap, 4-way custom IVs | `cred_backend.rs`, `signer.rs`, `whir_stark/` |
| [`BulletproofSoundness.lean`](../lean/ArkPrivacyLean/BulletproofSoundness.lean) | **11** | 51-bit & 64-slot bit bounds, constant-term identity, IPA fold step, exact satoshi conservation (`secp256k1`, `P-521`) | `bulletproof.rs`, `kvac.rs` |
| [`SessionSafety.lean`](../lean/ArkPrivacyLean/SessionSafety.lean) | **9** | Crash-safe MuSig2 & SHRINCS WALs, at-most-once FORS, `post_confirm_shared_unlock_deadlock`, `connector_forfeit_pre_broadcast_safe` | `session.rs`, `ws_ark.rs`, `signer.rs` |
| [`GameHopping.lean`](../lean/ArkPrivacyLean/GameHopping.lean) | **5** | Exact finite game-hopping (`advNum_triangle`, `countTrue_bijection`) & constructive ElGamal IND-CPA $\le$ DDH | `kvac.rs` |
| [`ForkingLemma.lean`](../lean/ArkPrivacyLean/ForkingLemma.lean) | **9** | Finite Cauchy–Schwarz, **fixed-statement** Bellare–Neven multi-query ROM forking, Schnorr & 9-eq `HonestIssue` key extraction | `kvac.rs`, `ptlc.rs` |
| [`CollisionReduction.lean`](../lean/ArkPrivacyLean/CollisionReduction.lean) | **6** | Constructive depth-10 Merkle collision → SHA-256 compression collision + 4-way IV disjointness | `whir_stark/`, `cred_backend.rs` |
| [`IpaExtraction.lean`](../lean/ArkPrivacyLean/IpaExtraction.lean) | **6** | Laurent–Vandermonde inversion + inductive `k`-round 4-ary IPA tree extraction (`k = 6, 7, 8`) | `bulletproof.rs` |
| [`CmzAgmUnforgeability.lean`](../lean/ArkPrivacyLean/CmzAgmUnforgeability.lean) | **6** | Finite Schwartz–Zippel + **static non-adaptive AGM** CMZ14 `MAC_GGM` EUF-CMA unforgeability ($\le 3/q$ unconditional; $\le 2/q$ deg-2) | `kvac.rs` |
| [`WhirSoundnessComposition.lean`](../lean/ArkPrivacyLean/WhirSoundnessComposition.lean) | **21** | KoalaBear $\mathbb{F}_{p^5}$ field soundness (`totalFieldNum = 270,809`, `< 2^{-136}` classical), **`whir_stir_query_rounds_joint_grover_100bit`** (STIR query+PoW rounds only at `queries = [44, 28]`), **`whir_f5_sumcheck_qrom_grover_bottleneck`** (`< 2^{77}` Grover / `> 2^{-69}` `~68.5-bit` CMS19), fixed odd-`invRateLog2` ceiling covering BOTH Round 0 (`2^64`) AND Round 1 (`2^70` covering `2^{69.5}`) in **`bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling`**, **`whir_cl128_classical_field_and_query_bound`** & **`whir_cl128_f7_classical_soundness_unconditional`**, **`bciks20_with_eta_slack_f7_vs_f8`** (`slackBits = 18`: $\mathbb{F}_{p^7}$ borderline `≈ 2^{-128.9}` vs. $\mathbb{F}_{p^8}$ `< 2^{-158}`), **`sha256_bht_quantum_collision_bound`** (85.3-bit BHT), **`domainBciks130_impossible_f5/f6`**, & `domainBciks204_f9` (bare `2^70`; `18`-bit $\eta^{-3}$ slack needs $\mathbb{F}_{p^{10}}$ for `≤ 2^{-204}` classical) | `whir_stark/` |
| [`P521OrderPrimeCert.lean`](../lean/ArkPrivacyLean/P521OrderPrimeCert.lean) + [`LucasPrimality.lean`](../lean/ArkPrivacyLean/LucasPrimality.lean) | **31** | `decide +kernel` Pratt/Lucas & Lucas–Lehmer primality (`SECP_N`, `SECP_P`, `KOALA_P`, `P521_P`, AND **63-node unconditional `P521_N` `instPrimeP521N`**) + unconditional `secp256k1_*` & `p521_*` theorems | `secp_group.rs`, `p521_group.rs`, `koala.rs` |
| [`TranscriptFraming.lean`](../lean/ArkPrivacyLean/TranscriptFraming.lean) + [`WideScalarBias.lean`](../lean/ArkPrivacyLean/WideScalarBias.lean) | **16** | `U64_BE` length-prefixed framing injectivity (`domain_inj`, `query_inj`), XOF output-length disjointness, 33-tag registry distinctness (`[]`), exact wide-reduction TV bounds (`66 B` vs `98 B` `< 2^{-262}`), 7-spare-bit `127`-multiple malleability trap, packed66 `[y000000x]` canonicality, and parity-free P-521 adaptors | `secp_group.rs`, `p521_group.rs`, `signer.rs`, `ptlc.rs` |
| [`ToyNonVacuity.lean`](../lean/ArkPrivacyLean/ToyNonVacuity.lean) + [`AxiomAudit.lean`](../lean/ArkPrivacyLean/AxiomAudit.lean) | **6 + Gate** | Concrete `ToyGroup` non-vacuity instantiations over `SECP_N` and `P521_N` + compile-time `run_cmd` `assertStandardAxioms` / `assertConstructiveAxioms` gate | `AxiomCheck.lean`, `lean-vcv/Audit.lean` |
| [`ZeroKnowledgeSimulation.lean`](../lean/ArkPrivacyLean/ZeroKnowledgeSimulation.lean) | **38** | Zero-statistical-distance SHVZK simulators: 5-eq 6-witness CMZ14 `ShowPresentation`, **full presentation blindness & issuer unlinkability** (`kvacShow_presentation_blindness_perfect`, `kvacShow_full_issuer_unlinkability_perfect`, `kvacShow_full_issuer_unlinkability_two_creds`), **5-equation `reveal_m1 = true` Anti-DoS SHVZK** (`kvacShow_revealM1_shvzk_perfect`), Schnorr, PTLC, 9-eq `HonestIssue`, Bulletproofs (unconditional `secp256k1` & `P-521`); WHIR HVZK **conditional on an independent uniform mask / full-rank linear map `M`** (not proving full-rankness of `subcube_blind_start`) | `kvac.rs`, `bulletproof.rs`, `ptlc.rs`, `whir_stark/` |
| [`CompositionSecurity.lean`](../lean/ArkPrivacyLean/CompositionSecurity.lean) | **24** | **Modular bad-event union-bound composition** (not monolithic UC): Shoup's Difference Lemma, multi-instance DDH hybrid, Bellare–Neven Pillar-2 `Q/H` bound (**`honest_issue_cheating_soundness_bound`** → `Pr[roundBreak] ≤ 3T/q + N·ε_DLog + Qhi/Hhi`), composed classical (`secp256k1` & unconditional `P-521`) & PQ soundness, `ws_ark_end_to_end_privacy_composed` on **`Session.ConnectorChainRound`**, **`connectorUnlockViewIndexed_nonuniform_leaks`**, Sybil bound, Frozen-Heart, **`bllor21_polytime_threshold_exact`** & **`wagner_ktree_breaks_16_concurrent_sessions`** ($16 \cdot 2^{52} = 2^{56} \ll 2^{128}$ at $\ell = 16$) | `ws_ark.rs`, `ptlc.rs`, `session.rs` |
| [`RustRefinement.lean`](../lean/ArkPrivacyLean/RustRefinement.lean) | **9** | Concrete forward-simulation refinement for `ark-shield-verified-core` (incl. **`rust_pr1_stock_refresh_exact_conservation_and_bounds`** & **`rust_koala_limb_no_overflow_8in_8out`**) + compiled [`RefinementOracle.lean`](../lean/RefinementOracle.lean) (`17,500` bit-exact checks across `14` command families incl. `PR1_REFRESH`) | `ark-shield-verified-core`, `lean_refinement_diff.rs` |
| [`lean-vcv/BarkShieldVcv/`](../lean-vcv/BarkShieldVcv/) | **15** | Split VCV-io (`v4.36.0`, `srcDir = "../lean"`): CALLA `game_liftComp`, framed RO disjointness, two-role split-vs-shared ROM, unconditional `Fact (Nat.Prime P521_N)`, adaptive Pointcheval–Stern Schnorr EUF-CMA (generic & concrete `ZMod P521_N`), zero-loss adaptor completion $\le$ DLog, Vector-Pedersen hiding & 64/256-slot binding ($\le$ DLog + `1/|F|` & GGM), and generic adaptive Σ-protocol Fiat–Shamir ROM extraction | `signer.rs`, `ptlc.rs`, `bulletproof.rs`, `kvac.rs` |

### 6.1 Honest Formal-Verification Scope & Boundaries

- **What IS formally proved (`250` pure-Lean + `15` VCV-io audited declarations):** Algebraic completeness, exact satoshi conservation, 3-of-3 keypath adaptor, exhaustive 3-regime PTLC timelock partition (`ptlc_three_regime_timelock_partition` + `ptlc_gateway_ln_cltv_margin_safe` + counterfactual `ptlc_leaf1_with_csv_enables_post_expiry_theft`), **unconditional** kernel-checked `SECP_N`/`SECP_P`/`KOALA_P`/`P521_P`/`P521_N` primality, `U64_BE` transcript framing injectivity & XOF output-length disjointness, wide-reduction TV bounds (`66 B` vs `98 B` `< 2^{-262}`) & P-521 packed66 canonicality / 7-spare-bit malleability trap, concrete `ToyGroup` non-vacuity, split `lean-vcv/` adaptive ROM reductions (Pointcheval–Stern Schnorr EUF-CMA on `ZMod P521_N`, zero-loss adaptor completion $\le$ DLog, two-role ROM equivalence, Vector-Pedersen 64/256-slot binding, generic adaptive Σ-protocol extraction), core computational reductions (DDH, static non-adaptive CMZ14 AGM $\le 3/q$, fixed-statement ROM forking + Bellare–Neven Pillar-2 `Q/H` bound, inductive 6–8 round IPA extraction, SHA-256 Merkle collisions, STIR-round joint-Grover QROM + exact $\mathbb{F}_{p^5}$ sumcheck Grover/CMS19 bottleneck, 85.3-bit BHT 256-bit Merkle ceiling, Round-0+Round-1+$\eta^{-3}$ BCIKS20 domain bounds), exact SHVZK/HVZK simulators (full issuer-unlinkable CMZ14 `ShowPresentation` and **5-equation** `reveal_m1 = true` Anti-DoS mode), modular bad-event union-bound composition, Wagner $k$-tree $\ell = 16$ break / Frozen-Heart / Sybil bounds, protocol/WAL/deadlock state machines, and forward-simulation refinement of `ark-shield-verified-core`.
- **Remaining boundaries outside Lean 4:** `DomainBciksProximityBound` is uninhabitable for `Cl128`/`Pq100` on $\mathbb{F}_{p^5}$ & $\mathbb{F}_{p^6}$ (`domainBciks130_impossible_f5/f6`, constructively inhabited on $\mathbb{F}_{p^7}$ without slack / $\mathbb{F}_{p^8}$ with `slackBits = 18` / $\mathbb{F}_{p^9}$ for bare `2^70` `Pq100`, while `18`-bit $\eta^{-3}$ slack requires $\mathbb{F}_{p^{10}}$ for `≤ 2^{-204}` classical); `CmzAgmUnforgeability` remains static non-adaptive AGM, the middle `(x, y, z)` Bulletproofs fork bridging `VectorPedersen` to `IpaExtraction` and concurrent 2-nonce MuSig2 remain open, and `CompositionSecurity` proves modular bad-event union-bound composition (not monolithic UC); WHIR HVZK theorems assume an independent uniform mask / full-rank linear map `M` rather than proving full-rankness of `subcube_blind_start` (validated empirically against `whir_prove_chained` including `extra_sparse` at `sc3_mask_start = 163,689` across 16 trials: `Pq100` `865/1024`, `Cl128` `613/1024`, `Cap128` `443/1024`); and formal refinement covers `ark-shield-verified-core` (`17,500` compiled-oracle checks across `14` command families), whereas the variable-time heavy crypto crates (`kvac.rs`, `bulletproof.rs`, `ptlc.rs`, `whir_stark/*`), constant-time curve backends (`libsecp256k1` + `k256` / `secp256k1-zkp` FFI), and Bitcoin L1 consensus rules are audited and tested rather than compiler-extracted from Rust MIR.

---

## 7. Honest Remaining Upstream Engineering Work & Open Research

1. **Applying PRs 1–4 (`secp256k1` Only) Against Live `bark` CI (Regtest / Signet):**
   - Implementing PRs 1–4 from [BARK_INTEGRATION.md](BARK_INTEGRATION.md) (`pver 6 -> 9`, delegating BIP-340/MuSig2 to `libsecp256k1` / `ark::musig` plus integrating a constant-time curve backend such as `k256` or `secp256k1-zkp` FFI for arbitrary-generator NUMS MSM in CMZ14/Bulletproofs, adaptor `T`-binding or $\ell = 1$ serialization, RAM-only hedged `RoundSecretNonces`, SQLite + `IndexedDB` migrations + `wasm32` feature work on `ark-shield-core`, `IsolateSOCKSAuth` for `captaind` + Esplora, `GetRoundFilters` RPC + versioned crash-atomic seed-encrypted backup before disabling `m/350'/2'`, external-LSP discovery/swap protocol specification, and BIP-431 TRUC v3 / Bitcoin Core v29+ `submitpackage` ephemeral-dust & flat-connector L1 footprint `43 * N` vB/round handling) and running live multi-node `bitcoind -regtest` + Lightning + Tor tests.
2. **External Cryptographic Audit & Non-Interactive Round Research:**
   - Production `bark` MUST NOT run the variable-time reference arithmetic in `ark-shield-core` on secret keys; any custom Rust arithmetic deployed outside `libsecp256k1` (including `k256` integration or optional Stage-2/Stage-3 research backends) requires constant-time implementation, third-party audit, and binary-level `dudect` verification.
   - Sizing interactive cohorts to `32–64` users works today, while eliminating interactive mobile liveness limits and sequential 3-Sybil stalling via **asynchronous OAFE rounds** remains an open research direction.
3. **Future Upgrades Beyond Mainnet Today:**
   - Multi-hop Lightning PTLC support for upgrading PR 4 from neutral `HtlcVtxoPolicy` (`0x0c`) to the hardened 3-leaf `PtlcVtxoPolicy` (`0x0d`, with exact 3-regime timelock partition, `0-CSV` Leaf 1, `0 sat` P2A anchors, `build_leaf3_tapscript_witness`, `gateway_safe_ln_cltv_max`, `PtlcRefundGuard`, and opt-in split 3-party 3-of-3 keypath adaptor), closing intra-Ark and global `payment_hash` correlation.
   - Stage-3 PQ research improvements: migrating KoalaBear WHIR-STARK from $\mathbb{F}_{p^5}$ to $\mathbb{F}_{p^8}$ (classical `Cl128` with `18`-bit $\eta^{-3}$ slack; $\mathbb{F}_{p^7}$ without slack) or $\mathbb{F}_{p^9}$–$\mathbb{F}_{p^{10}}$ (with `18`-bit $\eta^{-3}$ slack for `≤ 2^{-204}` classical) + >= 300-bit Merkle hashes (true end-to-end `Pq100` QROM) and upgrading `SHRINCS` from `n = 16` (64-bit Grover) to `n = 24/32` (96–128-bit Grover) alongside unconditional MDS masking; plus Bitcoin L1 post-quantum script activation (`BIP-360 P2MR` + `SHRINCS` / covenants) if Stage-3 L1 emergency exits are eventually adopted.

---

## 8. Reproducing All Proofs, Benchmarks & Cross-Verification Locally

Run the single-command **5-gate reproducible audit** (Lean 4 **250/250** pure-Lean audited theorem build across 22 modules with compile-time `AxiomAudit` gate + auto-detected **15/15** `lean-vcv` VCV-io audit, native oracle, Rust `-D warnings` **73/73** release test + `--no-default-features` check / `17,500`-case Lean diff across `14` command families / `17,339`-trial fuzz / `23` audit + `10` red-team suite, `spec/test_vectors.json` export & independent pure-Python 3 cross-verifier across `6/6` sections with `36/36` negative tamper checks, isolated Stage-3 mobile Peak RSS check, and repository + Mermaid hygiene check):

```bash
./scripts/verify_all.sh
```

Or run each gate individually:

```bash
# 1. Verify all 250 audited pure Lean 4 theorems across 22 modules + native oracle (0 sorryAx, 0 Lean.ofReduceBool)
cd lean
lake build
lake build refinement_oracle
lake env lean -DwarningAsError=true ArkPrivacyLean/AxiomCheck.lean

# 1b. (Optional) Verify the 15 split VCV-io adaptive ROM declarations in lean-vcv/
cd ../lean-vcv
lake build BarkShieldVcv
lake env lean -DwarningAsError=true BarkShieldVcv/Audit.lean

# 2. Run ALL 73 Rust release tests (11 #![no_std] verified-core + 62 ark-shield-core incl. 23 audit regressions, 10 red-team, 17,500 Lean diff across 14 families, 500-user, 17,339 fuzz + chaos) + lean secp256k1-only build
cd ../rust/ark-shield-verified-core
RUSTFLAGS="-D warnings" cargo test --release
cd ../ark-shield-core
RUSTFLAGS="-D warnings" cargo test --locked --no-default-features --lib --release
RUSTFLAGS="-D warnings" cargo test --locked --release -- --test-threads=1 --nocapture

# 3. Run the independent zero-dependency pure-Python 3 cross-verifier on spec/test_vectors.json (6/6 sections + 36/36 negative tamper checks)
python3 ../../scripts/verify_vectors.py ../../spec/test_vectors.json

# 4. Measure isolated Stage-3 PQ prover Peak RSS (`log_w = 18`: 265–293 MiB)
/usr/bin/time -l cargo run --locked --release --example bench_pq_prover -- 1
/usr/bin/time -l cargo run --locked --release --example bench_pq_prover -- 2

# 5. Run the standalone Synthetic 500-user comparative simulator + HonestStressMetrics (0% & 1% Tor e2e)
RUSTFLAGS="-D warnings" cargo run --locked --release --example sim_500_users
```
