# Bark-Shield Integration Plan for Second's `bark` (`02ccef15`)

- **Target Codebase:** Second's `bark` workspace (`v0.9.3+`, HEAD `02ccef15` — post-`v0.9.3` `master`, including SNOT `cosignerd` v0.4.0, interactive `SubmitPaymentRequest.unblinded_mailbox_id`, and daemon recovery catchup)
- **Protocol Negotiation Baseline:** `MIN_PROTOCOL_VERSION = 4` (`PROTOCOL_VERSION_PPM_FEE_TOTAL`), `MAX_PROTOCOL_VERSION = 6` (`PROTOCOL_VERSION_SCRIPT_ARKOOR`) in `server-rpc/src/pver.rs` & `server-rpc/src/lib.rs`
- **Upstream Scope (`bark` PRs 1–4):** Strictly `secp256k1` (`libsecp256k1` / `secp256k1_musig` / `ark::musig` for Schnorr/MuSig2, plus a constant-time curve backend such as `k256` or `secp256k1-zkp` FFI for arbitrary-generator NUMS MSM in CMZ14/Bulletproofs; `ark-shield-core` supports `--no-default-features` for a lean `secp256k1`-only build). Optional Stage-2 (`NIST P-521`) and Stage-3 (`WHIR-STARK` + `SHRINCS`) post-quantum research tracks are excluded from PRs 1–4 and documented separately in [Appendix A](#appendix-a-optional-post-quantum-research-appendix-not-bundled-into-bark-prs-14).

---

## Executive Summary

Upstreaming end-to-end Lightning and Ark privacy into production `bark` does **not** require a flag day, a Bitcoin consensus soft fork, or breaking legacy wallets. Because `bark` already ships protocol-version negotiation (`pver`), SOCKS5h proxy plumbing, neutral 3-party `HtlcVtxoPolicy` / `ScriptArkoorGenesis`, extensible `VtxoDelivery`, and crash-resumable `WalletActionCheckpoint` persistence, Bark-Shield can land in **four incremental, backwards-compatible, strictly `secp256k1` pull requests** (with Blinded Rounds implementing a dedicated full-round blame restart rather than reusing stock `SigningVtxoTree::restart()`, and with disabling `m/350'/2'` / `RecoverVtxosByXpub` staged explicitly behind a new `GetRoundFilters` RPC and seed-encrypted snapshots):

| PR | Scope & Title (`secp256k1` Only) | Negotiated `pver` | Legacy `pver 4–6` Compat | Client Storage Migration (`SQLite` + `IndexedDB`) | Server Postgres Migration | Primary Privacy Leaks Closed |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **PR 1** | Client-Only Hygiene, Pragmatic Quarantine, Ephemeral Mailboxes & Tor Isolation *(staged private recovery follows with `GetRoundFilters` RPC + encrypted backup)* | `6` *(unchanged)* | 100% (zero server changes) | `m0046_vtxo_taint_and_ephemeral_mailbox.rs` (+ `indexed_db.rs`) | *None* *(until `GetRoundFilters` lands)* | All 3 pubkey-reuse paths (G1–G3), static `m/350'/1'` 33-byte `MailboxIdentifier` on interactive rounds & pre-blinding `board.rs:240-255` (plus `board.rs:222` recovery gate & `Wallet::flush_refresh_schedule*` at `refresh/mod.rs:310-359`), single-bucket `EphemeralMailbox::generate_in_bucket`, privacy-blind `InputScanner`, odd-sat single-output refreshes (cliff-free `plan_pr1_stock_refresh_outputs` + `plan_pr1_stock_refresh_outputs_with_fees`), Esplora & `captaind` stream correlation *(disabling `m/350'/2'` & `RecoverVtxosByXpub` staged behind `GetRoundFilters` + encrypted backup)* |
| **PR 2** | Blinded Anti-DoS & Issuer-Verified `CMZ14` KVAC Primitives (`secp256k1`, `BP51` / `AggBP51`, `GetRoundFilters` RPC) | `7` | 100% (additive `oneof` arm) | `m0047_blinded_antidos_creds.rs` (+ `indexed_db.rs`) | `V82__blinded_antidos_kvac.sql` | Linked `LightningReceiveAntiDos::InputVtxo`, IP-filtered UUID tokens, rogue Anti-DoS key-tagging; enables staged disabling of `m/350'/2'` & `RecoverVtxosByXpub` once paired with seed-encrypted backup |
| **PR 3** | Unlinkable **OAFE-First** Async Rounds (`OafeCoordinator`, `154 vB` `tx_round`) + Optional Interactive Flat-Connector Fallback (WabiSabi-Ark), Multi-Node Radix-4 `0 sat` P2A Tree & Full Blame Restart | `8` | 100% (parallel round path) | `m0048_blinded_round_state.rs` (+ `indexed_db.rs`; **no** nonce WAL!) | `V83__blinded_rounds.sql` | Linked `SubmitPayment` / `SubmitRoundParticipation`, per-user `unlock_hash` forfeit relinking, post-confirm shared-unlock deadlock, anonymous tree-DoS, false-blame & last-signer nonce cancellation, Ark server equivocation |
| **PR 4** | Private LN Bridge (`HtlcVtxoPolicy` + External LSP Swaps Today; Hardened 3-Leaf `PtlcVtxoPolicy` Future) | `9` | 100% (reuses `0x0c`; additive `0x0d` later) | `m0049_private_ln_bridge.rs` (+ `indexed_db.rs`) | `V84__private_ln_bridge.sql` | Plaintext `InitiateLightningPayment` / `FetchBolt12Invoice` *(note: `0x0c` still leaks 100% intra-Ark `payment_hash` matches until multi-hop LN PTLCs deploy)* |

**3-Tier Readiness Stratification (Matching `README.md`):**

| Readiness Tier | Scope & Included Components | Production Gaps, Open Trade-Offs & Honest Boundaries |
| :--- | :--- | :--- |
| **Tier 1 — Ready to Upstream Now (`bark` PR 1, Client-Only Hygiene)** | Fixes all 3 `bark` (`02ccef15`) pubkey-reuse paths (G1–G3: `pay.rs`, `arkoor.rs`, `receive.rs`), blocks static `m/350'/1'` `unblinded_mailbox_id` in interactive `SubmitPaymentRequest` / `fetch_finished_round` (`6b9cbb358`, MR `!2978`) and stages gating daemon `sync_pending_recovery` / `catchup_recovery_vtxos` (`ae68a6555`/`b4d3165ec`, MR `!2986`), wires Tor `IsolateSOCKSAuth` (`server-rpc/src/client.rs` + Esplora), adds 3-state quarantine + `SpendPolicy`, ships cliff-free `plan_pr1_stock_refresh_outputs` (19-entry `CANONICAL_DENOMS_SAT` + explicit `Quarantined` remainder conserving 100% of satoshis on stock `captaind` with zero KVAC, proved in `rust_pr1_stock_refresh_exact_conservation_and_bounds`, plus `plan_pr1_stock_refresh_outputs_with_fees`), and ephemeral stealth mailboxes with single-bucket grinding (`EphemeralMailbox::generate_in_bucket`, ~64 trials = `< 1 ms` for 6-bit buckets). | Zero server changes; disabling `m/350'/2'` (including daemon `catchup_recovery_vtxos`) & `RecoverVtxosByXpub` is staged behind PR 2's `GetRoundFilters` RPC + versioned crash-atomic seed-encrypted backup (`m/350'/99'/0'`). Static reusable `ark1p...` addresses stay linkable without BIP-352 Silent Payments / ECDH scanning, and greedy `1-2-5` quarantine temporarily freezes odd-sat LN change until refreshed. |
| **Tier 2 — Reference Protocol Prototype (`bark` PR 2–3, Requires CT Curve Backend & `bitcoind -regtest` Validation)** | PR 2 blinded Anti-DoS unified `HA-KVAC` (`HaKeyMode::Unlocked`, **8-eq `OAFE/HonestIssue/v2`**, **3-response** `HaShowDirect`, `GetRoundFilters` RPC) + `AggBP51` (`820 B` `m = 4`); PR 3 **OAFE-first** async rounds (`OafeCoordinator`, `154 vB` `tx_round`) + optional interactive Blinded Rounds (`RoundParams/v6` committing `ppm_per_1000_blocks`, `InputAttest/v4`, `Proposal/v4`, multi-level `Radix4VtxoTree` signing across ALL internal nodes `nodes[0..]` with witnesses attached to every `signed_nodes[k]`, `vsize <= 1,000 vB` per node & `tx_round.vsize() <= 10,000 vB`, DFS-verified via `verify_proposal_and_signed_tree`, strict `SigningTree -> TreeSigned -> Finalized` + `RoundPhase::Aborted` on `BlameAbort`, stateful ASP-last nonces + `NonceCancellationRetry`, Bitcoin Core v29+ PR #30239 ephemeral-dust-compliant `fee == 0 sat` forfeits with `0 sat` P2A). | `bark`'s `bitcoin::secp256k1` / `ark::musig` does **NOT** expose constant-time arbitrary-generator MSM over NUMS generators (`H`, `H_nf`, `BpGens[256]`) — production PR 2–3 require a constant-time curve backend (`k256` or `secp256k1-zkp` FFI) plus live `bitcoind -regtest` `submitpackage` validation. `ark-shield-core` needs `wasm32` feature work before browser use (`#![no_std]`/`wasm32`-clean policy lives in `ark-shield-verified-core`). Open Ark trade-offs: interactive `32–64` user cohorts (`N = 500` drops to `0.66%` single-try / `2.06%` 3-try at `1%` dropout; `AutoRefreshStrategy::Delegated` remains non-private offline fallback; integrated `[H1]` `HA-KVAC` OAFE in [`OAFE.md`](OAFE.md) provides constant `154 vB` `tx_round` and `100%` async holdout completion), 3 sequential Sybils exhausting `MAX_BLAME_ROUNDS = 2` + 1-abort fake-timeout denom diffing; **flat-connector L1 footprint** (`1 + N` P2TR outputs on `tx_round` add `43 * N` vB/round on L1, e.g., `~2,752 vB` at `N = 64`, ~7× stock `bark`, hitting `10 kvB` at ~230 inputs, requiring server connector capital and subject to BIP-431 1P1C rules while `tx_round` is unconfirmed); round-rotated `kvac_value_sk` burns unredeemed `< 500 sat` remainders (`unredeemed_dust_burn_sat`), fresh `RefreshFees` price out single-input `< 656 sat` quarantined change; and `GetRoundFilters` recovers **round VTXOs only** (off-round `arkoor` & LN VTXOs require seed-encrypted snapshots). |
| **Tier 3 — Future Upgrades & Optional Research (`bark` PR 4 PTLC `0x0d` & PQ Research Appendix)** | Immediate mainnet external-LSP swaps on neutral `HtlcVtxoPolicy (0x0c)` plus future 3-leaf `PtlcVtxoPolicy (0x0d)` (Leaf 1 `40 B` `CLTV(expiry_height)` ONLY with zero `CSV`, Leaf 2 `45 B`, Leaf 3 `38 B` `CSV(claim_exit_delta)` + `0 sat` P2A + `build_leaf3_tapscript_witness`, exact 3-regime timelock partition `ptlc_three_regime_timelock_partition` + `ptlc_gateway_ln_cltv_margin_safe` / `gateway_safe_ln_cltv_max`, opt-in split 3-party 3-of-3 keypath adaptor with `complete_3of3_keypath_adaptor_claim` sighash recomputation, `>= 330 sat` guard, and `PtlcRefundGuard`); optional Stage-2 `NIST P-521` and Stage-3 `WHIR-STARK` + height-11 `SHRINCS` (`Node/v3`, `FORS/Node/v3`) appendix ([Appendix A](#appendix-a-optional-post-quantum-research-appendix-not-bundled-into-bark-prs-14)). | Mainnet `0x0c` retains **100% intra-Ark `payment_hash` correlation** (`48.8%` direct LN→HTLC-VTXO hash linking at 20% colluding routers) and external-LSP swap RPCs/RGS are not yet in `bark_server.proto`. Future `0x0d` awaits multi-hop LN PTLCs; MuSig2 adaptor `T`-binding (`BarkShield/MuSig2Adaptor/noncecoef/v1`) requires patching `secp256k1-zkp` or serializing adaptor sessions (`ℓ = 1` per key); opt-in 3-of-3 pre-signed claims carry an honest Gateway-disappearance liveness caveat under `PtlcRefundGuard`. Stage-3 `WHIR-STARK` over $\mathbb{F}_{p^5}$ + 256-bit SHA-256 achieves 100-bit joint-Grover QROM on **STIR query+PoW rounds only** — end-to-end QROM is bounded by ~76-bit Grover (`< 2^{77}`) on 0-PoW $\mathbb{F}_{p^5}$ sumchecks (~68.5-bit / `> 2^{-69}` CMS19 over true `totalFieldNum = 270,809`, zero Round-0 OODs; `< 2^{-136}` classical upper bound), Round-0+Round-1+$\eta^{-3}$ BCIKS20 proximity (`domainBciks130_impossible_f5/f6`, $\mathbb{F}_{p^7}$ unconditional without slack / borderline `≈ 2^{-128.9}` with `slackBits = 18` vs. $\mathbb{F}_{p^8}$ `< 2^{-158}`, $\mathbb{F}_{p^9}$ for bare `2^70` `Pq100` vs. $\mathbb{F}_{p^{10}}$ with `18`-bit $\eta^{-3}$ slack for `≤ 2^{-204}` classical), and 85.3-bit BHT 256-bit Merkle; **both** stateful `n = 16` WOTS+C and 1-time FORS in `SHRINCS` are 128-bit classical / 64-bit Grover PQ; L1 PQ exits require Bitcoin consensus changes. |

**Production Cryptography, Crate Feature Gating & Nonce Boundary for `bark`:**
1. **Mandatory Constant-Time Curve Backends & `libsecp256k1` API Gap (Reference Crate Is Variable-Time):** `rust/ark-shield-core` is a zero-dependency pure-Rust **variable-time reference specification crate** — its pure-Rust `BigUint`/field/Jacobian arithmetic in `secp_group.rs`, `p521_group.rs`, and `bulletproof.rs` is **NOT constant-time** (though secret keys, nonces, and credentials implement `Drop` zeroization). In production `bark` PRs 1–4:
   - All BIP-340 Schnorr signing and BIP-327 MuSig2 tree/forfeit/adaptor signing delegate directly to `bark`'s existing audited `libsecp256k1` / `secp256k1_musig` (`ark::musig`) C bindings.
   - **Critical `libsecp256k1` API Gap:** `bark`'s `bitcoin::secp256k1` / `ark::musig` does **NOT** expose constant-time arbitrary-generator multi-scalar multiplication (MSM) over NUMS generators (`H`, `H_nf`, `BpGens[256]`) required by CMZ14 KVAC and 51-bit Bulletproofs. Production PR 2 and PR 3 therefore require a constant-time curve backend such as **`k256`** or **`secp256k1-zkp` FFI** (not just `ark::musig`).
2. **Cargo Feature Gating (`--no-default-features`) & `wasm32` / `#![no_std]` Split:** `ark-shield-core/Cargo.toml` gates all optional components via `[features]` (`default = ["p521", "pq-research", "simulator", "file-wal"]`). Compiling with `--no-default-features` yields a lean **`secp256k1`-only** build (**`20/20`** tests: `12` lib + `8` OAFE, `0` warnings) truly excluding `P-521`, `WHIR-STARK`, `SHRINCS` (`ShrincsHashSigner` / `PersistentShrincsWal`), `simulator`, and `FileWal`. Meanwhile `#![no_std]` / `wasm32`-clean deterministic policy lives in `ark-shield-verified-core` (which `ark-shield-core` actively delegates to as its single source of truth); `ark-shield-core` itself still requires `wasm32` feature work (RNG/time/collections gating) before direct browser `wasm-web` compilation.
3. **MuSig2 Adaptor `T`-Binding Interop:** `ark-shield-core` binds the adaptor point `T` into the MuSig2 nonce coefficient hash via `BarkShield/MuSig2Adaptor/noncecoef/v1` to block multi-session ROS forgery. Because `secp256k1-zkp`'s standard `MuSig/noncecoef` does not bind `T`, production `bark` deploying MuSig2 adaptors must either add this tagged `T`-binding or strictly serialize adaptor sessions (`ℓ = 1` per signing key).
4. **Keep `RoundSecretNonces` Strictly RAM-Only (Hedged Nonces):** Production `bark` does **not** need a SQLite `bark_nonce_wal` table for ephemeral `secp256k1` round nonces. Keeping `RoundSecretNonces` strictly in volatile RAM with BIP-327 key-hedged nonce generation (`MuSig2SecNonce::generate_hedged` / `secp256k1_musig`) ensures that a mobile app crash or power loss simply discards the unspent secret nonce pair; the wallet resumes by joining a later round with fresh OS-CSPRNG nonces, avoiding flash write amplification and eliminating any on-disk secret-nonce exposure. (The `PersistentNonceWal` wrapper in `ark-shield-core` is provided only for custom signers that intentionally persist in-flight signing sessions across process restarts.)
5. **Workspace Dependency Alignment:** Second's `bark` (`02ccef15`, `Cargo.toml`) pins `bitcoin = "0.32.7"`, `lightning = "0.2.0"`, `hyper-socks2 = "0.9.1"`, `subtle = "2.6.1"`, `snot-protocol = "0.4.0"`, `snot-cosignerd-client = "0.4.0"`, and `snot-registry-client = "0.4.0"`. `ark-shield-core` targets `bitcoin 0.32` with zero external elliptic-curve or zkSNARK crate dependencies.

---

## 1. Executive Integration Overview & Why Incremental Adoption Works

A source-level review of Second's `bark` (`02ccef15`) confirms that **six foundational architectural seams** already exist in production `bark`, making every Bark-Shield layer a clean, localized extension rather than a structural rewrite:

1. **First-Class Protocol-Version Negotiation (`server-rpc/src/pver.rs:1-45`, `server-rpc/src/lib.rs:133-138`):**
   - `HandshakeResponse` (`server-rpc/protos/bark_server.proto:109-114`) advertises `[min_protocol_version, max_protocol_version]`. Currently `MIN_PROTOCOL_VERSION = 4` (`PROTOCOL_VERSION_PPM_FEE_TOTAL`) and `MAX_PROTOCOL_VERSION = 6` (`PROTOCOL_VERSION_SCRIPT_ARKOOR`).
   - Every RPC attaches the `pver` gRPC metadata header (`PROTOCOL_VERSION_HEADER = "pver"`), checked per-handler via `req.pver()?`. Bumping `MAX_PROTOCOL_VERSION` sequentially (`6 -> 7 -> 8 -> 9`) while holding `MIN_PROTOCOL_VERSION = 4` enables rolling upgrades for both the Ark server (`captaind`) and `bark-wallet` clients.

2. **Existing `socks5h://` Proxy Support (`bark/src/config.rs:391`, `server-rpc/src/client.rs:99-120`, `bitcoin-ext/src/rpc/socks5_transport.rs:56-61`):**
   - `Config::socks5_proxy` (`#[cfg(feature = "socks5-proxy")]`) routes non-localhost gRPC traffic through `hyper_socks2::SocksConnector` in `transport::connect_with_proxy` (`server-rpc/src/client.rs:99-120`), preventing DNS leaks and supporting `.onion` endpoints. In `v0.9.3+`, `bitcoin-ext/src/rpc/socks5_transport.rs:56-61` explicitly installs `rustls::crypto::ring::default_provider()` (`0071a58a6`, paired with `server-rpc` `7c396f045`).
   - **Code-level findings closed in PR 1:**
     - Although `server-rpc/src/client.rs:108` comments *"Only host and port, as the URL may carry credentials"*, line `120` still hardcodes `auth: None`. Wiring proxy URI `user:pass` credentials into `Some(hyper_socks2::Auth::UserPass { username, password })` enables Tor `IsolateSOCKSAuth` stream isolation in ~20 lines of code.
     - `Config::esplora_address` (`bark/src/config.rs:251`) HTTP queries must also route through isolated per-session SOCKS5h credentials so blockchain/scriptPubKey lookups never leak IP identity or share a Tor circuit with `captaind`.

3. **Neutral 3-Party `HtlcVtxoPolicy` + Generic `ScriptArkoorGenesis` (`lib/src/vtxo/policy/mod.rs:881-971`, `lib/src/vtxo/genesis.rs:457-615`, `lib/src/vtxo/mod.rs:1062`):**
   - Commit `a706c9c` (`htlc-vtxos`) ships `VtxoPolicy::Htlc(HtlcVtxoPolicy)` (`VTXO_POLICY_HTLC = 0x0c`), where the Ark server acts strictly as a **neutral 3rd-party cosigner** between `claim_pubkey` (claimer) and `refund_pubkey` (payer), together with `ScriptArkoorGenesis` (`genesis.rs:457-615`).
   - Immediate mainnet PR 4 builds directly on this existing neutral `HtlcVtxoPolicy` (`0x0c`) for external LSP swaps, while the hardened non-custodial 3-leaf `PtlcVtxoPolicy` (`0x0d`) fits cleanly as a future upgrade once mainstream Lightning supports multi-hop PTLCs.

4. **Forward-Compatible `VtxoDelivery` (`lib/src/address.rs:55-125`):**
   - `VtxoDelivery` is annotated `#[non_exhaustive]` with an `Unknown { delivery_type: u8, data: Vec<u8> }` fallback and a 1-byte type discriminator (`DELIVERY_BUILTIN = 0x00`, `DELIVERY_MAILBOX = 0x01`).
   - Ephemeral stealth mailbox + adaptive prefix wakeup bucket delivery (`DELIVERY_EPHEMERAL_WAKEUP = 0x02`) encodes inside standard `ark1p...` policy addresses without breaking address parsing on older clients.

5. **Crash-Resumable `WalletActionCheckpoint` (`bark/src/actions/mod.rs:50-64`) & Blame-Restart Boundary (Why Stock `SigningVtxoTree::restart()` Does NOT Plug Into Blinded Rounds):**
   - Client-side, `WalletActionCheckpoint` (`bark/src/actions/mod.rs:50-64`) persists multi-step wallet state machines across native SQLite and browser `IndexedDB` (`bark/src/persist/adaptor/indexed_db.rs`), providing the exact persistence boundary for Blinded Round receipts, credentials, and private LN swap state (while `RoundSecretNonces` stays strictly RAM-only).
   - **Important Correction on `SigningVtxoTree::restart()`:** Stock `bark`'s `SigningVtxoTree::restart()` (`server/src/round/mod.rs:1330`) strips stalled cosigners from `allowed_inputs` while reusing the same round's payment state. **That does NOT plug directly into Blinded Rounds:** because Phase-2 anonymous outputs are unlinkable to Phase-1 inputs, excluding a blamed Phase-1 input forces a **full Blinded Round blame restart (`WsArkCoordinator::restart_blame_round`)** that wipes all Phase-2 outputs/receipts, rotates `kvac_value_sk`, checks `surviving_inputs >= min_anon_set`, mandates fresh `output_pubkey`s, and re-runs Phases 1–3 from scratch (see PR 3 §4 below).

6. **SNOT External Global Cosigners (`cosignerd` v0.4.0, MRs `!2943`/`!2944`, open `!2946`):**
   - `v0.9.3+` adds `snot-protocol = "0.4.0"`, `snot-cosignerd-client = "0.4.0"`, and `snot-registry-client = "0.4.0"`, exposing `InternalNodeCosignData` / `internal_node_cosign_data()` (`lib/src/tree/signed.rs:530, 636`), `server/src/cosigners.rs`, `server/src/round/cosigners.rs`, and `server/captaind.default.toml:453-472` (`[cosigners]`, with `nb_round_nonces = 8` capped at `<= 12` by `1c919f23f` and extra client nonces accepted in `80b1f39eb`).
   - During round setup (`server/src/round/mod.rs:897, 1084, 1981`), `captaind` appends each external cosigner's ephemeral `session_pubkey` into `vtxos_spec.global_cosign_pubkeys`, so every internal node aggregates `input_cosigner_pks ∪ global_cosign_pubkeys ∪ {server_pk}` and `cosigners::start_cosigning` collects external signatures across all internal nodes.
   - `ark-shield-core::ws_ark` provides `aggregate_tree_cosigners_with_global` and `verify_global_cosigners_present` so Bark-Shield Phase-3 trees compose directly with SNOT `cosignerd` global cosigners (rejecting identity, duplicate, and opposite-parity negated keys across all three roles). If an external cosigner fails (`server/src/round/mod.rs:1325, 2036` `cosigner_failed()`), Blinded Rounds must still run full `restart_blame_round` rather than silently reusing Phase-2 outputs across a changed cosigner set.

---

## 2. Current Privacy Gaps in Second's `bark` (`02ccef15`) (Verified File & Line Audit)

Every leak below was audited directly against Second's `bark` (`02ccef15`) (`bark-wallet`, `ark-lib`, `bark-server`, `bark-server-rpc`):

| Gap ID | Privacy Vulnerability | Exact `bark` (`02ccef15`) File & Line(s) | Mechanism of Leakage | Closed By | Lean 4 / Rust Guarantee |
| :--- | :--- | :--- | :--- | :---: | :--- |
| **G1** | **Pubkey-Reuse #1: LN Send HTLC + Change Key Reuse** | `bark/src/actions/lightning/pay.rs:79, 437-451, 566-577` | `send.htlc_key` is reused for both `ServerHtlcSendVtxoPolicy` (`:566`) and every change output `VtxoPolicy::new_pubkey(send.htlc_key)` across all `change_pieces` (`:577`), linking post-payment change VTXOs to the LN payment. *(Note: `!3017` deprecated `LightningSend::movement_id` in favor of `recorded_movement_id()` at `:132`.)* | **PR 1** | `quarantine_severs_wallet_linkage`, `BarkWalletPrivacyGuard::plan_ln_send_split_keys` |
| **G2** | **Pubkey-Reuse #2: Multi-Piece Arkoor & HTLC Split Change Reuse** | `bark/src/arkoor.rs:51-60, 255-262`; `bark/src/actions/arkoor_send.rs:42-46, 243-272`; `bark/src/actions/htlc/send.rs:62, 349, 389-391` | When `change > pay` and `change_vtxo_split_factor > 1`, `split_change_amount` (`arkoor.rs:51-60`) splits change into multiple VTXOs, but `arkoor.rs:255-262` assigns the identical `change_policy` (`change_pubkey`) from one `change_key_index` to every sibling change piece. | **PR 1** | `BarkWalletPrivacyGuard::plan_arkoor_split_keys` (`m0046` + multi-index checkpoint) |
| **G3** | **Pubkey-Reuse #3: LN Receive HTLC-Recv + Claim Output Reuse** | `bark/src/actions/lightning/receive.rs:92, 727-728` | `LightningReceive::key_index` backs both the `ServerHtlcRecv` VTXO and the local claimed `VtxoPolicy::new_pubkey(claim_key)` (`:727-728`), tying claimed spendable balance directly to the inbound LN invoice pubkey. | **PR 1** | `BarkWalletPrivacyGuard::plan_ln_receive_claim_key` + `Quarantined` taint tag |
| **G4** | **Static `m/350'/1'` Mailbox (incl. Interactive Rounds & `RegisterBoard`), `m/350'/2'` Daemon Recovery Catchup & `RecoverVtxosByXpub` (`m/350'/0'`)** | `bark/src/lib.rs:800, 805`; `bark/src/round/mod.rs:1116, 1151, 1648-1655, 2268`; `bark/src/actions/board.rs:230-260`; `bark/src/refresh/mod.rs:310-359`; `server-rpc/protos/bark_server.proto:636`; `bark/src/daemon/mod.rs:502, 512`; `bark/src/actions/recovery.rs:265-284` | `to_mailbox_keypair()` (`m/350'/1'`) is sent on interactive `SubmitPaymentRequest.unblinded_mailbox_id = 5` (`6b9cbb358`, MR `!2978`), `fetch_finished_round` (`round/mod.rs:1648-1655`), **`RegisterBoard` (`board.rs:240-255`)**, and delegated rounds (`:2268`), while `Wallet::flush_refresh_schedule*` (`refresh/mod.rs:310-359`) automatically schedules non-private delegated consolidations. Meanwhile `bark/src/daemon/mod.rs:502, 512` (`ae68a6555`/`b4d3165ec`, MR `!2986`) automatically runs `sync_pending_recovery()` and `catchup_recovery_vtxos()`, retrying `post_recovery_vtxo_ids` uploads to `m/350'/2'`. `RecoverVtxosByXpub` (`recovery.rs:284`) uploads `m/350'/0'`. | **PR 1** *(mailbox + board + refresh manager + interactive guard)* + **PR 2** *(recovery RPC, daemon gate + encrypted backup)* | `wakeup_adaptive_6bit_concrete`, `shield_mode_forbids_static_interactive_mailbox_id`, `shield_mode_forbids_static_board_mailbox_id`, `shield_mode_forbids_auto_delegated_refresh`, `shield_mode_forbids_recovery_mailbox_upload`, `shield_mode_forbids_daemon_recovery_catchup` |
| **G5** | **Privacy-Blind `InputScanner` & Single-Output `build_refresh_participation`** | `bark/src/vtxo/selection/inputs.rs:43-336`; `bark/src/lib.rs:2525-2614` (`VtxoRequest` `:2606`) | `InputScanner::new` (`:234-251`) sorts strictly by `(expiry_height, Reverse(exit_depth))` with zero taint awareness, co-spending boarded `PreMix` VTXOs alongside LN change and inbound claims. `inner_build_refresh_participation` (`:2525-2614`) merges all refreshed inputs into ONE odd-sat `VtxoRequest` (`:2606`), exposing amount fingerprints. | **PR 1** | `quarantine_severs_wallet_linkage`, `quarantine_never_links_two_ln_sessions`, `SpendPolicy`, cliff-free `plan_pr1_stock_refresh_outputs` (`rust_pr1_stock_refresh_exact_conservation_and_bounds`) + `plan_pr1_stock_refresh_outputs_with_fees`, 19-entry `CANONICAL_DENOMS_SAT` |
| **G6** | **Linked Round Submission & Per-User `unlock_hash` Forfeit-Relinking Trap** | `server/src/rpcserver/ark.rs:822, 938`; `server/schema.sql:1420-1488`; `server/src/round/forfeit.rs:1-312` | `SubmitPayment` (`:822`) and `SubmitRoundParticipation` (`:938`) bind inputs, outputs, and `unblinded_mailbox_id` under one `participation_id` in `round_participation` / `round_part_input` / `round_part_output`. Worse, `forfeit.rs:43-311` binds each user's forfeits to a per-user `unlock_hash` (and naively sharing one post-confirm unlock hits a 1-of-N deadlock — see §2.1). | **PR 3** | `hark_per_user_unlock_leaks_permutation`, `post_confirm_shared_unlock_deadlock`, `connector_forfeit_pre_broadcast_safe`, `blame_attribution_complete`, `equivocation_fraud_proof_sound` |
| **G7** | **Linked Inbound LN Anti-DoS Verification** | `server/src/ln/mod.rs:962-1019`; `server-rpc/protos/bark_server.proto:482-493` | `verify_ln_receive_anti_dos` forces claimers to either sign `payment_hash \|\| vtxo_id` with an existing spendable VTXO (`InputVtxo`, `:971-982` — linking inbound LN to an existing VTXO graph) or redeem a server-tracked `SingleUseBoard` UUID token filtered by `client_address` IP (`Token`, `:983-1012`). | **PR 2** | `kvac_show_exact_iff`, 3-response `ha_kvac_unlocked_antidos_shvzk`, `honest_issue_nizk_binds_issuer_keys`, `honest_issue_cheating_soundness_bound`, `nullifier_prevents_double_spend` |
| **G8** | **Server-Routed Plaintext LN, BOLT 12 Proxy & Intra-Ark `payment_hash` Correlation** | `server/src/rpcserver/ark.rs:545-582, 613-636`; `server/src/ln/node_manager.rs:277-431` | `InitiateLightningPayment` hands raw BOLT11/BOLT12 invoices, `payment_hash`, `htlc_vtxo_ids`, `mailbox_id`, and `user_agent` to `start_payment` (`node_manager.rs:277-431`). Line `:303` queries `get_htlc_subscription_by_payment_hash(payment_hash)` and short-circuits intra-Ark payments (`:368-405`). Even with external LSPs on `HtlcVtxoPolicy (0x0c)`, `captaind` still sees matching `payment_hash`es on Alice's outbound `0x0c` and Bob's inbound `ServerHtlcRecv` (**100% intra-Ark link** on mainnet today). `FetchBolt12Invoice` (`ark.rs:613-636`) proxies plaintext merchant `Offer` + `amount_sat`. | **PR 4** *(invoice privacy today; intra-Ark & global hash link closed only by future LN PTLCs)* | External LSP `HtlcVtxoPolicy` (`0x0c`) removes plaintext invoices today; hardened 3-leaf `PtlcVtxoPolicy` (`0x0d`) future (`ptlc_three_regime_timelock_partition`, `ptlc_gateway_ln_cltv_margin_safe`, `ptlc_3of3_presigned_keypath_adaptor_complete_verifies`, `musig2_2nonce_adaptor_complete_verifies`, `hop_blind_exact_surjective`) |

### 2.1 Deep Dive: The `hArk` Post-Confirmation Shared-Unlock Deadlock vs. Pre-Broadcast Flat Connector Forfeits

An adversarial protocol review of `server/src/round/forfeit.rs:1-312` uncovered a **two-horned impossibility** for post-confirmation hash-locked (`hArk`) blinded rounds:

1. **Horn 1 — Per-User `unlock_hash` Relinks Every Output (`hark_per_user_unlock_leaks_permutation`):**
   - In stock `bark`, `generate_forfeit_nonces` (`forfeit.rs:43-135`) and `register_vtxo_forfeit` (`:137-311`) bind each user's Phase-1 inputs and Phase-2 outputs through a distinct `(unlock_hash, unlock_preimage)` row in `round_participation`. Even if outputs were registered anonymously over Tor, unlocking leaves with per-user hashes **100% recovers the input-to-output permutation** — both in the Ark server's database and on Bitcoin L1 during an emergency exit — and gives a malicious Ark server a selective-release timing oracle.
2. **Horn 2 — Post-Confirmation Shared `round_unlock_preimage` Hits the 1-of-N Hostage / Theft Deadlock (`post_confirm_shared_unlock_deadlock`):**
   - Replacing per-user hashes with ONE round-wide `round_unlock_hash` makes the observed unlock transcript permutation-invariant (`hark_simultaneous_unlock_zero_leak`). **However**, if `funding_tx` is **already confirmed on Bitcoin L1** with $N \ge 2$ inputs sharing one `round_unlock_preimage`, and even **one** participant withholds their forfeit (whether maliciously or because their phone died offline), the Ark server faces an unresolvable deadlock (machine-checked in `SessionSafety.lean::post_confirm_shared_unlock_deadlock`):
     - **Withhold `round_unlock_preimage`:** All $N - 1$ honest users who already forfeited their old VTXOs cannot spend or emergency-exit their newly confirmed VTXOs (`honestHostage`).
     - **Release `round_unlock_preimage`:** The 1 holdout claims their new confirmed VTXO *without* forfeiting their old VTXO, stealing directly from the Ark server (`serverTheft`).
     - Adding a post-confirm timeout refund on `HarkLeaf` re-introduces a per-user refund key or requires re-linking inputs to outputs!

**Architectural Resolution in PR 3 (`InteractiveConnectorForfeitGate`, Lean `connector_forfeit_pre_broadcast_safe`):**
- **Blinded Rounds (WabiSabi-Ark) are strictly interactive.** Following strict 2-step `SigningTree -> TreeSigned -> Finalized` ordering (and transitioning to `RoundPhase::Aborted` on any `BlameAbort`), the Ark server signs ALL internal nodes `nodes[0..]` of the bottom-up `Radix4VtxoTree` and delivers the complete verified signed VTXO tree (`SignedVtxoTree`, DFS-verified via `verify_proposal_and_signed_tree`) first, and every Phase-1 input then submits and cryptographically verifies its Bitcoin Core v29+ PR #30239 ephemeral-dust-compliant forfeit (`fee == 0 sat`, `output[0] = vtxo_amount_sat + 330`, `output[1] = 0 sat` BIP-433 P2A ephemeral anchor, CPFP-bumped via 1P1C) anchored to its flat P2TR connector output on `funding_tx` (`tx_round` emits flat `1 + N` P2TR outputs — `1` VTXO tree root + `N` `330 sat` P2TR connectors) **before** `funding_tx` is broadcast to Bitcoin L1.
- If **any** participant (even 1 out of $N$) stalls or submits a forged forfeit, `InteractiveConnectorForfeitGate::finalize_pre_broadcast` triggers `PreBroadcastBlameAbort`, attributing the exact holdout `vtxo_id` and withholding `funding_tx` — resulting in **zero hostage deadlock** and **zero Ark server theft** (`connector_forfeit_pre_broadcast_safe`).
- When all $N$ inputs submit valid pre-broadcast forfeits, `funding_tx` is broadcast with its shared batch funding commitment: every Phase-2 output unlocks atomically upon confirmation with exact $S_N$ output-permutation invariance (and `connectorUnlockViewIndexed_nonuniform_leaks` confirms that uniform cohort unlock heights are necessary to preserve this invariance).
- **Offline Expiry Safety Fallback:** Stock `bark`'s non-interactive `AutoRefreshStrategy::Delegated` remains untouched as the explicit **non-private offline expiry fallback** so mobile wallets that remain offline near VTXO expiry never lose funds; privacy-seeking refreshes run interactively in the foreground (or during scheduled active wake windows).

---

## 3. Detailed 4-PR Upstreaming Roadmap (Strictly `secp256k1`)

Each PR is independently reviewable, CI-testable against Second's `bark` (`02ccef15`) `testing/` integration harness, guarded by feature flags / `pver` negotiation, and safely revertible.

---

### PR 1: Client-Only Privacy Hygiene, Pragmatic Quarantine, Ephemeral Mailboxes & Tor Isolation (`pver = 6`)

- **Protocol Version:** `pver = 6` (unchanged — **zero changes to `captaind` or wire protocols**). Disabling `m/350'/2'` (`post_recovery_vtxo_ids`) and `RecoverVtxosByXpub` (`m/350'/0'`) is explicitly **staged** behind adding `GetRoundFilters(from_round, to_round)` in PR 2 (`pver = 7`) and shipping a versioned, crash-atomic seed-encrypted backup (`m/350'/99'/0'`) so PR 1 never introduces device-loss recovery regressions with zero server changes.
- **Target Crates:** `bark-wallet` (`bark/`), `bark-server-rpc` (`server-rpc/`), `bark-cli` (`bark-cli/`), `ark-shield-verified-core` (`#![no_std]`/`wasm32`-clean policy crate) & `ark-shield-core` (`--no-default-features` `secp256k1`-only build; note `ark-shield-core` requires `wasm32` feature work before browser use).
- **Feature Flags & Config:**
  - `bark/Cargo.toml`: `shield = ["dep:ark-shield-verified-core", "dep:ark-shield-core"]` (`ark-shield-core` compiled with `default-features = false` in native builds; browser `wasm-web` consumes `#![no_std]` `ark-shield-verified-core` immediately and requires `wasm32` feature gating on `ark-shield-core` before full PR 2/3 browser use).
  - `bark/src/config.rs`: `pub shield_mode: bool` (`--shield-mode`, default `false` in PR 1 canary, promoted to opt-in default after PR 3 regtest sign-off) and `pub spend_policy: SpendPolicy` (default `SpendPolicy::StrictSingleClean`).

#### Exact File Changes
1. **Fix All 3 Pubkey-Reuse Leaks (Backwards-Compatible Checkpoint Serde):**
   - `bark/src/actions/lightning/pay.rs:79, 437-451, 566-577`: Add `#[serde(default)] pub change_keys: Vec<PublicKey>` to `LightningSend`. Derive one fresh keypair per change piece via `wallet.derive_store_next_keypair()`, enforcing `BarkWalletPrivacyGuard::plan_ln_send_split_keys` (`change_pk != send.htlc_key` and pairwise distinct). Legacy persisted checkpoints with empty `change_keys` fall back cleanly to `send.htlc_key` during in-flight replay. *(Note: `!3017` deprecated `LightningSend::movement_id` in favor of `recorded_movement_id()` at `:132`.)*
   - `bark/src/arkoor.rs:51-60, 255-262`, `bark/src/actions/arkoor_send.rs:42-46, 243-272`, `bark/src/actions/htlc/send.rs:62, 349, 389-391`: Add `#[serde(default)] pub change_key_indices: Vec<u32>` alongside `change_key_index: u32` on `ArkoorSend` and `HtlcSend`. Update `create_checkpointed_arkoor_with_vtxos` to take `&[PublicKey]` validated by `plan_arkoor_split_keys` (one unique key per sibling change piece), falling back to `[change_pubkey]` for pre-PR1 checkpoints.
   - `bark/src/actions/lightning/receive.rs:92, 727-728`: Add `#[serde(default)] pub claim_output_key_index: Option<u32>` on `LightningReceive`. Pre-derive a second key at invoice creation validated by `plan_ln_receive_claim_key` so local claim outputs (`:727-728`) never reuse the `ServerHtlcRecv` `recv.key_index`.
   - `bark/src/round/mod.rs:1116, 1151, 1648-1655`: Enforce `BarkWalletPrivacyGuard::shield_mode_forbids_static_interactive_mailbox_id` so interactive `SubmitPaymentRequest` (field 5, `6b9cbb358` / MR `!2978`) and `fetch_finished_round` omit `unblinded_mailbox_id` or supply a single-use ephemeral mailbox keypair instead of `wallet.mailbox_identifier()`. *(Note intersecting open upstream MR `!3005`, renaming `RefreshRequest::Interactive` -> `RefreshRequest::SelfSigned` to align with `AutoRefreshStrategy::SelfSigned`.)*
   - `bark/src/actions/board.rs:230-260`: In `register`, replace `wallet.mailbox_identifier()` with a fresh throwaway ephemeral keypair per board registration when `wallet.is_shield_mode()` is true (`BarkWalletPrivacyGuard::shield_mode_forbids_static_board_mailbox_id`).
   - `bark/src/refresh/mod.rs:310-359`: In `Wallet::flush_refresh_schedule`, `flush_refresh_schedule_if_due`, and `flush_refresh_schedule_and_maintain_if_due`, gate automatic background delegated consolidation behind `!self.is_shield_mode()` (`BarkWalletPrivacyGuard::shield_mode_forbids_auto_delegated_refresh`), preserving explicit offline expiry fallback only when opted in.
   - **Operational Daemon Topology (`watchmand`):** In `bark v0.9.3+` (`02ccef15`), board finalization and frontier watching run in a separate **`watchmand`** daemon using a separate `data_dir` (e.g., `./bark-server-watchmand`), a copy of `MNEMONIC_FILE`, and the shared Postgres DB. Local regtest integration harnesses and production deployments running Shield rounds must start `watchmand` alongside `captaind` so boards confirm and become spendable before Phase-1 input registration.
   - **PR 3 Intra-Ark `bshield1:` Stealth Outputs & Arbitrary-Amount Policy:** Direct Ark-to-Ark payments in PR 3 use reusable `bshield1:<scan_pk>:<spend_pk>` ECDH stealth addresses (carrying a `33 B` ephemeral key hint per leaf in round metadata), closing intra-Ark `HtlcVtxoPolicy (0x0c)` correlation on mainnet today with zero soft forks. Arbitrary sends `>= 330 sat` (`plan_arbitrary_blinded_send`) isolate odd leaves in `Quarantined` and surface the mod-500 complementary-residue correlation law (`(r_recip + r_change) ≡ 0 mod 500`), offering `Phase2UnredeemedBurn` (drops `< 500 sat` change residue inside Phase 2 rather than burning publicly in Phase 1) or canonical `500`-sat rounding to eliminate sender odd leaves.

2. **3-State `VtxoTaint` Quarantine & Pragmatic `SpendPolicy` (`wallet_policy.rs`, `inputs.rs`):**
   - `bark/src/vtxo/selection/inputs.rs:43-336`: Extend `InputSelection<F>` with `allowed_taints`, `max_quarantined_inputs`, and `spend_policy: SpendPolicy`:
     - **`SpendPolicy::StrictSingleClean` (Default):** Selects at most **one** smallest `Clean` VTXO `>= required_sat` for outbound LN / `arkoor` sends. Refuses `PreMix` and `Quarantined` VTXOs (`quarantine_severs_wallet_linkage`).
     - **`SpendPolicy::AllowMultiClean`:** Prevents UX deadlock when no single `Clean` VTXO covers an invoice by combining largest-first `Clean` VTXOs while **still strictly excluding** `PreMix` and `Quarantined` VTXOs.
     - **`SpendPolicy::ExplicitUrgentOverride`:** Available only when the user explicitly confirms the linkability trade-off in UI/CLI; prefers `Clean` first, then `PreMix`, then `Quarantined`.
   - Inbound LN claims and outbound LN change VTXOs are written with `taint = 'quarantined'`; newly boarded VTXOs start as `'pre_mix'`. Refreshes pop at most one `Quarantined` VTXO per isolated refresh identity (`quarantine_never_links_two_ln_sessions`).
   - Add client-side **MPP Anti-Hash-Link Guard** (`used_htlc_gateway_hashes` in `wallet_policy.rs:124-160`), refusing to dispatch two same-`payment_hash` HTLC shards through the same gateway.

3. **Respect Stock `captaind` Output Cap (`max_round_participation_outputs = 4`) With Zero KVAC (Cliff-Free `plan_pr1_stock_refresh_outputs`), Real Expiry-Based `RefreshFees` & Honest Residual/UX Trade-Offs:**
   - Stock `captaind` enforces **`max_round_participation_outputs = 4`** (`captaind.default.toml:138`). Because PR 1 (`pver = 6`, zero server changes) has **zero KVAC**, it uses cliff-free **`plan_pr1_stock_refresh_outputs`** (`ark-shield-verified-core`, actively delegated to by `ark-shield-core`, proved in Lean `rust_pr1_stock_refresh_exact_conservation_and_bounds`), which emits up to **`3` canonical `Clean` outputs** from the extended **19-entry `CANONICAL_DENOMS_SAT`** palette (`500_000_000` down to `500` sat — covering multi-BTC wallets up to 5 BTC so large balances never drop residuals!) plus **`1` explicit `Quarantined` remainder output** (`>= P2TR_DUST_SAT = 330 sat`). Crucially, `plan_pr1_stock_refresh_outputs` eliminates the `D + r` greedy cliff: instead of stalling on a `< 330 sat` sub-dust remainder and falling back to one quarantined output (e.g., `1_000_200` sat), it steps down cleanly into `[500_000, 200_000, 200_000]` `Clean` + `100_200` `Quarantined` (**90% cleaned** while conserving **100% of satoshis** inside stock `captaind`'s 4-output cap with zero KVAC and zero server changes; `plan_pr1_stock_refresh_outputs_with_fees` handles fee-adjusted planning). Operators running PR 3+ may optionally bump `max_round_participation_outputs` (e.g., to `8`) if they want finer single-round splitting.
   - **Honest Dust-Burn / Custodial Boundary on Unredeemed Hidden KVAC Change (PR 3+):** Once Blinded Rounds (PR 3) activate, round-scoped `kvac_value_sk` rotates every round. Any unredeemed `< 500 sat` remainder (or any hidden value credential not minted into L1-backed outputs inside the same round) has **NO backing output in `tx_round`**, cannot spend under the next round's rotated `kvac_value_sk`, and is explicitly accounted as **`unredeemed_dust_burn_sat`** (burned/forfeited rather than redeemable later; any off-round server promise to honor unredeemed credentials would be a custodial server IOU, NOT self-custodied). Wallets seeking strict self-custody must mint all canonical value inside the same round and roll sub-canonical `< 500 sat` remainders into explicit fee/dust accounting.
   - **Real Expiry-Based `RefreshFees` (`150 sat + 0–8,000 ppm`) & Small Coffee-Change Floor (`< 656 sat`):** Stock `captaind` computes refresh fees from each input VTXO's remaining lifetime (`150 sat` base + `0–8,000 ppm` expiry-weighted schedule; near-expiry VTXOs pay `0 ppm`, fresh VTXOs pay up to `8,000 ppm`). Because fee differences across expiry bands would act as an exact fingerprint if left visible in Phase 2, Bark-Shield deducts the exact per-input expiry-weighted `RefreshFees` (`ws_ark::RefreshFees`) **transparently at Phase-1 input registration** (`net_cred = input_sat - refresh_fee(input, remaining_blocks)`) and enforces **`fee_sats == 0`** strictly in Phase 2 (`ws_ark.rs`). Honestly, fresh `RefreshFees` impose a real economic floor on small coffee change: a fresh single-input quarantined change VTXO below **`656 sat`** cannot cover the `8,000 ppm + 150 sat` fee (`156 sat`) plus the minimum `500 sat` canonical output, so it must wait for a lower-fee expiry band, be absorbed as fee/dust, or be consolidated only under an explicit user-acknowledged privacy trade-off.
   - **Greedy `1-2-5` Quarantine Balance-Freezing UX Trade-Off:** Quarantining every LN change and inbound LN claim until the next interactive Blinded Round temporarily freezes odd-sat change out of `StrictSingleClean` spending, reducing immediately available spendable balance until refreshed. `SpendPolicy::AllowMultiClean` and `SpendPolicy::ExplicitUrgentOverride` prevent hard payment deadlocks, but small-balance mobile wallets still experience visible pending/quarantined balance friction compared to unshielded `bark`.

4. **Staged Disabling of `post_recovery_vtxo_ids` (`m/350'/2'`) & `RecoverVtxosByXpub` (`m/350'/0'`) + Concrete Private Seed-Phrase Recovery Design:**
   - **Honest Staging Boundary (NOT Disabled in Zero-Server-Change PR 1 Alone):** PR 1 (`pver = 6`, zero server changes) MUST **NOT** disable `m/350'/2'` (`post_recovery_vtxo_ids`) or `RecoverVtxosByXpub` (`m/350'/0'`) before a working private recovery path exists — otherwise a user who loses their device would have no RPC to scan historical rounds and no encrypted backup for off-round VTXOs. Disabling `m/350'/2'` (`BarkWalletPrivacyGuard::shield_mode_forbids_recovery_mailbox_upload()`) and `RecoverVtxosByXpub` (`bark/src/actions/recovery.rs:265-284`, retaining `--unsafe-xpub-recovery` override) is therefore **explicitly staged** behind TWO prerequisites:
     1. *Server RPC Prerequisite (`GetRoundFilters(from_round, to_round)` in `bark_server.proto`, landed in PR 2 / `pver = 7`):* Adds a public, unauthenticated RPC serving compact Golomb-coded round pubkey filters (and public round VTXO trees) indexed by round range `[from_round, to_round]`. On restore, the wallet fetches filters over fresh isolated Tor circuits and scans them **locally** against its derived `m/350'/0'/k` key window (`10,000`-key lookahead). The Ark server learns only that an anonymous Tor client downloaded public round filters — never which public keys belong to the wallet. **Honest boundary:** client-side Tor round-filter scanning recovers **round VTXOs only**; off-round **`arkoor`** VTXOs and **Lightning** VTXOs do not appear in public round trees.
     2. *Versioned, Crash-Atomic Seed-Encrypted Backup (`m/350'/99'/0'`):* Specify and implement a versioned, crash-atomic AEAD snapshot (`ChaCha20-Poly1305` with monotonic revision counter and atomic upload/commit semantics) derived from `m/350'/99'/0'` containing active VTXO outpoints (including off-round `arkoor` and Lightning VTXOs), derivation indices, taint tags, and active credentials whenever wallet state mutates, stored on a user-selected **oblivious external backend** (e.g., encrypted cloud object storage, self-hosted WebDAV, or NIP-44/encrypted Nostr relay events — completely decoupled from `captaind`). Only once both `GetRoundFilters` and this versioned crash-atomic encrypted backup are active does Shield mode disable `m/350'/2'`, `RecoverVtxosByXpub`, AND the `v0.9.3+` daemon auto-driven recovery loop (`bark/src/daemon/mod.rs:502, 512` `sync_pending_recovery()` / `catchup_recovery_vtxos()`, MR `!2986`, guarded by `BarkWalletPrivacyGuard::shield_mode_forbids_daemon_recovery_catchup`).

5. **Ephemeral Stealth Mailboxes (`m/350'/1'/k`), Committed `wakeup_prefix_bits` & Push Fingerprinting Hazard:**
   - `bark/src/lib.rs:547-554, 786-809`: Replace single-key `to_mailbox_keypair()` with monotonic per-flow derivation `m/350'/1'/k` (retaining legacy `m/350'/1'` read-only during migration so pre-PR1 messages are not orphaned).
   - **Adaptive Prefix Sizing & Global Commitment (`adaptive_wakeup_bucket`, `active_wakeup_prefixes`, Lean `wakeup_adaptive_6bit_concrete`):** A fixed 12-bit (`4,096`-bucket) wakeup table degrades to a **`k = 1` singleton tail** on small deployments (at `500` active users, expected occupancy is `500 / 4,096 = 0.12` users/bucket, uniquely identifying most recipients!). `PersistentWalletJournal::active_wakeup_prefixes` therefore tracks `(wakeup_prefix_bits, wakeup_bucket)` pairs using the actual adaptive prefix width, and from PR 3 onward `RoundParams/v6` globally commits cohort-wide **`wakeup_prefix_bits`** (`{6, 8, 10, 12}`):
     - `active_users <= 1,000` → **`6`-bit prefix (`64` buckets)** (`>= 7` avg users/bucket at `500` users; proved in `wakeup_adaptive_6bit_concrete`),
     - `active_users <= 4,000` → **`8`-bit prefix (`256` buckets)**,
     - `active_users <= 16,000` → `10`-bit prefix (`1,024` buckets),
     - `active_users > 16,000` → `12`-bit prefix (`4,096` buckets; `wakeup_12bit_concrete`).
   - **Mobile APNs/FCM Combinatorial Multi-Bucket Fingerprinting Hazard, Single-Bucket Grinding (`EphemeralMailbox::generate_in_bucket`) & Static-Address Limit:** Even with 6-bit (`64`) wakeup buckets, subscribing a mobile push token to multiple concurrent wakeup buckets exposes a combinatorial subset fingerprint — for just **4 concurrent buckets**, $\binom{64}{4} = 635{,}376$ subsets uniquely identify the device to the push/wakeup server! Mobile wallets using APNs/FCM push notifications (including intersecting open upstream MR `!2952`, `companiond` 12-hour silent push wake server) MUST therefore subscribe to at most **1 coarse wakeup bucket** — using **`EphemeralMailbox::generate_in_bucket`**, which grinds fresh stealth mailbox keys into the wallet's single assigned bucket (~64 trials = **`< 1 ms`** for 6-bit buckets) — or rely on Tor/OHTTP polling instead of multi-bucket push subscriptions. In addition, static reusable `ark1p...` addresses remain linkable across multiple payers unless paired with BIP-352 Silent Payments / ECDH payment-code scanning.

6. **Per-Session Tor Isolation (`captaind` + Esplora `Config::esplora_address`), `wasm-web`/`IndexedDB` & Embedded `arti` Constraints:**
   - `server-rpc/src/client.rs:99-126`: Parse `user:pass` from `proxy_uri.authority()` into `Some(hyper_socks2::Auth::UserPass { username, password })` and add `ServerConnection::connect_isolated_circuit(address, proxy, session_tag)` generating random 16-byte `user:pass` pairs per logical role (Phase-1 input session, Phase-2 anonymous output session, LN swap session, ephemeral mailbox poll) to trigger Tor `IsolateSOCKSAuth`. Normalize `x-user-agent` to a coarse cohort string (e.g., `bark-shield/1`).
   - **Esplora Tor Isolation (`Config::esplora_address`):** Apply the same per-session `IsolateSOCKSAuth` connector to `bark`'s Esplora HTTP client (chain tip, tx broadcast, VTXO exit status, and boarding UTXO lookups) so Esplora operators cannot link boarding UTXOs, emergency exits, and `captaind` sessions by IP or shared circuit.
   - **`wasm-web` / `IndexedDB` Persistence Parity (`bark/src/persist/adaptor/indexed_db.rs`):** `bark`'s `BarkPersister` trait backs both native SQLite and browser `IndexedDB` (`bark/src/persist/adaptor/indexed_db.rs`). Every migration in PRs 1–4 (`taint`, `bark_ephemeral_mailbox`, blinded Anti-DoS credentials, Blinded Round receipts/credentials, private LN swap state) **must add the corresponding object stores and indices in `indexed_db.rs`**. Note that while `ark-shield-verified-core` is `#![no_std]`/`wasm32`-clean today, `ark-shield-core` requires `wasm32` feature work before compiling directly for browser targets, and browser `wasm-web` builds cannot open raw SOCKS5 TCP sockets natively (requiring a local SOCKS/Tor bridge or authenticated oblivious HTTP/WebSocket relay proxy, documented clearly in capability flags).
   - **Realistic Embedded `arti` Mobile Bootstrap Timing:** Mobile builds embedding `arti` (pure-Rust Tor) experience **~5–20 s** cold consensus/guard bootstrap on first launch after install or long sleep, and **~1–3 s** per fresh isolated stream circuit once consensus is cached on disk, with iOS/Android background process suspension killing idle Tor circuits after ~30 s. Wallet UX should therefore pre-warm `arti` on app foreground open and display an honest *"Establishing private circuits…"* progress indicator before joining a Blinded Round.

#### Client Storage Migration (`bark/src/persist/sqlite/migrations/m0046_vtxo_taint_and_ephemeral_mailbox.rs` + `bark/src/persist/adaptor/indexed_db.rs`)
```sql
-- m0046_vtxo_taint_and_ephemeral_mailbox.rs (additive to bark_vtxo in bark/schema.sql:71-76)
ALTER TABLE bark_vtxo
    ADD COLUMN taint TEXT NOT NULL DEFAULT 'pre_mix'
    CHECK (taint IN ('pre_mix', 'clean', 'quarantined'));

CREATE INDEX idx_bark_vtxo_taint ON bark_vtxo(taint);

CREATE TABLE bark_ephemeral_mailbox (
    idx             INTEGER PRIMARY KEY,
    public_key      TEXT    NOT NULL UNIQUE,
    wakeup_bits     INTEGER NOT NULL CHECK (wakeup_bits IN (6, 8, 10, 12)),
    wakeup_bucket   INTEGER NOT NULL CHECK (wakeup_bucket >= 0 AND wakeup_bucket < 4096),
    purpose         TEXT    NOT NULL,
    checkpoint      INTEGER NOT NULL DEFAULT 0,
    created_at      DATETIME NOT NULL DEFAULT (strftime('%Y-%m-%d %H:%M:%f', 'now')),
    retired_at      DATETIME
);
```

- **Rollback Safety:** 100% client-local. Disabling `--shield-mode` restores stock `bark` selection and static mailbox behavior while keeping existing SQLite/`IndexedDB` rows intact.

---

### PR 2: Blinded Anti-DoS, `GetRoundFilters` Private Recovery RPC & Issuer-Verified `secp256k1` `CMZ14` KVAC Primitives (`pver = 7`)

- **Protocol Version:** Add `pub const PROTOCOL_VERSION_BLINDED_ANTIDOS: u64 = 7;` in `server-rpc/src/pver.rs` and bump `MAX_PROTOCOL_VERSION = 7` in `server-rpc/src/lib.rs:138`.
- **Target Crates:** `ark-shield-core` (`--no-default-features` `secp256k1`-only subset + constant-time `k256` or `secp256k1-zkp` FFI backend for arbitrary-generator NUMS MSM), `ark-lib`, `bark-server-rpc`, `bark-server`, `bark-wallet`.
- **Feature Flags:** `server/Cargo.toml` & `bark/Cargo.toml` add `shield-kvac` (enabled on `captaind` behind runtime operator config `enable_blinded_antidos: bool`).

#### Protobuf Additions (`server-rpc/protos/bark_server.proto`)
```protobuf
// Added to service ArkService (bark_server.proto:15-103)
rpc GetShieldPublicParams(core.Empty) returns (ShieldPublicParamsResponse) {}
rpc IssueBlindedCredential(IssueBlindedCredentialRequest) returns (IssueBlindedCredentialResponse) {}
rpc GetRoundFilters(GetRoundFiltersRequest) returns (GetRoundFiltersResponse) {}

message GetRoundFiltersRequest {
	uint64 from_round = 1;
	uint64 to_round = 2;
}

message RoundFilterEntry {
	uint64 round_seq = 1;
	bytes gcs_filter = 2;               // Compact Golomb-coded filter of round output pubkeys
	bytes filter_hash = 3;
}

message GetRoundFiltersResponse {
	repeated RoundFilterEntry filters = 1;
}

// Additive arm on existing PrepareLightningReceiveClaimRequest (bark_server.proto:482-493)
// Field 6 is already `optional bytes claim_attestation = 6;`
message PrepareLightningReceiveClaimRequest {
	bytes payment_hash = 1;
	bytes user_pubkey = 2;
	uint32 htlc_recv_expiry = 3;
	oneof lightning_receive_anti_dos {
		InputVtxo input_vtxo = 4;
		string token = 5;
		BlindedAntiDosToken blinded_token = 7;
	};
	optional bytes claim_attestation = 6;
}

message ShieldPublicParamsResponse {
	uint64 epoch = 1;
	uint64 antidos_epoch = 2;           // Epoch committed into signed RoundParams/v6 too!
	bytes antidos_kvac_params = 3;      // Serialized secp256k1 IssuerPublicParams (170 B)
	bytes value_kvac_params = 4;        // Populated in pver >= 8 (170 B)
	bytes server_receipt_pubkey = 5;    // 32-byte x-only BIP-340 pubkey
	bytes server_sig = 6;               // Signed digest committing global params (anti-tagging)
}

message IssueBlindedCredentialRequest {
	uint64 antidos_epoch = 1;
	oneof rate_limit_proof {
		InputVtxo input_vtxo = 2;       // Issued during normal wallet session / Phase-1
		bytes hashcash_pow = 3;         // Zero-balance first-receive rate limit (capped)
		string integration_token = 4;   // Blinded exchange of SingleUseBoard token
	}
	repeated bytes blind_issue_reqs = 5; // Up to 8 CMZ14 BlindIssueRequest payloads (395 B each)
}

message IssueBlindedCredentialResponse {
	repeated bytes blind_issue_resps = 1; // CMZ14 BlindIssueResponse + 8-eq OAFE/HonestIssue/v2 NIZK
}

message BlindedAntiDosToken {
	uint64 antidos_epoch = 1;
	bytes show_presentation = 2;         // 269 B raw / 274 B framed unlocked HaShowDirect (314 B AntiDosPresentation wire) bound to payment_hash
}
```

#### Core Cryptographic & Server/Client Integration
- **Anti-Tagging via Signed `RoundParams/v6` Commitment:** Epoch-scoped `antidos_kvac_params` and `antidos_epoch` are committed directly inside the Ark server's globally signed `RoundParams` (`BarkShield/WS-Ark/RoundParams/v6`: `500 B` BIP-340 / `942 B` P-521 packed66 / `1,913 B` SHRINCS) as well as `ShieldPublicParamsResponse`. Every blind issuance includes the **8-equation** **Issuer Honest-Issuance NIZK** (`BarkShield/OAFE/HonestIssue/v2`, `kvac.rs`, Lean `honest_issue_sigma_9eq_complete`, `honest_issue_nizk_binds_issuer_keys`, `honest_issue_extracted_mac_exact`, plus Bellare–Neven Pillar-2 `Q/H` bound `honest_issue_cheating_soundness_bound`), preventing the Ark server from silently tagging individual users with per-victim Anti-DoS keys.
- **Range Proof Primitives Staged for PR 3 (`secp256k1` + Constant-Time NUMS MSM Backend):** Both `BulletproofRange51<Secp256k1Group>` (**`688 B`**) and **`AggregatedBulletproof51<Secp256k1Group>`** (`m = 2`: **`754 B`**, `m = 4`: **`820 B`** — **`3.36×` smaller** than `4 × 688 = 2,752 B`) are compiled behind `ark-lib::shield` in PR 2 so PR 3 reuses the verified, fuzz-tested codec directly. Because `bitcoin::secp256k1` / `ark::musig` does not expose constant-time arbitrary-generator MSM over `H`, `H_nf`, and `BpGens[256]`, production PR 2 wires a constant-time curve backend (`k256` or `secp256k1-zkp` FFI) for CMZ14 and Bulletproof scalar multiplications.
- **Server Verification (`server/src/ln/mod.rs:962-1019`):** Add the `LightningReceiveAntiDos::BlindedToken(tok)` match arm in `verify_ln_receive_anti_dos`. Verify `tok.antidos_epoch` is active, verify the `314 B` `AntiDosPresentation` (`274 B` unlocked `HaShowDirect`, 3-response Lean `ha_kvac_unlocked_antidos_shvzk`) bound to `payment_hash`, and atomically `INSERT INTO shield_antidos_nullifier ... ON CONFLICT DO NOTHING` in Postgres (`nullifier_prevents_double_spend`).
- **Client Claim (`bark/src/actions/lightning/receive.rs:421-445`):** When `pver >= 7` and `shield_mode` is active, connect over a fresh isolated Tor circuit (`IsolateSOCKSAuth`) and submit a cached unblinded `BlindedAntiDosToken` instead of `InputVtxo`. Once `GetRoundFilters` is live and the user configures the versioned crash-atomic seed-encrypted backup (`m/350'/99'/0'`), Shield mode safely disables `m/350'/2'` (`post_recovery_vtxo_ids`) and `RecoverVtxosByXpub` (`m/350'/0'`).

#### Database Migrations
- **Server Postgres (`server/src/database/migrations/V82__blinded_antidos_kvac.sql`):**
```sql
CREATE TABLE public.shield_kvac_epoch (
    antidos_epoch       bigint PRIMARY KEY,
    antidos_pub_params  bytea NOT NULL,
    value_pub_params    bytea,
    server_receipt_pk   bytea NOT NULL,
    params_sig          bytea NOT NULL,
    valid_until         timestamp with time zone NOT NULL,
    created_at          timestamp with time zone NOT NULL DEFAULT now()
);

CREATE TABLE public.shield_antidos_nullifier (
    nullifier       bytea PRIMARY KEY,
    antidos_epoch   bigint NOT NULL REFERENCES public.shield_kvac_epoch(antidos_epoch),
    spent_at        timestamp with time zone NOT NULL DEFAULT now()
);
CREATE INDEX idx_shield_antidos_nullifier_epoch ON public.shield_antidos_nullifier(antidos_epoch);
```
- **Client SQLite (`bark/src/persist/sqlite/migrations/m0047_blinded_antidos_creds.rs`) + `indexed_db.rs`:**
```sql
CREATE TABLE bark_shield_antidos_cred (
    id              INTEGER PRIMARY KEY AUTOINCREMENT,
    antidos_epoch   INTEGER NOT NULL,
    cred_blob       BLOB    NOT NULL,
    spent           INTEGER NOT NULL DEFAULT 0,
    created_at      DATETIME NOT NULL DEFAULT (strftime('%Y-%m-%d %H:%M:%f', 'now'))
);
CREATE INDEX idx_bark_shield_antidos_unspent ON bark_shield_antidos_cred(antidos_epoch, spent);
```

- **Rollback Safety:** `PrepareLightningReceiveClaimRequest` retains both `input_vtxo = 4` and `token = 5`. Setting `enable_blinded_antidos = false` on `captaind` reverts clients cleanly to `pver = 6`.

---

### PR 3: Unlinkable Interactive Blinded Rounds (WabiSabi-Ark), Multi-Node Radix-4 `0 sat` P2A Tree & Pre-Broadcast `0-Fee` Flat Connector Forfeits (`pver = 8`)

- **Protocol Version:** Add `pub const PROTOCOL_VERSION_BLINDED_ROUNDS: u64 = 8;` in `server-rpc/src/pver.rs` and bump `MAX_PROTOCOL_VERSION = 8`.
- **Target Crates:** `ark-shield-core` (`--no-default-features` `secp256k1`-only subset + constant-time `k256` or `secp256k1-zkp` FFI backend for CMZ14/Bulletproof NUMS MSM), `ark-lib` (`ark::musig` / `libsecp256k1` for BIP-340/MuSig2), `bark-server-rpc`, `bark-server`, `bark-wallet`.
- **Feature Flags:** Server runtime flag `enable_blinded_rounds: bool`, `blinded_round_min_anon_set: usize` (default `32`), optional `max_round_participation_outputs: usize` (default `4`, tunable up to `8`).

#### Dual-Tor Interactive 4-Phase Flow & Protobuf Additions (`server-rpc/protos/bark_server.proto`)
```protobuf
// Added to service ArkService for pver >= 8 (interactive-only Blinded Rounds)
rpc RegisterRoundInputs(RegisterRoundInputsRequest) returns (RegisterRoundInputsResponse) {}
rpc ReissueCredentialsOnly(ReissueCredentialsOnlyRequest) returns (ReissueCredentialsOnlyResponse) {}
rpc RegisterAnonOutputs(RegisterAnonOutputsRequest) returns (RegisterAnonOutputsResponse) {}
// Explicit Phase-3 tree-signing RPCs (called AFTER RoundProposal fixes radix-4 `internal_nodes`!)
rpc SubmitTreeNonces(SubmitTreeNoncesRequest) returns (SubmitTreeNoncesResponse) {}
rpc SubmitTreePartials(SubmitTreePartialsRequest) returns (SubmitTreePartialsResponse) {}
// Called ONLY after `SigningTree -> TreeSigned` delivers the verified SignedVtxoTree!
rpc SubmitPreBroadcastForfeit(SubmitPreBroadcastForfeitRequest) returns (core.Empty) {}
rpc SubmitEquivocationProof(EquivocationFraudProofProto) returns (core.Empty) {}

// Phase 0: Emitted inside RoundEvent (globally signed by Ark server; BarkShield/WS-Ark/RoundParams/v6)
message BlindedRoundParams {
	uint64 round_seq = 1;
	uint32 attempt_seq = 2;
	uint64 epoch = 3;
	uint64 antidos_epoch = 4;             // Committed epoch for Anti-DoS credentials
	uint64 ppm_per_1000_blocks = 5;       // Committed expiry-weighted RefreshFees rate
	uint32 expiry_height = 6;
	uint32 vtxo_exit_delta = 7;           // Committed cohort-wide VTXO CSV exit_delta (u16, > 0)
	uint32 wakeup_prefix_bits = 8;        // Globally committed wakeup prefix width in {6, 8, 10, 12}
	uint32 min_anon_set = 9;
	// AggregatedBulletproof51 is the sole range proof (zero mode-partitioning field).
	bytes value_kvac_params = 11;         // Single global secp256k1 Ipar (170 B)
	bytes antidos_kvac_params = 12;       // Single global secp256k1 Anti-DoS Ipar (170 B)
	bytes server_receipt_pubkey = 13;     // 32-byte x-only BIP-340 pubkey
	bytes server_sig = 14;                // 64-byte BIP-340 signature (500 B RoundParams/v6 wire)
}

// Phase 1 (Tor Circuit #1 -- Input Identity): pays expiry-weighted RefreshFees transparently
// InputAttest/v4 commits `(input_exit_delta, remaining_blocks)`!
// NOTE: `cosigner_pub_nonces` is NOT sent here because `internal_nodes` is unknown until Phase 2 closes!
message RegisterRoundInputsRequest {
	uint64 round_seq = 1;
	uint32 attempt_seq = 2;
	repeated InputVtxo input_vtxos = 3;   // InputAttest/v4 binding (input_exit_delta, remaining_blocks)
	bytes cosigner_pubkey = 4;            // Input-side BIP-327 MuSig2 tree cosigner
	repeated bytes value_blind_reqs = 5;  // CMZ14 BlindIssueRequest for (input_sat - refresh_fee)
	repeated bytes antidos_blind_reqs = 6;
}

message RegisterRoundInputsResponse {
	repeated bytes value_blind_resps = 1;   // With 8-eq OAFE/HonestIssue/v2 NIZK
	repeated bytes antidos_blind_resps = 2; // Verified strictly against RoundParams.antidos_kvac_params
}

// Phase 2A (Tor Circuit #2 -- Pure hidden credential split/merge: public_out_sat == 0, NO receipt!)
message ReissueCredentialsOnlyRequest {
	uint64 round_seq = 1;
	uint32 attempt_seq = 2;
	bytes value_reissue_proof = 3;        // Must have public_out_sat == 0 && fee_sats == 0
}

message ReissueCredentialsOnlyResponse {
	repeated bytes change_cred_resps = 1; // Blinded credentials ONLY (zero OutputInclusionReceipt!)
}

// Phase 2B (Tor Circuit #2 -- UNLINKABLE Anon Output Identity): strictly dust-valid public output
message RegisterAnonOutputsRequest {
	uint64 round_seq = 1;
	uint32 attempt_seq = 2;
	bytes output_pubkey = 3;              // Bound into Fiat-Shamir context (blocks Tor-exit hijack)
	uint64 output_amount_sat = 4;         // Strictly canonical (>= P2TR_DUST_SAT = 330 sat)
	uint32 wakeup_bits = 5;               // Must match RoundParams.wakeup_prefix_bits
	uint32 wakeup_bucket = 6;             // k-anonymous wakeup bucket
	bytes value_reissue_proof = 7;        // HaShowHidden + AggregatedBulletproof51 (820 B m=4)
}

message RegisterAnonOutputsResponse {
	bytes output_inclusion_receipt = 1;   // Server-signed OutputInclusionReceipt (amount >= 330 sat)
	repeated bytes change_cred_resps = 2; // Blinded hidden change KVAC credentials
}

// Phase 3A (AFTER RoundProposal fixes the multi-level radix-4 tree & `internal_nodes` count):
// Input cosigner submits 1 hedged BIP-327 MuSig2 pubnonce per internal node (RAM-only secret!);
// ASP locks all user nonces first (`lock_user_tree_nonces_and_reveal_asp_nonce`) and returns
// the aggregated nonces including its ASP-last nonce.
message SubmitTreeNoncesRequest {
	uint64 round_seq = 1;
	uint32 attempt_seq = 2;
	bytes cosigner_pubkey = 3;
	repeated bytes tree_pub_nonces = 4;   // Exactly `proposal.internal_nodes` hedged BIP-327 pubnonces
}

message SubmitTreeNoncesResponse {
	repeated bytes agg_tree_nonces = 1;   // Includes one-shot ASP-last nonce per internal node
}

// Phase 3B (SigningTree -> TreeSigned): Input cosigner submits 1 partial sig per internal node;
// coordinator verifies, signs the tree, transitions `SigningTree -> TreeSigned`, and returns
// the complete verified SignedVtxoTree BEFORE any client submits forfeits!
message SubmitTreePartialsRequest {
	uint64 round_seq = 1;
	uint32 attempt_seq = 2;
	bytes cosigner_pubkey = 3;
	repeated bytes tree_partial_sigs = 4; // Exactly `proposal.internal_nodes` partial sigs
}

message SubmitTreePartialsResponse {
	bytes signed_vtxo_tree = 1;           // Complete verified SignedVtxoTree (SigningTree -> TreeSigned)
}

// Signed Phase-3 BlameAbort notice (BarkShield/WS-Ark/BlameAbort/v1)
message BlameAbortNotice {
	uint64 round_seq = 1;
	uint32 attempt_seq = 2;
	repeated bytes culprit_vtxo_ids = 3;  // Deterministically sorted culprits
	bytes server_sig = 4;                 // Signed by server_receipt_pubkey
}
```

#### Exact Server & Client Adapter Mapping (`ark-shield-core` -> `bark`)
1. **Strict Phase-1 -> Phase-2 Barrier, `RoundParams/v6`, `InputAttest/v4`, `Proposal/v4`, `RefreshFees`, `reissue_credentials_only`:**
   - The coordinator (`WsArkCoordinator`) enforces an explicit lifecycle (`CollectingInputs -> CollectingOutputs -> SigningTree -> TreeSigned -> Finalized`, plus **`RoundPhase::Aborted`** entered on any `BlameAbort`), rejecting late Phase-1 registrations once `close_input_phase()` opens Phase 2 so Phase-1 timing cannot overlap Phase-2 proofs.
   - **`RoundParams/v6`** (`BarkShield/WS-Ark/RoundParams/v6`: `500 B` BIP-340 / `942 B` P-521 packed66 / `1,913 B` SHRINCS) globally commits **`ppm_per_1000_blocks`**, `vtxo_exit_delta` (`u16 > 0`), cohort-wide `wakeup_prefix_bits` (`{6, 8, 10, 12}`), `antidos_epoch`, both value and Anti-DoS `Ipar`, and homogeneous `lock_mode`. Phase-1 **`InputAttest/v4`** (`BarkShield/WS-Ark/InputAttest/v4`) binds `(input_exit_delta, remaining_blocks)` into the owner signature while per-input expiry-weighted **`RefreshFees`** (`RefreshFees::expiry_weighted` / `flat`) settle transparently in Phase 1 and Phase 2 strictly enforces **`fee_sats == 0`**. Phase-3 **`Proposal/v4`** (`BarkShield/WS-Ark/Proposal/v4`) commits `tx_round_txid`, `vtxo_tree_root_txid`, and every output's mandatory `33 B` `ephemeral_pk` alongside sorted outputs.
   - `register_anonymous_output` rejects `amount_sat < P2TR_DUST_SAT` (`330 sat` for P2TR VTXO and connector outputs), and `OutputInclusionReceipt::verify` rejects any receipt below `330 sat` — preventing a malicious client from registering a `0`-sat output to obtain a receipt and falsely frame an honest Ark server with `EquivocationFraudProof`. Pure credential splits/merges (`public_out_sats == 0`) use **`reissue_credentials_only`**, which returns only `Vec<BlindIssueResponse>` and issues zero receipts.
   - `output_pubkey` is cryptographically bound into `phase2_context_for_output(output_pubkey)` before verifying `HaReissueRequest` (Lean: `phase2_output_binding_blocks_hijack`), blocking Tor-exit pubkey substitution.
   - **Explicit `unredeemed_dust_burn_sat` Accounting:** Because `kvac_value_sk` rotates every round, any `< 500 sat` hidden remainders not minted into L1-backed outputs inside the round cannot be redeemed in future rounds; `Phase3Outcome::BroadcastReady` surfaces `unredeemed_dust_burn_sat` explicitly so operator/wallet accounting makes burned dust transparent.

2. **Compact `AggregatedBulletproof51` Wire Budget (`secp256k1`):**
   - `AggregatedBulletproof51<Secp256k1Group>` (`m in {1, 2, 4}`, wire tag `0x03 = RANGE_MODE_AGGREGATED_EXTERNAL`) proves up to 4 hidden change outputs in a single IPA proof: **`688 B`** (`m = 1`), **`754 B`** (`m = 2`), and **`820 B`** (`m = 4` — **`3.36×` smaller** than `4 × 688 = 2,752 B` individual Bulletproofs and `32.1×` smaller than `4 × 6,579 = 26,316 B` AOS51).
   - For a typical Phase-2 output registration (`1-in -> 1-pub + 2-hidden`), the range proof drops from `1,376 B` to `754 B`, keeping mobile Tor uploads compact inside ~2 TCP packets.

3. **Multi-Node Radix-4 VTXO Tree Signing (`build_radix4_vtxo_tree`, `0 sat` BIP-433 P2A Anchors), SNOT `cosignerd` Compatibility & Cosigning Budget:**
   - Phase 1 registers `(cosigner_pubkey, input_vtxo_ids)` without tree nonces; Phase-2 anonymous outputs hold **zero tree-signing keys**. Once Phase 2 closes, `build_proposal` calls **`build_radix4_vtxo_tree`** to construct a bottom-up multi-level radix-4 VTXO tree (exact node-count parity with `estimate_radix4_cosign_budget`: e.g., 17 leaves = 8 internal nodes; `bark` `captaind.default.toml:133` defaults to `nb_round_nonces = 8`, capped at `<= 12` by `1c919f23f`) where **every internal node** carries `<= 4` child P2TR outputs PLUS **`1` `0 sat` BIP-433 P2A ephemeral anchor** (`OP_1 0x4e73`, `Amount::ZERO`, enforcing `vsize <= 1,000 vB` per node and `tx_round.vsize() <= 10,000 vB`) conserving satoshis exactly at every level.
   - **SNOT `cosignerd` v0.4.0 Global Cosigner Composition (`aggregate_tree_cosigners_with_global`, `verify_global_cosigners_present`):** When `captaind` configures external `[cosigners]` (`server/src/round/mod.rs:1084`), `vtxos_spec.global_cosign_pubkeys` are combined with `asp_l1_pk` and Phase-1 `input_cosigner_pks` via BIP-327 KeyAgg (rejecting identity, duplicate, and negated keys across all roles), and clients verify every expected global cosigner key is present before signing forfeits.
   - Only AFTER `RoundProposal` (`Proposal/v4`) fixes the exact `internal_nodes` count do Phase-1 input cosigners submit hedged BIP-327 pubnonces via `SubmitTreeNonces` and partial signatures via `SubmitTreePartials` across **ALL internal nodes `nodes[0..]`**, attaching BIP-340 keypath witnesses to every `signed_nodes[k]`. Each internal node requires `66 B` pubnonce + `32 B` partial sig (`98 B` upload) and `66 B` aggregated nonce (`66 B` download) per Phase-1 input cosigner (`estimate_radix4_cosign_budget` in `src/session.rs`):

| Round Size (`users × outs/user`) | Fanout (`f`) | Total Leaves | Tree Depth | Internal Nodes | Per-Signer Upload | Per-Signer Download | Total Coordinator I/O |
| :--- | :---: | ---: | :---: | ---: | ---: | ---: | ---: |
| `32 × 2` | `4` | `64` | `3` | `21` | `2.0 KiB` | `1.4 KiB` | `0.11 MiB` |
| `32 × 4` | `4` | `128` | `4` | `43` | `4.1 KiB` | `2.8 KiB` | `0.22 MiB` |
| `100 × 2` | `4` | `200` | `4` | `68` | `6.5 KiB` | `4.4 KiB` | `1.06 MiB` |
| `100 × 4` | `4` | `400` | `5` | `135` | `12.9 KiB` | `8.7 KiB` | `2.11 MiB` |
| `500 × 2` | `4` | `1,000` | `5` | `334` | `32.0 KiB` | `21.5 KiB` | `26.12 MiB` |
| `500 × 4` | `4` | `2,000` | `6` | `668` | `63.9 KiB` | `43.1 KiB` | `52.24 MiB` |
| `500 × 2` *(bounded higher fanout)* | `8` | `1,000` | `4` | `144` | `13.8 KiB` | `9.3 KiB` | `11.26 MiB` |

   - **Engineering Trade-Off:** Because every Phase-1 cosigner signs every internal node in a global tree, coordinator Phase-3 bandwidth scales as $O(N \cdot \text{internal\_nodes}) = O(N^2 \cdot \text{outs} / (f - 1))$. For `32–64` users per round, global radix-4 cosigning is compact (`0.11–0.85 MiB` coordinator I/O, `2–8 KiB` per mobile client). At `500` users (`26.12–52.24 MiB`), bandwidth grows steeply *and* synchronous mobile dropout liveness degrades sharply (see §4.2), so practical interactive mobile Blinded Rounds target **`32–64` users/round** today (or partitioned sub-trees) rather than 500-way synchronous signing.

4. **Stateful ASP-Last Nonce Revelation + `NonceCancellationRetry` + Full Blame Restart (`restart_blame_round`, `MAX_BLAME_ROUNDS = 2`):**
   - **False-Blame Nonce Cancellation Fixed (`ws_ark.rs`):** If a malicious signer at index 0 (or any colluding subset) crafts nonces cancelling the aggregate `(R1, R2)` to `(O, O)`, relying on naive last-signer blame lets an attacker at index 0 frame an honest last user. `ws_ark.rs` closes this with two mechanisms: (a) **stateful ASP-last Phase-3 nonce revelation** (`lock_user_tree_nonces_and_reveal_asp_nonce`), where the coordinator locks all user nonces first and only then reveals its one-shot WAL-backed BIP-327 nonce (users also use key-hedged nonces via `MuSig2SecNonce::generate_hedged`), and (b) **`Phase3Outcome::NonceCancellationRetry`**, which triggers a zero-ban retry whenever all partial signatures verify under a cancelled `(O, O)` aggregate (paired with BIP-327 `NonceAgg`'s `R_eff = G` infinity sentinel so honest partial signatures verify cleanly and only actual stallers/forgers are banned).
   - **Why Stock `SigningVtxoTree::restart()` Cannot Be Reused — `RoundPhase::Aborted` & Full `restart_blame_round` Required:** Because Phase-2 anonymous outputs are unlinkable to Phase-1 inputs, blaming and banning a stalling input in Blinded Rounds CANNOT simply strip that cosigner from `SigningVtxoTree` and keep existing outputs. Any `BlameAbort` transitions the coordinator explicitly into **`RoundPhase::Aborted`**, and **`WsArkCoordinator::restart_blame_round`** requires `RoundPhase::Aborted`, non-empty culprits, and `attempt_seq < MAX_BLAME_ROUNDS`, then: (i) emits a signed `BlameAbortNotice` (`BarkShield/WS-Ark/BlameAbort/v1`, verified via `verify_blame_abort`), (ii) **wipes all Phase-2 outputs and receipts**, (iii) **rotates `kvac_value_sk`**, (iv) verifies `surviving_inputs >= min_anon_set`, (v) **mandates fresh `output_pubkey`s** on the retry, and (vi) re-runs Phases 1–3 from scratch at `attempt_seq + 1` under fresh signed `RoundParams/v6`.
   - Clients enforce **`MAX_BLAME_ROUNDS = 2`** (`should_client_join_blame_round(attempt_seq)`): if an adversarial Ark server forces more than 2 blame restarts in an intersection attack, honest clients drop out and wait for a fresh round. **Open trade-offs:** (i) while `25` simultaneous Sybils are banned in `1` abort, **3 sequential 1-per-attempt Sybils** exhaust `MAX_BLAME_ROUNDS = 2` and abort that round (see §4.2), and (ii) even under full `restart_blame_round`, an active malicious `captaind` can still attempt **1-abort fake-timeout denomination-multiset diffing** across attempts to infer an excluded victim's output denominations.

5. **Strict 2-Step `SigningTree -> TreeSigned -> Finalized`, Bitcoin Core v29+ `0-Fee` Ephemeral-Dust Forfeits & Flat-Connector L1 Footprint (`InteractiveConnectorForfeitGate`):**
   - **Strict Signed-Tree-Before-Forfeit Ordering & DFS Verification:** `finalize_tree_signing` verifies all Phase-3 partials across every internal node `nodes[0..]`, attaches witnesses to every `signed_nodes[k]`, transitions `SigningTree -> TreeSigned`, and delivers the complete verified **`SignedVtxoTree`** to clients **before** `submit_forfeits_and_broadcast` accepts any forfeit! Each Phase-1 client DFS-verifies `Proposal/v4` and every signed node witness + value conservation via **`verify_proposal_and_signed_tree`** (otherwise exporting a self-contained `EquivocationFraudProof` and refusing to forfeit) before signing and submitting its connector-anchored forfeit via `SubmitPreBroadcastForfeit`.
   - **Bitcoin Core v29+ PR #30239 Ephemeral Dust Compliance (`fee == 0 sat`):** `build_connector_forfeit_tx` constructs a TRUC v3 forfeit transaction with **`fee == 0 sat`** (`output[0] = vtxo_amount_sat + 330` to the server sweep key, `output[1] = 0 sat` BIP-433 P2A ephemeral anchor `OP_1 0x4e73`), 100% compliant with **Bitcoin Core v29+ PR #30239 Ephemeral Dust** policy (ephemeral dust requires exact `0 sat` base fee on the parent transaction, with fees paid via a 1P1C CPFP child spending the P2A output; live `bitcoind -regtest` `submitpackage` validation remains a pre-merge integration step).
   - The Ark server verifies every forfeit strictly against its server-derived Taproot output key (`asp_derived_forfeit_key_blocks_forgery`) and each input's parameterized `input_exit_delta` via `InteractiveConnectorForfeitGate`. Only when 100% of registered inputs submit valid forfeits (`ConnectorGateOutcome::BroadcastAuthorized`) does `submit_forfeits_and_broadcast` transition `TreeSigned -> Finalized`, broadcast `funding_tx` to Bitcoin L1, and surface explicit `unredeemed_dust_burn_sat`; any holdout transitions to `RoundPhase::Aborted` via `PreBroadcastBlameAbort` with exact culprit attribution (`connector_forfeit_pre_broadcast_safe`).
   - **Honest Flat-Connector L1 Footprint & BIP-431 TRUC v3 Trade-Offs:**
     - **L1 footprint overhead (`43 * N` vB/round):** Putting flat `1 + N` P2TR outputs directly on `tx_round` (`1` VTXO tree root + `N` `P2TR_DUST_SAT = 330 sat` P2TR connectors) adds **`43 * N` vB/round** on Bitcoin L1 — e.g., **`~2,752 vB`** at `N = 64` (~7× stock `bark`), hitting BIP-431's **10 kvB parent limit** at **~230 inputs** and requiring **server-funded connector capital** ($N \times 330\text{ sat}$, reclaimed once old VTXOs expire or forfeits sweep).
     - **BIP-431 1P1C topology limits:** Linear unconfirmed TRUC v3 connector chains violate BIP-431's 1-parent-1-child (v3 package) topology limit while `tx_round` is unconfirmed (maximum unconfirmed ancestor/descendant count of 2), and multi-level unconfirmed v3 `Radix4VtxoTree` nodes (`vsize <= 1,000 vB` per node) likewise exceed unconfirmed depth-2 unless internal tree levels use v2 or spend confirmed parents. This L1 footprint and 1P1C trade-off explains why production `bark` uses off-chain v2 connector chains today (or awaits future non-interactive designs such as OAFE).
   - **RAM-Only `RoundSecretNonces`:** Production `bark` uses `ark::musig` / `secp256k1_musig` with hedged ephemeral secret nonces kept strictly in volatile RAM (`RoundSecretNonces`). No SQLite `bark_nonce_wal` table is required or created.

#### Database Migrations
- **Server Postgres (`server/src/database/migrations/V83__blinded_rounds.sql`):**
```sql
ALTER TABLE public.round
    ADD COLUMN connector_funding_txid text,
    ADD COLUMN ppm_per_1000_blocks    bigint,
    ADD COLUMN vtxo_exit_delta        smallint,
    ADD COLUMN wakeup_prefix_bits     smallint,
    ADD COLUMN round_params_sig       bytea;
    -- AggregatedBulletproof51 is the sole range proof; no range_proof_mode column needed.

-- Phase-1 table: inputs & input-side tree cosigner (NO FK to ws_round_output!)
CREATE TABLE public.ws_round_input (
    round_seq         bigint  NOT NULL,
    attempt_seq       integer NOT NULL,
    vtxo_id           text    NOT NULL,
    cosigner_pubkey   bytea   NOT NULL,
    signed_forfeit_tx bytea,
    forfeited_at      timestamp with time zone,
    PRIMARY KEY (round_seq, attempt_seq, vtxo_id)
);

-- Phase-2 table: anonymous outputs (ZERO input/participation FK!)
CREATE TABLE public.ws_round_output (
    round_seq           bigint  NOT NULL,
    attempt_seq         integer NOT NULL,
    idempotency_nf      bytea   NOT NULL,
    output_policy       bytea   NOT NULL,
    amount_sat          bigint  NOT NULL CHECK (amount_sat >= 330),
    wakeup_bits         smallint NOT NULL CHECK (wakeup_bits IN (6, 8, 10, 12)),
    wakeup_bucket       smallint NOT NULL CHECK (wakeup_bucket >= 0 AND wakeup_bucket < 4096),
    receipt_sig         bytea   NOT NULL,
    PRIMARY KEY (round_seq, attempt_seq, idempotency_nf)
);

CREATE TABLE public.ws_spent_value_nullifier (
    nullifier   bytea  PRIMARY KEY,
    round_seq   bigint NOT NULL,
    spent_at    timestamp with time zone NOT NULL DEFAULT now()
);
```
- **Client SQLite (`bark/src/persist/sqlite/migrations/m0048_blinded_round_state.rs`) + `indexed_db.rs`:**
```sql
-- NOTE: RoundSecretNonces stay RAM-only via ark::musig / libsecp256k1 (NO bark_nonce_wal table!)
CREATE TABLE bark_ws_ark_receipt (
    id              INTEGER PRIMARY KEY AUTOINCREMENT,
    round_seq       INTEGER NOT NULL,
    attempt_seq     INTEGER NOT NULL,
    output_pubkey   BLOB    NOT NULL,
    amount_sat      INTEGER NOT NULL CHECK (amount_sat >= 330),
    receipt_blob    BLOB    NOT NULL,
    created_at      DATETIME NOT NULL DEFAULT (strftime('%Y-%m-%d %H:%M:%f', 'now'))
);

CREATE TABLE bark_shield_value_cred (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    round_seq   INTEGER NOT NULL,
    amount_sat  INTEGER NOT NULL,
    cred_blob   BLOB    NOT NULL,
    spent       INTEGER NOT NULL DEFAULT 0
);
```

- **Rollback Safety:** Legacy `SubmitPayment` / `SubmitRoundParticipation` (`pver 5–7`) and `AutoRefreshStrategy::Delegated` remain completely untouched; `captaind` can drain and disable `enable_blinded_rounds` at any round boundary without affecting active VTXO trees or emergency exits.

---

### PR 4: Private Lightning Bridge (`pver = 9`, `secp256k1` Only)

- **Protocol Version:** Add `pub const PROTOCOL_VERSION_PRIVATE_LN_BRIDGE: u64 = 9;` in `server-rpc/src/pver.rs` and bump `MAX_PROTOCOL_VERSION = 9`.
- **Target Crates:** `ark-lib`, `bark-server-rpc`, `bark-server`, `bark-wallet`, `bark-cli`.
- **Scope:** Strictly `secp256k1` mainnet Lightning privacy — **no** Stage-2 `P-521` or Stage-3 `WHIR-STARK`/`SHRINCS` bundled into PR 4 (see [Appendix A](#appendix-a-optional-post-quantum-research-appendix-not-bundled-into-bark-prs-14)).

#### A. Immediate Mainnet PR 4 Path: Neutral `HtlcVtxoPolicy` (`0x0c`) + External LSP Swaps
Because mainstream Lightning nodes today route SHA-256 HTLCs rather than multi-hop PTLCs, **immediate mainnet PR 4** grounds private outbound Lightning payments in `bark`'s **already-shipped neutral 3-party `HtlcVtxoPolicy` (`VTXO_POLICY_HTLC = 0x0c`)** + `ScriptArkoorGenesis` paired with external/competitive swap LSPs over isolated Tor circuits:

1. **Client-Side Swap & Invoice Privacy (With Explicit Intra-Ark HTLC Retraction):** Instead of calling `InitiateLightningPayment` (`server/src/rpcserver/ark.rs:545-582`) or `FetchBolt12Invoice` (`:613-636`) on `captaind`, the wallet selects a `Clean` VTXO (via `SpendPolicy`), locks it into a neutral 3-party `HtlcVtxoPolicy` (`0x0c`) between `(payer, external_lsp, server)`, and sends the BOLT11/BOLT12 payment request directly to the chosen external LSP over a fresh isolated Tor circuit. `captaind` no longer sees plaintext merchant invoices or BOLT 12 offers. **Honest Intra-Ark Correlation Disclosure:** routing through an external LSP on `HtlcVtxoPolicy (0x0c)` does **NOT** eliminate intra-Ark correlation on mainnet today! Whenever Alice pays Bob inside the same Ark, `captaind` still observes the identical SHA-256 `payment_hash` on Alice's outbound `0x0c` HTLC VTXO and Bob's inbound `ServerHtlcRecv` VTXO — yielding a **100% intra-Ark link** even without `is_self_payment()` short-circuiting, until multi-hop LN PTLCs deploy.
2. **Four Honest Engineering Constraints on Mainnet Today:**
   - **(a) External-LSP Discovery & Swap Protocol Not Yet Specified in `bark_server.proto`:** While `bark` ships the neutral `HtlcVtxoPolicy` (`0x0c`) VTXO primitive (and open upstream MR `!3025` adds `payment_hash`-first hold-invoice receives easing external swap integrations), an interoperable external-LSP discovery, quote, and swap negotiation protocol is **not yet specified** in `bark_server.proto` (and must be defined independently or via Boltz-style external swap APIs before shipping PR 4).
   - **(b) `bark`'s `lightning = "0.2.0"` Dependency Is Struct-Only Today:** Second's `bark` (`02ccef15`) imports `lightning = "0.2.0"` only for BOLT11/BOLT12 data structures and crypto helpers — it does **not** currently include a Lightning network graph, Rapid Gossip Sync (RGS) client, pathfinder, or Sphinx onion (`sendonion`) builder. Shipping direct client-side Sphinx onion routing requires adding an RGS sync + lightweight LDK `NetworkGraph` / router module as a standalone client addition; external LSP swap routing works without RGS, while client-built blinded onions add sender-to-LSP hop privacy once RGS is wired.
   - **(c) `vtxopool` Liquidity Symmetry & Inbound LN Privacy:** In stock `bark`, `captaind` handles both outbound and inbound Lightning flows, which naturally rebalances its Lightning channels and `vtxopool` liquidity. Moving outbound Lightning sends off `captaind` to external LSPs breaks that natural symmetry: `captaind` must rebalance outbound/inbound liquidity via swap fees or `vtxopool` replenishment, and **inbound** Lightning receives remain routed through `captaind` (protected by PR 2's `BlindedAntiDosToken`, PR 1's fresh claim output key, and `Quarantined` taint isolation) unless receivers also opt into external-LSP inbound swaps.
   - **(d) Honest HTLC / External-LSP Correlation Bounds (Synthetic Model + `48.8%` Direct Hash Linking):** Under `HtlcVtxoPolicy` (`0x0c`), the SHA-256 `payment_hash` is shared between the Ark HTLC script and Lightning routing hops. Under `20%` colluding LN routers on a 3-hop path, a colluding router observes the matching `payment_hash` on **`48.8%`** ($1 - 0.8^3$) of payments — creating **`48.8%` direct LN→HTLC-VTXO hash linking** (and **100%** for intra-Ark payments!). Our **Synthetic Model** (`simulator.rs`) reports **`4.61%`** (`5.92%` at `1%` Tor e2e correlation) for linking back to Phase-1 wallet identity ONLY because it assumes **`0%` intra-Ark sends**, fixed `10,000 sat` sends, and multiplies the `48.8%` direct HTLC-VTXO link by the round anonymity factor (`1 / min_anon`); 3-shard MPP reports `10.10%` (`11.55%` at `1%` Tor). On real Lightning traffic, skewed/unique invoice amounts and narrow CLTV expiry deltas add further correlation even beyond hash matching.

#### B. Future Upgrade (Once Mainstream LN Supports Multi-Hop PTLCs): Hardened Non-Custodial 3-Leaf `PtlcVtxoPolicy` (`0x0d`)
Once Lightning channels deploy Taproot/MuSig2 multi-hop PTLCs, PR 4's bridge upgrades cleanly to **`VtxoPolicy::Ptlc(PtlcVtxoPolicy)` (`VTXO_POLICY_PTLC = 0x0d`)** (`rust/ark-shield-core/src/ptlc.rs`) with **zero `OP_SHA256`, `OP_HASH256`, or `OP_HASH160` opcodes**:

- **Taproot Internal Keypath + Opt-In Split 3-Party 3-of-3 Keypath Adaptor (With `PtlcRefundGuard` & Liveness Caveat):** **3-of-3 `MuSig2(payer, gateway, server)`** — cooperative instant off-chain PTLC settlement. Neither `gateway + server` nor `payer + server` can move funds unilaterally. Standard non-custodial `PtlcVtxoPolicy` uses online cooperative 3-of-3 keypath settlement + Leaf-3 2-of-2 adaptor fallback (where `0-CSV` Leaf 1 safely protects `captaind` after `expiry_height`). An opt-in **split 3-party 3-of-3 keypath adaptor** (`pre_sign_3of3_keypath_adaptor_partial` + `complete_3of3_keypath_adaptor_claim`, each party signing locally with its own secret key and `MuSig2SecNonce::generate_hedged` — no trusted dealer! — recomputing the BIP-341 keypath sighash directly and enforcing `>= 330 sat` P2TR dust) targets an Ark **`PubkeyVtxoPolicy(gateway, server, exit_delta)`** output + **`0 sat` BIP-433 P2A ephemeral anchor** (`ptlc_3of3_presigned_keypath_adaptor_complete_verifies`). **`PtlcRefundGuard` enforces the critical safety rule** that `captaind` MUST NOT grant an off-chain Leaf-1 expired refund if it co-signed a `0-CSV` 3-of-3 keypath claim without Gateway's explicit revocation — with the **honest Gateway-disappearance liveness caveat** that if Gateway disappears permanently without revoking an opt-in pre-signed 3-of-3 claim, `captaind` stays blocked from issuing an off-chain Leaf-1 refund and the payer falls back to Leaf-2 unilateral L1 emergency refund.
- **Explicit Security Fix — NO Unguarded `MuSig2(gateway, server)` Leaf:** An earlier 4-leaf draft included an unguarded `MuSig2(gateway, server) OP_CHECKSIG` claim leaf, which allowed a colluding swap gateway and Ark server to steal the payer's VTXO *without* ever completing the adaptor signature or revealing $t_{\text{ark}}$. That backdoor leaf has been **permanently removed**.
- **Exact Non-Custodial 3-Leaf Tapscript Tree (`depths [1, 2, 2]`, `PtlcVtxoPolicy::NUM_LEAVES = 3`):**
  1. **Leaf 1 (depth 1, `40 B`, ZERO `OP_CSV`) — Cooperative Post-Expiry Refund:** `<expiry_height> OP_CLTV OP_DROP <xonly(MuSig2(payer, server))> OP_CHECKSIG`. Matching `bark`'s `HtlcVtxoPolicy (0x0c)` refund semantics, omitting `OP_CSV` on Leaf 1 is **required** so that after `expiry_height`, `captaind` can safely honor off-chain expired PTLC refunds (sweeping immediately at `confHeight + 0` on L1, beating Leaf 3 by `>= 12` blocks). Lean 4 proves all three confirmation regimes in **`ptlc_three_regime_timelock_partition`** and proves the counterfactual hazard in **`ptlc_leaf1_with_csv_enables_post_expiry_theft`** (putting `CSV(exit_delta)` on Leaf 1 would give a malicious gateway an exclusive `>= 12`-block post-expiry theft window!).
  2. **Leaf 2 (depth 2, `45 B`) — Payer Emergency Refund:** `<expiry_height> OP_CLTV OP_DROP <exit_delta> OP_CSV OP_DROP <xonly(payer)> OP_CHECKSIG`.
  3. **Leaf 3 (depth 2, `38 B`) — Gateway Emergency Adaptor Claim:** `<claim_exit_delta> OP_CSV OP_DROP <xonly(MuSig2(payer, gateway))> OP_CHECKSIG`, pre-signed with a **BIP-327 2-nonce MuSig2 BIP-340 adaptor signature** anchored to $T_{\text{ark}} = t_{\text{ark}} \cdot G$, spending to Gateway + a **`0 sat` BIP-433 P2A ephemeral anchor** (`fee == 0 sat`) with full Tapscript witness & control-block Merkle path construction via **`build_leaf3_tapscript_witness`** for guaranteed CPFP fee-bumping.
- **Strict Key, Exact 3-Regime Timelock Partition & Gateway LN-CLTV Margin (`PtlcVtxoPolicy::validate`, `validate_with_batch_expiry`, `gateway_safe_ln_cltv_max`):** Rejects identity keys, duplicate or opposite x-only keys `(P, -P)`, and enforces **`claim_exit_delta >= MIN_CLAIM_WINDOW` (`12` blocks)**, **`exit_delta >= claim_exit_delta + MIN_CLAIM_WINDOW`**, **`claim_exit_delta + MIN_CLAIM_WINDOW < expiry_height < 500_000_000`**, and **`batch_expiry_height > expiry_height + exit_delta`** (`< 500_000_000`). Lean **`ptlc_three_regime_timelock_partition`** exhaustively partitions every confirmation height `confHeight`:
  - **Regime 1 (`confHeight + claimExitDelta ≤ expiryHeight`):** Leaf 3 (`38 B`) strictly beats Leaf 1 (`40 B`), Leaf 2 (`45 B`), and the enclosing Ark batch sweep.
  - **Regime 2 (`confHeight + claimExitDelta = expiryHeight + 1`):** Exact mempool race tie `leaf1 = leaf3 = expiryHeight + 1`.
  - **Regime 3 (`expiryHeight + 2 ≤ confHeight + claimExitDelta`, covering BOTH the pre-expiry dead-zone `confHeight ≤ expiryHeight` AND all post-expiry `expiryHeight < confHeight`):** `0-CSV` Leaf 1 strictly beats Leaf 3 and Leaf 2 so `captaind` can safely honor off-chain expired refunds.
  - **Gateway LN-CLTV Margin (`ptlc_gateway_ln_cltv_margin_safe` / Rust `gateway_safe_ln_cltv_max`):** Gateways MUST enforce **`lnCltvExpiry + treeConfirmMargin + claimExitDelta ≤ expiryHeight`**, explicitly budgeting **`treeConfirmMargin`** for multi-level TRUC v3 VTXO tree exit depth plus mempool congestion confirmation buffer so unilateral exits always confirm inside Regime 1.
- **AMHL / A2L Hop Blinding & MuSig2 `T`-Binding Interop:** Re-randomizing $T_{\text{ln}} = T_{\text{ark}} + y \cdot G$ across the external gateway (`hop_blind_exact_surjective`) removes all shared hashes and curve points between Ark and Lightning (including closing intra-Ark `payment_hash` correlation!), reducing LN→Ark collusion linkability in the **Synthetic Model** from `4.61%` to **`0.73%`** (`2.05%` at `1%` Tor correlation) and 3-shard MPP correlation from `10.10%` to **`0.00%`** (`0.32%` at `1%` Tor), while skewed real-world LN amounts and CLTV deltas remain timing/amount side-channels. Note that `ark-shield-core` binds `T` via `BarkShield/MuSig2Adaptor/noncecoef/v1` to block multi-session ROS forgery (and consistently rejects `raw_r_eff.is_identity()` across partial sign/verify/agg); production `bark` using `secp256k1-zkp`'s standard `MuSig/noncecoef` must either add this tag or strictly serialize adaptor sessions (`ℓ = 1` per key).

#### Database Migrations
- **Server Postgres (`server/src/database/migrations/V84__private_ln_bridge.sql`):**
  - Additive policy-kind registry entry for `VTXO_POLICY_PTLC = 0x0d` (disabled by default until multi-hop LN PTLCs activate; `HtlcVtxoPolicy` `0x0c` requires zero new server tables).
- **Client SQLite (`bark/src/persist/sqlite/migrations/m0049_private_ln_bridge.rs`) + `indexed_db.rs`:**
```sql
CREATE TABLE bark_lsp_swap_session (
    swap_id         TEXT PRIMARY KEY,
    lsp_endpoint    TEXT NOT NULL,
    lock_mode       TEXT NOT NULL CHECK (lock_mode IN ('htlc', 'ptlc')),
    payment_hash    BLOB,
    adaptor_point   BLOB,
    vtxo_id         TEXT NOT NULL,
    state           TEXT NOT NULL,
    created_at      DATETIME NOT NULL DEFAULT (strftime('%Y-%m-%d %H:%M:%f', 'now'))
);
```

- **Rollback Safety:** `VtxoPolicy::Htlc` (`0x0c`), `ServerHtlcSend`, and `ServerHtlcRecv` remain supported; disabling external-LSP swap routing reverts clients cleanly to `pver = 8`.

---

## 4. Operational Readiness, Telemetry, Liveness & Risk Matrix (`secp256k1` Mainnet)

### 4.1 Mobile RAM, CPU & Bandwidth Impact per PR (Measured `secp256k1` Release Numbers)

| Rollout Stage (`secp256k1` Only) | Client Wire Upload (per Round / Claim) | Client Proving Time (Single-Core) | Client Peak RAM Overhead | Server Verify Cost (per User / 100-User Round) |
| :--- | ---: | ---: | ---: | :--- |
| **Baseline `bark` (`pver = 6`)** | `~0.5 KiB` | `< 1 ms` | Baseline (`~25 MiB`) | `< 0.5 ms` / `< 50 ms` |
| **PR 1 (Client Hygiene + Tor Isolation)** | `+0.3 KiB` *(up to 4 canonical outs)* | `< 2 ms` | `+2–4 MiB` *(extra SOCKS5 circuits; `+15–30 MiB` if embedded `arti`)* | `0 ms` delta (unchanged server) |
| **PR 2 (Blinded Anti-DoS `CMZ14` `secp256k1`)** | **`274 B`** *(unlocked HaShowDirect; `314 B` AntiDoS wire)* / **`395 B`** *(Blind Req)* | `< 1 ms` | `+1 MiB` | `< 1 ms` per LN claim |
| **PR 3 (Interactive Blinded Rounds + `AggBP51` + Radix-4)** | **`~1.7–2.2 KiB`** *(Phase-2 `AggBP51` `m=1..4` = `688–820 B`)* + **`2.0–4.1 KiB`** *(Phase-3 Radix-4 `32×2..4`; `6.5–12.9 KiB` at `100×2..4`)* | `~15–26 ms` *(variable-time reference crate; production `bark` requires constant-time `k256` or `secp256k1-zkp` FFI for NUMS MSM + `ark::musig` for MuSig2)* | `+4 MiB` *(cached `AggBpGens`, RAM-only nonces)* | `~8–23 ms` / `~0.1–0.3 s` (8-core) |
| **PR 4 (Private LN Bridge: `HtlcVtxoPolicy` / Future `PtlcVtxoPolicy`)** | `< 0.5 KiB` *(swap lock + invoice/onion)* | `< 2 ms` *(delegated to `libsecp256k1`)* | `+1 MiB` *(+ RGS graph cache if local pathfinding enabled)* | `< 1 ms` per neutral cosign |

### 4.2 Honest Mobile Liveness Model, `HonestStressMetrics` & Sequential Sybil Stalling

Mobile operating systems suspend background apps within seconds, and embedded `arti` requires ~5–20 s on cold bootstrap (~1–3 s warm circuits). Moreover, exact binomial modeling (`HonestStressMetrics` in `src/simulator.rs`) exposes hard liveness limits on large synchronous MuSig2 rounds:

| Interactive Cohort ($N$) | Per-Attempt Dropout ($p_{\text{drop}}$) | Single-Attempt Completion | `<= 2` Blame Retries (3 Tries) |
| ---: | ---: | ---: | ---: |
| **`32`** | `1.0%` | **`72.50%`** | **`98.11%`** |
| **`32`** | `2.0%` | `52.39%` | `90.17%` |
| **`100`** | `1.0%` | `36.60%` | `75.22%` |
| **`100`** | `2.0%` | `13.26%` | `36.19%` |
| **`500`** | `1.0%` | **`0.66%`** | **`2.06%`** |
| **`500`** | `2.0%` | **`0.004%`** | **`0.02%`** |

- **Cohort Sizing & Asynchronous OAFE Research:** At $N = 500$ even a `1%` honest mobile dropout rate drops single-try completion to **`0.66%`** (`2.06%` across 3 tries; `0.004%` single-try at `2%`). Practical interactive mobile cohorts therefore target **`32–64` users** today (`98.11%` 3-try completion at $N = 32$, $p = 1\%$), while **asynchronous OAFE rounds** (eliminating interactive Phase-3 cosigning liveness) remain an open research direction.
- **Simultaneous vs. Sequential 3-Sybil Stalling (`MAX_BLAME_ROUNDS = 2`) & Fake-Timeout Denomination Diffing:** While `25` simultaneous Sybils stalling attempt 0 are all blamed and banned in `1` abort (`100%` completion), **3 sequential 1-per-attempt Sybils** (1 stalling each of attempts `0, 1, 2`) exhaust `MAX_BLAME_ROUNDS = 2` (`should_client_join_blame_round(3) == false`) and **abort the round** (burning 3 Sybil input VTXOs/fees, an honest privacy-vs-liveness trade-off). Additionally, even with full `restart_blame_round` wiping outputs and mandating fresh `output_pubkey`s, an active malicious `captaind` can still attempt **1-abort fake-timeout denomination-multiset diffing** across attempts to infer an excluded victim's denominations.
- **Three Operational Modes in Production `bark`:**
  1. **Foreground Interactive Blinded Rounds (`AutoRefreshStrategy::SelfSigned` + Shield Mode):** Strictly interactive (`32–64` user cohorts, Phases 0–3, `SigningTree -> TreeSigned -> Finalized`, pre-broadcast flat connector forfeits) to avoid the post-confirm shared-unlock deadlock (`post_confirm_shared_unlock_deadlock`).
  2. **Non-Private Offline Expiry Fallback (`AutoRefreshStrategy::Delegated`):** If a user stays offline near VTXO expiry, stock `bark`'s `AutoRefreshStrategy::Delegated` remains available as an explicit **non-private expiry-safety fallback** so funds are never lost to expiry; delegated outputs are refreshed in the next interactive Blinded Round when online.
  3. **Instant Outbound LN Spends Without Waiting for a Round:** Pre-mixed canonical `Clean` VTXOs fund outbound Lightning payments (`HtlcVtxoPolicy` today / `PtlcVtxoPolicy` future) in one round-trip without waiting for an Ark round.

### 4.3 Staged Rollout, Telemetry Hygiene & Operator Feature Flags

- **CLI / Wallet Flags:** `--shield-mode` (PR 1+), `--shield-spend-policy <strict|multi-clean|urgent-override>` (PR 1+), `--shield-min-anon-set <N>` (default `32`, PR 3+), `--shield-backup-url <url>` (versioned crash-atomic encrypted snapshot storage, paired with PR 2's `GetRoundFilters` before disabling `m/350'/2'`), `--unsafe-xpub-recovery` (explicit opt-in only once staged private recovery disables `RecoverVtxosByXpub`).
- **Operator Flags (`captaind`):** `--enable-blinded-antidos` (PR 2), `--enable-blinded-rounds` (PR 3), `--blinded-round-min-anon-set 32` (PR 3), `--max-round-participation-outputs 4` (tunable), `--blinded-round-tree-fanout 4` (tunable to `8` for large cohorts).
- **Telemetry Sanitization (`server/src/telemetry.rs`, `server/src/ln/node_manager.rs:310`):**
  - Never log raw `invoice`, `payment_hash` paired with `vtxo_id`, `output_pubkey` paired with `input_vtxo_id`, or unbucketed `x-user-agent` in Shield mode.
  - Export aggregate Prometheus counters only: `blinded_round_anon_set_min`, `blinded_round_blame_aborts_total`, `blinded_round_forfeit_duration_ms`, `shield_antidos_verifications_total`, `shield_kvac_verify_duration_ms`.

### 4.4 Pre-Merge Audit Checklist & Risk Mitigation Matrix

| Risk / Failure Mode | Severity | Concrete Mitigation in PRs 1–4 | Fallback / Resume Guarantee | Verification Gate |
| :--- | :---: | :--- | :--- | :--- |
| **Tor `IsolateSOCKSAuth` Stream Reuse (`captaind` or Esplora)** | High | Distinct random `user:pass` per Phase-1, Phase-2, LN, Mailbox, and Esplora session (`server-rpc/src/client.rs:99-126`) | Refuse Phase-2 submission if `socks5_proxy` is unset or shares circuit credentials with Phase 1 | Integration test asserting distinct SOCKS5 auth pairs across Phase 1, Phase 2 & Esplora |
| **Post-Confirm Shared-Unlock Hostage / Theft Deadlock, v29+ Ephemeral Dust & Flat-Connector L1 Footprint** | Critical | Use **interactive pre-broadcast flat connector forfeits** (`InteractiveConnectorForfeitGate`, strict `SigningTree -> TreeSigned -> Finalized` + `RoundPhase::Aborted`, `verify_proposal_and_signed_tree`, Bitcoin Core v29+ PR #30239 `fee == 0 sat` forfeits with `output[0] = vtxo_amount_sat + 330` and `0 sat` P2A); never broadcast `funding_tx` until 100% of forfeits verify; sign ALL internal nodes `nodes[0..]` of the multi-level radix-4 tree (`vsize <= 1,000 vB` per node, `tx_round <= 10,000 vB`); budget flat-connector L1 footprint (`43 * N` vB/round, e.g., `~2,752 vB` at `N = 64`, ~7× stock `bark`, `10 kvB` TRUC parent cap ~230 inputs) + server connector capital + BIP-431 1P1C rules while `tx_round` is unconfirmed | Any holdout transitions to `RoundPhase::Aborted` via `PreBroadcastBlameAbort` blaming the exact culprit; `AutoRefreshStrategy::Delegated` remains non-private offline fallback | Lean 4 `post_confirm_shared_unlock_deadlock` & `connector_forfeit_pre_broadcast_safe` + `bitcoind -regtest` `submitpackage` CI |
| **Mobile Crash / Nonce Reuse** | Critical | Keep `RoundSecretNonces` **strictly RAM-only** with hedged nonces (`MuSig2SecNonce::generate_hedged` / `ark::musig`; no `bark_nonce_wal` on disk) | Crashed app drops unspent volatile nonces and retries later with fresh OS-CSPRNG nonces | `secp256k1_musig` one-shot consumption + `wal_crash_trace_never_reuses_nonce` (for persisted signers) |
| **Loss of Mnemonic Recovery When Disabling Xpub / `m/350'/2'`** | High | Stage disabling `post_recovery_vtxo_ids` (`m/350'/2'`) & `RecoverVtxosByXpub` (`m/350'/0'`) strictly behind (a) `GetRoundFilters(from_round, to_round)` RPC in PR 2 and (b) versioned, crash-atomic seed-encrypted backup (`m/350'/99'/0'`) | Seed-encrypted snapshot restores full state (incl. off-round `arkoor` & LN VTXOs); Tor `GetRoundFilters` scan recovers **round VTXOs only** | `shield_mode_forbids_recovery_mailbox_upload` + restore integration tests |
| **Ark Server Rogue-Key Tagging, Equivocation, or Blame-Loop Intersection** | High | Signed `RoundParams/v6` committing `ppm_per_1000_blocks`, `vtxo_exit_delta`, `wakeup_prefix_bits`, and both value & Anti-DoS `Ipar` + `InputAttest/v4` + `Proposal/v4` + 8-eq `OAFE/HonestIssue/v2` NIZK (`Q/H` Pillar-2 bound) + `OutputInclusionReceipt` (`>= 330 sat`) + `EquivocationFraudProof` + `RoundPhase::Aborted` + full `restart_blame_round` (`MAX_BLAME_ROUNDS = 2`) | Client refuses to forfeit on omission, publishes fraud proof, and exits round if `attempt_seq > 2` (note: 3 sequential Sybils abort 1 round & active malicious `captaind` can still attempt 1-abort fake-timeout denom-multiset diffing) | Lean 4 `honest_issue_nizk_binds_issuer_keys`, `honest_issue_cheating_soundness_bound`, `equivocation_fraud_proof_sound` + `tests/redteam_mitigations.rs` |
| **False-Blame & Last-Signer BIP-327 Nonce Cancellation DoS** | High | **Stateful ASP-last Phase-3 nonce revelation** (`lock_user_tree_nonces_and_reveal_asp_nonce`) + **`Phase3Outcome::NonceCancellationRetry`** + BIP-327 `NonceAgg` infinity sentinel (`R_eff = G`) | Zero honest users falsely banned by an index-0 attacker; retry succeeds cleanly with ASP-last nonces and blames only true stallers/forgers | `tests/audit_fixes_regression.rs` + `test_redteam_pass2_bip327_nonce_cancellation_dos_and_signed_blame_abort` |
| **Small-Cohort Wakeup De-Anonymization & Push Multi-Bucket Fingerprinting** | Medium | Globally committed `RoundParams.wakeup_prefix_bits` (`<= 1,000` users → 6-bit / 64 buckets; `<= 4,000` → 8-bit) + `active_wakeup_prefixes` returning `(bits, bucket)`; grind single mobile bucket via `EphemeralMailbox::generate_in_bucket` (~64 trials = `< 1 ms` for 6-bit buckets) so mobile APNs/FCM push tokens subscribe to 1 coarse bucket (avoiding $\binom{64}{4} = 635{,}376$ 4-bucket fingerprinting), or use Tor/OHTTP polling | Maintains `>= 7` avg users/bucket at 500 users; static reusable `ark1p...` addresses stay linkable without BIP-352 Silent Payments / ECDH scanning | Lean 4 `wakeup_adaptive_6bit_concrete` + `generate_in_bucket` tests |
| **UX Deadlock, Small-Change Freezing & Dust Burn** | Medium | Pragmatic `SpendPolicy` (`StrictSingleClean` default, `AllowMultiClean`, `ExplicitUrgentOverride`); cliff-free `plan_pr1_stock_refresh_outputs` (19-entry palette, zero loss in PR 1, `1_000_200` → 90% cleaned, plus `plan_pr1_stock_refresh_outputs_with_fees`); explicit `unredeemed_dust_burn_sat` accounting in PR 3 & honest UI messaging for fresh `< 656 sat` `RefreshFees` floor | Users can merge multiple `Clean` VTXOs or confirm an urgent override instead of stalling | Lean 4 `rust_pr1_stock_refresh_exact_conservation_and_bounds` + `select_for_ln_send_with_policy` & `plan_pr1_stock_refresh_outputs` tests |
| **Scalar-Multiplication Timing Side-Channels, `libsecp256k1` MSM Gap & Adaptor `T`-Binding** | High | Reference `ark-shield-core` pure-Rust `BigUint`/field/Jacobian arithmetic is **variable-time** (with `Drop` zeroization); production `bark` PRs 1–4 delegate BIP-340/MuSig2 to `libsecp256k1` / `ark::musig`, **require a constant-time curve backend (`k256` or `secp256k1-zkp` FFI) for arbitrary-generator NUMS MSM (`H`, `H_nf`, `BpGens[256]`) in PR 2/3**, and either add `BarkShield/MuSig2Adaptor/noncecoef/v1` or serialize adaptor sessions (`ℓ = 1` per key) | Constant-time curve backends for all secret-key ops in production `bark` | Constant-time backend integration + adaptor serialization / tag check |

#### Pre-Merge Sign-Off Gate (Before Enabling `--shield-mode` by Default)
1. **Formal Verification Gate:** `cd lean && lake build && lake build refinement_oracle && lake env lean -DwarningAsError=true ArkPrivacyLean/AxiomCheck.lean` reports **305/305 audited theorems** (`62` constructive) across **28** pure-Lean proof modules (with compile-time `run_cmd` `AxiomAudit` gate and unconditional `SECP_N` + `P521_N` primality) depending strictly on `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero `Lean.ofReduceBool`, zero warnings (plus **92/92** VCV-io declarations across **10** modules in `lean-vcv/BarkShieldVcv/Audit.lean`).
2. **Rust Cryptographic, Refinement & Audit-Regression Gate:** `ark-shield-verified-core` (`13/13`, actively delegated to by `ark-shield-core`) + `RUSTFLAGS="-D warnings" cargo test --locked --release` (`83/83`) passes **96/96** release tests, **19,500** Rust↔Lean native oracle differential checks across **16 command families** (including `PR1_REFRESH`, `ARB_SEND`, and `MOD500_PAIRS`), **17,339** zero-panic fuzz trials, **9/9** `HA-KVAC` OAFE E2E/red-team tests, **29/29** audit regressions (including P-521 packed66 reserved-bit, 7-spare-bit malleability, parity-free adaptor, `framed_xof_sha256`, and `bark` `v0.9.3+` interactive mailbox / daemon recovery catchup / SNOT global cosigner checks), and **10/10** red-team regressions, plus clean `--no-default-features` (`secp256k1`-only build truly excluding `P-521`, `WHIR-STARK`, `SHRINCS`, `simulator`, `FileWal`; **`20/20` tests**: `12` lib + `8` OAFE, `0` warnings).
3. **Pure-Python Independent Cross-Verification Gate:** `python3 scripts/verify_vectors.py spec/test_vectors.json` passes all **8/8** canonical vector sections (9 JSON vector suites) and **56/56** negative tamper checks (§3=5, §4=5, §5=23, §6=7, §7=5, §8=11; independently recomputing BIP-341 keypath sighashes on `kp3_tx` & `forfeit_tx`, Leaf-3 control-block Merkle path + Tapscript sighash + BIP-340 sig on `adaptor_claim_tx`, **8-eq `OAFE/HonestIssue/v2`** incl. `s_r_iss`, P-521 packed66 Schnorr & parity-free adaptor + reserved-bit / 7-spare-bit `s + n` rejection, `0 sat` P2A / `fee == 0 sat`, `SHRINCS` `Node/v3` & `FORS/Node/v3`, `RoundParams/v6`, `plan_pr1_stock_refresh_outputs`, Section 6 WHIR-PCS + Transcript + Sumcheck-Transition verification, Section 7 stealth/mod-500, and Section 8 `HA-KVAC` OAFE).
4. **Live `bark` Regtest Harness:** Cross-version regtest suite (`pver = 6`, `7`, `8`, `9` clients sharing one `captaind` instance, native SQLite + `IndexedDB`, plus Bitcoin Core v29+ `bitcoind -regtest` `submitpackage` validation of TRUC v3 ephemeral-dust forfeits and multi-level radix-4 trees) passes emergency exits, pre-broadcast holdout Blame Rounds (`restart_blame_round`), `GetRoundFilters` + versioned seed-encrypted snapshot restore, and external-LSP Lightning sends/receives.

---


### Dual-Key Stealth Recovery (`m/350'/3'/{0,1}'`) & `RoundFilterEntry` Extension

- **Normative BIP-32 paths:** `b_scan` derives from `m/350'/3'/0'`, and `b_spend` derives from `m/350'/3'/1'`.
- **Protobuf extension (`GetRoundFilters`):** Because `gcs_filter` over `output_pk` alone cannot match `P = B_spend + H(... || e·B_scan || ... )·G` from a BIP-39 mnemonic, `RoundFilterEntry` carries `repeated bytes ephemeral_pubkeys` (33-byte compressed non-identity `E_j`, mandatory on every output including self-refreshes) plus optional `bytes view_tags` (1 byte per output).
- **Mobile scan budget:** At 128 outputs/hour, scanning takes `~37 MB/year` of compressed `E_j` download and `~1.12M` ECDH scalar multiplications/year (1-byte view tags cut point additions 256×).
- **Pre-blinding board guard & polling:** `board.rs:240-255` validates the unblinded 33-byte `MailboxIdentifier` before `.to_blinded(...)`; `board.rs:222` calls `post_recovery_vtxo_ids([board.vtxo_id])` (`m/350'/2'`, gated when Shield mode is on), and throwing away the ephemeral board mailbox relies on `sync_pending_boards()` (`daemon/mod.rs:522`) polling rather than `BoardVtxoCreated` push.

## Appendix A: Optional Post-Quantum Research Appendix (NOT Bundled into `bark` PRs 1–4)

The trait boundaries in `rust/ark-shield-core` (`PrimeGroup`, `ReceiptSigner`, `AnonCredentialBackend`, `LockMode` — gated behind Cargo features `p521` and `pq-research`, truly excluded under `--no-default-features` including `ShrincsHashSigner` and `PersistentShrincsWal`) also implement and benchmark two optional post-quantum research tracks. **Neither Stage 2 nor Stage 3 is bundled into `bark` PRs 1–4**; they are preserved here for future evaluation once Bitcoin L1 post-quantum migration standards mature (see [`ARCHITECTURE.md`](./ARCHITECTURE.md) §4 for complete analysis):

1. **Optional Stage 2 — Off-Chain `NIST P-521` HNDL Hardening (Zero Bitcoin Soft Forks):**
   - Motivations: While Pedersen commitments and CMZ14 `Show` presentations are information-theoretically hiding forever (`pedersen_perfect_hiding_equiv`, `kvacShow_full_issuer_unlinkability_perfect`), Phase-1 ElGamal blind-issuance ciphertexts are only DDH-hiding — vulnerable to Harvest-Now-Decrypt-Later (HNDL) quantum decryption if archived.
   - Measured off-chain sizes on `P521Group`: `HaShowDirect` = `546 B` unlocked / `679 B` locked, `BulletproofRange51` = `1,402 B`, `AggregatedBulletproof51` = `1,536 B` (`m = 2`) / `1,670 B` (`m = 4`), `P521SchnorrSigner` = `132 B` packed66 (`66 B` `[y000000x]` pk, strict `< P521_N` blocking 7-spare-bit malleability, 66-byte `framed_xof_sha256` (`TV ∈ (2^{-263}, 2^{-262})`, `98 B` `< 2^{-265}`), parity-free packed66 adaptors), `RoundParams/v6` = `942 B`. Runs purely off-chain between clients and Ark server while keeping L1 Taproot on `secp256k1` (note: reference Rust `p521_group.rs` is variable-time and requires a hardened constant-time backend before any production use).
2. **Optional Stage 3 — Pure-SHA-256 Post-Quantum Credentials (`WHIR-STARK`) & Hash Signatures (`SHRINCS`):**
   - **Zero-ECC, Zero-Lattice Vouchers:** Depth-10 (`1,024`-leaf) salted SHA-256 Merkle tree proved with a custom KoalaBear $\mathbb{F}_{p^5}$ `WHIR-STARK` (`log_w = 18`, domain-separated `MERKLE_NODE_IV = SHA256("BarkShield/WHIR/MerkleNode/IV/v1")`, proved 4-way distinct from `SHA256_IV`, `PQ_SER_IV`, `PQ_NODE_IV` in Lean `pq_domain_ivs_4way_distinct`).
   - **Measured `log_w = 18` Prototype Metrics (`queries = [44, 28]`, `pow_bits = [28, 22]`):** **`~65.5–66.7 KB`** proof (`~66.3 KB` vector in `spec/test_vectors.json`), **`265–293 MiB`** isolated prover Peak RSS, **`~263–296 ms`** prove, **`~4.1 ms`** single-core verify (`~256 ms` estimated for 500 proofs on 8 cores).
   - **Honest End-to-End QROM & Algebraic Soundness Boundaries (Lean 4 Machine-Checked):**
     - **(a) 100-Bit Joint-Grover QROM Applies ONLY to STIR Query+PoW Rounds (`whir_stir_query_rounds_joint_grover_100bit`):** End-to-end QROM on the current $\mathbb{F}_{p^5}$ + 256-bit SHA-256 prototype is **NOT** 100 bits; it is bounded by **(i)** **~76-bit Grover** (`< 2^{77}`) on 0-PoW degree-5 $\mathbb{F}_{p^5}$ LogUp-GKR sumchecks and **~68.5-bit** (`> 2^{-69}`, true `totalFieldNum = 270,809`, zero Round-0 OODs; `< 2^{-136}` classical upper bound) CMS19 QROM state-restoration across interactive $\mathbb{F}_{p^5}$ field rounds (`whir_f5_sumcheck_qrom_grover_bottleneck`), **(ii)** the generic **BCIKS20 proximity-gap ceiling** across BOTH Round 0 (`2^64`) AND Round 1 (`2^70` covering `2^{69.5}` via fixed odd-`invRateLog2` ceiling; `bciks20_f5_vs_f6_vs_f7_vs_f9_domain_ceiling`, `domainBciks130_impossible_f5/f6`, `whir_cl128_classical_field_and_query_bound`, `whir_cl128_f7_classical_soundness_unconditional`, `bciks20_with_eta_slack_f7_vs_f8`): generic BCIKS20 error fails classical `Cl128` on both $\mathbb{F}_{p^5}$ and $\mathbb{F}_{p^6}$, discharges unconditionally on **$\mathbb{F}_{p^7}$** without $\eta^{-3}$ slack, is borderline on $\mathbb{F}_{p^7}$ (`≈ 2^{-128.9}`) vs. **`< 2^{-158}`** on **$\mathbb{F}_{p^8}$** under `slackBits = 18` ($\eta^{-3}$), and requires **$\mathbb{F}_{p^9}$** (`domainBciks204_f9`) for bare `2^70` `Pq100` (while `18`-bit $\eta^{-3}$ slack requires **$\mathbb{F}_{p^{10}}$** for `≤ 2^{-204}` classical), and **(iii)** the **85.3-bit BHT quantum collision ceiling** (`< 86` bits, `(2^{85})^3 < 2^{256} < (2^{86})^3`) on 256-bit SHA-256 Merkle digests (`sha256_bht_quantum_collision_bound`).
     - **(b) Empirical Exact `whir_prove_chained` ZK Rank Check:** Zero-knowledge of the structured subcube blinding layout at `log_w = 18` is checked empirically across 16 Layer-2 trials matching `whir_prove_chained` exactly (zero fake Round-0 OODs, exact Round-`r` structured `cur_weight`, including `extra_sparse` at `sc3_mask_start = 163,689`, **`16/16 FULL RANK`**: `Pq100` **`865/1024`**, `Cl128` **`613/1024`**, `Cap128` **`443/1024`** in `verify_whir_zk_joint_rank`), NOT an unconditional MDS proof (Lean's WHIR HVZK theorems remain conditional on an independent uniform mask / full-rank linear map `M`, not proving full-rankness of `subcube_blind_start`).
   - **Hardened Height-11 `SHRINCS` Receipts (`Node/v3` & `FORS/Node/v3`, 128-Bit Classical / 64-Bit Grover PQ):** `SHRINCS_TREE_HEIGHT = 11` (**`2,048` stateful leaves** — covering 500 users × 4 outputs — using `BarkShield/SHRINCS/Node/v3` binding `(tree_height, node_idx)`, **`1,461 B`** stateful signature, `48 B` pk with `16 B pk_seed`, `RoundParams/v6` wire = **`1,913 B`**, `OutputInclusionReceipt` wire = **`1,593 B`**, returning a clean `Err` on leaf exhaustion via `try_sign_digest`) paired with a **strictly one-time-only** FORS emergency fallback (**`2,369 B`**, upgraded to **`BarkShield/SHRINCS/FORS/Node/v3`** binding `node_idx`, tracked durably in `PersistentShrincsWal` delegating to `ShrincsWalCore` and proved in Lean `shrincs_wal_fors_at_most_once`). Both `ShrincsHashSigner` and `PersistentShrincsWal` are truly gated behind `pq-research`. **Honest PQ level:** **BOTH** stateful WOTS+C (`WOTS_HASH_LEN = 16`, `n = 16`) AND 1-time FORS (`FORS_ELEM_LEN = 16`) provide **128-bit classical / 64-bit Grover PQ** query security (`n = 24` or `n = 32` byte elements are required for 96–128-bit Grover query security). For operators requiring stateless multi-signature issuance without stateful leaf counters, standard **SLH-DSA (FIPS 205 / SPHINCS+)** is recommended instead of FORS.
   - **L1 Dependency:** Quantum-safe L1 emergency exits require Bitcoin consensus deployment of hash-based spend paths (e.g., BIP-360 `P2MR` + `SHRINCS` / covenants such as `OP_CTV` or `OP_TXHASH`).
