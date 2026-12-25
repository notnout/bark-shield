# Privacy Measures for Wallet Apps Using the Unmodified `bark` SDK

This guide covers what an application consuming the **unmodified upstream `bark` SDK (`02ccef15`, `v0.9.3+`)** can do today — without forking `bark` or changing `captaind` — and where those client-only measures stop.

- **Meaningful gains against:** merchants, counterparties, external Lightning routers, public Esplora operators, and passive chain analysts.
- **Hard ceiling against `captaind` itself:** unmodified `bark` still links round inputs to outputs via `SubmitPayment` / `SubmitRoundParticipation` and per-user `hArk` `unlock_hash` values, and unconditionally sends `wallet.mailbox_identifier()` in rounds and boards. Closing those requires a client-side `bark` patch ([`BARK_INTEGRATION.md`](./BARK_INTEGRATION.md) PR 1) and server protocol upgrades (PR 2–4 / [`OAFE.md`](./OAFE.md)).

---

## 1. Multi-Seed Compartmentalization (Highest-Leverage Lever)

Upstream `bark` has **no coin-control or taint-filtering API** on `send_arkoor_payment` or `pay_lightning_invoice` (`LightningSendOptions` only exposes `wait` and `retry_for`), and `InputScanner` sorts strictly by `(expiry_height, Reverse(exit_depth))`. In addition, upstream `bark` always derives a single static mailbox (`m/350'/1'`) and recovery mailbox (`m/350'/2'`) per `WalletSeed`.

**What the app can do:** derive multiple independent 64-byte sub-seeds from one master BIP-39 mnemonic (using BIP-85 or domain-separated HMAC-SHA512) and manage separate `bark::Wallet` instances with separate databases:

- **Boarding / Pre-Mix** — receives L1 boards and pending swaps.
- **Clean Spend** — holds canonical-denomination VTXOs ready for outbound payments.
- **LN Receive / Quarantine** — isolates inbound Lightning claims and odd-sat change.
- **Burner / Per-Counterparty** — optional short-lived compartments for high-privacy flows.

```rust
// Each compartment gets its own WalletSeed, datadir/DB, lock manager,
// InputScanner pool, m/350'/1' mailbox ID, and m/350'/2' recovery ID.
let seed = WalletSeed::new_from_seed(network, &compartment_seed_64);
let wallet = Wallet::open(network, seed, config, OpenWalletArgs {
    datadir: Some(compartment_dir),
    create_if_not_exists: true,
    skip_recovery: true, // defaults to false (bark/src/lib.rs:869, 890); prevents auto-recovery on create
    run_daemon: false,   // app drives sync/refresh/exit explicitly (see Section 3)
    ..Default::default()
}).await?;
```

*(If you prefer explicit creation, `Wallet::create(...)` at `bark/src/lib.rs:1332` returns `anyhow::Result<()>`, not a `Wallet`, so follow it with `Wallet::open(...)` at `bark/src/lib.rs:1406`. With `run_daemon: false`, your app must explicitly drive refreshes and `wallet.progress_exits().await?` so VTXOs never expire.)*

**Why it helps:**
- Prevents `InputScanner` from co-spending boarded funds, LN change, and inbound LN claims together.
- Gives each compartment distinct `m/350'/1'` and `m/350'/2'` mailbox identifiers.

**Honest caveat:** moving funds between compartments via rounds or arkoor on stock `captaind` is still visible to `captaind`, so compartmentalization primarily prevents cross-activity merging inside the wallet and separates third-party observers and recipients.

---

## 2. Disable Sibling Change Key Reuse (`change_vtxo_split_factor = 1`)

Upstream `bark` defaults to `Config::change_vtxo_split_factor = 2` (`bark/src/config.rs:434, 482`). When splitting change on arkoor (`bark/src/actions/arkoor_send.rs:270`), HTLC sends (`bark/src/actions/htlc/send.rs:367`), Lightning sends (`bark/src/actions/lightning/pay.rs:449`), or offboards (`bark/src/actions/offboard.rs:503`), `bark/src/arkoor.rs:255-262` assigns the **same `change_pubkey`** to every sibling change piece.

```rust
config.change_vtxo_split_factor = 1;
```

Setting it to `1` removes sibling change pubkey reuse immediately on unmodified `bark`. By itself, it does **not** fix LN send change reusing `send.htlc_key` (`bark/src/actions/lightning/pay.rs:451`) or LN receive claim reusing the `ServerHtlcRecv` key — those are hardcoded inside `bark`. However, `create_htlc` (`bark/src/actions/htlc/send.rs:347-351`) already derives distinct `refund_keypair`, `change_key_index`, and `refund_dest_key_index`, so pairing `change_vtxo_split_factor = 1` with Section 4 (`create_htlc` external swaps) avoids both G1 and G2 on outbound Lightning payments.

---

## 3. Manual Single-Input Canonical-Denomination Refreshes

Stock `Wallet::refresh_vtxos` / `build_refresh_participation` merges multiple input VTXOs into **one single odd-sat output**, linking unrelated inputs and exposing exact amount fingerprints.

**What the app can do:**
1. Disable early background refreshes and avoid coarse `Wallet::sync()`:
   ```rust
   config.auto_refresh_strategy = AutoRefreshStrategy::Disabled; // disables early refreshes only (bark/src/config.rs:81)
   config.daemon.manual_sync = true; // app drives sync timing explicitly (or run_daemon: false in OpenWalletArgs)
   ```
   **Important upstream trap:** `AutoRefreshStrategy::Disabled` only disables *early* refreshes; **scheduled delegated refreshes still run at their scheduled height**. Moreover, `Wallet::sync()` **unconditionally** calls `catchup_recovery_vtxos()` (`bark/src/lib.rs:2303`, posting `m/350'/2'` recovery IDs) and `flush_refresh_schedule_after_round()` (`bark/src/lib.rs:2310`, submitting scheduled delegated multi-VTXO consolidations to `captaind`) even when `auto_refresh_strategy == AutoRefreshStrategy::Disabled` and `daemon.manual_sync == true` or `run_daemon == false`.

   To stay fully off those code paths on unmodified `bark`, call the **granular public sync methods** directly instead of `wallet.sync()`:
   - `sync_mailbox()`, `sync_pending_boards()`, `sync_pending_rounds()`
   - `sync_pending_arkoor_sends()`, `sync_pending_arkoor_receives()`, `sync_pending_htlcs()`, `sync_pending_offboards()`
   - `sync_exits()`, `sync_force_exited_vtxos()`, `sync_onchain()`

   *(If you still call `wallet.sync()`, manually refresh every VTXO well before `expiry_height - vtxo_refresh_schedule_margin`, and clear any queued delegated rounds with `wallet.cancel_all_pending_rounds().await?` at `bark/src/round/mod.rs:2847`.)*
2. Refresh **one VTXO at a time** using the public `Wallet::join_next_round` API (`bark/src/round/mod.rs:2146`), splitting `net_sat = vtxo.amount() - fee` (after subtracting `RefreshFees`, matching `bark/src/lib.rs:2574-2582`) into up to `4` outputs (`max_round_participation_outputs` default on stock `captaind`):
   - Up to `3` canonical `1-2-5` denominations from `500_000_000` down to `500` sat (`500`, `1_000`, `2_000`, `5_000`, `10_000`, `20_000`, `50_000`, ...).
   - At most `1` explicit remainder output (`>= 330` sat `VTXO_DUST` floor).
   - If the greedy remainder falls in `1..=329` sat, step down one canonical output and re-decompose `last_denom + remainder - 330` so the remainder is `>= 330` sat and 100% of satoshis are conserved (matching `plan_pr1_stock_refresh_outputs` in [`DESIGN.md`](./DESIGN.md)).
   - Assign a fresh keypair from `wallet.derive_store_next_keypair().await?` to **every** output `VtxoRequest`.

```rust
let full_vtxo = wallet.get_full_vtxo(vtxo_id).await?;
let tip = wallet.chain().tip().await?;
let ark_info = wallet.require_ark_info().await?;
let fee = ark_info.fees.refresh.calculate([VtxoFeeInfo::from_vtxo_and_tip(&full_vtxo, tip)])?;
let net_sat = full_vtxo.amount().checked_sub(fee)
    .ok_or_else(|| anyhow::anyhow!("refresh fee exceeds VTXO amount"))?
    .to_sat();
// Plan canonical 1-2-5 amounts + optional remainder (>= 330 sat VTXO_DUST) summing to net_sat.
let planned_amounts = plan_canonical_outputs(net_sat)?;

let mut outputs = Vec::new();
for amount_sat in planned_amounts {
    let (kp, _idx) = wallet.derive_store_next_keypair().await?;
    outputs.push(VtxoRequest {
        amount: Amount::from_sat(amount_sat),
        policy: VtxoPolicy::new_pubkey(kp.public_key()),
    });
}
let participation = RoundParticipation {
    inputs: vec![full_vtxo],
    outputs,
    unblinded_mailbox_id: None,
};
// join_next_round only queues the intent and returns a locked StoredRoundState.
let state = wallet.join_next_round(participation, None).await?;
drop(state); // or state.unlock() before driving the round
// Required when run_daemon: false or config.daemon.manual_sync = true:
wallet.participate_ongoing_rounds().await?;
```

**Important upstream warning:** even when you pass `unblinded_mailbox_id: None`, upstream `bark` (`bark/src/round/mod.rs:1116, 1151`) ignores that field during interactive submission and still sends `wallet.mailbox_identifier()`. Combined with Section 1 (separate seeds per compartment), each compartment at least uses its own mailbox ID rather than one global ID across all activity.

---

## 4. Route External Lightning Payments via Neutral HTLC Swaps

Calling `Wallet::pay_lightning_invoice` sends the raw BOLT11/BOLT12 invoice, payee destination, and `payment_hash` directly to `captaind`.

Upstream `bark` already exposes public `Wallet::create_htlc` and `Wallet::claim_htlc` (`bark/src/htlc.rs:136, 199`) using neutral 3-party `HtlcVtxoPolicy` (`0x0c`):

- **What the app can do:** swap Ark VTXOs through an **external Lightning LSP / submarine swap provider** over Tor using `create_htlc` / `claim_htlc`, so `captaind` never sees the merchant invoice or destination node.
- **MPP shard hygiene:** never send two same-`payment_hash` shards through the same swap gateway / LSP.
- **Honest limitation:** `HtlcVtxoPolicy` (`0x0c`) still exposes `payment_hash` on the VTXO policy. This hides external invoice/destination metadata from `captaind`, but it does **not** prevent `captaind` from correlating an intra-Ark `0x0c` send to an intra-Ark `ServerHtlcRecv` with the same `payment_hash`.

---

## 5. Network, Chain-Source, Address, Backup & Timing Hygiene

- **Dedicated Tor `SocksPort` per compartment:** enable the `socks5-proxy` feature and set:
  ```rust
  config.socks5_proxy = Some("socks5h://127.0.0.1:9051".into()); // unique port per compartment
  ```
  Use **separate local Tor `SocksPort` listeners** rather than relying on `user:pass` `IsolateSOCKSAuth` URLs — upstream `server-rpc/src/client.rs:120` currently hardcodes `auth: None` and ignores SOCKS5 credentials. Also note two proxy routing details: `bark/src/proxy.rs:19-38` bypasses `socks5_proxy` for localhost (`localhost`, `127.0.0.1`, `::1`), and a non-localhost `esplora_address` shares the same `socks5_proxy` port as `captaind` (`bark/src/lib.rs:1486, 1648`). Configure Tor `SocksPort <port> IsolateDestAddr IsolateDestPort` per compartment (or use a self-hosted `bitcoind_address`).
- **Self-hosted chain source:** set `config.bitcoind_address` (or a private Esplora server reached over Tor) instead of a public Esplora endpoint that observes your IP and queried scriptPubKeys.
- **Generic `user_agent`:** leave `config.user_agent = None` so `server-rpc/src/client.rs:480-481` sends the stock default `bark/<CARGO_PKG_VERSION>`, keeping the app inside the default `bark` cohort instead of fingerprinting your wallet.
- **Fresh addresses only:** call `wallet.new_address().await?` (`bark/src/lib.rs:1291-1301`) for every receive; never reuse an `ark1p...` address or static invoice. Note that `new_address()` blinds `wallet.mailbox_identifier()` so **payers and merchants** cannot link addresses, **but `captaind` (holding the mailbox private key) can still unblind them back to that compartment's `m/350'/1'` mailbox ID**.
- **Encrypted app-layer backups instead of `RecoverVtxosByXpub`:** back up the master mnemonic (or compartment sub-seeds) plus local VTXO/derivation state to an encrypted external store (WebDAV, encrypted cloud object storage, or NIP-44 Nostr events) so restore does not need to upload `m/350'/0'` xpubs to `captaind`.
- **Decouple timing:** add randomized delays between L1 board confirmation, canonical-denom refresh, and outbound sends rather than chaining them immediately back-to-back.
- **Stay aware of dust and expiry:** canonical `1-2-5` splits + quarantine temporarily freeze odd-sat change until refreshed, and fresh expiry-weighted `RefreshFees` price out single-input change below ~`656 sat` (`150 sat` base + `8,000 ppm` + `500 sat` min canonical output).

---

## 6. Boundary Matrix: Unmodified SDK vs. `bark` Patch vs. Server Upgrades

| Privacy Leak / Capability | (A) Unmodified `bark` SDK (This Guide) | (B) Client-Only `bark` Patch ([PR 1](./BARK_INTEGRATION.md)) | (C) `captaind` Upgrades ([PR 2–4](./BARK_INTEGRATION.md) / [`OAFE.md`](./OAFE.md)) |
| :--- | :--- | :--- | :--- |
| Cross-activity VTXO mixing | Mitigated (separate `Wallet` seeds) | Solved (`VtxoTaint` + `SpendPolicy`) | Solved |
| Sibling arkoor/HTLC change reuse (G2) | Solved (`change_vtxo_split_factor = 1`) | Solved (fresh key per split piece) | Solved |
| Odd-sat single-output refreshes (G5) | Mitigated (manual 1-in `join_next_round`) | Solved (built-in cliff-free planner) | Solved (hidden N-to-M `HA-KVAC` reissue) |
| External LN invoice/destination to `captaind` (G8) | Mitigated (`create_htlc` + external LSP; also avoids G1 + G2 with `split_factor = 1`) | Same | Solved + PTLC (`0x0d`) future |
| Public Esplora / IP correlation | Mitigated (Tor `SocksPort` + `IsolateDestAddr IsolateDestPort` + own `bitcoind`) | Solved (`IsolateSOCKSAuth` per circuit) | Solved |
| LN send change reusing `htlc_key` (G1) | **Cannot fix** on `pay_lightning_invoice` (avoided via `create_htlc` external swap) | Solved (`pay.rs` fresh `change_keys`) | Solved |
| LN receive claim reusing `ServerHtlcRecv` key (G3) | **Cannot fix** | Solved (`receive.rs` separate claim key) | Solved |
| Static `m/350'/1'` mailbox in rounds/boards (G4) | Mitigated (1 mailbox per compartment; `captaind` unblinds `new_address()`) | Solved (ephemeral / omitted) | Solved (single-bucket wakeups) |
| `Wallet::sync()` `m/350'/2'` auto-recovery & delegated refresh (G4) | Mitigated (skip `Wallet::sync()`, call granular `sync_*` methods; 1 ID per compartment) | Staged gate (`shield_mode` + `GetRoundFilters` + backup) | Solved (`GetRoundFilters` RPC) |
| `captaind` linking round inputs → outputs (G6) | **Cannot fix** | **Cannot fix** | Solved (`OafeCoordinator` / `WsArkCoordinator`) |
| Unlinkable inbound LN Anti-DoS (G7) | **Cannot fix** | **Cannot fix** | Solved (`314 B` unlocked `HA-KVAC` ticket) |
| Intra-Ark `payment_hash` linkage (G8) | **Cannot fix** on `0x0c` | **Cannot fix** on `0x0c` | Solved (`bshield1:` rounds / PTLC `0x0d`) |
