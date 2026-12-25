# Oblivious Adaptor-for-Forfeit Exchange (`HA-KVAC` OAFE)

> **In plain terms:** OAFE lets Ark users refresh into unlinkable new coins asynchronously—with zero connector outputs. Your new anonymous coin starts locked with a blinded version of your forfeit secret. Whenever you forfeit your old coin, you unlock your new one—no holdouts, no server linking.

> **Scope:** Integrated into `ark-shield-core` (`rust/ark-shield-core/src/kvac.rs` + `rust/ark-shield-core/src/oafe/`), serialized in canonical `BSHW\x01` (`wire.rs`), cross-verified in pure Python 3 (`scripts/verify_vectors.py` Section 8), and formally verified across **25 pure Lean 4 declarations** (`OafeHaKvac.lean`, `OafeAdaptor.lean`, `OafeRoundSafety.lean`; zero Mathlib, zero `sorry`, zero `native_decide`).
> **Cryptographic basis:** Pure `secp256k1` on Bitcoin mainnet (generic over `PrimeGroup`, also verified on `NIST P-521`), zero Bitcoin soft forks, and zero new assumptions beyond CMZ14 AGM + DDH + BIP-340 / MuSig2 ROM.

---

## 1. Problem Addressed

In hash-locked Ark (`hArk`), users forfeit old VTXOs asynchronously after `tx_round` confirms. Prior Lean proofs (`SessionSafety.lean`) established a two-horned impossibility for naive post-confirmation `hArk` privacy:

1. **Per-user `unlock_hash` leaks the permutation:** Assigning distinct unlock hashes links Phase-1 inputs to Phase-2 outputs at forfeit time (`hark_per_user_unlock_leaks_permutation`).
2. **Shared post-confirmation unlock deadlocks on 1 holdout:** Sharing one `round_unlock_preimage` traps `N - 1` honest users if withheld (`honestHostage`) or lets a holdout double-spend if released (`serverTheft`) (`post_confirm_shared_unlock_deadlock`).

Bark-Shield's baseline interactive pre-broadcast flat-connector gate (`connector_forfeit_pre_broadcast_safe`) avoids both horns at two costs:
- **L1 connector bloat:** `+43 vB/input` on `tx_round` (`2,906 vB` at `N = 64`; `21,654 vB` at `N = 500`, hitting BIP-431's `10 kvB` TRUC v3 parent limit around `~230` inputs).
- **Interactive mobile dropout:** Under `1%` per-attempt dropout and `<= 2` retries (`3` tries), completion falls from `98.11%` (`N = 32`) to **`2.06%` (`N = 500`)**; 3 sequential stallers abort the round.

`HA-KVAC` OAFE eliminates both costs while keeping per-user bandwidth `O(1)` independent of round size `N`.

---

## 2. Protocol Design (`rust/ark-shield-core/src/oafe/`)

### 2.1 Hardened Lock-Optional Credential Format (`src/kvac.rs`)

Global issuer parameters committed in round params:
- `C_x0 = x0 * G + x0_blind * H`
- `X1 = x1 * H`, `X2 = x2 * H`, `X3_g = x3 * G`, `X3_h = x3 * H`

A credential on `(m1, m2)` locked to `lock_point = alpha * Y_batch + beta * G` is:

```text
U = b * G
V = (x0 + x1 * m1 + x2 * m2) * U + x3 * lock_point
```

Security hardenings built into `ark-shield-core::kvac` & `ark-shield-core::oafe::round`:
- **Fresh ElGamal re-randomization (`r_iss`)** in `E1_tilde` and `E2_tilde` blocks `e1_tilde` linear inflation.
- **Issuer-additive nullifier shift (`s_asp != 0`)** (`m2 = nu + s_asp mod q`) blocks sibling-credential subtraction.
- **Key-mode isolation (`HaKeyMode::{Locked, Unlocked}`):** locked OAFE keys refuse unlocked issuance/verify and vice versa; `ha_verify_show_direct` takes explicit `expect_locked: bool`.
- **Explicit `prove_y_dlog` & 8-eq `HonestIssueProof`** binds global `X3_g / X3_h` and optional `dlog_G(Y_batch)`; Phase 2a requires `s_y == 0` and exact `resp.y_pt == expected_lock_point`.
- **Additive adaptor blinding (`T = z * lock_point + delta * G`)** + Pedersen `C_V` blinding (`r_v * G`) gives exact 0-bit post-extraction unlinkability.
- **Stateful `OafePhase` barriers & context binding:** enforces `CollectingInputs -> CollectingOutputs -> ProposalPublished -> Finalized`, `min_anon_set`, `MAX_ROUND_ITEMS`, signed `fee_per_input_sat` (`ppm_per_1000_blocks == 0`), BIP-340 input ownership proofs (`BarkShield/OAFE/InputAttest/v1`), output-bound `phase2b_context_for_output(out_pk, eph_pk)`, idempotent Phase-2a/2b retry caches, proposal freeze before Phase 3/4, BIP-65 height limits (`< 500_000_000`), and `asp_sweep_spk`-bound verify-before-consume Phase-4 sessions.
- **Stateful single-use `asp_nonce`** derives anti-cancellation merge weights (`BarkShield/OAFE/MergeWeight/v1`).
- **Strict input validation & `Drop` zeroization:** rejects identity points, `user_pk` in `{H, H_nf}`, revealed-`m1` with `resp_m1 != 0`, out-of-range amounts `>= VALUE_BOUND`, and `V == O`.

### 2.2 Four-Phase Flow (`round.rs`, `tx.rs`)

```mermaid
sequenceDiagram
  autonumber
  participant W as "User Wallet"
  participant T1 as "Tor Circuit #1"
  participant T2 as "Tor Circuit #2"
  participant S as "ASP / Coordinator"
  participant L1 as "Bitcoin L1"

  Note over W,S: Phase 1 - Input Batch Registration (single Y_batch)
  W->>T1: HaBlindIssueRequest(user_pk, ct1(m1), ct2(nu)) + old VTXO outpoints
  T1->>S: Verify asp_pk, unique outpoints, dust bounds, total < VALUE_BOUND
  S-->>W: Y_batch, s_asp, U, E1_tilde(r_iss), E2_tilde(r_iss, s_asp), 8-eq HonestIssueProof
  W->>W: Verify 8-eq proof & expected Y_batch, unblind V

  Note over W,S: Phase 2a - Optional OafeReissue (1..16 in -> 1..4 out)
  W->>T2: HaShowHidden + AggregatedBulletproof51 + ct1-Pedersen DLog bind + asp_nonce
  T2->>S: Consume asp_nonce, verify proofs, unique nullifiers, T_comb != O
  S-->>W: Fresh (s_asp_j, r_iss_j) credentials locked to expected_t_comb (s_y = 0)

  Note over W,S: Phase 2b - Anonymous Output Registration (reveal_m1 = true)
  W->>T2: HaShowDirect(m1, U', C_m2, nf, C_V, T_j = z*lock + delta*G)
  T2->>S: Verify 3-eq Sigma proof & record nullifier

  Note over S,L1: Phase 3 - Non-Interactive tx_round (0 connectors, 154 vB)
  S->>L1: Broadcast TRUC v3 tx_round (tree root + optional ASP change)
  S-->>W: Publish HarkAdaptorLeaf tree + all M adaptor pre-sigs publicly
  W->>W: verify_all_leaf_adaptors() before any forfeit

  Note over W,S: Phase 4 - Async Post-Confirm ASP-First MuSig2 Forfeits
  W->>W: Enforce OAFE-Expiry-Guard (checked_add overflow safe)
  W->>T1: user_pub_nonces[0..m]
  S-->>W: asp_pub_nonces + asp_adaptor_part_sigs (MuSig2SecNonce moved & dropped)
  W->>W: Verify ASP partials & persist ForfeitWalEntry (AdaptorPreSig)
  W->>T1: user_adaptor_part_sigs[0..m]
  S->>S: Match stored_user_nonces, verify, aggregate & complete ff_tx
  S-->>W: y_batch (32 B) -> unlock all k leaves via t_j = alpha_j*y_batch + beta_j
```

### 2.3 On-Chain TRUC v3 Scripts (`tx.rs`)

- **`tx_round` (TRUC v3):** `1` input + `1` VTXO tree root + optional `1` ASP change output (**`154 vB` constant**, zero flat connectors).
- **`HarkAdaptorLeafPolicy` (Taproot):**
  - Internal key: `MuSig2(user_pk, asp_pk)` (`KeyAggContext::aggregate_unique`)
  - Leaf 0 (expiry sweep): `OP_CLTV(expiry_new) OP_DROP <asp_pk_xonly> OP_CHECKSIG`
  - Leaf 1 (adaptor unlock): `<user_pk_xonly> OP_CHECKSIGVERIFY <asp_pk_xonly> OP_CHECKSIG`
  - Claim tx: TRUC v3 `fee == 0 sat` + `0 sat` BIP-433 P2A anchor (`vsize <= 1,000 vB`), 4-element Tapscript witness verified on `libsecp256k1`.
- **`OldVtxo` forfeit tx (`ff_tx`):** TRUC v3 keypath spend to ASP sweep output + `0 sat` P2A anchor (`fee == 0 sat`, `vsize <= 1,000 vB`), zero flat connector input.

### 2.4 Critical Safety Guards

1. **`OAFE-Single-Root-Forfeit`:** Never merge credentials from two distinct nonzero Phase-1 `root_batch_id`s into one output. (0-sat dummy credentials carry `lock_point = O` and may pad any reissue.)
2. **`OAFE-Expiry-Guard` (`checked_add`):** Before Phase-4 signing, verify `cur_height + max(exit_delta, v.exit_delta) + safety_margin < v.expiry_old` and `v.expiry_old + max(exit_delta, v.exit_delta) < expiry_new`.
3. **ASP-First MuSig2 with `T`-Binding & Immediate Nonce Drop:** `phase4_asp_first_pre_sign` uses `MuSig2SecNonce::generate_hedged` and passes the secret nonce by value into `ptlc::adaptor_partial_sign` (binding `Y_batch` into `BarkShield/MuSig2Adaptor/noncecoef/v1` and zeroizing immediately). Step 2 atomically removes the pending session and enforces `user_nonces == stored_user_nonces`.
4. **Rogue-ASP Fair Exchange:** If the ASP withholds `y_batch` off-chain after receiving `user_adaptor_part_sigs`, sweeping any single `ff_tx` reveals `y_batch = b * (s_final - s_tilde) mod n` via `ForfeitWalEntry::extract_y_batch`, unlocking all `k` new leaves before `expiry_new`. If the ASP sweeps none, the user exits old VTXOs after `exit_delta`, strictly before `expiry_old`.

---

## 3. Verified Measurements (`ark-shield-core` `bench_oafe`, `BSHW\x01`)

Measured in release mode on pure-Rust reference `secp_group` (`cargo run --locked --offline --release --example bench_oafe`):

| Round `N` | OAFE `tx_round` | Flat Conn `tx_round` | Saved L1 vB | Phase 1-4 Total (Ref Rust) | Latency / User | 3-Try @ 1% Dropout |
| ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `32` | **`154 vB`** | `1,530 vB` | `-1,376 vB` | `375.7 ms` | `11.74 ms` | Conn `98.11%` vs **OAFE `100%`** |
| `64` | **`154 vB`** | `2,906 vB` | `-2,752 vB` | `693.8 ms` | `10.84 ms` | Conn interactive vs **OAFE `100%`** |
| `128` | **`154 vB`** | `5,658 vB` | `-5,504 vB` | `1,509.3 ms` | `11.79 ms` | Conn interactive vs **OAFE `100%`** |
| `500` | **`154 vB`** | `21,654 vB` | `-21,500 vB` | `5,832.2 ms` | `11.66 ms` | Conn `2.06%` vs **OAFE `100%`** |

*Note on constant-time performance:* `ark-shield-core` uses variable-time pure-Rust `secp_group` reference arithmetic (`~10.8–11.8 ms/user` incl. Phase-1 BIP-340 ownership attestations and `OutputInclusionReceipt` signing). Delegating secret scalar multiplication to constant-time `libsecp256k1` / `k256` lowers Phase 1-4 latency to `~2.2 ms/user` (`~1.1 s` at `N = 500`, measured in the standalone `libsecp256k1` prototype).

Exact `BSHW\x01` framed wire sizes (`secp256k1`):
- `HaBlindIssueRequest`: **`395 B`**
- `HaBlindIssueResponse`: **`558 B`**
- `HaShowDirect`: **`339 B`** (locked) / **`274 B`** (unlocked)
- `OafeReissueRequest` (`1 -> 2` incl. `AggregatedBulletproof51` + `ct1`-Pedersen bind): **`2,286 B`** (`1,116 B` responses, `83.12 ms` prove+verify on ref Rust)
- `AdaptorPreSig`: **`103 B`**
- `ForfeitWalEntry`: **`204 B`**
- Direct `1 -> 1` core (framed Phase 1 + 2b + raw `162 B` Phase 4): **`1,454 B/user`** (`1,292 B` framed Phase 1 + 2b)

---

## 4. Threat Matrix (All 9 Attack Classes Verified)

| # | Attack Class | Mitigation | Verification |
| :-: | :--- | :--- | :--- |
| 1 | `e1_tilde` linear inflation | Fresh `r_iss` in `E1_tilde` / `E2_tilde` | `oafe_redteam_all_9_attack_classes_rejected` (`secp256k1` + `P-521`); Lean `ha_kvac_agm_unforgeability_from_poly_identity`; Python §8 |
| 2 | Sibling-credential subtraction | Issuer-additive `s_asp != 0` (`m2 = nu + s_asp`) | Rust red-team & reissue matrix; Lean `ha_kvac_nullifier_collision_bound`; Python §8 |
| 3 | Merge cancellation (`T'_A + T'_B = O`) | Single-use `asp_nonce` + `merge_weight` | Rust red-team + replay check; Lean `ha_kvac_merge_non_cancellation_unique_root` |
| 4 | Rogue `x3` tagging | 8-eq `HonestIssueProof` binding `X3_g / X3_h` | Rust red-team; Lean `ha_kvac_honest_issue_extract_binds_keys`; Python §8 |
| 5 | Phase-2a rogue `y_pt` / nonzero `s_y` | Mandatory `expected_lock_point` & `s_y == 0` | Rust red-team; `wire.rs` decode guard; Python §8 |
| 6 | Phase-4 nonce swap / re-sign / bad `asp_pk` | Atomic session consume, exact nonce match, `finalized_sigs` guard | Rust red-team; Lean `oafe_forfeit_musig2_extract_exact` |
| 7 | Partial-merge abort & expiry griefing | `OAFE-Single-Root-Forfeit` & `checked_add` `OAFE-Expiry-Guard` | Rust red-team; Lean `oafe_single_y_batch_eliminates_partial_merge` & `oafe_expiry_guard_fair_exchange` |
| 8 | Dust, overflow, dup/negated keys, `user_pk` in `{H, H_nf}` | Fallible constructors & request validation | Rust red-team & `oafe_e2e_zero_connector_taproot_and_truc_policy` |
| 9 | Malformed / truncated / trailing `BSHW\x01` frames | Strict `CanonicalWire` decoders across all 9 structs | `wire::tests::oafe_wire_roundtrip_and_malformed_rejections` & Rust red-team |

---

## 5. Pure Lean 4 Dependency Graph (28 Audited Declarations)

```mermaid
flowchart TD
  classDef done fill:#d3f9d8,stroke:#2b8a3e,color:#0b3d1a
  classDef part fill:#fff3bf,stroke:#e67700,color:#4a2c00
  classDef hyp  fill:#ffffff,stroke:#868e96,color:#343a40,stroke-dasharray: 5 3

  subgraph HYP["Explicit Assumptions"]
    H_AGM["◇ AGM + DDH + BIP-340 / MuSig2 ROM"]:::hyp
    H_DL["◇ DLog Hardness on (G, H)"]:::hyp
  end
  style HYP fill:none,stroke:#868e96

  subgraph EXIST["Reused Bark-Shield Core"]
    E_GRP["✓ Group, Forking.scalarInv, LucasPrimality<br/>instPrimeSecpN & instPrimeP521N"]:::done
    E_SESS["✓ Session.FinPerm & ToyGroup"]:::done
  end
  style EXIST fill:none,stroke:#868e96

  subgraph OAFE_LEAN["OAFE Pure Lean 4 Modules (28 Audited Decls)"]
    O_HK["◐ OafeHaKvac.lean (16)<br/>completeness, 8-eq extract, Show iff (delta*G),<br/>exactDistEq unlocked SHVZK, unlocked AGM, 0-bit bijection, merge 1/q"]:::part
    O_AD["✓ OafeAdaptor.lean (4)<br/>leaf adaptor, multi-hop affine,<br/>tweaked MuSig2 extract, BIP-65 Expiry-Guard"]:::done
    O_RS["✓ OafeRoundSafety.lean (8)<br/>breaks deadlock, partial-merge fix, OafeCoordState,<br/>ToyGroup SECP_N & P521_N, raw AGM SECP_N & P521_N"]:::done
  end
  style OAFE_LEAN fill:none,stroke:#868e96

  E_GRP --> O_HK
  E_GRP --> O_AD
  H_AGM --> O_HK
  H_DL --> O_HK
  O_HK --> O_RS
  O_AD --> O_RS
  E_SESS --> O_RS
```

---

## 6. Security Boundaries & Honest Limitations

1. **Cryptographic assumptions:** Unforgeability inherits static AGM + DDH + random-oracle assumptions matching `bark-shield` (no new assumptions added). Post-extraction unlinkability is unconditional (0 bits).
2. **Internal VTXO tree nodes:** OAFE makes forfeits and leaf unlocking asynchronous with zero flat connectors; internal radix-4 tree nodes still use `bark`'s existing tree-signing model (`cosignerd` / global cosigners on mainnet today, `OP_CTV` after a future soft fork, or interactive signing).
3. **Holdout liquidity & anonymity cohort:** Holdout leaves remain locked until `expiry_new`, and `h` holdouts reduce the forfeited cohort anonymity set to `N - h` (async batching of Phase-4 forfeits mitigates timing correlation).
4. **Constant-time curve backend & `bitcoind -regtest`:** Production `bark` integration requires delegating secret scalar operations to constant-time `libsecp256k1` / `k256` / `secp256k1-zkp` FFI and running live `bitcoind -regtest` `submitpackage` tests.
5. **Post-quantum migration:** Like Taproot, `HA-KVAC` relies on ECDLP (`secp256k1` / `P-521`). The feature-gated Stage-3 hash-only `WHIR-STARK` voucher backend remains the long-term post-quantum replacement.
