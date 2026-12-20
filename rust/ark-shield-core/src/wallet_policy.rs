//! Bark-Shield Wallet Privacy Policy Engine:
//!
//! 1. **Strict Quarantine Coin Selector (`WalletInventory` + `SpendPolicy`):**
//!    - Mirrors `ArkPrivacyLean.StateMachine.quarantine_severs_wallet_linkage`:
//!      * `PreMix` VTXOs may ONLY enter a `WS-Ark` round (never fund LN directly under default policy!),
//!      * `Clean` canonical-denomination VTXOs fund instant outbound LN sends,
//!      * `Quarantined` VTXOs (odd-sat LN change or inbound LN claims) are NEVER merged
//!        with any other VTXO — their ONLY permitted spend is as a single isolated input
//!        into the next `WS-Ark` round!
//!    - `SpendPolicy::{StrictSingleClean, AllowMultiClean, ExplicitUrgentOverride}` prevents UX
//!      deadlock while defaulting to maximum single-VTXO privacy.
//! 2. **Canonical Denomination Palette (`{1, 2, 5} * 10^k` sat) & Exact Boltzmann Entropy.**
//! 3. **Ephemeral Stealth Mailboxes (kills `bark`'s static `mailbox_id` cookie!) +
//!    Adaptive k-Anonymous Prefix-Bucket Wakeup (`adaptive_wakeup_bucket`: 6/8/10/12 bits scaled
//!    to `active_users`, plus backwards-compatible `wakeup_prefix_12bit`).**
//! 4. **MPP Anti-Hash-Link Guard:** refuses sending two same-`payment_hash` HTLC shards
//!    through the same gateway.

use std::collections::{HashMap, HashSet};

use rand::{CryptoRng, RngCore};
use zeroize::Zeroize;

pub use ark_shield_verified_core::quarantine::{
    count_mod500_complement_pairs, plan_arbitrary_blinded_send, ArbitrarySendPlanCore,
    ArbitrarySendPolicyCore,
};
use ark_shield_verified_core::quarantine::{
    check_fresh_change_key, check_ln_spend_allowed, mpp_guard_record, SpendPolicyCore, TaintCore,
    P2TR_DUST_SAT,
};
use crate::group_trait::{CurvePoint, PrimeGroup, PrimeScalar};
use crate::secp_group::{tagged_hash, Point, Scalar};

/// Privacy taint class of every VTXO in the wallet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VtxoTaint {
    /// Freshly boarded or pre-mix VTXO linked to L1 identity.
    PreMix,
    /// Post-`WS-Ark` canonical denomination VTXO (unlinked; ready for instant LN spend!).
    Clean,
    /// Odd-sat LN change or inbound LN claim VTXO (strictly quarantined until next `WS-Ark` wash!).
    Quarantined,
}

impl VtxoTaint {
    pub fn to_core(self) -> TaintCore {
        match self {
            Self::PreMix => TaintCore::PreMix,
            Self::Clean => TaintCore::Clean,
            Self::Quarantined => TaintCore::Quarantined,
        }
    }
}

/// Coin-selection privacy policy for outbound Lightning payments.
///
/// Defaults to [`SpendPolicy::StrictSingleClean`] so users get strict privacy by default while
/// allowing explicit controlled fallbacks without UX deadlock.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SpendPolicy {
    /// Privacy-strict default: select at most ONE `Clean` VTXO (`>= required_sat`).
    /// Never merges VTXOs and never spends `PreMix` or `Quarantined` VTXOs.
    #[default]
    StrictSingleClean,
    /// Permits combining multiple `Clean` VTXOs when no single `Clean` VTXO covers `required_sat`,
    /// while STILL strictly forbidding `PreMix` and `Quarantined` VTXOs.
    AllowMultiClean,
    /// Explicit user-confirmed urgent override: prefers `Clean` VTXOs first, then falls back to
    /// `PreMix` / `Quarantined` only when the user explicitly accepts the linkability trade-off.
    ExplicitUrgentOverride,
}

impl SpendPolicy {
    pub fn to_core(self) -> SpendPolicyCore {
        match self {
            Self::StrictSingleClean => SpendPolicyCore::StrictSingleClean,
            Self::AllowMultiClean => SpendPolicyCore::AllowMultiClean,
            Self::ExplicitUrgentOverride => SpendPolicyCore::ExplicitUrgentOverride,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WalletVtxo {
    pub id: [u8; 32],
    pub amount_sat: u64,
    pub pubkey: Point,
    pub taint: VtxoTaint,
}

/// Canonical WabiSabi-style denomination palette (`{1, 2, 5} * 10^k` sat, sorted desc, 19 entries up to 5 BTC).
/// Single source of truth directly from `ark_shield_verified_core::quarantine::CANONICAL_DENOMS_SAT`.
pub const CANONICAL_DENOMS_SAT: &[u64] =
    &ark_shield_verified_core::quarantine::CANONICAL_DENOMS_SAT;

/// Decompose an arbitrary satoshi balance strictly into `CANONICAL_DENOMS_SAT` outputs plus a
/// `< 500 sat` residual (which stays hidden inside a private KVAC/PQ change voucher or fee —
/// NEVER emitted as an identifying odd-sat public VTXO!).
///
/// Delegates directly to `ark_shield_verified_core::quarantine::plan_canonical_denoms`.
pub fn decompose_strict_canonical(amount_sat: u64) -> (Vec<u64>, u64) {
    ark_shield_verified_core::quarantine::plan_canonical_denoms(amount_sat, usize::MAX)
}

/// Decompose an arbitrary satoshi balance into canonical denominations (plus optional small
/// residual `>= 330` sat only if unavoidable).
pub fn decompose_canonical_denoms(amount_sat: u64) -> Vec<u64> {
    let (mut out, residual) = decompose_strict_canonical(amount_sat);
    if residual >= P2TR_DUST_SAT {
        out.push(residual);
    }
    out
}

/// Compute exact **Shannon / Boltzmann output-denomination anonymity entropy** (in bits) for a
/// round's multiset of output denominations:
///   - Counts multiplicity `c_d` of each distinct output denomination `d`.
///   - A user whose output has denomination `d` shares an exact anonymity set of size `c_d`
///     (minimum anonymity set = `min_d c_d`, per-output entropy `log2(c_d)` bits).
pub fn round_denomination_anonymity(outputs_sat: &[u64]) -> (usize, f64, HashMap<u64, usize>) {
    let mut counts: HashMap<u64, usize> = HashMap::new();
    for &amt in outputs_sat {
        *counts.entry(amt).or_insert(0) += 1;
    }
    if outputs_sat.is_empty() {
        return (0, 0.0, counts);
    }
    let min_anon_set = counts.values().copied().min().unwrap_or(0);
    let avg_bits: f64 = outputs_sat
        .iter()
        .map(|amt| (counts[amt] as f64).log2())
        .sum::<f64>()
        / (outputs_sat.len() as f64);
    (min_anon_set, avg_bits, counts)
}

/// Strict Bark-Shield wallet inventory enforcing quarantine & MPP anti-correlation invariants.
///
/// Delegates taint spend authorization (`check_ln_spend_allowed`), fresh change-key checks
/// (`check_fresh_change_key`), and MPP anti-hash-link tracking (`mpp_guard_record`) directly to
/// `ark_shield_verified_core::quarantine` as the single verified source of truth!
pub struct WalletInventory {
    pub vtxos: Vec<WalletVtxo>,
    /// Tracks `(gateway_id, payment_hash)` pairs already used in HTLC mode (for snapshot export).
    used_htlc_gateway_hashes: HashSet<(String, [u8; 32])>,
    /// Collision-free interned gateway IDs mapped into `ark_shield_verified_core::quarantine::mpp_guard_record`.
    gateway_ids: HashMap<String, u64>,
    /// Collision-free interned payment hash IDs mapped into `ark_shield_verified_core::quarantine::mpp_guard_record`.
    payment_hash_ids: HashMap<[u8; 32], u64>,
    /// Verified-core MPP guard ledger passed to `ark_shield_verified_core::quarantine::mpp_guard_record`.
    mpp_core_used: Vec<(u64, u64)>,
}

impl WalletInventory {
    pub fn new() -> Self {
        Self {
            vtxos: Vec::new(),
            used_htlc_gateway_hashes: HashSet::new(),
            gateway_ids: HashMap::new(),
            payment_hash_ids: HashMap::new(),
            mpp_core_used: Vec::new(),
        }
    }

    fn intern_gateway_id(&mut self, gateway_id: &str) -> u64 {
        if let Some(&id) = self.gateway_ids.get(gateway_id) {
            return id;
        }
        let id = self.gateway_ids.len() as u64;
        self.gateway_ids.insert(gateway_id.to_string(), id);
        id
    }

    fn intern_payment_hash_id(&mut self, payment_hash: [u8; 32]) -> u64 {
        if let Some(&id) = self.payment_hash_ids.get(&payment_hash) {
            return id;
        }
        let id = self.payment_hash_ids.len() as u64;
        self.payment_hash_ids.insert(payment_hash, id);
        id
    }

    pub fn add_vtxo(&mut self, v: WalletVtxo) {
        self.vtxos.push(v);
    }

    /// Select VTXO(s) to fund an outbound LN payment according to [`SpendPolicy`], while ALWAYS
    /// enforcing the **MPP Anti-Hash-Link Rule** (never sends two same-`payment_hash` HTLC shards
    /// through the same gateway!) and delegating spend-taint and MPP checks directly to
    /// `ark_shield_verified_core::quarantine`.
    pub fn select_for_ln_send_with_policy(
        &mut self,
        required_sat: u64,
        gateway_id: &str,
        payment_hash: [u8; 32],
        is_ptlc_rerandomized: bool,
        policy: SpendPolicy,
    ) -> Result<Vec<WalletVtxo>, &'static str> {
        if !is_ptlc_rerandomized {
            if let (Some(&gw_id), Some(&ph_id)) = (
                self.gateway_ids.get(gateway_id),
                self.payment_hash_ids.get(&payment_hash),
            ) {
                let mut probe = self.mpp_core_used.clone();
                if !mpp_guard_record(&mut probe, gw_id, ph_id) {
                    return Err(
                        "MPP Anti-Hash-Link Guard: refused 2nd HTLC shard with same payment_hash on same gateway!",
                    );
                }
            }
        }

        // First try single smallest Clean VTXO >= required_sat (optimal privacy under all policies!)
        let picked: Vec<usize> = if let Some(idx) = self
            .vtxos
            .iter()
            .enumerate()
            .filter(|(_, v)| v.taint == VtxoTaint::Clean && v.amount_sat >= required_sat)
            .min_by_key(|(_, v)| v.amount_sat)
            .map(|(i, _)| i)
        {
            vec![idx]
        } else {
            match policy {
                SpendPolicy::StrictSingleClean => {
                    return Err("no suitable Clean VTXO available; wash funds via WS-Ark first!");
                }
                SpendPolicy::AllowMultiClean => {
                    let mut clean_indices: Vec<(usize, u64)> = self
                        .vtxos
                        .iter()
                        .enumerate()
                        .filter(|(_, v)| v.taint == VtxoTaint::Clean)
                        .map(|(i, v)| (i, v.amount_sat))
                        .collect();
                    // Sort largest-first to minimize the number of Clean VTXOs merged
                    clean_indices.sort_by(|a, b| b.1.cmp(&a.1));
                    let mut picked = Vec::new();
                    let mut sum = 0u64;
                    for (i, amt) in clean_indices {
                        picked.push(i);
                        sum = sum.saturating_add(amt);
                        if sum >= required_sat {
                            break;
                        }
                    }
                    if sum < required_sat {
                        return Err(
                            "insufficient Clean VTXO balance even with AllowMultiClean; wash funds via WS-Ark first!",
                        );
                    }
                    picked
                }
                SpendPolicy::ExplicitUrgentOverride => {
                    // Priority: Clean (largest first) -> PreMix -> Quarantined
                    let mut candidates: Vec<(usize, u8, u64)> = self
                        .vtxos
                        .iter()
                        .enumerate()
                        .map(|(i, v)| {
                            let prio = match v.taint {
                                VtxoTaint::Clean => 0u8,
                                VtxoTaint::PreMix => 1u8,
                                VtxoTaint::Quarantined => 2u8,
                            };
                            (i, prio, v.amount_sat)
                        })
                        .collect();
                    candidates.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| b.2.cmp(&a.2)));
                    let mut picked = Vec::new();
                    let mut sum = 0u64;
                    for (i, _, amt) in candidates {
                        picked.push(i);
                        sum = sum.saturating_add(amt);
                        if sum >= required_sat {
                            break;
                        }
                    }
                    if sum < required_sat {
                        return Err("insufficient total wallet VTXO balance");
                    }
                    picked
                }
            }
        };

        // Authoritative delegation to `ark_shield_verified_core::quarantine::check_ln_spend_allowed`
        let selected_taints: Vec<TaintCore> = picked
            .iter()
            .map(|&idx| self.vtxos[idx].taint.to_core())
            .collect();
        if !check_ln_spend_allowed(&selected_taints, policy.to_core()) {
            return Err("verified-core SpendPolicy rejected selected VTXO taint classes");
        }

        // Authoritative delegation to `ark_shield_verified_core::quarantine::mpp_guard_record`
        if !is_ptlc_rerandomized {
            let gw_id = self.intern_gateway_id(gateway_id);
            let ph_id = self.intern_payment_hash_id(payment_hash);
            if !mpp_guard_record(&mut self.mpp_core_used, gw_id, ph_id) {
                return Err(
                    "MPP Anti-Hash-Link Guard: refused 2nd HTLC shard with same payment_hash on same gateway!",
                );
            }
            self.used_htlc_gateway_hashes
                .insert((gateway_id.to_string(), payment_hash));
        }

        let mut remove_order = picked;
        remove_order.sort_unstable_by(|a, b| b.cmp(a));
        let mut selected = Vec::with_capacity(remove_order.len());
        for idx in remove_order {
            selected.push(self.vtxos.remove(idx));
        }
        Ok(selected)
    }

    /// Select a SINGLE `Clean` VTXO to fund an instant outbound LN payment
    /// (`SpendPolicy::StrictSingleClean` default).
    pub fn select_for_ln_send(
        &mut self,
        required_sat: u64,
        gateway_id: &str,
        payment_hash: [u8; 32],
        is_ptlc_rerandomized: bool,
    ) -> Result<WalletVtxo, &'static str> {
        let mut chosen = self.select_for_ln_send_with_policy(
            required_sat,
            gateway_id,
            payment_hash,
            is_ptlc_rerandomized,
            SpendPolicy::StrictSingleClean,
        )?;
        chosen
            .pop()
            .ok_or("no suitable Clean VTXO available; wash funds via WS-Ark first!")
    }

    /// Record an LN send's change VTXO: enforces **fresh change pubkey** (never reuses `htlc_pk`!,
    /// delegating directly to `ark_shield_verified_core::quarantine::check_fresh_change_key`)
    /// and tags it `Quarantined` so it can NEVER be merged in an `arkoor`!
    pub fn record_ln_change(
        &mut self,
        change_id: [u8; 32],
        change_sat: u64,
        change_pk: Point,
        htlc_pk: Point,
    ) -> Result<(), &'static str> {
        let htlc_tag = 0u64;
        let change_tag = if change_pk == htlc_pk { 0u64 } else { 1u64 };
        if !check_fresh_change_key(htlc_tag, &[change_tag]) {
            return Err("PRIVACY VIOLATION: change pubkey MUST NOT reuse HTLC pubkey!");
        }
        self.vtxos.push(WalletVtxo {
            id: change_id,
            amount_sat: change_sat,
            pubkey: change_pk,
            taint: VtxoTaint::Quarantined,
        });
        Ok(())
    }

    /// Select an isolated `Quarantined` VTXO for washing in the next `WS-Ark` round.
    /// Returns at most ONE quarantined VTXO per Phase-1 identity to prevent cross-session linking!
    pub fn pop_isolated_quarantined_for_ws_ark(&mut self) -> Option<WalletVtxo> {
        let idx = self
            .vtxos
            .iter()
            .position(|v| v.taint == VtxoTaint::Quarantined)?;
        Some(self.vtxos.remove(idx))
    }

    /// Deterministically sorted snapshot of `(gateway_id, payment_hash)` HTLC pairs already used.
    pub fn used_htlc_gateway_hashes(&self) -> Vec<(String, [u8; 32])> {
        let mut items: Vec<(String, [u8; 32])> =
            self.used_htlc_gateway_hashes.iter().cloned().collect();
        items.sort();
        items
    }

    /// Reconstruct a `WalletInventory` from a persisted snapshot, replaying the MPP ledger
    /// through `ark_shield_verified_core::quarantine::mpp_guard_record`.
    pub fn from_snapshot(vtxos: Vec<WalletVtxo>, used: Vec<(String, [u8; 32])>) -> Self {
        let mut inv = Self {
            vtxos,
            used_htlc_gateway_hashes: HashSet::with_capacity(used.len()),
            gateway_ids: HashMap::new(),
            payment_hash_ids: HashMap::new(),
            mpp_core_used: Vec::with_capacity(used.len()),
        };
        for (gw, ph) in used {
            let gw_id = inv.intern_gateway_id(&gw);
            let ph_id = inv.intern_payment_hash_id(ph);
            let _ = mpp_guard_record(&mut inv.mpp_core_used, gw_id, ph_id);
            inv.used_htlc_gateway_hashes.insert((gw, ph));
        }
        inv
    }
}

impl Default for WalletInventory {
    fn default() -> Self {
        Self::new()
    }
}

/// Adaptive k-anonymous wakeup bucket `(prefix_bits, bucket_id)` scaled to `active_users` so
/// push-wakeup crowds stay dense even for small deployments:
/// - `active_users <= 1_000`  -> 6-bit prefix (`64` buckets)
/// - `active_users <= 4_000`  -> 8-bit prefix (`256` buckets)
/// - `active_users <= 16_000` -> 10-bit prefix (`1,024` buckets)
/// - `active_users > 16_000`  -> 12-bit prefix (`4,096` buckets)
pub fn adaptive_wakeup_bucket(id: &[u8], active_users: usize) -> (u8, u16) {
    let h = tagged_hash("BarkShield/WakeupBucket/v1", &[id]);
    let raw16 = u16::from_be_bytes([h[0], h[1]]);
    ark_shield_verified_core::quarantine::adaptive_wakeup_bucket_u64(raw16, active_users as u64)
}

/// Backwards-compatible 12-bit wakeup bucket prefix (`0..4096`) for large deployments (`> 16k` users).
pub fn wakeup_prefix_12bit(id: &[u8]) -> u16 {
    let h = tagged_hash("BarkShield/WakeupBucket/v1", &[id]);
    u16::from_be_bytes([h[0], h[1]]) >> 4
}

/// Ephemeral one-time Stealth Mailbox + Adaptive k-Anonymous Prefix-Bucket Wakeup
/// (replaces `bark`'s permanent wallet-wide `MailboxIdentifier`!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EphemeralMailbox {
    pub mailbox_pubkey: Point,
    /// Full 12-bit prefix bucket (`0..4096`) retained for canonical wire compatibility.
    pub wakeup_bucket_12bit: u16,
    /// Cohort-scaled adaptive prefix width (`6`, `8`, `10`, or `12` bits) via [`adaptive_wakeup_bucket`].
    pub wakeup_prefix_bits: u8,
    /// Cohort-scaled adaptive bucket ID (`0..(1 << wakeup_prefix_bits)`) subscribed on the push relay.
    pub wakeup_bucket: u16,
}

impl EphemeralMailbox {
    /// Construct an [`EphemeralMailbox`] from `pk` scaled to `active_users` using
    /// [`adaptive_wakeup_bucket`] so push-wakeup crowds remain dense across cohort sizes
    /// (e.g., 6-bit / 64 buckets for `<= 1,000` users instead of sparse 12-bit / 4,096 buckets!),
    /// strictly rejecting `Point::IDENTITY`!
    pub fn from_keypair_for_cohort(pk: Point, active_users: usize) -> Result<Self, &'static str> {
        if pk.is_identity() {
            return Err("EphemeralMailbox pubkey cannot be identity");
        }
        let pk_bytes = pk.to_compressed_bytes();
        let wakeup_bucket_12bit = wakeup_prefix_12bit(&pk_bytes);
        let (wakeup_prefix_bits, wakeup_bucket) = adaptive_wakeup_bucket(&pk_bytes, active_users);
        Ok(Self {
            mailbox_pubkey: pk,
            wakeup_bucket_12bit,
            wakeup_prefix_bits,
            wakeup_bucket,
        })
    }

    /// Generate a fresh single-use mailbox keypair & cohort-scaled adaptive wakeup bucket for ONE
    /// invoice/flow.
    pub fn generate_for_cohort<R: RngCore>(rng: &mut R, active_users: usize) -> (Scalar, Self) {
        let sk = Scalar::random(rng);
        let pk = Point::GENERATOR.smul(sk);
        (
            sk,
            Self::from_keypair_for_cohort(pk, active_users)
                .expect("random scalar produces non-identity pubkey"),
        )
    }

    /// Construct an [`EphemeralMailbox`] directly from a signed `RoundParams::wakeup_prefix_bits`
    /// (`6 | 8 | 10 | 12`), eliminating any untrusted `active_users` partitioning oracle and
    /// strictly rejecting `Point::IDENTITY`!
    pub fn from_keypair_with_prefix_bits(pk: Point, prefix_bits: u8) -> Result<Self, &'static str> {
        if pk.is_identity() {
            return Err("EphemeralMailbox pubkey cannot be identity");
        }
        if !matches!(prefix_bits, 6 | 8 | 10 | 12) {
            return Err("wakeup_prefix_bits must be one of {6, 8, 10, 12}");
        }
        let pk_bytes = pk.to_compressed_bytes();
        let h = tagged_hash("BarkShield/WakeupBucket/v1", &[&pk_bytes]);
        let raw16 = u16::from_be_bytes([h[0], h[1]]);
        Ok(Self {
            mailbox_pubkey: pk,
            wakeup_bucket_12bit: raw16 >> 4,
            wakeup_prefix_bits: prefix_bits,
            wakeup_bucket: raw16 >> (16 - prefix_bits),
        })
    }

    /// Generate a fresh single-use mailbox keypair bound to a signed `RoundParams::wakeup_prefix_bits`.
    pub fn generate_with_prefix_bits<R: RngCore>(
        rng: &mut R,
        prefix_bits: u8,
    ) -> Result<(Scalar, Self), &'static str> {
        let sk = Scalar::random(rng);
        let pk = Point::GENERATOR.smul(sk);
        Ok((sk, Self::from_keypair_with_prefix_bits(pk, prefix_bits)?))
    }

    /// Single-bucket key-grinding helper for mobile APNs/FCM push privacy: grinds a fresh
    /// single-use secp256k1 mailbox keypair whose `prefix_bits`-wide wakeup prefix equals
    /// `target_bucket`, so a mobile wallet with multiple active invoices subscribes to only ONE
    /// push bucket instead of leaking bucket-intersection fingerprints across invoices!
    pub fn generate_in_bucket<R: RngCore + CryptoRng>(
        rng: &mut R,
        prefix_bits: u8,
        target_bucket: u16,
    ) -> Result<(Scalar, Self), &'static str> {
        if !matches!(prefix_bits, 6 | 8 | 10 | 12) {
            return Err("wakeup_prefix_bits must be one of {6, 8, 10, 12}");
        }
        if (target_bucket as u32) >= (1u32 << prefix_bits) {
            return Err("target_bucket out of range for wakeup_prefix_bits");
        }
        // Sample ONE random starting scalar and step incrementally (`sk += 1`, `pk += G`) so
        // 6-bit grinding (~64 point additions) executes in < 1 ms even in pure Rust!
        let mut sk = Scalar::random(rng);
        let mut pk = Point::GENERATOR.smul(sk);
        loop {
            if !sk.is_zero() && !pk.is_identity() {
                let mb = Self::from_keypair_with_prefix_bits(pk, prefix_bits)?;
                if mb.wakeup_bucket == target_bucket {
                    return Ok((sk, mb));
                }
            }
            sk = sk.add(Scalar::ONE);
            pk = pk.add(Point::GENERATOR);
        }
    }

    /// Generate a fresh single-use mailbox keypair & 12-bit wakeup bucket for ONE invoice/flow
    /// (large-cohort `> 16,000` users default; prefer [`Self::generate_for_cohort`] or
    /// [`Self::from_keypair_for_cohort`] whenever `active_users` is known).
    pub fn generate<R: RngCore>(rng: &mut R) -> (Scalar, Self) {
        Self::generate_for_cohort(rng, 20_000)
    }

    /// Compute the adaptive k-anonymous wakeup bucket `(prefix_bits, bucket_id)` for `active_users`.
    pub fn adaptive_bucket(&self, active_users: usize) -> (u8, u16) {
        adaptive_wakeup_bucket(&self.mailbox_pubkey.to_compressed_bytes(), active_users)
    }
}

/// Normative BIP-340 tagged-hash domain separator for context-bound ECDH stealth derivation.
pub const STEALTH_TWEAK_TAG: &str = "BarkShield/Stealth/v2";

/// Normative string prefix for unchecksummed reference/debug dual-key ECDH stealth addresses.
///
/// Production `bark` PR 3 wallets MUST use Bech32m with network HRP (`bshield` mainnet /
/// `tbshield` testnet/signet) wrapping the same compressed `(B_scan, B_spend)` payload.
pub const STEALTH_ADDR_PREFIX: &str = "bshield1:";

fn encode_lower_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn decode_hex_strict_lower(s: &str) -> Result<Vec<u8>, &'static str> {
    if s.is_empty() || s.len() % 2 != 0 {
        return Err("invalid hex length in stealth address");
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = match pair[0] {
            b'0'..=b'9' => pair[0] - b'0',
            b'a'..=b'f' => pair[0] - b'a' + 10,
            _ => return Err("invalid hex character in stealth address (lowercase hex required)"),
        };
        let lo = match pair[1] {
            b'0'..=b'9' => pair[1] - b'0',
            b'a'..=b'f' => pair[1] - b'a' + 10,
            _ => return Err("invalid hex character in stealth address (lowercase hex required)"),
        };
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

/// Zeroize a temporary byte buffer without `unsafe` via `zeroize::Zeroize`.
#[inline]
fn zeroize_bytes(buf: &mut [u8]) {
    buf.zeroize();
}

/// Reusable dual-key ECDH stealth address `(B_scan, B_spend)` generic over `PrimeGroup`.
///
/// Enables direct in-round Ark-to-Ark shielded payments on Bitcoin mainnet (`secp256k1`) with
/// zero `HtlcVtxoPolicy (0x0c)` `payment_hash` correlation and zero soft forks.
///
/// Fields are private so every instance satisfies non-identity invariants by construction.
#[derive(Clone, Debug)]
pub struct StealthAddress<G: PrimeGroup> {
    scan_pk: G::Point,
    spend_pk: G::Point,
}

impl<G: PrimeGroup> PartialEq for StealthAddress<G> {
    fn eq(&self, other: &Self) -> bool {
        self.scan_pk == other.scan_pk && self.spend_pk == other.spend_pk
    }
}

impl<G: PrimeGroup> Eq for StealthAddress<G> {}

impl<G: PrimeGroup> StealthAddress<G> {
    pub fn new(scan_pk: G::Point, spend_pk: G::Point) -> Result<Self, &'static str> {
        if scan_pk.is_identity() || spend_pk.is_identity() {
            return Err("stealth address pubkeys cannot be identity");
        }
        Ok(Self { scan_pk, spend_pk })
    }

    pub fn scan_pk(&self) -> G::Point {
        self.scan_pk
    }

    pub fn spend_pk(&self) -> G::Point {
        self.spend_pk
    }

    pub fn encode(&self) -> String {
        format!(
            "{}{}:{}",
            STEALTH_ADDR_PREFIX,
            encode_lower_hex(&self.scan_pk.to_compressed_vec()),
            encode_lower_hex(&self.spend_pk.to_compressed_vec()),
        )
    }

    /// Parse a strict canonical lowercase `bshield1:<scan_pk_hex>:<spend_pk_hex>` string.
    /// Rejects leading/trailing whitespace, uppercase hex, wrong prefix, extra `:`, and identity keys.
    pub fn parse(raw: &str) -> Result<Self, &'static str> {
        let rest = raw
            .strip_prefix(STEALTH_ADDR_PREFIX)
            .ok_or("stealth address must start with 'bshield1:'")?;
        let mut parts = rest.split(':');
        let scan_hex = parts.next().ok_or("missing scan pubkey in stealth address")?;
        let spend_hex = parts.next().ok_or("missing spend pubkey in stealth address")?;
        if parts.next().is_some() {
            return Err("unexpected extra ':' in stealth address");
        }
        let scan_bytes = decode_hex_strict_lower(scan_hex)?;
        let spend_bytes = decode_hex_strict_lower(spend_hex)?;
        if scan_bytes.len() != G::Point::COMPRESSED_LEN
            || spend_bytes.len() != G::Point::COMPRESSED_LEN
        {
            return Err("stealth pubkey byte length mismatch");
        }
        let scan_pk = G::Point::from_compressed_slice(&scan_bytes)
            .ok_or("invalid scan pubkey in stealth address")?;
        let spend_pk = G::Point::from_compressed_slice(&spend_bytes)
            .ok_or("invalid spend pubkey in stealth address")?;
        Self::new(scan_pk, spend_pk)
    }
}

fn compute_stealth_tweak<G: PrimeGroup>(
    shared: G::Point,
    ephemeral_pk: G::Point,
    spend_pk: G::Point,
    output_idx: u32,
) -> Option<G::Scalar> {
    if shared.is_identity() || ephemeral_pk.is_identity() || spend_pk.is_identity() {
        return None;
    }
    let mut shared_bytes = shared.to_compressed_vec();
    let eph_bytes = ephemeral_pk.to_compressed_vec();
    let spend_bytes = spend_pk.to_compressed_vec();
    let idx_bytes = output_idx.to_be_bytes();
    let tweak = G::Scalar::hash_to_scalar_framed(
        STEALTH_TWEAK_TAG,
        &[
            G::NAME.as_bytes(),
            &shared_bytes,
            &eph_bytes,
            &spend_bytes,
            &idx_bytes,
        ],
    );
    zeroize_bytes(&mut shared_bytes);
    if tweak.is_zero() {
        None
    } else {
        Some(tweak)
    }
}

/// One-time derived stealth output `(E = e*G, P = B_spend + H(ctx, e*B_scan, E, B_spend, idx)*G)`.
#[derive(Clone, Copy, Debug)]
pub struct StealthOutput<G: PrimeGroup> {
    pub ephemeral_pk: G::Point,
    pub output_pk: G::Point,
}

impl<G: PrimeGroup> PartialEq for StealthOutput<G> {
    fn eq(&self, other: &Self) -> bool {
        self.ephemeral_pk == other.ephemeral_pk && self.output_pk == other.output_pk
    }
}

impl<G: PrimeGroup> Eq for StealthOutput<G> {}

impl<G: PrimeGroup> StealthOutput<G> {
    /// Deterministically derive a one-time stealth output from `ephemeral_sk` and `output_idx`
    /// (used by test vectors and cross-verifiers). Rejects zero `ephemeral_sk`, zero tweak, or
    /// identity points.
    pub fn derive_deterministic(
        ephemeral_sk: G::Scalar,
        addr: &StealthAddress<G>,
        output_idx: u32,
    ) -> Result<Self, &'static str> {
        if ephemeral_sk.is_zero() {
            return Err("ephemeral_sk cannot be zero");
        }
        if addr.scan_pk.is_identity() || addr.spend_pk.is_identity() {
            return Err("stealth address pubkeys cannot be identity");
        }
        let ephemeral_pk = G::Point::GENERATOR.smul(ephemeral_sk);
        let shared = addr.scan_pk.smul(ephemeral_sk);
        let mut tweak = compute_stealth_tweak::<G>(shared, ephemeral_pk, addr.spend_pk, output_idx)
            .ok_or("stealth ECDH shared point or tweak scalar invalid")?;
        let output_pk = addr.spend_pk.add(G::Point::GENERATOR.smul(tweak));
        tweak.zeroize();
        if ephemeral_pk.is_identity() || output_pk.is_identity() {
            return Err("derived stealth output key cannot be identity");
        }
        Ok(Self {
            ephemeral_pk,
            output_pk,
        })
    }

    /// Derive a fresh random one-time stealth output `(E, P)` for `addr` and `output_idx`.
    /// Validates non-identity upfront and bounds resampling attempts to prevent DoS loops.
    pub fn derive<R: RngCore + CryptoRng>(
        rng: &mut R,
        addr: &StealthAddress<G>,
        output_idx: u32,
    ) -> Result<Self, &'static str> {
        if addr.scan_pk.is_identity() || addr.spend_pk.is_identity() {
            return Err("stealth address pubkeys cannot be identity");
        }
        for _ in 0..16 {
            let mut e = G::Scalar::random(rng);
            let res = Self::derive_deterministic(e, addr, output_idx);
            e.zeroize();
            if let Ok(out) = res {
                return Ok(out);
            }
        }
        Err("failed to sample valid stealth ephemeral scalar after 16 attempts")
    }
}

/// View-only stealth scanning key `(b_scan, B_spend)`. Detects incoming outputs without holding
/// the spend secret `b_spend`.
pub struct StealthViewKey<G: PrimeGroup> {
    scan_sk: G::Scalar,
    spend_pk: G::Point,
}

impl<G: PrimeGroup> Drop for StealthViewKey<G> {
    fn drop(&mut self) {
        self.scan_sk.zeroize();
    }
}

impl<G: PrimeGroup> StealthViewKey<G> {
    pub fn new(scan_sk: G::Scalar, spend_pk: G::Point) -> Result<Self, &'static str> {
        if scan_sk.is_zero() || spend_pk.is_identity() {
            return Err("invalid stealth view key");
        }
        Ok(Self { scan_sk, spend_pk })
    }

    pub fn spend_pk(&self) -> G::Point {
        self.spend_pk
    }

    /// Return the scalar tweak `t` iff `out` belongs to this view key at `output_idx`.
    pub fn detect(&self, out: &StealthOutput<G>, output_idx: u32) -> Option<G::Scalar> {
        if out.ephemeral_pk.is_identity() || out.output_pk.is_identity() {
            return None;
        }
        let shared = out.ephemeral_pk.smul(self.scan_sk);
        let mut tweak =
            compute_stealth_tweak::<G>(shared, out.ephemeral_pk, self.spend_pk, output_idx)?;
        let expected = self.spend_pk.add(G::Point::GENERATOR.smul(tweak));
        if expected == out.output_pk {
            Some(tweak)
        } else {
            tweak.zeroize();
            None
        }
    }
}

/// Full dual-key ECDH stealth keypair `(b_scan, b_spend)` with `Drop` zeroization.
pub struct StealthKeypair<G: PrimeGroup> {
    scan_sk: G::Scalar,
    spend_sk: G::Scalar,
    pub address: StealthAddress<G>,
}

impl<G: PrimeGroup> Drop for StealthKeypair<G> {
    fn drop(&mut self) {
        self.scan_sk.zeroize();
        self.spend_sk.zeroize();
    }
}

impl<G: PrimeGroup> StealthKeypair<G> {
    pub fn from_secrets(scan_sk: G::Scalar, spend_sk: G::Scalar) -> Result<Self, &'static str> {
        if scan_sk.is_zero() || spend_sk.is_zero() {
            return Err("stealth secret scalars cannot be zero");
        }
        let scan_pk = G::Point::GENERATOR.smul(scan_sk);
        let spend_pk = G::Point::GENERATOR.smul(spend_sk);
        let address = StealthAddress::new(scan_pk, spend_pk)?;
        Ok(Self {
            scan_sk,
            spend_sk,
            address,
        })
    }

    pub fn generate<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        for _ in 0..16 {
            let mut scan_sk = G::Scalar::random(rng);
            let mut spend_sk = G::Scalar::random(rng);
            let res = Self::from_secrets(scan_sk, spend_sk);
            scan_sk.zeroize();
            spend_sk.zeroize();
            if let Ok(kp) = res {
                return kp;
            }
        }
        panic!("RNG failed to sample non-zero stealth keypair scalars after 16 attempts");
    }

    #[cfg(test)]
    pub fn scan_secret(&self) -> G::Scalar {
        self.scan_sk
    }

    #[cfg(test)]
    pub fn spend_secret(&self) -> G::Scalar {
        self.spend_sk
    }

    pub fn view_key(&self) -> StealthViewKey<G> {
        StealthViewKey {
            scan_sk: self.scan_sk,
            spend_pk: self.address.spend_pk,
        }
    }

    /// Detect `out` at `output_idx` and recover its one-time spend secret scalar
    /// `(b_spend + t) mod q` directly without cloning `scan_sk`.
    pub fn scan(&self, out: &StealthOutput<G>, output_idx: u32) -> Option<G::Scalar> {
        if out.ephemeral_pk.is_identity() || out.output_pk.is_identity() {
            return None;
        }
        let shared = out.ephemeral_pk.smul(self.scan_sk);
        let mut tweak = compute_stealth_tweak::<G>(
            shared,
            out.ephemeral_pk,
            self.address.spend_pk,
            output_idx,
        )?;
        let expected = self.address.spend_pk.add(G::Point::GENERATOR.smul(tweak));
        if expected != out.output_pk {
            tweak.zeroize();
            return None;
        }
        let derived_sk = self.spend_sk.add(tweak);
        tweak.zeroize();
        if derived_sk.is_zero() {
            return None;
        }
        Some(derived_sk)
    }
}
