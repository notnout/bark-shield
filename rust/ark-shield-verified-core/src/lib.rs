//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero-external-dependency,
//! Charon/Aeneas-ready verification core for Bark-Shield (`ark-shield-verified-core`).
//!
//! Maps 1-to-1 to the pure Lean 4 specification (`RustRefinement.lean`) so a
//! differential oracle can cross-check every function bit-for-bit:
//! - [`quarantine`]: Canonical denomination planner, adaptive k-anonymous wakeup buckets,
//!   quarantine spend policy gate, fresh change-key distinctness, and MPP anti-hash-link guard.
//! - [`wal`]: Crash-safe MuSig2 nonce WAL (`NonceWalCore`) and SHRINCS stateful/one-time-FORS
//!   WAL (`ShrincsWalCore`).
//! - [`connector_gate`]: Pre-broadcast connector forfeit gate
//!   (`ConnectorForfeitGateCore`) with exact culprit blame attribution.
//! - [`koala_gadgets`]: KoalaBear `F_p` exact 51-bit two-limb conservation check and
//!   conditional-swap Merkle gadget.
//! - [`wire_framing`]: Strict canonical `BSHW` / `BSPQ` header validation and
//!   allocation-safe vector length checking.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod quarantine {
    use alloc::vec::Vec;

    /// Canonical WabiSabi-style denomination palette (`{1, 2, 5} * 10^k` sat, descending, 19 entries up to 5 BTC).
    pub const CANONICAL_DENOMS_SAT: [u64; 19] = [
        500_000_000,
        200_000_000,
        100_000_000,
        50_000_000,
        20_000_000,
        10_000_000,
        5_000_000,
        2_000_000,
        1_000_000,
        500_000,
        200_000,
        100_000,
        50_000,
        20_000,
        10_000,
        5_000,
        2_000,
        1_000,
        500,
    ];

    /// Strict 51-bit satoshi upper bound (`2^51`, covering all 21M BTC satoshis).
    pub const VALUE_BOUND: u64 = 1u64 << 51;

    /// Bitcoin Core standard Taproot (`P2TR`, 43-vB output) dust threshold (`330 sat` at 3 sat/vB).
    pub const P2TR_DUST_SAT: u64 = 330;

    /// Bitcoin Core v28+ BIP-433 Pay-to-Anchor (`P2A`, 13-vB `OP_1 0x4e73`) dust threshold (`240 sat`).
    pub const BIP433_P2A_DUST_SAT: u64 = 240;

    /// Backwards-compatible alias for [`P2TR_DUST_SAT`] (`330 sat`).
    pub const P2A_DUST_SAT: u64 = P2TR_DUST_SAT;

    /// Greedy descending decomposition into `CANONICAL_DENOMS_SAT`, stopping once
    /// `outputs.len() == max_outputs` or `remaining < 500`.
    ///
    /// Invariants:
    /// - `outputs.len() <= max_outputs`
    /// - Every output belongs to `CANONICAL_DENOMS_SAT`
    /// - `outputs.iter().sum::<u64>() + residual == amount_sat` ALWAYS.
    pub fn plan_canonical_denoms(amount_sat: u64, max_outputs: usize) -> (Vec<u64>, u64) {
        let mut outputs = Vec::new();
        let mut remaining = amount_sat;
        let mut idx = 0;
        while idx < CANONICAL_DENOMS_SAT.len() && outputs.len() < max_outputs && remaining >= 500 {
            let d = CANONICAL_DENOMS_SAT[idx];
            while remaining >= d && outputs.len() < max_outputs {
                outputs.push(d);
                remaining -= d;
            }
            idx += 1;
        }
        (outputs, remaining)
    }

    /// Stock `captaind` (`pver = 6`, zero KVAC!) PR-1 refresh output planner:
    /// returns `(canonical_clean_outputs, quarantined_remainder_output)` matching
    /// `RustRefinement.lean` bit-for-bit:
    /// - If `amount_sat == 0`: returns `(Vec::new(), None)`.
    /// - If `max_outputs == 0 || amount_sat < P2TR_DUST_SAT`: returns `(Vec::new(), Some(amount_sat))`
    ///   (conserving 100% of satoshis with zero silent drop!).
    /// - If `max_outputs == 1`: uses a single canonical denomination if exact, otherwise
    ///   `(Vec::new(), Some(amount_sat))`.
    /// - Otherwise (`max_outputs >= 2`, `amount_sat >= P2TR_DUST_SAT`):
    ///   1. If `plan_canonical_denoms(amount_sat, max_outputs)` has zero remainder, returns `(full_outs, None)`.
    ///   2. Otherwise reserves 1 output slot (`clean_cap = max_outputs - 1`) and plans
    ///      `(outs, rem) = plan_canonical_denoms(amount_sat, clean_cap)`.
    ///   3. If `rem >= P2TR_DUST_SAT`, returns `(outs, Some(rem))`.
    ///   4. Otherwise (`0 < rem < P2TR_DUST_SAT`, the `D + r` greedy cliff): pops `last_d` from `outs`,
    ///      splits `cleanable = (last_d + rem) - P2TR_DUST_SAT` into the remaining `clean_cap - outs.len()`
    ///      slots, extends `outs`, and returns `(outs, Some(sub_rem + P2TR_DUST_SAT))` — eliminating
    ///      the greedy cliff while preserving exact conservation and `q >= P2TR_DUST_SAT`!
    pub fn plan_pr1_stock_refresh_outputs(
        amount_sat: u64,
        max_outputs: usize,
    ) -> (Vec<u64>, Option<u64>) {
        if amount_sat == 0 {
            return (Vec::new(), None);
        }
        if max_outputs == 0 || amount_sat < P2TR_DUST_SAT {
            return (Vec::new(), Some(amount_sat));
        }
        if max_outputs == 1 {
            let (outs, rem) = plan_canonical_denoms(amount_sat, 1);
            if rem == 0 {
                return (outs, None);
            }
            return (Vec::new(), Some(amount_sat));
        }
        let (full_outs, full_rem) = plan_canonical_denoms(amount_sat, max_outputs);
        if full_rem == 0 {
            return (full_outs, None);
        }
        let clean_cap = max_outputs - 1;
        let (mut outs, rem) = plan_canonical_denoms(amount_sat, clean_cap);
        if rem >= P2TR_DUST_SAT {
            return (outs, Some(rem));
        }
        // `0 < rem < P2TR_DUST_SAT` (the `D + r` greedy cliff): break `last_d + rem` so we keep
        // `>= P2TR_DUST_SAT` for the quarantined slot while greedily cleaning the remainder across
        // all unused clean slots!
        match outs.pop() {
            Some(last_d) => {
                let budget = last_d + rem;
                let slots_left = clean_cap - outs.len();
                let cleanable = budget - P2TR_DUST_SAT;
                let (sub_outs, sub_rem) = plan_canonical_denoms(cleanable, slots_left);
                outs.extend(sub_outs);
                (outs, Some(sub_rem + P2TR_DUST_SAT))
            }
            None => (Vec::new(), Some(amount_sat)),
        }
    }

    /// Change-residual policy for arbitrary-amount (`>= P2TR_DUST_SAT = 330 sat`) blinded sends
    /// funded strictly from `Clean 1-2-5` inputs (`total_clean_in % 500 == 0`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum ArbitrarySendPolicyCore {
        /// Exact conservation with zero fee when `change >= 330 sat`; non-500 sends emit
        /// complementary mod-500 quarantined leaves `(r_recip + r_change) ≡ 0 (mod 500)` in the
        /// same round (strictly isolated from the `Clean` pool).
        ExactWithQuarantinedChange = 0,
        /// Keeps Phase-1 `net == total_clean_in` (`≡ 0 mod 500`), emits canonical `1-2-5` change
        /// only (`change_quarantined == None`), and records the `< 500 sat` change residue as
        /// `phase2_unredeemed_burn_sat` — eliminating sender-side odd leaves and mod-500 pairs.
        Phase2UnredeemedBurn = 1,
    }

    /// Deterministic output plan for an arbitrary-amount blinded send.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ArbitrarySendPlanCore {
        pub recip_clean: Vec<u64>,
        pub recip_quarantined: Option<u64>,
        pub change_clean: Vec<u64>,
        pub change_quarantined: Option<u64>,
        pub phase2_unredeemed_burn_sat: u64,
    }

    /// Plan an arbitrary-amount (`>= P2TR_DUST_SAT = 330 sat`) blinded send funded strictly from
    /// canonical `Clean` inputs (`total_clean_in % 500 == 0`).
    ///
    /// Returns `None` if `max_outputs_per_side == 0`, `amount_sat < P2TR_DUST_SAT`,
    /// `total_clean_in < amount_sat`, `total_clean_in % 500 != 0`, or (under
    /// [`ArbitrarySendPolicyCore::Phase2UnredeemedBurn`]) `max_outputs_per_side` is too tight to
    /// represent the canonical change floor (`rem >= 500`). This guarantees
    /// `phase2_unredeemed_burn_sat < 500` on every returned plan.
    pub fn plan_arbitrary_blinded_send(
        total_clean_in: u64,
        amount_sat: u64,
        max_outputs_per_side: usize,
        policy: ArbitrarySendPolicyCore,
    ) -> Option<ArbitrarySendPlanCore> {
        if max_outputs_per_side == 0
            || amount_sat < P2TR_DUST_SAT
            || total_clean_in < amount_sat
            || total_clean_in % 500 != 0
        {
            return None;
        }
        let (recip_clean, recip_quarantined) =
            plan_pr1_stock_refresh_outputs(amount_sat, max_outputs_per_side);
        let chg = total_clean_in - amount_sat;
        let (change_clean, change_quarantined, phase2_unredeemed_burn_sat) = if chg == 0 {
            (Vec::new(), None, 0)
        } else {
            match policy {
                ArbitrarySendPolicyCore::ExactWithQuarantinedChange => {
                    if chg < P2TR_DUST_SAT {
                        (Vec::new(), None, chg)
                    } else {
                        let (cc, cq) = plan_pr1_stock_refresh_outputs(chg, max_outputs_per_side);
                        (cc, cq, 0)
                    }
                }
                ArbitrarySendPolicyCore::Phase2UnredeemedBurn => {
                    let (cc, rem) = plan_canonical_denoms(chg, max_outputs_per_side);
                    if rem >= 500 {
                        return None;
                    }
                    (cc, None, rem)
                }
            }
        };
        Some(ArbitrarySendPlanCore {
            recip_clean,
            recip_quarantined,
            change_clean,
            change_quarantined,
            phase2_unredeemed_burn_sat,
        })
    }

    /// Count unordered pairs `(i < j)` of non-canonical outputs in a single round whose values
    /// sum to `0 (mod 500)` — measuring exposure to the mod-500 complementary-residue correlation
    /// attack.
    pub fn count_mod500_complement_pairs(round_outputs_sat: &[u64]) -> usize {
        let mut odd_residues = Vec::new();
        for &amt in round_outputs_sat {
            let r = amt % 500;
            if r != 0 {
                odd_residues.push(r);
            }
        }
        let mut pairs = 0usize;
        for i in 0..odd_residues.len() {
            for j in (i + 1)..odd_residues.len() {
                if (odd_residues[i] + odd_residues[j]) % 500 == 0 {
                    pairs += 1;
                }
            }
        }
        pairs
    }

    /// Adaptive k-anonymous wakeup bucket prefix bit-width scaled to `active_users`:
    /// - `active_users <= 1_000`  -> `6` bits (`64` buckets)
    /// - `active_users <= 4_000`  -> `8` bits (`256` buckets)
    /// - `active_users <= 16_000` -> `10` bits (`1,024` buckets)
    /// - `active_users > 16_000`  -> `12` bits (`4,096` buckets)
    pub fn adaptive_wakeup_bits(active_users: u64) -> u8 {
        if active_users <= 1_000 {
            6
        } else if active_users <= 4_000 {
            8
        } else if active_users <= 16_000 {
            10
        } else {
            12
        }
    }

    /// Extract the top `bits` prefix of a 16-bit identifier into the adaptive k-anonymous wakeup bucket
    /// `(bits, id_prefix_u16 >> (16 - bits))`.
    pub fn adaptive_wakeup_bucket_u64(id_prefix_u16: u16, active_users: u64) -> (u8, u16) {
        let bits = adaptive_wakeup_bits(active_users);
        (bits, id_prefix_u16 >> (16 - bits))
    }

    /// Privacy taint class of a VTXO.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum TaintCore {
        PreMix = 0,
        Clean = 1,
        Quarantined = 2,
    }

    /// Outbound Lightning coin-selection privacy policy.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum SpendPolicyCore {
        StrictSingleClean = 0,
        AllowMultiClean = 1,
        ExplicitUrgentOverride = 2,
    }

    /// Decide whether a proposed set of VTXO taint classes is allowed to fund an
    /// outbound Lightning spend under `policy`.
    pub fn check_ln_spend_allowed(taints: &[TaintCore], policy: SpendPolicyCore) -> bool {
        if taints.is_empty() {
            return false;
        }
        match policy {
            SpendPolicyCore::StrictSingleClean => {
                taints.len() == 1 && taints[0] == TaintCore::Clean
            }
            SpendPolicyCore::AllowMultiClean => {
                let mut i = 0;
                while i < taints.len() {
                    if taints[i] != TaintCore::Clean {
                        return false;
                    }
                    i += 1;
                }
                true
            }
            SpendPolicyCore::ExplicitUrgentOverride => true,
        }
    }

    /// Return `true` iff every `ck ∈ change_keys` satisfies `ck != htlc_key`
    /// AND all elements of `change_keys` are pairwise distinct.
    pub fn check_fresh_change_key(htlc_key: u64, change_keys: &[u64]) -> bool {
        let mut i = 0;
        while i < change_keys.len() {
            if change_keys[i] == htlc_key {
                return false;
            }
            let mut j = i + 1;
            while j < change_keys.len() {
                if change_keys[i] == change_keys[j] {
                    return false;
                }
                j += 1;
            }
            i += 1;
        }
        true
    }

    /// MPP Anti-Hash-Link Guard: reject (`false`) if `(gateway_id, payment_hash_tag)`
    /// already exists in `used`, else record it and return `true`.
    pub fn mpp_guard_record(
        used: &mut Vec<(u64, u64)>,
        gateway_id: u64,
        payment_hash_tag: u64,
    ) -> bool {
        let mut i = 0;
        while i < used.len() {
            let entry = used[i];
            if entry.0 == gateway_id && entry.1 == payment_hash_tag {
                return false;
            }
            i += 1;
        }
        used.push((gateway_id, payment_hash_tag));
        true
    }
}

pub mod wal {
    use alloc::vec::Vec;

    /// Pure crash-safe BIP-327 MuSig2 nonce Write-Ahead Log core state machine.
    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct NonceWalCore {
        pub wal_next_id: u64,
        pub ram_pending: Vec<u64>,
        pub wal_spent: Vec<(u64, u64)>,
    }

    impl NonceWalCore {
        pub fn new() -> Self {
            Self {
                wal_next_id: 0,
                ram_pending: Vec::new(),
                wal_spent: Vec::new(),
            }
        }

        /// Allocate the next monotonic nonce ID into volatile RAM pending state while
        /// durably advancing `wal_next_id` using checked addition.
        pub fn alloc(&mut self) -> Result<u64, &'static str> {
            let next = self
                .wal_next_id
                .checked_add(1)
                .ok_or("nonce wal_next_id overflow")?;
            let id = self.wal_next_id;
            self.wal_next_id = next;
            self.ram_pending.push(id);
            Ok(id)
        }

        /// Consume pending nonce `id` for `msg_tag` after fsync: requires `id` in
        /// `ram_pending` and `id` not in `wal_spent`.
        pub fn fsync_and_consume(&mut self, id: u64, msg_tag: u64) -> Result<(), &'static str> {
            let mut s = 0;
            while s < self.wal_spent.len() {
                if self.wal_spent[s].0 == id {
                    return Err("nonce already spent in WAL");
                }
                s += 1;
            }
            let mut pending_pos: Option<usize> = None;
            let mut i = 0;
            while i < self.ram_pending.len() {
                if self.ram_pending[i] == id {
                    pending_pos = Some(i);
                    break;
                }
                i += 1;
            }
            match pending_pos {
                None => Err("nonce not found in ram_pending"),
                Some(pos) => {
                    self.ram_pending.remove(pos);
                    self.wal_spent.push((id, msg_tag));
                    Ok(())
                }
            }
        }

        /// Simulate power-loss crash and WAL reload: wipes volatile `ram_pending`,
        /// preserving durable `wal_next_id` and `wal_spent`.
        pub fn crash_reload(&mut self) {
            self.ram_pending.clear();
        }
    }

    /// Pure crash-safe SHRINCS stateful WOTS+C / XMSS + one-time FORS fallback WAL state machine.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ShrincsWalCore {
        pub wal_next_leaf: u64,
        pub max_leaves: u64,
        pub fors_spent: bool,
        pub stateful_sigs: Vec<(u64, u64)>,
        pub stateless_sigs: Vec<u64>,
    }

    impl ShrincsWalCore {
        /// Default stateful XMSS/WOTS+C leaf capacity (`2,048` = height-11 `SHRINCS_STATEFUL_LEAVES`).
        pub const DEFAULT_MAX_LEAVES: u64 = 2048;

        pub fn new(max_leaves: u64) -> Self {
            Self {
                wal_next_leaf: 0,
                max_leaves,
                fors_spent: false,
                stateful_sigs: Vec::new(),
                stateless_sigs: Vec::new(),
            }
        }

        /// Consume the next stateful leaf (`wal_next_leaf < max_leaves`), advance
        /// `wal_next_leaf`, record `(leaf, msg_tag)`, and return `Ok(leaf)`.
        pub fn sign_stateful(&mut self, msg_tag: u64) -> Result<u64, &'static str> {
            if self.wal_next_leaf >= self.max_leaves {
                return Err("SHRINCS stateful leaves exhausted");
            }
            let leaf = self.wal_next_leaf;
            let next = leaf
                .checked_add(1)
                .ok_or("SHRINCS wal_next_leaf overflow")?;
            self.wal_next_leaf = next;
            self.stateful_sigs.push((leaf, msg_tag));
            Ok(leaf)
        }

        /// Consume the strictly one-time emergency FORS fallback (`!fors_spent`),
        /// set `fors_spent = true`, and record `msg_tag`.
        pub fn sign_onetime_fors(&mut self, msg_tag: u64) -> Result<(), &'static str> {
            if self.fors_spent {
                return Err("SHRINCS one-time FORS fallback already spent");
            }
            self.fors_spent = true;
            self.stateless_sigs.push(msg_tag);
            Ok(())
        }

        /// Simulate crash and WAL reload: all durable fields are preserved identically.
        pub fn crash_reload(&mut self) {}
    }

    impl Default for ShrincsWalCore {
        fn default() -> Self {
            Self::new(Self::DEFAULT_MAX_LEAVES)
        }
    }
}

pub mod connector_gate {
    use alloc::vec::Vec;

    /// Pre-broadcast decision of [`ConnectorForfeitGateCore::evaluate_pre_broadcast`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum GateOutcomeCore {
        BroadcastAuthorized,
        PreBroadcastBlameAbort(Vec<u64>),
    }

    /// Pure pre-broadcast connector forfeit gate core.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ConnectorForfeitGateCore {
        pub registered_inputs: Vec<u64>,
        pub forfeited_inputs: Vec<u64>,
    }

    /// Short alias for [`ConnectorForfeitGateCore`].
    pub type ConnectorGateCore = ConnectorForfeitGateCore;

    impl ConnectorForfeitGateCore {
        /// Construct a pre-broadcast gate from unique registered input IDs
        /// (rejects empty or duplicate input lists).
        pub fn new(inputs: Vec<u64>) -> Result<Self, &'static str> {
            if inputs.is_empty() {
                return Err("connector gate requires at least one registered input");
            }
            let mut i = 0;
            while i < inputs.len() {
                let mut j = i + 1;
                while j < inputs.len() {
                    if inputs[i] == inputs[j] {
                        return Err("duplicate registered input ID");
                    }
                    j += 1;
                }
                i += 1;
            }
            Ok(Self {
                registered_inputs: inputs,
                forfeited_inputs: Vec::new(),
            })
        }

        /// Record a valid forfeit for `input_id` (rejects unknown or duplicate IDs).
        pub fn submit_forfeit(&mut self, input_id: u64) -> Result<(), &'static str> {
            let mut known = false;
            let mut i = 0;
            while i < self.registered_inputs.len() {
                if self.registered_inputs[i] == input_id {
                    known = true;
                    break;
                }
                i += 1;
            }
            if !known {
                return Err("forfeit submitted for unknown input ID");
            }
            let mut j = 0;
            while j < self.forfeited_inputs.len() {
                if self.forfeited_inputs[j] == input_id {
                    return Err("duplicate forfeit for input ID");
                }
                j += 1;
            }
            self.forfeited_inputs.push(input_id);
            Ok(())
        }

        /// Authorize L1 broadcast iff 100% of registered inputs submitted valid forfeits;
        /// otherwise abort pre-broadcast and blame all missing culprit input IDs.
        pub fn evaluate_pre_broadcast(&self) -> GateOutcomeCore {
            let mut culprits = Vec::new();
            let mut i = 0;
            while i < self.registered_inputs.len() {
                let id = self.registered_inputs[i];
                let mut found = false;
                let mut j = 0;
                while j < self.forfeited_inputs.len() {
                    if self.forfeited_inputs[j] == id {
                        found = true;
                        break;
                    }
                    j += 1;
                }
                if !found {
                    culprits.push(id);
                }
                i += 1;
            }
            if culprits.is_empty() {
                GateOutcomeCore::BroadcastAuthorized
            } else {
                GateOutcomeCore::PreBroadcastBlameAbort(culprits)
            }
        }
    }
}

pub mod koala_gadgets {
    /// KoalaBear prime modulus `p = 2^31 - 2^24 + 1 = 2,130,706,433`.
    pub const KOALA_P: u64 = 0x7f00_0001;
    /// Low-limb bit width (`24` bits, matching `voucher_circuit.rs` `amount_lo24_lc`).
    pub const LIMB_LO_BITS: u32 = 24;
    /// Low-limb radix (`2^24 = 16,777,216`).
    pub const LIMB_LO_BASE: u64 = 1u64 << 24;
    /// High-limb bit width (`27` bits, matching `voucher_circuit.rs` `amount_hi27_lc`).
    pub const LIMB_HI_BITS: u32 = 27;
    /// High-limb bound (`2^27 = 134,217,728`; `2^24 * 2^27 = 2^51`).
    pub const LIMB_HI_BASE: u64 = 1u64 << 27;

    /// Check exact 51-bit two-limb conservation over KoalaBear `F_p` without modular wraparound
    /// using the biased-8 4-bit carry (`carry ∈ 0..16`, matching `RustRefinement.lean` & `voucher_circuit.rs`):
    /// - `in_lo.len() == in_hi.len() <= 8`
    /// - `out_lo.len() == out_hi.len() <= 8`
    /// - `carry < 16`
    /// - every `lo < 2^24` and every `hi < 2^27`
    /// - `lhs_lo = sum_in_lo + 8 * 2^24 < KOALA_P`, `rhs_lo = sum_out_lo + carry * 2^24 < KOALA_P`
    /// - `lhs_hi = sum_in_hi + carry < KOALA_P`, `rhs_hi = sum_out_hi + 8 < KOALA_P`
    /// - `lhs_lo % KOALA_P == rhs_lo % KOALA_P` AND `lhs_hi % KOALA_P == rhs_hi % KOALA_P`.
    ///
    /// With `(24-bit lo, 27-bit hi)`, even 8 max-limb inputs/outputs satisfy:
    /// - `lhs_lo <= 16 * 2^24 - 8 = 268,435,448 < KOALA_P`,
    /// - `rhs_lo <= 23 * 2^24 - 8 = 385,875,960 < KOALA_P`,
    /// - `lhs_hi <= 8 * (2^27 - 1) + 15 = 1,073,741,831 < KOALA_P`,
    /// - `rhs_hi <= 8 * (2^27 - 1) + 8  = 1,073,741,824 < KOALA_P`,
    /// completely eliminating the 8-input `KOALA_P` overflow bug!
    pub fn koala_51bit_limb_check(
        in_lo: &[u64],
        in_hi: &[u64],
        out_lo: &[u64],
        out_hi: &[u64],
        carry: u64,
    ) -> bool {
        if in_lo.len() != in_hi.len()
            || out_lo.len() != out_hi.len()
            || in_lo.len() > 8
            || out_lo.len() > 8
            || carry >= 16
        {
            return false;
        }

        let mut sum_in_lo: u64 = 0;
        let mut sum_in_hi: u64 = 0;
        let mut i = 0;
        while i < in_lo.len() {
            let lo = in_lo[i];
            let hi = in_hi[i];
            if lo >= LIMB_LO_BASE || hi >= LIMB_HI_BASE {
                return false;
            }
            sum_in_lo += lo;
            sum_in_hi += hi;
            i += 1;
        }

        let mut sum_out_lo: u64 = 0;
        let mut sum_out_hi: u64 = 0;
        let mut j = 0;
        while j < out_lo.len() {
            let lo = out_lo[j];
            let hi = out_hi[j];
            if lo >= LIMB_LO_BASE || hi >= LIMB_HI_BASE {
                return false;
            }
            sum_out_lo += lo;
            sum_out_hi += hi;
            j += 1;
        }

        let lhs_lo = sum_in_lo + 8 * LIMB_LO_BASE;
        let rhs_lo = sum_out_lo + carry * LIMB_LO_BASE;
        let lhs_hi = sum_in_hi + carry;
        let rhs_hi = sum_out_hi + 8;

        lhs_lo < KOALA_P
            && rhs_lo < KOALA_P
            && lhs_hi < KOALA_P
            && rhs_hi < KOALA_P
            && (lhs_lo % KOALA_P) == (rhs_lo % KOALA_P)
            && (lhs_hi % KOALA_P) == (rhs_hi % KOALA_P)
    }

    /// Zero-leakage KoalaBear `F_p` Merkle conditional-swap gadget:
    /// requires `cur < KOALA_P`, `sib < KOALA_P`, `is_right <= 1`;
    /// computes `left = (cur + is_right * (sib + KOALA_P - cur)) % KOALA_P`
    /// and `right = (cur + sib + KOALA_P - left) % KOALA_P`.
    pub fn merkle_cond_swap_fp(
        cur: u64,
        sib: u64,
        is_right: u64,
    ) -> Result<(u64, u64), &'static str> {
        if cur >= KOALA_P || sib >= KOALA_P {
            return Err("field element out of KoalaBear range");
        }
        if is_right > 1 {
            return Err("merkle direction bit must be boolean (0 or 1)");
        }
        let left = (cur + is_right * (sib + KOALA_P - cur)) % KOALA_P;
        let right = (cur + sib + KOALA_P - left) % KOALA_P;
        Ok((left, right))
    }
}

pub mod wire_framing {
    /// Hard ceiling on decoded vector element counts to prevent allocation DoS.
    pub const MAX_WIRE_VEC_LEN: u32 = 4096;
    /// Hard ceiling on total canonical wire message length (`1 MiB`).
    pub const MAX_WIRE_BYTES: u64 = 1_048_576;

    /// Validate a canonical `BSHW` v1 wire header (`"BSHW" || 0x01`) and total length bound.
    /// Returns the body start offset `Ok(5)` on success.
    pub fn check_bshw_header(bytes: &[u8]) -> Result<usize, &'static str> {
        if (bytes.len() as u64) > MAX_WIRE_BYTES {
            return Err("wire payload exceeds MAX_WIRE_BYTES");
        }
        if bytes.len() < 5 {
            return Err("unexpected EOF in wire payload");
        }
        if bytes[0] != b'B' || bytes[1] != b'S' || bytes[2] != b'H' || bytes[3] != b'W' {
            return Err("invalid wire magic (expected BSHW)");
        }
        if bytes[4] != 1 {
            return Err("unsupported wire version");
        }
        Ok(5)
    }

    /// Validate a canonical `BSPQ` v1 PQ WHIR-STARK proof header
    /// (`"BSPQ" || 0x01 || profile(1..=3) || depth(1..=16) || body(>=1 byte)`).
    /// Returns `Ok((profile, depth))` on success.
    pub fn check_bspq_header(bytes: &[u8]) -> Result<(u8, u8), &'static str> {
        if (bytes.len() as u64) > MAX_WIRE_BYTES {
            return Err("PQ WHIR-STARK proof exceeds MAX_WIRE_BYTES");
        }
        if bytes.len() < 8 {
            return Err("PQ WHIR-STARK proof too short");
        }
        if bytes[0] != b'B' || bytes[1] != b'S' || bytes[2] != b'P' || bytes[3] != b'Q' {
            return Err("PQ WHIR-STARK bad magic");
        }
        if bytes[4] != 1 {
            return Err("PQ WHIR-STARK unsupported version");
        }
        let profile = bytes[5];
        if profile < 1 || profile > 3 {
            return Err("PQ WHIR-STARK unknown security profile");
        }
        let depth = bytes[6];
        if depth < 1 || depth > 16 {
            return Err("PQ WHIR-STARK merkle depth must be in 1..=16");
        }
        Ok((profile, depth))
    }

    /// Validate a decoded vector length prefix `count` against `MAX_WIRE_VEC_LEN`,
    /// nonzero minimum element size `elem_min_bytes`, and remaining payload bytes without overflow.
    pub fn checked_vec_len(
        count: u32,
        elem_min_bytes: u64,
        remaining: u64,
    ) -> Result<usize, &'static str> {
        if count > MAX_WIRE_VEC_LEN {
            return Err("wire vector length exceeds maximum bound");
        }
        if elem_min_bytes == 0 {
            return Err("wire element minimum size must be nonzero");
        }
        match (count as u64).checked_mul(elem_min_bytes) {
            Some(needed) if needed <= remaining => Ok(count as usize),
            _ => Err("truncated wire vector payload"),
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use crate::connector_gate::{ConnectorForfeitGateCore, ConnectorGateCore, GateOutcomeCore};
    use crate::koala_gadgets::{
        koala_51bit_limb_check, merkle_cond_swap_fp, KOALA_P, LIMB_HI_BASE, LIMB_HI_BITS,
        LIMB_LO_BASE, LIMB_LO_BITS,
    };
    use crate::quarantine::{
        adaptive_wakeup_bits, adaptive_wakeup_bucket_u64, check_fresh_change_key,
        check_ln_spend_allowed, count_mod500_complement_pairs, mpp_guard_record,
        plan_arbitrary_blinded_send, plan_canonical_denoms, plan_pr1_stock_refresh_outputs,
        ArbitrarySendPolicyCore, SpendPolicyCore, TaintCore, BIP433_P2A_DUST_SAT,
        CANONICAL_DENOMS_SAT, P2A_DUST_SAT, P2TR_DUST_SAT, VALUE_BOUND,
    };
    use crate::wal::{NonceWalCore, ShrincsWalCore};
    use crate::wire_framing::{
        check_bshw_header, check_bspq_header, checked_vec_len, MAX_WIRE_BYTES, MAX_WIRE_VEC_LEN,
    };

    #[test]
    fn quarantine_canonical_denoms_exact_conservation_and_caps() {
        assert_eq!(CANONICAL_DENOMS_SAT.len(), 19);
        assert_eq!(CANONICAL_DENOMS_SAT[0], 500_000_000);
        assert_eq!(CANONICAL_DENOMS_SAT[18], 500);
        assert_eq!(VALUE_BOUND, 1u64 << 51);
        assert_eq!(P2TR_DUST_SAT, 330);
        assert_eq!(BIP433_P2A_DUST_SAT, 240);
        assert_eq!(P2A_DUST_SAT, P2TR_DUST_SAT);

        let (outs, rem) = plan_canonical_denoms(137_450, 4);
        assert_eq!(outs, vec![100_000, 20_000, 10_000, 5_000]);
        assert_eq!(rem, 2_450);
        assert_eq!(outs.iter().sum::<u64>() + rem, 137_450);

        let (outs_wide, rem_wide) = plan_canonical_denoms(137_450, 8);
        assert_eq!(outs_wide, vec![100_000, 20_000, 10_000, 5_000, 2_000]);
        assert_eq!(rem_wide, 450);
        assert_eq!(outs_wide.iter().sum::<u64>() + rem_wide, 137_450);

        // Multi-BTC decomposition up to 5 BTC per canonical output!
        let (outs_3btc, rem_3btc) = plan_canonical_denoms(300_000_000, 4);
        assert_eq!(outs_3btc, vec![200_000_000, 100_000_000]);
        assert_eq!(rem_3btc, 0);

        let (outs_zero_cap, rem_zero_cap) = plan_canonical_denoms(100_000, 0);
        assert!(outs_zero_cap.is_empty());
        assert_eq!(rem_zero_cap, 100_000);

        // Large values including >= 500M sat (5 BTC) and u64::MAX with bounded max_outputs
        for amt in [
            0u64,
            1,
            329,
            330,
            499,
            500,
            999,
            1_234,
            12_345_678,
            75_432_100,
            300_000_000,
            1_234_567_890,
            3_000_000_000,
            VALUE_BOUND - 1,
            u64::MAX,
        ] {
            for max_out in [0usize, 1, 4, 8, 16] {
                let (o, r) = plan_canonical_denoms(amt, max_out);
                assert!(o.len() <= max_out);
                for d in &o {
                    assert!(CANONICAL_DENOMS_SAT.contains(d));
                }
                let sum: u64 = o.iter().sum();
                assert_eq!(sum + r, amt);
                if o.len() < max_out {
                    assert!(r < 500);
                }
            }
        }

        // PR-1 stock captaind (pver=6, zero KVAC) refresh output planner: NEVER drops satoshis!
        assert_eq!(plan_pr1_stock_refresh_outputs(0, 4), (vec![], None));
        assert_eq!(plan_pr1_stock_refresh_outputs(329, 4), (vec![], Some(329)));
        assert_eq!(
            plan_pr1_stock_refresh_outputs(100_000, 0),
            (vec![], Some(100_000))
        );
        assert_eq!(
            plan_pr1_stock_refresh_outputs(100_000, 1),
            (vec![100_000], None)
        );
        assert_eq!(
            plan_pr1_stock_refresh_outputs(123_456, 1),
            (vec![], Some(123_456))
        );
        assert_eq!(
            plan_pr1_stock_refresh_outputs(300_000_000, 4),
            (vec![200_000_000, 100_000_000], None)
        );
        // 30 BTC capped at 4 outputs -> 3x 5 BTC Clean + 15 BTC Quarantined (0 sat lost!)
        assert_eq!(
            plan_pr1_stock_refresh_outputs(3_000_000_000, 4),
            (
                vec![500_000_000, 500_000_000, 500_000_000],
                Some(1_500_000_000)
            )
        );
        // Odd residual >= 330 sat reserves 1 slot -> 3 Clean + 1 Quarantined
        assert_eq!(
            plan_pr1_stock_refresh_outputs(137_450, 4),
            (vec![100_000, 20_000, 10_000], Some(7_450))
        );
        // Greedy cliff cases (`D + r` with `0 < r < 330`): splits `D + r - 330` across free slots!
        assert_eq!(
            plan_pr1_stock_refresh_outputs(1_000_200, 4),
            (vec![500_000, 200_000, 200_000], Some(100_200))
        );
        assert_eq!(
            plan_pr1_stock_refresh_outputs(500_000_200, 4),
            (vec![200_000_000, 200_000_000, 50_000_000], Some(50_000_200))
        );
        assert_eq!(plan_pr1_stock_refresh_outputs(700, 4), (vec![], Some(700)));
        assert_eq!(
            plan_pr1_stock_refresh_outputs(1_200, 4),
            (vec![500], Some(700))
        );
        assert_eq!(
            plan_pr1_stock_refresh_outputs(150_200, 4),
            (vec![100_000, 20_000, 20_000], Some(10_200))
        );
        for amt in [
            330u64,
            499,
            500,
            600,
            700,
            1_200,
            1_234,
            100_100,
            137_450,
            150_200,
            1_000_200,
            12_345_678,
            300_000_000,
            500_000_200,
            3_000_000_000,
            VALUE_BOUND - 1,
        ] {
            for max_out in [1usize, 2, 4, 8] {
                let (clean, quar) = plan_pr1_stock_refresh_outputs(amt, max_out);
                let total_outs = clean.len() + usize::from(quar.is_some());
                assert!(total_outs <= max_out);
                for d in &clean {
                    assert!(CANONICAL_DENOMS_SAT.contains(d));
                }
                if let Some(q) = quar {
                    assert!(q >= P2TR_DUST_SAT);
                }
                let total_sat = clean.iter().sum::<u64>() + quar.unwrap_or(0);
                assert_eq!(total_sat, amt, "PR-1 planner must conserve 100% of satoshis!");
            }
        }
    }

    #[test]
    fn quarantine_adaptive_wakeup_buckets_and_boundaries() {
        assert_eq!(adaptive_wakeup_bits(0), 6);
        assert_eq!(adaptive_wakeup_bits(1_000), 6);
        assert_eq!(adaptive_wakeup_bits(1_001), 8);
        assert_eq!(adaptive_wakeup_bits(4_000), 8);
        assert_eq!(adaptive_wakeup_bits(4_001), 10);
        assert_eq!(adaptive_wakeup_bits(16_000), 10);
        assert_eq!(adaptive_wakeup_bits(16_001), 12);
        assert_eq!(adaptive_wakeup_bits(u64::MAX), 12);

        assert_eq!(adaptive_wakeup_bucket_u64(0xFFFF, 500), (6, 0x003F));
        assert_eq!(adaptive_wakeup_bucket_u64(0xFFFF, 2_500), (8, 0x00FF));
        assert_eq!(adaptive_wakeup_bucket_u64(0xFFFF, 10_000), (10, 0x03FF));
        assert_eq!(adaptive_wakeup_bucket_u64(0xFFFF, 50_000), (12, 0x0FFF));
        assert_eq!(adaptive_wakeup_bucket_u64(0xABCD, 1_000), (6, 0xABCD >> 10));
        assert_eq!(adaptive_wakeup_bucket_u64(0xABCD, 4_000), (8, 0xABCD >> 8));
        assert_eq!(
            adaptive_wakeup_bucket_u64(0xABCD, 16_000),
            (10, 0xABCD >> 6)
        );
        assert_eq!(
            adaptive_wakeup_bucket_u64(0xABCD, 16_001),
            (12, 0xABCD >> 4)
        );
    }

    #[test]
    fn quarantine_spend_policy_fresh_keys_and_mpp_guard() {
        // Empty taints always denied under every policy
        assert!(!check_ln_spend_allowed(&[], SpendPolicyCore::StrictSingleClean));
        assert!(!check_ln_spend_allowed(&[], SpendPolicyCore::AllowMultiClean));
        assert!(!check_ln_spend_allowed(
            &[],
            SpendPolicyCore::ExplicitUrgentOverride
        ));

        // StrictSingleClean
        assert!(check_ln_spend_allowed(
            &[TaintCore::Clean],
            SpendPolicyCore::StrictSingleClean
        ));
        assert!(!check_ln_spend_allowed(
            &[TaintCore::Clean, TaintCore::Clean],
            SpendPolicyCore::StrictSingleClean
        ));
        assert!(!check_ln_spend_allowed(
            &[TaintCore::PreMix],
            SpendPolicyCore::StrictSingleClean
        ));
        assert!(!check_ln_spend_allowed(
            &[TaintCore::Quarantined],
            SpendPolicyCore::StrictSingleClean
        ));

        // AllowMultiClean
        assert!(check_ln_spend_allowed(
            &[TaintCore::Clean, TaintCore::Clean],
            SpendPolicyCore::AllowMultiClean
        ));
        assert!(!check_ln_spend_allowed(
            &[TaintCore::Clean, TaintCore::PreMix],
            SpendPolicyCore::AllowMultiClean
        ));
        assert!(!check_ln_spend_allowed(
            &[TaintCore::Clean, TaintCore::Quarantined],
            SpendPolicyCore::AllowMultiClean
        ));

        // ExplicitUrgentOverride
        assert!(check_ln_spend_allowed(
            &[TaintCore::Quarantined],
            SpendPolicyCore::ExplicitUrgentOverride
        ));
        assert!(check_ln_spend_allowed(
            &[TaintCore::PreMix, TaintCore::Quarantined],
            SpendPolicyCore::ExplicitUrgentOverride
        ));

        // Fresh change key distinctness
        assert!(check_fresh_change_key(10, &[]));
        assert!(check_fresh_change_key(10, &[1, 2, 3]));
        assert!(!check_fresh_change_key(10, &[1, 10, 3]));
        assert!(!check_fresh_change_key(10, &[1, 2, 1]));

        // MPP guard
        let mut used = Vec::new();
        assert!(mpp_guard_record(&mut used, 1, 0xAA));
        assert!(!mpp_guard_record(&mut used, 1, 0xAA)); // same gateway + same payment_hash rejected
        assert!(mpp_guard_record(&mut used, 2, 0xAA)); // different gateway allowed
        assert!(mpp_guard_record(&mut used, 1, 0xBB)); // different payment_hash allowed
        assert_eq!(used.len(), 3);
    }

    #[test]
    fn wal_nonce_crash_reload_and_overflow_safety() {
        let mut wal = NonceWalCore::new();
        let id0 = wal.alloc().unwrap();
        let id1 = wal.alloc().unwrap();
        assert_eq!((id0, id1), (0, 1));
        assert_eq!(wal.wal_next_id, 2);
        assert_eq!(wal.ram_pending, vec![0, 1]);

        // Consuming id0 succeeds once, second attempt fails
        wal.fsync_and_consume(id0, 0x1111).unwrap();
        assert!(wal.fsync_and_consume(id0, 0x2222).is_err());
        assert_eq!(wal.ram_pending, vec![1]);
        assert_eq!(wal.wal_spent, vec![(0, 0x1111)]);

        // Unknown nonce cannot be consumed
        assert!(wal.fsync_and_consume(99, 0x3333).is_err());

        // Crash wipes volatile ram_pending but keeps durable wal_next_id and wal_spent
        wal.crash_reload();
        assert!(wal.ram_pending.is_empty());
        assert_eq!(wal.wal_next_id, 2);
        assert_eq!(wal.wal_spent, vec![(0, 0x1111)]);

        // Previously pending id1 cannot be consumed post-crash and next alloc returns 2 (no reuse!)
        assert!(wal.fsync_and_consume(id1, 0x4444).is_err());
        let id2 = wal.alloc().unwrap();
        assert_eq!(id2, 2);

        // Overflow guard at u64::MAX
        let mut max_wal = NonceWalCore {
            wal_next_id: u64::MAX,
            ram_pending: Vec::new(),
            wal_spent: Vec::new(),
        };
        assert!(max_wal.alloc().is_err());
        assert_eq!(max_wal.wal_next_id, u64::MAX);
    }

    #[test]
    fn wal_shrincs_stateful_and_onetime_fors_crash_safety() {
        let def = ShrincsWalCore::default();
        assert_eq!(def.max_leaves, 2048);

        let mut wal = ShrincsWalCore::new(3);
        assert_eq!(wal.sign_stateful(10).unwrap(), 0);
        assert_eq!(wal.sign_stateful(20).unwrap(), 1);
        wal.crash_reload();
        assert_eq!(wal.wal_next_leaf, 2);
        assert_eq!(wal.sign_stateful(30).unwrap(), 2);
        // Stateful capacity exhausted
        assert!(wal.sign_stateful(40).is_err());
        assert_eq!(wal.stateful_sigs, vec![(0, 10), (1, 20), (2, 30)]);

        // Strictly one-time FORS fallback survives crash/reload
        assert!(!wal.fors_spent);
        wal.sign_onetime_fors(0xBEEF).unwrap();
        assert!(wal.fors_spent);
        wal.crash_reload();
        assert!(wal.fors_spent);
        assert!(wal.sign_onetime_fors(0xCAFE).is_err());
        assert_eq!(wal.stateless_sigs, vec![0xBEEF]);
    }

    #[test]
    fn connector_gate_pre_broadcast_authorization_and_blame() {
        // Reject empty and duplicate inputs
        assert!(ConnectorForfeitGateCore::new(vec![]).is_err());
        assert!(ConnectorForfeitGateCore::new(vec![1, 2, 1]).is_err());

        // Verify ConnectorGateCore alias works identically
        let mut gate: ConnectorGateCore = ConnectorForfeitGateCore::new(vec![10, 20, 30]).unwrap();
        // Unknown input rejected
        assert!(gate.submit_forfeit(99).is_err());

        gate.submit_forfeit(20).unwrap();
        // Duplicate forfeit rejected
        assert!(gate.submit_forfeit(20).is_err());

        // Missing inputs 10 and 30 -> PreBroadcastBlameAbort([10, 30])
        assert_eq!(
            gate.evaluate_pre_broadcast(),
            GateOutcomeCore::PreBroadcastBlameAbort(vec![10, 30])
        );

        gate.submit_forfeit(10).unwrap();
        assert_eq!(
            gate.evaluate_pre_broadcast(),
            GateOutcomeCore::PreBroadcastBlameAbort(vec![30])
        );

        gate.submit_forfeit(30).unwrap();
        assert_eq!(
            gate.evaluate_pre_broadcast(),
            GateOutcomeCore::BroadcastAuthorized
        );
    }

    #[test]
    fn koala_gadgets_51bit_conservation_and_cond_swap() {
        assert_eq!(KOALA_P, 2_130_706_433);
        assert_eq!(LIMB_LO_BITS, 24);
        assert_eq!(LIMB_LO_BASE, 1u64 << 24);
        assert_eq!(LIMB_HI_BITS, 27);
        assert_eq!(LIMB_HI_BASE, 1u64 << 27);

        // Valid biased-8 zero-net-carry conservation: [1000, 2000] == [3000] (carry = 8)
        assert!(koala_51bit_limb_check(&[1000, 2000], &[0, 0], &[3000], &[0], 8));

        // Valid +1 carry across 2^24 boundary (biased carry = 9):
        // Two inputs each (lo = 2^24 - 1, hi = 5) -> sum = (2^25 - 2) + 10*2^24 = (2^24 - 2) + 11*2^24
        let max_lo = LIMB_LO_BASE - 1;
        let max_hi = LIMB_HI_BASE - 1;
        assert!(koala_51bit_limb_check(
            &[max_lo, max_lo],
            &[5, 5],
            &[max_lo - 1],
            &[11],
            9
        ));

        // Valid borrow (sum_out_lo > sum_in_lo, biased carry = 7):
        // Input (lo = 0, hi = 1) == Outputs (lo = 2^24 - 1, hi = 0) + (lo = 1, hi = 0)
        assert!(koala_51bit_limb_check(&[0], &[1], &[max_lo, 1], &[0, 0], 7));

        // Wrong carry fails
        assert!(!koala_51bit_limb_check(
            &[max_lo, max_lo],
            &[5, 5],
            &[max_lo - 1],
            &[11],
            8
        ));

        // 8-input max-limb regression test: proves (24-bit lo, 27-bit hi) NEVER overflows KOALA_P!
        // 8 inputs at (2^24 - 1, 2^27 - 1):
        //   lhs_lo = 8*(2^24 - 1) + 8*2^24 = 268,435,448 < KOALA_P
        //   lhs_hi = 8*(2^27 - 1) + 8      = 1,073,741,824 < KOALA_P
        assert!(8 * max_lo + 8 * LIMB_LO_BASE < KOALA_P);
        assert!(8 * max_lo + 15 * LIMB_LO_BASE < KOALA_P);
        assert!(8 * max_hi + 15 < KOALA_P);
        assert!(koala_51bit_limb_check(
            &[max_lo; 8],
            &[max_hi; 8],
            &[max_lo; 8],
            &[max_hi; 8],
            8
        ));
        // 8 inputs at max lo with maximum positive carry (carry = 15):
        // sum_in_lo = 8*(2^24 - 1) = (2^24 - 8) + 7*2^24 -> out_lo = [2^24 - 8, 0..], carry = 15
        // sum_in_hi = 8*(max_hi - 1) -> sum_out_hi = 8*(max_hi - 1) + 7 = 7*max_hi + (max_hi - 1)
        assert!(koala_51bit_limb_check(
            &[max_lo; 8],
            &[max_hi - 1; 8],
            &[LIMB_LO_BASE - 8, 0, 0, 0, 0, 0, 0, 0],
            &[max_hi, max_hi, max_hi, max_hi, max_hi, max_hi, max_hi, max_hi - 1],
            15
        ));

        // Range & length validation
        assert!(!koala_51bit_limb_check(&[0], &[0, 0], &[0], &[0], 8));
        assert!(!koala_51bit_limb_check(&[0; 9], &[0; 9], &[0], &[0], 8));
        assert!(!koala_51bit_limb_check(&[LIMB_LO_BASE], &[0], &[0], &[1], 9));
        assert!(!koala_51bit_limb_check(&[0], &[LIMB_HI_BASE], &[0], &[LIMB_HI_BASE], 8));
        assert!(!koala_51bit_limb_check(&[0], &[0], &[0], &[0], 16));

        // Merkle conditional swap over KoalaBear F_p
        assert_eq!(merkle_cond_swap_fp(42, 99, 0), Ok((42, 99)));
        assert_eq!(merkle_cond_swap_fp(42, 99, 1), Ok((99, 42)));
        assert_eq!(
            merkle_cond_swap_fp(0, KOALA_P - 1, 0),
            Ok((0, KOALA_P - 1))
        );
        assert_eq!(
            merkle_cond_swap_fp(0, KOALA_P - 1, 1),
            Ok((KOALA_P - 1, 0))
        );
        assert_eq!(
            merkle_cond_swap_fp(KOALA_P - 1, 0, 1),
            Ok((0, KOALA_P - 1))
        );
        assert!(merkle_cond_swap_fp(KOALA_P, 0, 0).is_err());
        assert!(merkle_cond_swap_fp(0, KOALA_P, 1).is_err());
        assert!(merkle_cond_swap_fp(1, 2, 2).is_err());
    }

    #[test]
    fn wire_framing_bshw_bspq_and_checked_vec_len() {
        assert_eq!(MAX_WIRE_VEC_LEN, 4096);
        assert_eq!(MAX_WIRE_BYTES, 1_048_576);

        // BSHW header checks
        assert_eq!(check_bshw_header(b"BSHW\x01"), Ok(5));
        assert_eq!(check_bshw_header(b"BSHW\x01hello"), Ok(5));
        assert!(check_bshw_header(b"BSHW").is_err());
        assert!(check_bshw_header(b"BSHX\x01").is_err());
        assert!(check_bshw_header(b"BSHW\x02").is_err());
        let mut oversized = vec![0u8; (MAX_WIRE_BYTES as usize) + 1];
        oversized[0..5].copy_from_slice(b"BSHW\x01");
        assert!(check_bshw_header(&oversized).is_err());

        // BSPQ header checks
        assert_eq!(check_bspq_header(b"BSPQ\x01\x01\x0a\x99"), Ok((1, 10)));
        assert_eq!(check_bspq_header(b"BSPQ\x01\x03\x10\x00"), Ok((3, 16)));
        assert!(check_bspq_header(b"BSPQ\x01\x01\x0a").is_err()); // len 7 < 8
        assert!(check_bspq_header(b"BSHW\x01\x01\x0a\x00").is_err());
        assert!(check_bspq_header(b"BSPQ\x02\x01\x0a\x00").is_err());
        assert!(check_bspq_header(b"BSPQ\x01\x00\x0a\x00").is_err()); // profile 0
        assert!(check_bspq_header(b"BSPQ\x01\x04\x0a\x00").is_err()); // profile 4
        assert!(check_bspq_header(b"BSPQ\x01\x01\x00\x00").is_err()); // depth 0
        assert!(check_bspq_header(b"BSPQ\x01\x01\x11\x00").is_err()); // depth 17
        oversized[0..7].copy_from_slice(b"BSPQ\x01\x01\x0a");
        assert!(check_bspq_header(&oversized).is_err());

        // checked_vec_len checks
        assert_eq!(checked_vec_len(0, 1, 0), Ok(0));
        assert_eq!(checked_vec_len(10, 32, 320), Ok(10));
        assert_eq!(checked_vec_len(4096, 1, 4096), Ok(4096));
        assert!(checked_vec_len(4097, 1, 10_000).is_err());
        assert!(checked_vec_len(0, 0, 100).is_err());
        assert!(checked_vec_len(10, 32, 319).is_err());
        // Overflow in count * elem_min_bytes must return Err, not Ok!
        assert!(checked_vec_len(4096, u64::MAX, u64::MAX).is_err());

        // Exact MAX_WIRE_BYTES boundary accepted
        let mut exact_max = vec![0u8; MAX_WIRE_BYTES as usize];
        exact_max[0..5].copy_from_slice(b"BSHW\x01");
        assert_eq!(check_bshw_header(&exact_max), Ok(5));
        exact_max[0..7].copy_from_slice(b"BSPQ\x01\x02\x10");
        assert_eq!(check_bspq_header(&exact_max), Ok((2, 16)));
    }

    #[test]
    fn wal_nonce_multi_crash_never_reuses_id() {
        let mut wal = NonceWalCore::new();
        let mut seen = Vec::new();
        for round in 0u64..16 {
            let id = wal.alloc().unwrap();
            assert!(!seen.contains(&id));
            seen.push(id);
            if round % 2 == 0 {
                wal.fsync_and_consume(id, round + 100).unwrap();
            } else {
                // Simulate crash before consume: id is abandoned and never reused
                wal.crash_reload();
                assert!(wal.fsync_and_consume(id, round + 200).is_err());
            }
        }
        assert_eq!(wal.wal_next_id, 16);
        assert_eq!(wal.wal_spent.len(), 8);
    }

    #[test]
    fn wal_shrincs_full_2048_leaf_cycle_and_single_fors() {
        let mut wal = ShrincsWalCore::default();
        assert_eq!(wal.max_leaves, 2048);
        for expected in 0u64..2048 {
            let leaf = wal.sign_stateful(expected ^ 0xA5A5).unwrap();
            assert_eq!(leaf, expected);
            if expected % 128 == 0 {
                wal.crash_reload();
            }
        }
        assert_eq!(wal.wal_next_leaf, 2048);
        assert!(wal.sign_stateful(999).is_err());
        wal.sign_onetime_fors(0xDEAD_BEEF).unwrap();
        wal.crash_reload();
        assert!(wal.sign_onetime_fors(0xDEAD_BEEF).is_err());
        assert_eq!(wal.stateful_sigs.len(), 2048);
        assert_eq!(wal.stateless_sigs.len(), 1);
    }

    #[test]
    fn koala_51bit_8_inputs_max_limbs_and_biased_carry_15_exact_conservation() {
        // 8 inputs each with lo = 2^24 - 1, hi = 100 -> sum_lo = 8*2^24 - 8 = (2^24 - 8) + 7*2^24
        // Biased-8 carry = 8 + 7 = 15; lhs_lo = 16*2^24 - 8 = 268,435,448 < KOALA_P!
        // Previously failed under the buggy (27-bit lo, 24-bit hi) split; now PASSES cleanly!
        let max_lo = LIMB_LO_BASE - 1;
        let in_lo = [max_lo; 8];
        let in_hi = [100u64; 8];
        let out_lo = [LIMB_LO_BASE - 8];
        let out_hi = [807u64];
        assert!(koala_51bit_limb_check(&in_lo, &in_hi, &out_lo, &out_hi, 15));

        // Verify exact 51-bit integer equality holds
        let sum_in: u128 = in_lo
            .iter()
            .zip(in_hi.iter())
            .map(|(&lo, &hi)| (lo as u128) + (hi as u128) * (LIMB_LO_BASE as u128))
            .sum();
        let sum_out: u128 = out_lo
            .iter()
            .zip(out_hi.iter())
            .map(|(&lo, &hi)| (lo as u128) + (hi as u128) * (LIMB_LO_BASE as u128))
            .sum();
        assert_eq!(sum_in, sum_out);

        // High-limb mismatch rejected
        assert!(!koala_51bit_limb_check(&in_lo, &in_hi, &out_lo, &[806], 15));
        // Enum discriminants match Lean 4 encoding
        assert_eq!(TaintCore::PreMix as u8, 0);
        assert_eq!(TaintCore::Clean as u8, 1);
        assert_eq!(TaintCore::Quarantined as u8, 2);
        assert_eq!(SpendPolicyCore::StrictSingleClean as u8, 0);
        assert_eq!(SpendPolicyCore::AllowMultiClean as u8, 1);
        assert_eq!(SpendPolicyCore::ExplicitUrgentOverride as u8, 2);
        assert_eq!(ArbitrarySendPolicyCore::ExactWithQuarantinedChange as u8, 0);
        assert_eq!(ArbitrarySendPolicyCore::Phase2UnredeemedBurn as u8, 1);
    }

    #[test]
    fn quarantine_arbitrary_send_exact_vs_phase2_burn() {
        // Invalid inputs rejected
        assert!(plan_arbitrary_blinded_send(
            10_000,
            329,
            16,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange
        )
        .is_none());
        assert!(plan_arbitrary_blinded_send(
            10_100,
            6_123,
            16,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange
        )
        .is_none());
        assert!(plan_arbitrary_blinded_send(
            5_000,
            6_123,
            16,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange
        )
        .is_none());
        assert!(plan_arbitrary_blinded_send(
            10_000,
            6_123,
            0,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange
        )
        .is_none());

        // 6,123 sat from 10,000 Clean: exact mode emits complementary 623 + 377 pair
        let p_exact = plan_arbitrary_blinded_send(
            10_000,
            6_123,
            16,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
        )
        .unwrap();
        assert_eq!(p_exact.recip_clean, vec![5_000, 500]);
        assert_eq!(p_exact.recip_quarantined, Some(623));
        assert_eq!(p_exact.change_clean, vec![2_000, 1_000, 500]);
        assert_eq!(p_exact.change_quarantined, Some(377));
        assert_eq!(p_exact.phase2_unredeemed_burn_sat, 0);
        let mut all_exact = p_exact.recip_clean.clone();
        all_exact.extend(p_exact.recip_quarantined);
        all_exact.extend(&p_exact.change_clean);
        all_exact.extend(p_exact.change_quarantined);
        assert_eq!(all_exact.iter().sum::<u64>(), 10_000);
        assert_eq!(count_mod500_complement_pairs(&all_exact), 1);

        // Same 6,123 sat under Phase2UnredeemedBurn: ZERO sender odd leaf, 0 mod-500 pairs
        let p_burn = plan_arbitrary_blinded_send(
            10_000,
            6_123,
            16,
            ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
        )
        .unwrap();
        assert_eq!(p_burn.recip_clean, vec![5_000, 500]);
        assert_eq!(p_burn.recip_quarantined, Some(623));
        assert_eq!(p_burn.change_clean, vec![2_000, 1_000, 500]);
        assert_eq!(p_burn.change_quarantined, None);
        assert_eq!(p_burn.phase2_unredeemed_burn_sat, 377);
        let mut all_burn = p_burn.recip_clean.clone();
        all_burn.extend(p_burn.recip_quarantined);
        all_burn.extend(&p_burn.change_clean);
        assert_eq!(
            all_burn.iter().sum::<u64>() + p_burn.phase2_unredeemed_burn_sat,
            10_000
        );
        assert_eq!(count_mod500_complement_pairs(&all_burn), 0);

        // 9,800 sat from 10,000 (sub-dust change 200 -> burn) vs 10,500 (change 700 -> quarantined)
        let p_sub = plan_arbitrary_blinded_send(
            10_000,
            9_800,
            16,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
        )
        .unwrap();
        assert_eq!(p_sub.recip_quarantined, Some(800));
        assert_eq!(p_sub.change_clean, Vec::<u64>::new());
        assert_eq!(p_sub.change_quarantined, None);
        assert_eq!(p_sub.phase2_unredeemed_burn_sat, 200);

        let p_9800 = plan_arbitrary_blinded_send(
            10_500,
            9_800,
            16,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
        )
        .unwrap();
        assert_eq!(p_9800.recip_quarantined, Some(800));
        assert_eq!(p_9800.change_quarantined, Some(700));
        assert_eq!(p_9800.phase2_unredeemed_burn_sat, 0);

        // Canonical 6,000 sat: zero odd leaves, zero burn
        let p_canon = plan_arbitrary_blinded_send(
            10_000,
            6_000,
            16,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
        )
        .unwrap();
        assert_eq!(p_canon.recip_clean, vec![5_000, 1_000]);
        assert_eq!(p_canon.recip_quarantined, None);
        assert_eq!(p_canon.change_clean, vec![2_000, 2_000]);
        assert_eq!(p_canon.change_quarantined, None);
        assert_eq!(p_canon.phase2_unredeemed_burn_sat, 0);

        // Small dust-valid 400 sat send
        let p_400 = plan_arbitrary_blinded_send(
            1_000,
            400,
            16,
            ArbitrarySendPolicyCore::ExactWithQuarantinedChange,
        )
        .unwrap();
        assert_eq!(p_400.recip_clean, Vec::<u64>::new());
        assert_eq!(p_400.recip_quarantined, Some(400));
        assert_eq!(p_400.change_clean, Vec::<u64>::new());
        assert_eq!(p_400.change_quarantined, Some(600));

        // Phase2UnredeemedBurn MUST fail closed instead of silently burning >= 500 sat when
        // max_outputs_per_side is too tight to represent the canonical change floor!
        assert!(plan_arbitrary_blinded_send(
            1_000_000,
            6_123,
            4,
            ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
        )
        .is_none());
        assert!(plan_arbitrary_blinded_send(
            1_000_000,
            10_000,
            2,
            ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
        )
        .is_none());
        assert!(plan_arbitrary_blinded_send(
            1_000_000,
            10_000,
            1,
            ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
        )
        .is_none());
        assert!(plan_arbitrary_blinded_send(
            1_000_000,
            6_123,
            8,
            ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
        )
        .is_none());
        // 993,500 = 500k + 200k + 200k + 50k + 20k + 20k + 2k + 1k + 500 (9 clean leaves)
        let p_tight_ok = plan_arbitrary_blinded_send(
            1_000_000,
            6_123,
            9,
            ArbitrarySendPolicyCore::Phase2UnredeemedBurn,
        )
        .unwrap();
        assert_eq!(p_tight_ok.phase2_unredeemed_burn_sat, 377);
        assert!(p_tight_ok.phase2_unredeemed_burn_sat < 500);
        assert!(p_tight_ok.change_quarantined.is_none());
    }

    #[test]
    fn quarantine_mod500_complement_pair_counter() {
        assert_eq!(count_mod500_complement_pairs(&[5_000, 2_000, 1_000, 500]), 0);
        assert_eq!(count_mod500_complement_pairs(&[5_000, 623]), 0);
        assert_eq!(
            count_mod500_complement_pairs(&[5_000, 500, 623, 2_000, 1_000, 500, 377]),
            1
        );
        // Two independent complementary pairs in same round: (623, 377) and (800, 700)
        assert_eq!(count_mod500_complement_pairs(&[623, 377, 800, 700]), 2);
        // Two identical 750 leaves sum to 1500 ≡ 0 mod 500
        assert_eq!(count_mod500_complement_pairs(&[750, 750]), 1);
        // Non-canonical 500-multiples and 0 MUST NOT be counted as odd mod-500 complement pairs
        assert_eq!(count_mod500_complement_pairs(&[1_500, 3_000]), 0);
        assert_eq!(count_mod500_complement_pairs(&[0, 0]), 0);
        assert_eq!(count_mod500_complement_pairs(&[1_500, 3_000, 623, 377]), 1);
    }
}
