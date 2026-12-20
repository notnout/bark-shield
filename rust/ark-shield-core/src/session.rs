//! Crash-Safe Write-Ahead Log (WAL) Persistence & `bark` Integration Adapter.
//!
//! Directly mirrors the machine-checked theorems in `lean/ArkPrivacyLean/SessionSafety.lean`:
//! - [`PersistentNonceWal`]: crash-safe BIP-327 2-nonce MuSig2 persistence
//!   (`ArkPrivacy.Session.wal_crash_trace_never_reuses_nonce`).
//! - [`PersistentShrincsWal`]: crash-safe 2,048-leaf SHRINCS stateful WOTS+C / XMSS leaf
//!   monotonicity + strictly ONE-TIME-ONLY emergency FORS fallback (`fors_spent: bool`,
//!   128-bit classical / 64-bit Grover PQ), delegating state transitions to
//!   `ark_shield_verified_core::wal::ShrincsWalCore`.
//! - [`PersistentWalletJournal`]: durable wallet taint inventory, MPP anti-hash-link guard state,
//!   round phase machine, saved `OutputInclusionReceipt`s (for post-crash `EquivocationFraudProof`
//!   publication), and active `EphemeralMailbox` wakeup prefixes.
//! - [`bark_adapter`]: protocol-versioned integration surface aligned with `bark` `v0.9.3+` (`02ccef15`),
//!   including [`bark_adapter::BarkWalletPrivacyGuard`],
//!   [`bark_adapter::InteractiveConnectorForfeitGate`] (pre-broadcast connector forfeit gate —
//!   0 hostage deadlock, 0 server theft!),
//!   [`bark_adapter::Radix4TreeCosignBudget`], and [`bark_adapter::BarkAntiDosArm`].

use std::collections::{HashMap, HashSet};
#[cfg(feature = "file-wal")]
use std::fs::{self, OpenOptions};
#[cfg(feature = "file-wal")]
use std::io::{ErrorKind, Write};
#[cfg(feature = "file-wal")]
use std::path::{Path, PathBuf};
#[cfg(feature = "file-wal")]
use std::sync::atomic::{AtomicU64, Ordering};

use ark_shield_verified_core::wal::NonceWalCore;
#[cfg(feature = "pq-research")]
use ark_shield_verified_core::wal::ShrincsWalCore;
use rand::RngCore;
use zeroize::Zeroize;

use crate::ptlc::{MuSig2AggNonce, MuSig2PubNonce};
use crate::secp_group::{Point, Scalar};
#[cfg(feature = "pq-research")]
use crate::signer::{ReceiptSigner, ShrincsHashSigner, SHRINCS_FORS_SPENT_ERR};
use crate::wallet_policy::{EphemeralMailbox, WalletInventory, WalletVtxo};
use crate::wire::{CanonicalWire, WireReader, WireWriter, MAX_WIRE_VEC_LEN};
use crate::ws_ark::{
    client_sign_tree_partial, client_sign_tree_partials, CrashSafeNonceStore,
    EquivocationFraudProof, OutputInclusionReceipt, RoundProposal,
};

/// Default WAL storage keys.
pub const NONCE_WAL_KEY: &str = "musig2_nonces.wal";
#[cfg(feature = "pq-research")]
pub const SHRINCS_WAL_KEY: &str = "shrincs_signer.wal";
pub const WALLET_JOURNAL_KEY: &str = "wallet_journal.wal";

/// Canonical `BSHW` v1 internal domain tags distinguishing persisted WAL record types.
const WAL_TAG_NONCES: u8 = 0xA1;
#[cfg(feature = "pq-research")]
const WAL_TAG_SHRINCS: u8 = 0xA2;
const WAL_TAG_WALLET_JOURNAL: u8 = 0xA3;

/// Atomic write-ahead log persistence backend.
pub trait WalBackend {
    /// Durably and atomically replace the stored payload for `key` (write + fsync + atomic swap).
    fn save_atomic(&mut self, key: &str, data: &[u8]) -> Result<(), &'static str>;

    /// Load the latest durably persisted payload for `key`, or `Ok(None)` if not yet created.
    fn load(&self, key: &str) -> Result<Option<Vec<u8>>, &'static str>;
}

fn validate_wal_key(key: &str) -> Result<(), &'static str> {
    if key.is_empty() || key.len() > 128 || key == "." || key == ".." {
        return Err("invalid WAL key name");
    }
    if !key
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'_' || b == b'-')
    {
        return Err("WAL key contains disallowed path character");
    }
    Ok(())
}

/// Deterministic in-memory WAL backend for tests, fuzzing, and crash/fault-injection simulations.
#[derive(Clone, Debug, Default)]
pub struct InMemoryWal {
    store: HashMap<String, Vec<u8>>,
    fail_next_save: bool,
}

impl InMemoryWal {
    pub fn new() -> Self {
        Self {
            store: HashMap::new(),
            fail_next_save: false,
        }
    }

    /// Inject a simulated I/O / fsync failure on the very next `save_atomic` call.
    pub fn set_fail_next_save(&mut self, fail: bool) {
        self.fail_next_save = fail;
    }

    /// Snapshot the durable disk image to simulate a hard power-loss crash and restart.
    pub fn snapshot_disk_image(&self) -> Self {
        Self {
            store: self.store.clone(),
            fail_next_save: false,
        }
    }
}

impl WalBackend for InMemoryWal {
    fn save_atomic(&mut self, key: &str, data: &[u8]) -> Result<(), &'static str> {
        validate_wal_key(key)?;
        if self.fail_next_save {
            self.fail_next_save = false;
            return Err("simulated WAL atomic save/fsync failure");
        }
        self.store.insert(key.to_string(), data.to_vec());
        Ok(())
    }

    fn load(&self, key: &str) -> Result<Option<Vec<u8>>, &'static str> {
        validate_wal_key(key)?;
        Ok(self.store.get(key).cloned())
    }
}

#[cfg(feature = "file-wal")]
static FILE_WAL_TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Real filesystem WAL backend: writes to a unique temp file, calls `File::sync_all()`,
/// atomically `fs::rename()`s into place, and strictly fsyncs the parent directory (propagating
/// any parent-directory `sync_all()` error!).
#[cfg(feature = "file-wal")]
#[derive(Clone, Debug)]
pub struct FileWal {
    root_dir: PathBuf,
}

#[cfg(feature = "file-wal")]
impl FileWal {
    pub fn new(root_dir: impl Into<PathBuf>) -> Result<Self, &'static str> {
        let dir = root_dir.into();
        fs::create_dir_all(&dir).map_err(|_| "failed to create FileWal directory")?;
        Ok(Self { root_dir: dir })
    }

    pub fn root_dir(&self) -> &Path {
        &self.root_dir
    }
}

#[cfg(feature = "file-wal")]
impl WalBackend for FileWal {
    fn save_atomic(&mut self, key: &str, data: &[u8]) -> Result<(), &'static str> {
        validate_wal_key(key)?;
        let seq = FILE_WAL_TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let tmp_name = format!("{key}.tmp.{pid}.{seq}");
        let tmp_path = self.root_dir.join(&tmp_name);
        let final_path = self.root_dir.join(key);

        let write_result = (|| -> Result<(), &'static str> {
            let mut f = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp_path)
                .map_err(|_| "failed to create temporary WAL file")?;
            f.write_all(data)
                .map_err(|_| "failed to write temporary WAL file")?;
            f.sync_all()
                .map_err(|_| "failed to fsync temporary WAL file")?;
            Ok(())
        })();

        if let Err(e) = write_result {
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }

        if fs::rename(&tmp_path, &final_path).is_err() {
            let _ = fs::remove_file(&tmp_path);
            return Err("failed to atomically rename WAL file into place");
        }

        // Strict POSIX parent directory fsync for atomic rename durability (errors propagated!).
        let dir_file = fs::File::open(&self.root_dir)
            .map_err(|_| "failed to open WAL parent directory for fsync")?;
        dir_file
            .sync_all()
            .map_err(|_| "failed to fsync WAL parent directory")?;
        Ok(())
    }

    fn load(&self, key: &str) -> Result<Option<Vec<u8>>, &'static str> {
        validate_wal_key(key)?;
        let path = self.root_dir.join(key);
        match fs::read(&path) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
            Err(_) => Err("failed to read WAL file"),
        }
    }
}

// ============================================================================
// 1. PersistentNonceWal (mirrors `wal_crash_trace_never_reuses_nonce`)
// ============================================================================

fn encode_nonce_wal(next_id: u64, spent: &[(u64, [u8; 32])]) -> Vec<u8> {
    let mut w = WireWriter::new_framed();
    w.write_u8(WAL_TAG_NONCES);
    w.write_u64(next_id);
    w.write_vec_len(spent.len());
    for (id, msg) in spent {
        w.write_u64(*id);
        w.write_fixed(msg);
    }
    w.into_bytes()
}

fn decode_nonce_wal(bytes: &[u8]) -> Result<(u64, Vec<(u64, [u8; 32])>), &'static str> {
    let mut r = WireReader::new_framed(bytes)?;
    if r.read_u8()? != WAL_TAG_NONCES {
        return Err("unexpected WAL domain tag (expected nonce WAL)");
    }
    let next_id = r.read_u64()?;
    let count = r.read_vec_len()?;
    let mut spent = Vec::with_capacity(count.min(256));
    let mut seen_ids = HashSet::with_capacity(count.min(256));
    for _ in 0..count {
        let id = r.read_u64()?;
        let msg = r.read_fixed::<32>()?;
        if id >= next_id {
            return Err("corrupt nonce WAL: spent id >= next_id");
        }
        if !seen_ids.insert(id) {
            return Err("corrupt nonce WAL: duplicate spent nonce id");
        }
        spent.push((id, msg));
    }
    r.ensure_eof()?;
    Ok((next_id, spent))
}

/// Crash-safe WAL-backed BIP-327 2-nonce MuSig2 store.
pub struct PersistentNonceWal<W: WalBackend> {
    wal: W,
    key: String,
    store: CrashSafeNonceStore,
}

impl<W: WalBackend> PersistentNonceWal<W> {
    pub fn new(wal: W) -> Self {
        Self::with_key(wal, NONCE_WAL_KEY)
    }

    pub fn with_key(wal: W, key: impl Into<String>) -> Self {
        Self {
            wal,
            key: key.into(),
            store: CrashSafeNonceStore::new(),
        }
    }

    /// Reload durable nonce state after a power loss or process crash.
    pub fn reload_after_crash(wal: W) -> Result<Self, &'static str> {
        Self::reload_after_crash_with_key(wal, NONCE_WAL_KEY)
    }

    pub fn reload_after_crash_with_key(
        wal: W,
        key: impl Into<String>,
    ) -> Result<Self, &'static str> {
        let key_str = key.into();
        let store = match wal.load(&key_str)? {
            None => CrashSafeNonceStore::new(),
            Some(bytes) => {
                let (next_id, spent) = decode_nonce_wal(&bytes)?;
                CrashSafeNonceStore::restore_after_crash(next_id, spent)
            }
        };
        Ok(Self {
            wal,
            key: key_str,
            store,
        })
    }

    fn persist_snapshot(&mut self) -> Result<(), &'static str> {
        let (next_id, spent) = self.store.snapshot_wal();
        let encoded = encode_nonce_wal(next_id, &spent);
        self.wal.save_atomic(&self.key, &encoded)
    }

    /// Allocate a fresh BIP-327 key-hedged 2-nonce pair and durably advance `walNextId` before returning.
    pub fn allocate_fresh_hedged_durable<R: RngCore>(
        &mut self,
        rng: &mut R,
        sk: Scalar,
        pk: Point,
        agg_pk_x: Option<&[u8; 32]>,
        msg: Option<&[u8]>,
    ) -> Result<(u64, MuSig2PubNonce), &'static str> {
        let (id, pub_n) = self
            .store
            .allocate_fresh_hedged(rng, sk, pk, agg_pk_x, msg)?;
        self.persist_snapshot()?;
        Ok((id, pub_n))
    }

    /// Reference to the underlying formally verified `NonceWalCore` state machine.
    pub fn verified_core(&self) -> &NonceWalCore {
        self.store.verified_core()
    }

    /// Allocate a fresh BIP-327 2-nonce pair and durably advance `walNextId` before returning.
    pub fn allocate_fresh_durable<R: RngCore>(
        &mut self,
        rng: &mut R,
    ) -> Result<(u64, MuSig2PubNonce), &'static str> {
        let (id, pub_n) = self.store.allocate_fresh(rng);
        self.persist_snapshot()?;
        Ok((id, pub_n))
    }

    /// Consume single-use secret nonce `id` for `(msg, b_coef)`, persisting the WAL snapshot
    /// BEFORE returning `k_eff`. If WAL persistence fails, `k_eff` is immediately zeroized!
    pub fn consume_once_durable(
        &mut self,
        id: u64,
        msg: [u8; 32],
        b_coef: Scalar,
    ) -> Result<Scalar, &'static str> {
        let mut k_eff = self.store.consume_once(id, msg, b_coef)?;
        if let Err(e) = self.persist_snapshot() {
            k_eff.zeroize();
            return Err(e);
        }
        Ok(k_eff)
    }

    /// Convenience durable wrapper around `client_sign_tree_partial`: persists WAL BEFORE
    /// releasing the MuSig2 partial tree signature over the network!
    pub fn sign_tree_partial_durable(
        &mut self,
        nonce_id: u64,
        cosigner_secret: Scalar,
        cosigner_pk: Point,
        proposal: &RoundProposal,
        agg_nonce: &MuSig2AggNonce,
    ) -> Result<Scalar, &'static str> {
        let mut partial = client_sign_tree_partial(
            &mut self.store,
            nonce_id,
            cosigner_secret,
            cosigner_pk,
            proposal,
            agg_nonce,
        )?;
        if let Err(e) = self.persist_snapshot() {
            partial.zeroize();
            return Err(e);
        }
        Ok(partial)
    }

    /// Multi-node durable wrapper around `client_sign_tree_partials`: consumes one single-use
    /// nonce per internal radix-4 tree node and persists the WAL BEFORE releasing ANY partial
    /// signature over the network!
    pub fn sign_tree_partials_durable(
        &mut self,
        nonce_ids: &[u64],
        cosigner_secret: Scalar,
        cosigner_pk: Point,
        proposal: &RoundProposal,
        agg_nonces: &[MuSig2AggNonce],
    ) -> Result<Vec<Scalar>, &'static str> {
        let mut partials = client_sign_tree_partials(
            &mut self.store,
            nonce_ids,
            cosigner_secret,
            cosigner_pk,
            proposal,
            agg_nonces,
        )?;
        if let Err(e) = self.persist_snapshot() {
            for p in &mut partials {
                p.zeroize();
            }
            return Err(e);
        }
        Ok(partials)
    }

    pub fn snapshot_wal(&self) -> (u64, Vec<(u64, [u8; 32])>) {
        self.store.snapshot_wal()
    }

    pub fn wal(&self) -> &W {
        &self.wal
    }

    pub fn wal_mut(&mut self) -> &mut W {
        &mut self.wal
    }

    pub fn into_wal(self) -> W {
        self.wal
    }
}

// ============================================================================
// 2. PersistentShrincsWal (mirrors `shrincs_wal_crash_never_reuses_leaf` + 1-time FORS!)
// ============================================================================

#[cfg(feature = "pq-research")]
fn encode_shrincs_wal(
    pk_bytes: &[u8],
    next_leaf: usize,
    fors_spent: bool,
    used_leaves: &[(u32, [u8; 32])],
) -> Vec<u8> {
    let mut w = WireWriter::new_framed();
    w.write_u8(WAL_TAG_SHRINCS);
    w.write_bytes(pk_bytes);
    w.write_u32(next_leaf as u32);
    w.write_bool(fors_spent);
    w.write_vec_len(used_leaves.len());
    for (idx, digest) in used_leaves {
        w.write_u32(*idx);
        w.write_fixed(digest);
    }
    w.into_bytes()
}

#[cfg(feature = "pq-research")]
fn decode_shrincs_wal(
    bytes: &[u8],
) -> Result<(Vec<u8>, usize, bool, Vec<(u32, [u8; 32])>), &'static str> {
    let mut r = WireReader::new_framed(bytes)?;
    if r.read_u8()? != WAL_TAG_SHRINCS {
        return Err("unexpected WAL domain tag (expected SHRINCS WAL)");
    }
    let pk_bytes = r.read_bytes_max(64)?;
    if pk_bytes.len() != 48 {
        return Err("corrupt SHRINCS WAL: invalid 48-byte public key");
    }
    let next_leaf = r.read_u32()? as usize;
    if next_leaf > ShrincsHashSigner::MAX_LEAVES {
        return Err("corrupt SHRINCS WAL: next_leaf exceeds MAX_LEAVES");
    }
    let fors_spent = r.read_bool()?;
    let count = r.read_vec_len_max(ShrincsHashSigner::MAX_LEAVES)?;
    let mut used_leaves = Vec::with_capacity(count);
    let mut seen = HashSet::with_capacity(count);
    for _ in 0..count {
        let idx = r.read_u32()?;
        let digest = r.read_fixed::<32>()?;
        if (idx as usize) >= next_leaf {
            return Err("corrupt SHRINCS WAL: used leaf index >= next_leaf");
        }
        if !seen.insert(idx) {
            return Err("corrupt SHRINCS WAL: duplicate used leaf index");
        }
        used_leaves.push((idx, digest));
    }
    r.ensure_eof()?;
    Ok((pk_bytes, next_leaf, fors_spent, used_leaves))
}

/// Crash-safe WAL-backed 2,048-leaf SHRINCS pure-SHA-256 stateful WOTS+C / XMSS signer with
/// **strictly ONE-TIME-ONLY** FORS emergency fallback (128-bit classical / 64-bit Grover PQ,
/// persisting `fors_spent: bool`!), delegating all leaf/FORS state transitions directly to
/// `ark_shield_verified_core::wal::ShrincsWalCore`.
#[cfg(feature = "pq-research")]
pub struct PersistentShrincsWal<W: WalBackend> {
    wal: W,
    key: String,
    core: ShrincsWalCore,
    signer: ShrincsHashSigner,
    used_leaves: Vec<(u32, [u8; 32])>,
}

#[cfg(feature = "pq-research")]
impl<W: WalBackend> PersistentShrincsWal<W> {
    pub fn new(wal: W, signer: ShrincsHashSigner) -> Result<Self, &'static str> {
        Self::with_key(wal, SHRINCS_WAL_KEY, signer)
    }

    pub fn with_key(
        mut wal: W,
        key: impl Into<String>,
        signer: ShrincsHashSigner,
    ) -> Result<Self, &'static str> {
        let key_str = key.into();
        if wal.load(&key_str)?.is_some() {
            return Err(
                "SHRINCS WAL record already exists at key; use reload_after_crash to prevent OTS leaf reuse",
            );
        }
        let mut core = ShrincsWalCore::new(ShrincsHashSigner::MAX_LEAVES as u64);
        core.wal_next_leaf = signer.next_leaf() as u64;
        core.fors_spent = signer.fors_spent();
        let encoded = encode_shrincs_wal(
            &signer.public_key_bytes(),
            core.wal_next_leaf as usize,
            core.fors_spent,
            &[],
        );
        wal.save_atomic(&key_str, &encoded)?;
        Ok(Self {
            wal,
            key: key_str,
            core,
            signer,
            used_leaves: Vec::new(),
        })
    }

    /// Reference to the underlying formally verified `ShrincsWalCore` state machine.
    pub fn verified_core(&self) -> &ShrincsWalCore {
        &self.core
    }

    /// Reload a SHRINCS signer from its seed and durable WAL after a crash.
    pub fn reload_after_crash(wal: W, seed: [u8; 32]) -> Result<Self, &'static str> {
        Self::reload_after_crash_with_key(wal, SHRINCS_WAL_KEY, seed)
    }

    pub fn reload_after_crash_with_key(
        wal: W,
        key: impl Into<String>,
        seed: [u8; 32],
    ) -> Result<Self, &'static str> {
        let key_str = key.into();
        match wal.load(&key_str)? {
            None => {
                let signer = ShrincsHashSigner::from_seed_and_state(seed, 0, false)?;
                let mut core = ShrincsWalCore::new(ShrincsHashSigner::MAX_LEAVES as u64);
                core.crash_reload();
                Ok(Self {
                    wal,
                    key: key_str,
                    core,
                    signer,
                    used_leaves: Vec::new(),
                })
            }
            Some(bytes) => {
                let (stored_pk, next_leaf, fors_spent, used_leaves) = decode_shrincs_wal(&bytes)?;
                let signer = ShrincsHashSigner::from_seed_and_state(seed, next_leaf, fors_spent)?;
                if signer.public_key_bytes() != stored_pk {
                    return Err("SHRINCS seed does not match persisted WAL public key");
                }
                let mut core = ShrincsWalCore::new(ShrincsHashSigner::MAX_LEAVES as u64);
                core.wal_next_leaf = next_leaf as u64;
                core.fors_spent = fors_spent;
                core.stateful_sigs = used_leaves
                    .iter()
                    .map(|(idx, d)| {
                        let tag = u64::from_be_bytes(d[0..8].try_into().expect("8-byte digest tag"));
                        (*idx as u64, tag)
                    })
                    .collect();
                core.crash_reload();
                Ok(Self {
                    wal,
                    key: key_str,
                    core,
                    signer,
                    used_leaves,
                })
            }
        }
    }

    /// Sign `digest` durably, delegating every stateful leaf / one-time FORS state transition
    /// directly to `ark_shield_verified_core::wal::ShrincsWalCore`:
    /// - Stateful mode `0x00`: atomically persists `next_leaf + 1` to WAL **BEFORE** generating
    ///   and releasing the WOTS+C / XMSS signature (`1,461 B`; 128-bit classical / 64-bit Grover PQ).
    /// - One-time emergency FORS fallback mode `0x01`: atomically persists `fors_spent = true` to
    ///   WAL **BEFORE** generating the single FORS signature (`2,369 B`; 128-bit classical / 64-bit Grover PQ).
    /// - Any subsequent signing attempt returns `Err(SHRINCS_FORS_SPENT_ERR)`!
    pub fn sign_digest_durable<R: RngCore>(
        &mut self,
        rng: &mut R,
        digest: &[u8; 32],
    ) -> Result<Vec<u8>, &'static str> {
        let msg_tag = u64::from_be_bytes(digest[0..8].try_into().expect("8-byte digest tag"));
        let mut next_core = self.core.clone();
        if self.core.wal_next_leaf < self.core.max_leaves {
            let leaf = next_core.sign_stateful(msg_tag)?;
            debug_assert_eq!(leaf as usize, self.signer.next_leaf());
            let mut next_used = self.used_leaves.clone();
            next_used.push((leaf as u32, *digest));
            let encoded = encode_shrincs_wal(
                &self.signer.public_key_bytes(),
                next_core.wal_next_leaf as usize,
                next_core.fors_spent,
                &next_used,
            );
            // CRITICAL: Persist incremented leaf counter BEFORE signing or releasing any bytes!
            self.wal.save_atomic(&self.key, &encoded)?;
            let sig = self.signer.try_sign_digest(rng, digest)?;
            debug_assert_eq!(sig.first().copied(), Some(0x00));
            debug_assert_eq!(self.signer.next_leaf(), next_core.wal_next_leaf as usize);
            self.core = next_core;
            self.used_leaves = next_used;
            Ok(sig)
        } else {
            next_core
                .sign_onetime_fors(msg_tag)
                .map_err(|_| SHRINCS_FORS_SPENT_ERR)?;
            // CRITICAL: Persist `fors_spent = true` BEFORE releasing the single FORS fallback sig!
            let encoded = encode_shrincs_wal(
                &self.signer.public_key_bytes(),
                next_core.wal_next_leaf as usize,
                next_core.fors_spent,
                &self.used_leaves,
            );
            self.wal.save_atomic(&self.key, &encoded)?;
            let sig = self.signer.try_sign_digest(rng, digest)?;
            debug_assert_eq!(sig.first().copied(), Some(0x01));
            debug_assert!(self.signer.fors_spent());
            self.core = next_core;
            Ok(sig)
        }
    }

    pub fn public_key_bytes(&self) -> Vec<u8> {
        self.signer.public_key_bytes()
    }

    pub fn next_leaf(&self) -> usize {
        self.signer.next_leaf()
    }

    pub fn fors_spent(&self) -> bool {
        self.signer.fors_spent()
    }

    pub fn remaining_stateful_leaves(&self) -> usize {
        ShrincsHashSigner::MAX_LEAVES.saturating_sub(self.signer.next_leaf())
    }

    pub fn used_leaves(&self) -> &[(u32, [u8; 32])] {
        &self.used_leaves
    }

    pub fn seed_bytes(&self) -> &[u8; 32] {
        self.signer.seed_bytes()
    }

    pub fn wal(&self) -> &W {
        &self.wal
    }

    pub fn wal_mut(&mut self) -> &mut W {
        &mut self.wal
    }

    pub fn into_wal(self) -> W {
        self.wal
    }
}

// ============================================================================
// 3. ClientRoundPhase & PersistentWalletJournal
// ============================================================================

/// Durable client state machine phase across a `WS-Ark` round.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ClientRoundPhase {
    Idle = 0,
    Phase1Registered = 1,
    Phase2Registered = 2,
    Phase3Cosigned = 3,
    ForfeitSigned = 4,
    Finalized = 5,
    Aborted = 6,
}

impl CanonicalWire for ClientRoundPhase {
    fn encode_body(&self, w: &mut WireWriter) {
        w.write_u8(*self as u8);
    }

    fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
        match r.read_u8()? {
            0 => Ok(Self::Idle),
            1 => Ok(Self::Phase1Registered),
            2 => Ok(Self::Phase2Registered),
            3 => Ok(Self::Phase3Cosigned),
            4 => Ok(Self::ForfeitSigned),
            5 => Ok(Self::Finalized),
            6 => Ok(Self::Aborted),
            _ => Err("invalid ClientRoundPhase tag"),
        }
    }
}

/// Durable crash-safe wallet journal persisting:
/// - `WalletInventory` (`vtxos` + `used_htlc_gateway_hashes` MPP guard)
/// - active `WS-Ark` round phase (`ClientRoundPhase`)
/// - saved Phase-2 `OutputInclusionReceipt`s (guaranteeing `EquivocationFraudProof` capability
///   even after a crash mid-round!)
/// - active `EphemeralMailbox`es and their wakeup bucket prefixes.
pub struct PersistentWalletJournal<W: WalBackend> {
    wal: W,
    key: String,
    pub inventory: WalletInventory,
    pub active_round_id: Option<u64>,
    pub active_attempt_seq: u32,
    pub round_phase: ClientRoundPhase,
    pub saved_receipts: Vec<OutputInclusionReceipt>,
    pub active_mailboxes: Vec<EphemeralMailbox>,
}

impl<W: WalBackend> PersistentWalletJournal<W> {
    pub fn new(wal: W) -> Self {
        Self::with_key(wal, WALLET_JOURNAL_KEY)
    }

    pub fn with_key(wal: W, key: impl Into<String>) -> Self {
        Self {
            wal,
            key: key.into(),
            inventory: WalletInventory::new(),
            active_round_id: None,
            active_attempt_seq: 0,
            round_phase: ClientRoundPhase::Idle,
            saved_receipts: Vec::new(),
            active_mailboxes: Vec::new(),
        }
    }

    /// Encode the complete journal snapshot into canonical `BSHW` v1 wire bytes.
    pub fn to_wal_bytes(&self) -> Vec<u8> {
        let mut w = WireWriter::new_framed();
        w.write_u8(WAL_TAG_WALLET_JOURNAL);

        w.write_vec_len(self.inventory.vtxos.len());
        for v in &self.inventory.vtxos {
            v.encode_body(&mut w);
        }

        let used = self.inventory.used_htlc_gateway_hashes();
        w.write_vec_len(used.len());
        for (gw, ph) in &used {
            w.write_string(gw);
            w.write_fixed(ph);
        }

        match self.active_round_id {
            None => w.write_u8(0),
            Some(rid) => {
                w.write_u8(1);
                w.write_u64(rid);
            }
        }
        w.write_u32(self.active_attempt_seq);
        self.round_phase.encode_body(&mut w);

        w.write_vec_len(self.saved_receipts.len());
        for rcpt in &self.saved_receipts {
            rcpt.encode_body(&mut w);
        }

        w.write_vec_len(self.active_mailboxes.len());
        for mb in &self.active_mailboxes {
            mb.encode_body(&mut w);
        }
        w.into_bytes()
    }

    /// Persist the current journal state atomically to the WAL backend.
    pub fn persist(&mut self) -> Result<(), &'static str> {
        let bytes = self.to_wal_bytes();
        self.wal.save_atomic(&self.key, &bytes)
    }

    /// Reload durable wallet journal state after a crash.
    pub fn reload_after_crash(wal: W) -> Result<Self, &'static str> {
        Self::reload_after_crash_with_key(wal, WALLET_JOURNAL_KEY)
    }

    pub fn reload_after_crash_with_key(
        wal: W,
        key: impl Into<String>,
    ) -> Result<Self, &'static str> {
        let key_str = key.into();
        let Some(bytes) = wal.load(&key_str)? else {
            return Ok(Self::with_key(wal, key_str));
        };
        let mut r = WireReader::new_framed(&bytes)?;
        if r.read_u8()? != WAL_TAG_WALLET_JOURNAL {
            return Err("unexpected WAL domain tag (expected wallet journal)");
        }

        let n_vtxos = r.read_vec_len()?;
        let mut vtxos = Vec::with_capacity(n_vtxos.min(256));
        for _ in 0..n_vtxos {
            vtxos.push(WalletVtxo::decode_body(&mut r)?);
        }

        let n_used = r.read_vec_len()?;
        let mut used = Vec::with_capacity(n_used.min(256));
        for _ in 0..n_used {
            let gw = r.read_string()?;
            let ph = r.read_fixed::<32>()?;
            used.push((gw, ph));
        }
        let inventory = WalletInventory::from_snapshot(vtxos, used);

        let active_round_id = match r.read_u8()? {
            0 => None,
            1 => Some(r.read_u64()?),
            _ => return Err("invalid optional active_round_id tag"),
        };
        let active_attempt_seq = r.read_u32()?;
        let round_phase = ClientRoundPhase::decode_body(&mut r)?;

        let n_rcpts = r.read_vec_len_max(MAX_WIRE_VEC_LEN)?;
        let mut saved_receipts = Vec::with_capacity(n_rcpts.min(64));
        for _ in 0..n_rcpts {
            saved_receipts.push(OutputInclusionReceipt::decode_body(&mut r)?);
        }

        let n_mbs = r.read_vec_len_max(MAX_WIRE_VEC_LEN)?;
        let mut active_mailboxes = Vec::with_capacity(n_mbs.min(64));
        for _ in 0..n_mbs {
            active_mailboxes.push(EphemeralMailbox::decode_body(&mut r)?);
        }
        r.ensure_eof()?;

        Ok(Self {
            wal,
            key: key_str,
            inventory,
            active_round_id,
            active_attempt_seq,
            round_phase,
            saved_receipts,
            active_mailboxes,
        })
    }

    pub fn add_vtxo_durable(&mut self, vtxo: WalletVtxo) -> Result<(), &'static str> {
        self.inventory.add_vtxo(vtxo);
        self.persist()
    }

    pub fn set_round_phase(
        &mut self,
        round_id: Option<u64>,
        attempt_seq: u32,
        phase: ClientRoundPhase,
    ) -> Result<(), &'static str> {
        self.active_round_id = round_id;
        self.active_attempt_seq = attempt_seq;
        self.round_phase = phase;
        self.persist()
    }

    /// Persist a Phase-2 `OutputInclusionReceipt` immediately upon receipt from the ASP.
    pub fn record_inclusion_receipt(
        &mut self,
        receipt: OutputInclusionReceipt,
    ) -> Result<(), &'static str> {
        let already = self.saved_receipts.iter().any(|r| {
            r.round_id == receipt.round_id
                && r.attempt_seq == receipt.attempt_seq
                && r.output == receipt.output
        });
        if !already {
            self.saved_receipts.push(receipt);
        }
        self.persist()
    }

    /// Persist a fresh single-use `EphemeralMailbox` and its wakeup bucket prefix.
    pub fn register_ephemeral_mailbox(
        &mut self,
        mailbox: EphemeralMailbox,
    ) -> Result<(), &'static str> {
        if !self.active_mailboxes.contains(&mailbox) {
            self.active_mailboxes.push(mailbox);
        }
        self.persist()
    }

    /// Sorted, deduplicated adaptive k-anonymous wakeup bucket `(prefix_bits, bucket)` pairs
    /// across active mailboxes (uses each mailbox's actual adaptive `wakeup_prefix_bits` rather
    /// than a hardcoded 12-bit bucket!).
    pub fn active_wakeup_prefixes(&self) -> Vec<(u8, u16)> {
        let mut prefixes: Vec<(u8, u16)> = self
            .active_mailboxes
            .iter()
            .map(|m| (m.wakeup_prefix_bits, m.wakeup_bucket))
            .collect();
        prefixes.sort_unstable();
        prefixes.dedup();
        prefixes
    }

    /// Inspect a Phase-3 `RoundProposal` against all persisted Phase-2 inclusion receipts;
    /// if the ASP omitted any receipted output, construct the complete publicly verifiable
    /// [`EquivocationFraudProof`]!
    pub fn build_fraud_proof_if_omitted(
        &self,
        proposal: &RoundProposal,
    ) -> Option<EquivocationFraudProof> {
        for rcpt in &self.saved_receipts {
            if rcpt.round_id == proposal.round_id
                && rcpt.attempt_seq == proposal.attempt_seq
                && !proposal.outputs.contains(&rcpt.output)
            {
                return Some(EquivocationFraudProof {
                    receipt: rcpt.clone(),
                    proposal_round_id: proposal.round_id,
                    proposal_attempt_seq: proposal.attempt_seq,
                    proposal_tx_round_txid: proposal.tx_round.compute_txid(),
                    proposal_vtxo_tree_root_txid: proposal.vtxo_tree.root_tx.compute_txid(),
                    proposal_outputs: proposal.outputs.clone(),
                    proposal_asp_sig: proposal.asp_sig.clone(),
                });
            }
        }
        None
    }

    pub fn wal(&self) -> &W {
        &self.wal
    }

    pub fn into_wal(self) -> W {
        self.wal
    }
}

// ============================================================================
// 4. `bark_adapter`: Direct Integration Surface for `bark` `v0.9.3+` (`02ccef15`)
// ============================================================================

/// Protocol-versioned integration adapter aligned with `bark` `v0.9.3+` (`02ccef15`).
pub mod bark_adapter {
    use std::collections::{HashMap, HashSet};

    use ark_shield_verified_core::connector_gate::{ConnectorGateCore, GateOutcomeCore};
    use ark_shield_verified_core::quarantine::{
        check_fresh_change_key, plan_canonical_denoms, plan_pr1_stock_refresh_outputs,
    };
    use bitcoin::OutPoint;

    #[cfg(feature = "pq-research")]
    use crate::cred_backend::PqAntiDosSpendProof;
    use crate::group_trait::PrimeGroup;
    use crate::kvac::AntiDosPresentation;
    use crate::secp_group::Point;
    use crate::wallet_policy::{VtxoTaint, WalletInventory, WalletVtxo};
    use crate::wire::{CanonicalWire, WireReader, WireWriter};

    /// Stock `captaind` default maximum outputs per round participation (`4`).
    pub const DEFAULT_MAX_ROUND_PARTICIPATION_OUTPUTS: usize = 4;

    /// Additive protocol versions extending `bark` (`02ccef15`, `server-rpc/src/pver.rs`, `PROTOCOL_VERSION_SCRIPT_ARKOOR = 6`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    #[repr(u64)]
    pub enum BarkProtocolVersion {
        /// Current `bark` (`02ccef15`) baseline (`PROTOCOL_VERSION_SCRIPT_ARKOOR = 6`).
        V6ScriptArkoor = 6,
        /// Additive 3rd `oneof` arm on `PrepareLightningReceiveClaimRequest.lightning_receive_anti_dos`.
        V7BlindedAntiDos = 7,
        /// Unlinkable `WS-Ark` rounds + pre-broadcast `InteractiveConnectorForfeitGate`.
        V8UnlinkableWsArk = 8,
        /// Non-custodial 3-leaf zero-hash Taproot `PtlcVtxoPolicy` + AMHL/A2L Lightning bridge.
        V9PrivateLnPtlc = 9,
    }

    impl BarkProtocolVersion {
        pub fn as_u64(self) -> u64 {
            self as u64
        }

        pub fn from_u64(v: u64) -> Option<Self> {
            match v {
                6 => Some(Self::V6ScriptArkoor),
                7 => Some(Self::V7BlindedAntiDos),
                8 => Some(Self::V8UnlinkableWsArk),
                9 => Some(Self::V9PrivateLnPtlc),
                _ => None,
            }
        }

        pub fn supports_blinded_antidos(self) -> bool {
            self >= Self::V7BlindedAntiDos
        }

        pub fn supports_ws_ark(self) -> bool {
            self >= Self::V8UnlinkableWsArk
        }

        pub fn supports_ptlc(self) -> bool {
            self >= Self::V9PrivateLnPtlc
        }
    }

    impl CanonicalWire for BarkProtocolVersion {
        fn encode_body(&self, w: &mut WireWriter) {
            w.write_u64(self.as_u64());
        }

        fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
            let v = r.read_u64()?;
            Self::from_u64(v).ok_or("unsupported BarkProtocolVersion")
        }
    }

    /// Enforces all PR-1 wallet privacy hygiene guards against `bark` (`02ccef15`)'s 3 verified
    /// key-reuse paths, forbids `m/350'/2'` recovery mailbox uploads in Shield mode, blocks reuse
    /// of static/previously-seen 33-byte `MailboxIdentifier(PublicKey)` values, and enforces stock
    /// `captaind`'s `max_round_participation_outputs` (default `4`) during canonical planning.
    pub struct BarkWalletPrivacyGuard {
        pub inventory: WalletInventory,
        pub shield_mode: bool,
        pub max_round_participation_outputs: usize,
        /// Compressed 33-byte ephemeral mailbox identifiers (and their negations) already used
        /// in interactive rounds or board registrations — rejected on reuse.
        seen_ephemeral_mailboxes: HashSet<[u8; 33]>,
    }

    impl BarkWalletPrivacyGuard {
        pub fn new(inventory: WalletInventory) -> Self {
            Self {
                inventory,
                shield_mode: true,
                max_round_participation_outputs: DEFAULT_MAX_ROUND_PARTICIPATION_OUTPUTS,
                seen_ephemeral_mailboxes: HashSet::new(),
            }
        }

        pub fn with_max_round_outputs(mut self, max_outputs: usize) -> Self {
            self.max_round_participation_outputs = max_outputs.max(1);
            self
        }

        pub fn with_shield_mode(mut self, enabled: bool) -> Self {
            self.shield_mode = enabled;
            self
        }

        /// Block `bark`'s static `m/350'/2'` `post_recovery_vtxo_ids` recovery-mailbox upload
        /// whenever Bark-Shield privacy mode is enabled (uploading recovery VTXO IDs under a
        /// persistent wallet mailbox key would link every post-mix VTXO to one server identity!).
        pub fn shield_mode_forbids_recovery_mailbox_upload(&self) -> Result<(), &'static str> {
            if self.shield_mode {
                return Err(
                    "SHIELD MODE VIOLATION: recovery mailbox upload (m/350'/2' post_recovery_vtxo_ids) is forbidden in Bark-Shield privacy mode",
                );
            }
            Ok(())
        }

        /// Validate a 33-byte compressed secp256k1 `MailboxIdentifier(PublicKey)` against the
        /// persistent `static_mailbox_id` (`m/350'/1'`), its negation, identity/invalid encodings,
        /// and cross-round/cross-board ephemeral reuse.
        fn check_ephemeral_mailbox_id(
            &mut self,
            static_mailbox_id: &[u8; 33],
            submitted_id: &[u8; 33],
            context_label: &'static str,
        ) -> Result<(), &'static str> {
            let static_pt = Point::from_compressed_bytes(static_mailbox_id)
                .ok_or("SHIELD MODE VIOLATION: invalid static 33-byte MailboxIdentifier pubkey")?;
            if static_pt.is_identity() {
                return Err("SHIELD MODE VIOLATION: static MailboxIdentifier cannot be identity");
            }
            if submitted_id == &[0u8; 33] {
                return Err("SHIELD MODE VIOLATION: all-zero MailboxIdentifier is invalid");
            }
            let submitted_pt = Point::from_compressed_bytes(submitted_id).ok_or(
                "SHIELD MODE VIOLATION: invalid compressed 33-byte MailboxIdentifier pubkey",
            )?;
            if submitted_pt.is_identity() {
                return Err("SHIELD MODE VIOLATION: identity MailboxIdentifier is invalid");
            }
            if submitted_pt == static_pt || submitted_pt == static_pt.neg() {
                return Err(context_label);
            }
            let comp = submitted_pt.to_compressed_bytes();
            let neg_comp = submitted_pt.neg().to_compressed_bytes();
            if self.seen_ephemeral_mailboxes.contains(&comp)
                || self.seen_ephemeral_mailboxes.contains(&neg_comp)
            {
                return Err(
                    "SHIELD MODE VIOLATION: ephemeral MailboxIdentifier reused across rounds or boards",
                );
            }
            self.seen_ephemeral_mailboxes.insert(comp);
            Ok(())
        }

        /// Block `bark` `v0.9.3+` (`6b9cbb35`, MR `!2978`) from sending the static `m/350'/1'`
        /// 33-byte `unblinded_mailbox_id` (`MailboxIdentifier(PublicKey)`) inside interactive
        /// `SubmitPaymentRequest` (field 5) or `fetch_finished_round` calls when Shield mode is on.
        ///
        /// Permits `None` (omitted) or a fresh single-use 33-byte ephemeral mailbox pubkey; rejects
        /// all-zero/invalid encodings, `static_mailbox_id`, `-static_mailbox_id`, and reused IDs.
        pub fn shield_mode_forbids_static_interactive_mailbox_id(
            &mut self,
            static_mailbox_id: &[u8; 33],
            submitted_unblinded_mailbox_id: Option<&[u8; 33]>,
        ) -> Result<(), &'static str> {
            if !self.shield_mode {
                return Ok(());
            }
            match submitted_unblinded_mailbox_id {
                None => Ok(()),
                Some(id) => self.check_ephemeral_mailbox_id(
                    static_mailbox_id,
                    id,
                    "SHIELD MODE VIOLATION: interactive SubmitPaymentRequest / fetch_finished_round MUST NOT send static m/350'/1' MailboxIdentifier (or its negation); use None or a single-use ephemeral mailbox keypair",
                ),
            }
        }

        /// Gate `bark` `v0.9.3+` (`ae68a655`/`b4d3165e`, MR `!2986`) daemon auto-driven
        /// `sync_pending_recovery()` / `catchup_recovery_vtxos()` calls (which retry
        /// `m/350'/2'` `post_recovery_vtxo_ids` uploads in the background) once staged
        /// private recovery (`GetRoundFilters` + seed-encrypted backup) is active.
        pub fn shield_mode_forbids_daemon_recovery_catchup(
            &self,
            private_recovery_ready: bool,
        ) -> Result<(), &'static str> {
            if self.shield_mode && private_recovery_ready {
                return Err(
                    "SHIELD MODE VIOLATION: daemon sync_pending_recovery / catchup_recovery_vtxos (m/350'/2' post_recovery_vtxo_ids) is forbidden once staged private recovery is active",
                );
            }
            Ok(())
        }

        /// Block `bark` `02ccef15` (`bark/src/actions/board.rs:240-255`) from registering a board
        /// with the persistent wallet 33-byte unblinded `MailboxIdentifier(PublicKey)` (`m/350'/1'`)
        /// or its negation — inspected **pre-blinding**, before `.to_blinded(...)`.
        ///
        /// Note: `board.rs:222` also calls `wallet.post_recovery_vtxo_ids([board.vtxo_id])`
        /// (`m/350'/2'`), gated by [`Self::shield_mode_forbids_recovery_mailbox_upload`]; using a
        /// throwaway board mailbox relies on `sync_pending_boards()` (`daemon/mod.rs:522`) polling
        /// rather than `BoardVtxoCreated` mailbox push.
        pub fn shield_mode_forbids_static_board_mailbox_id(
            &mut self,
            static_mailbox_id: &[u8; 33],
            submitted_board_mailbox_id: &[u8; 33],
        ) -> Result<(), &'static str> {
            if !self.shield_mode {
                return Ok(());
            }
            self.check_ephemeral_mailbox_id(
                static_mailbox_id,
                submitted_board_mailbox_id,
                "SHIELD MODE VIOLATION: RegisterBoard MUST NOT send static m/350'/1' MailboxIdentifier (or its negation); inspect pre-blinding and use a throwaway ephemeral keypair",
            )
        }

        /// Gate `bark` `02ccef15` (`bark/src/refresh/mod.rs:310-359`, `Wallet::flush_refresh_schedule*`)
        /// automatic background delegated consolidation in Shield mode unless the caller explicitly
        /// invokes the non-private offline expiry fallback.
        pub fn shield_mode_forbids_auto_delegated_refresh(
            &self,
            is_explicit_expiry_fallback: bool,
        ) -> Result<(), &'static str> {
            if self.shield_mode && !is_explicit_expiry_fallback {
                return Err(
                    "SHIELD MODE VIOLATION: automatic delegated refresh consolidation is disabled in Shield mode (use interactive Blinded Rounds or explicit expiry fallback)",
                );
            }
            Ok(())
        }

        fn existing_key_bytes(&self) -> HashSet<[u8; 33]> {
            self.inventory
                .vtxos
                .iter()
                .map(|v| v.pubkey.to_compressed_bytes())
                .collect()
        }

        /// PR-1 Fix #1 (Lightning send change split): enforces that `htlc_key` is NEVER reused
        /// for any split change output, all change keys are pairwise distinct and non-identity,
        /// and no change key collides with any existing wallet VTXO pubkey — delegating key
        /// freshness directly to `ark_shield_verified_core::quarantine::check_fresh_change_key`.
        pub fn plan_ln_send_split_keys(
            &self,
            htlc_key: Point,
            change_keys: &[Point],
        ) -> Result<Vec<Point>, &'static str> {
            if htlc_key.is_identity() {
                return Err("LN send htlc_key cannot be identity");
            }
            let existing = self.existing_key_bytes();
            let htlc_bytes = htlc_key.to_compressed_bytes();
            let mut key_intern: HashMap<[u8; 33], u64> = HashMap::new();
            let htlc_id = 0u64;
            key_intern.insert(htlc_bytes, htlc_id);
            let mut change_ids = Vec::with_capacity(change_keys.len());
            let mut validated = Vec::with_capacity(change_keys.len());
            for &ck in change_keys {
                if ck.is_identity() {
                    return Err("LN send change key cannot be identity");
                }
                let cb = ck.to_compressed_bytes();
                if existing.contains(&cb) {
                    return Err(
                        "PR-1 PRIVACY VIOLATION: LN send change key reuses an existing wallet VTXO pubkey",
                    );
                }
                let next_id = key_intern.len() as u64;
                let id = *key_intern.entry(cb).or_insert(next_id);
                change_ids.push(id);
                validated.push(ck);
            }
            if !check_fresh_change_key(htlc_id, &change_ids) {
                if change_ids.contains(&htlc_id) {
                    return Err(
                        "PR-1 PRIVACY VIOLATION: LN send split change key MUST NOT reuse htlc_key",
                    );
                }
                return Err(
                    "PR-1 PRIVACY VIOLATION: duplicate change pubkey across LN send split outputs",
                );
            }
            Ok(validated)
        }

        /// PR-1 Fix #2 (`arkoor` split outputs): ensures every split/change output has a strictly
        /// unique non-identity pubkey that never reuses any input pubkey or existing wallet VTXO key,
        /// delegating freshness checks to `ark_shield_verified_core::quarantine::check_fresh_change_key`.
        pub fn plan_arkoor_split_keys(
            &self,
            input_keys: &[Point],
            output_keys: &[Point],
        ) -> Result<Vec<Point>, &'static str> {
            if output_keys.is_empty() {
                return Err("arkoor split requires at least one output key");
            }
            let existing = self.existing_key_bytes();
            let mut key_intern: HashMap<[u8; 33], u64> = HashMap::new();
            let mut input_ids = Vec::with_capacity(input_keys.len());
            for &ik in input_keys {
                let ib = ik.to_compressed_bytes();
                let next_id = key_intern.len() as u64;
                let id = *key_intern.entry(ib).or_insert(next_id);
                input_ids.push(id);
            }
            let mut output_ids = Vec::with_capacity(output_keys.len());
            let mut validated = Vec::with_capacity(output_keys.len());
            for &ok in output_keys {
                if ok.is_identity() {
                    return Err("arkoor split output key cannot be identity");
                }
                let ob = ok.to_compressed_bytes();
                if existing.contains(&ob) {
                    return Err(
                        "PR-1 PRIVACY VIOLATION: arkoor split output reuses an existing wallet VTXO pubkey",
                    );
                }
                let next_id = key_intern.len() as u64;
                let id = *key_intern.entry(ob).or_insert(next_id);
                output_ids.push(id);
                validated.push(ok);
            }
            if !check_fresh_change_key(u64::MAX, &output_ids) {
                return Err(
                    "PR-1 PRIVACY VIOLATION: arkoor split change outputs MUST have unique pubkeys",
                );
            }
            for &in_id in &input_ids {
                if !check_fresh_change_key(in_id, &output_ids) {
                    return Err(
                        "PR-1 PRIVACY VIOLATION: arkoor split output reuses an input pubkey",
                    );
                }
            }
            Ok(validated)
        }

        /// PR-1 Fix #3 (Lightning receive claim): strictly enforces
        /// `claim_output_key != htlc_recv_key` via `check_fresh_change_key` and rejects collisions
        /// with existing wallet keys.
        pub fn plan_ln_receive_claim_key(
            &self,
            htlc_recv_key: Point,
            claim_output_key: Point,
        ) -> Result<Point, &'static str> {
            if htlc_recv_key.is_identity() || claim_output_key.is_identity() {
                return Err("LN receive keys cannot be identity");
            }
            let htlc_id = 0u64;
            let claim_id = if claim_output_key == htlc_recv_key { 0u64 } else { 1u64 };
            if !check_fresh_change_key(htlc_id, &[claim_id]) {
                return Err(
                    "PR-1 PRIVACY VIOLATION: LN receive claim_output_key MUST NOT equal htlc_recv_key",
                );
            }
            let existing = self.existing_key_bytes();
            if existing.contains(&claim_output_key.to_compressed_bytes()) {
                return Err(
                    "PR-1 PRIVACY VIOLATION: LN receive claim_output_key reuses an existing wallet VTXO pubkey",
                );
            }
            Ok(claim_output_key)
        }

        /// Canonical denomination planner for `bark`'s `build_refresh_participation` (WS-Ark / KVAC mode):
        /// - Enforces single-input quarantine isolation (a `Quarantined` VTXO is NEVER merged with
        ///   another VTXO in the same Phase-1 identity).
        /// - Decomposes net satoshis strictly into `CANONICAL_DENOMS_SAT` public outputs capped at
        ///   `self.max_round_participation_outputs` (default `4` for stock `captaind`), rolling any
        ///   excess satoshis cleanly into the hidden private KVAC/PQ change residual!
        pub fn plan_refresh_participation_denoms(
            &self,
            input_vtxos: &[WalletVtxo],
            fee_per_input_sat: u64,
        ) -> Result<(Vec<u64>, u64), &'static str> {
            if input_vtxos.is_empty() {
                return Err("refresh participation requires at least one input VTXO");
            }
            let has_quarantined = input_vtxos
                .iter()
                .any(|v| v.taint == VtxoTaint::Quarantined);
            if has_quarantined && input_vtxos.len() > 1 {
                return Err(
                    "QUARANTINE VIOLATION: cannot merge Quarantined VTXO with other inputs in refresh participation",
                );
            }
            let mut total_net = 0u64;
            for v in input_vtxos {
                let net = v
                    .amount_sat
                    .checked_sub(fee_per_input_sat)
                    .ok_or("input VTXO amount below fee_per_input_sat")?;
                total_net = total_net
                    .checked_add(net)
                    .ok_or("refresh participation net satoshi overflow")?;
            }
            if total_net == 0 {
                return Err("refresh participation has zero net output value");
            }
            let cap = self.max_round_participation_outputs.max(1);
            let (denoms, residual) = plan_canonical_denoms(total_net, cap);
            Ok((denoms, residual))
        }

        /// Stock `captaind` (`pver = 6`, zero KVAC!) PR-1 refresh output planner with explicit
        /// expiry-weighted [`crate::ws_ark::RefreshFees`]: reserves 1 output slot for an explicit
        /// `Quarantined` remainder output whenever canonical splitting leaves residual satoshis
        /// (delegating directly to `ark_shield_verified_core::quarantine::plan_pr1_stock_refresh_outputs`),
        /// guaranteeing PR 1 **NEVER** drops satoshis into nonexistent KVAC and NEVER creates
        /// sub-dust `< 330 sat` remainders!
        pub fn plan_pr1_stock_refresh_outputs_with_fees(
            &self,
            input_vtxos: &[(WalletVtxo, u32)],
            refresh_fees: crate::ws_ark::RefreshFees,
        ) -> Result<(Vec<u64>, Option<u64>), &'static str> {
            if input_vtxos.is_empty() {
                return Err("refresh participation requires at least one input VTXO");
            }
            let has_quarantined = input_vtxos
                .iter()
                .any(|(v, _)| v.taint == VtxoTaint::Quarantined);
            if has_quarantined && input_vtxos.len() > 1 {
                return Err(
                    "QUARANTINE VIOLATION: cannot merge Quarantined VTXO with other inputs in refresh participation",
                );
            }
            let mut total_net = 0u64;
            for (v, remaining_blocks) in input_vtxos {
                let fee_sat = refresh_fees.refresh_fee(v.amount_sat, *remaining_blocks);
                let net = v
                    .amount_sat
                    .checked_sub(fee_sat)
                    .ok_or("input VTXO amount below refresh fee")?;
                total_net = total_net
                    .checked_add(net)
                    .ok_or("refresh participation net satoshi overflow")?;
            }
            if total_net < ark_shield_verified_core::quarantine::P2TR_DUST_SAT {
                return Err("PR-1 refresh net output below P2TR dust threshold (330 sat)");
            }
            let cap = self.max_round_participation_outputs.max(1);
            Ok(plan_pr1_stock_refresh_outputs(total_net, cap))
        }

        /// Flat-fee convenience wrapper around [`Self::plan_pr1_stock_refresh_outputs_with_fees`].
        pub fn plan_pr1_stock_refresh_outputs(
            &self,
            input_vtxos: &[WalletVtxo],
            fee_per_input_sat: u64,
        ) -> Result<(Vec<u64>, Option<u64>), &'static str> {
            let pairs: Vec<(WalletVtxo, u32)> =
                input_vtxos.iter().cloned().map(|v| (v, 0u32)).collect();
            self.plan_pr1_stock_refresh_outputs_with_fees(
                &pairs,
                crate::ws_ark::RefreshFees::flat(fee_per_input_sat),
            )
        }
    }

    // ========================================================================
    // Honest Pre-Broadcast `InteractiveConnectorForfeitGate` (Replaces Post-Confirm hArk Unlock!)
    // ========================================================================

    /// Decision returned by [`InteractiveConnectorForfeitGate::finalize_pre_broadcast`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum ConnectorGateOutcome {
        /// 100% of registered Phase-1 inputs submitted valid forfeits anchored to `tx_round`'s
        /// pre-broadcast connector forfeit gate — `tx_round` is authorized for L1 broadcast!
        BroadcastAuthorized {
            round_id: u64,
            connector_chain_root: OutPoint,
            forfeited_count: usize,
        },
        /// At least one Phase-1 input stalled or submitted an invalid forfeit — `tx_round` is
        /// NEVER broadcast (0 hostage deadlock, 0 Ark server theft!) and exact culprit(s) are blamed!
        PreBroadcastBlameAbort {
            round_id: u64,
            culprit_vtxo_ids: Vec<[u8; 32]>,
            reason: &'static str,
        },
    }

    /// Honest Pre-Broadcast Interactive Connector-Chain Forfeit Gate.
    ///
    /// Delegates registration, forfeit tracking, and pre-broadcast culprit attribution directly to
    /// `ark_shield_verified_core::connector_gate::ConnectorGateCore` (single verified source of
    /// truth!). Models the **pre-broadcast connector forfeit gate** anchored to `tx_round`
    /// (`connector_chain_root`):
    /// - ALL `N` Phase-1 input forfeits MUST be collected and cryptographically verified
    ///   **PRE-BROADCAST** before `tx_round` is ever broadcast to Bitcoin L1.
    /// - Eliminates BOTH the post-confirm 1-holdout hostage deadlock AND any risk of Ark server
    ///   theft of un-broadcast funds: if even 1 user stalls or sends a forged forfeit, the gate
    ///   aborts **pre-broadcast** with exact culprit attribution!
    pub struct InteractiveConnectorForfeitGate {
        round_id: u64,
        connector_chain_root: OutPoint,
        core: ConnectorGateCore,
        registered_order: Vec<[u8; 32]>,
        id_to_slot: HashMap<[u8; 32], u64>,
        verified_forfeits: HashMap<[u8; 32], [u8; 32]>,
        invalid_culprits: HashSet<[u8; 32]>,
    }

    impl InteractiveConnectorForfeitGate {
        pub fn new(
            round_id: u64,
            connector_chain_root: OutPoint,
            registered_input_ids: Vec<[u8; 32]>,
        ) -> Result<Self, &'static str> {
            if registered_input_ids.is_empty() {
                return Err("InteractiveConnectorForfeitGate requires at least one Phase-1 input");
            }
            let mut id_to_slot = HashMap::with_capacity(registered_input_ids.len());
            let mut slots = Vec::with_capacity(registered_input_ids.len());
            for (idx, &id) in registered_input_ids.iter().enumerate() {
                let slot = *id_to_slot.entry(id).or_insert(idx as u64);
                slots.push(slot);
            }
            // Authoritative delegation to `ConnectorGateCore::new` (rejects empty & duplicate IDs).
            let core = ConnectorGateCore::new(slots)
                .map_err(|_| "duplicate Phase-1 input in InteractiveConnectorForfeitGate")?;
            Ok(Self {
                round_id,
                connector_chain_root,
                core,
                registered_order: registered_input_ids,
                id_to_slot,
                verified_forfeits: HashMap::new(),
                invalid_culprits: HashSet::new(),
            })
        }

        /// Reference to the underlying formally verified `ConnectorGateCore` state machine.
        pub fn verified_core(&self) -> &ConnectorGateCore {
            &self.core
        }

        pub fn round_id(&self) -> u64 {
            self.round_id
        }

        /// Anchor outpoint for the pre-broadcast connector forfeit gate on `tx_round`.
        pub fn connector_chain_root(&self) -> OutPoint {
            self.connector_chain_root
        }

        /// Exact number of registered Phase-1 inputs gated by the pre-broadcast connector forfeit gate.
        pub fn connector_chain_length(&self) -> usize {
            self.core.registered_inputs.len()
        }

        pub fn required_count(&self) -> usize {
            self.core.registered_inputs.len()
        }

        pub fn verified_count(&self) -> usize {
            self.core.forfeited_inputs.len()
        }

        /// Record a Phase-3 pre-broadcast forfeit submission for `vtxo_id`, delegating valid
        /// forfeit state transitions directly to `ConnectorGateCore::submit_forfeit`.
        ///
        /// - Rejects unknown `vtxo_id` and duplicate submissions.
        /// - If `sig_valid == false`, marks `vtxo_id` as an explicit culprit for pre-broadcast
        ///   `BlameAbort` and returns `Err`.
        pub fn submit_forfeit(
            &mut self,
            vtxo_id: [u8; 32],
            forfeit_txid: [u8; 32],
            sig_valid: bool,
        ) -> Result<(), &'static str> {
            let Some(&slot) = self.id_to_slot.get(&vtxo_id) else {
                let _ = self.core.submit_forfeit(u64::MAX);
                return Err("unknown Phase-1 input vtxo_id for connector forfeit");
            };
            if self.verified_forfeits.contains_key(&vtxo_id) {
                let _ = self.core.submit_forfeit(slot);
                return Err("duplicate Phase-1 input forfeit submission");
            }
            if !sig_valid {
                self.invalid_culprits.insert(vtxo_id);
                return Err("invalid connector forfeit signature; culprit marked for pre-broadcast blame abort");
            }
            self.core.submit_forfeit(slot)?;
            self.invalid_culprits.remove(&vtxo_id);
            self.verified_forfeits.insert(vtxo_id, forfeit_txid);
            Ok(())
        }

        pub fn is_ready_to_broadcast(&self) -> bool {
            matches!(
                self.core.evaluate_pre_broadcast(),
                GateOutcomeCore::BroadcastAuthorized
            ) && self.invalid_culprits.is_empty()
        }

        /// Return deterministic list of all Phase-1 inputs that either withheld or forged forfeits.
        pub fn missing_or_invalid_culprits(&self) -> Vec<[u8; 32]> {
            match self.core.evaluate_pre_broadcast() {
                GateOutcomeCore::BroadcastAuthorized => Vec::new(),
                GateOutcomeCore::PreBroadcastBlameAbort(slots) => slots
                    .into_iter()
                    .map(|slot| self.registered_order[slot as usize])
                    .collect(),
            }
        }

        /// Finalize the pre-broadcast forfeit gate BEFORE broadcasting `tx_round`, delegating
        /// directly to `ConnectorGateCore::evaluate_pre_broadcast`.
        ///
        /// Guarantees:
        /// - Broadcast is authorized ONLY when 100% of registered inputs submitted valid forfeits.
        /// - Any holdout or forged forfeit triggers `PreBroadcastBlameAbort` banning the exact
        ///   culprit(s) with ZERO hostage deadlock and ZERO server theft!
        pub fn finalize_pre_broadcast(&self) -> ConnectorGateOutcome {
            match self.core.evaluate_pre_broadcast() {
                GateOutcomeCore::BroadcastAuthorized if self.invalid_culprits.is_empty() => {
                    ConnectorGateOutcome::BroadcastAuthorized {
                        round_id: self.round_id,
                        connector_chain_root: self.connector_chain_root,
                        forfeited_count: self.core.forfeited_inputs.len(),
                    }
                }
                GateOutcomeCore::PreBroadcastBlameAbort(slots) => {
                    let culprits: Vec<[u8; 32]> = slots
                        .into_iter()
                        .map(|slot| self.registered_order[slot as usize])
                        .collect();
                    let reason = if !self.invalid_culprits.is_empty() {
                        "invalid pre-broadcast connector forfeit signature (tx_round withheld)"
                    } else {
                        "missing pre-broadcast connector forfeit from holdout input (tx_round withheld)"
                    };
                    ConnectorGateOutcome::PreBroadcastBlameAbort {
                        round_id: self.round_id,
                        culprit_vtxo_ids: culprits,
                        reason,
                    }
                }
                GateOutcomeCore::BroadcastAuthorized => {
                    let mut culprits: Vec<[u8; 32]> =
                        self.invalid_culprits.iter().copied().collect();
                    culprits.sort_unstable();
                    ConnectorGateOutcome::PreBroadcastBlameAbort {
                        round_id: self.round_id,
                        culprit_vtxo_ids: culprits,
                        reason: "invalid pre-broadcast connector forfeit signature (tx_round withheld)",
                    }
                }
            }
        }
    }

    // ========================================================================
    // Radix-4 VTXO Tree Phase-3 MuSig2 Cosigning Budget Estimator (`bark` `VtxoTreeSpec`)
    // ========================================================================

    /// Exact internal-node count and Phase-3 BIP-327 MuSig2 bandwidth budget for cosigning a
    /// radix-`fanout` (default `4`, matching `bark`'s `VtxoTreeSpec`) VTXO tree across `num_users`
    /// input cosigners.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Radix4TreeCosignBudget {
        pub num_users: usize,
        pub outputs_per_user: usize,
        pub fanout: usize,
        pub total_leaves: usize,
        pub tree_depth: usize,
        pub internal_nodes: usize,
        /// Per-cosigner Phase-3 upload bytes (`internal_nodes * (66 B pubnonce + 32 B partial)`).
        pub per_signer_upload_bytes: usize,
        /// Per-cosigner Phase-3 download bytes (`internal_nodes * 66 B aggnonce`).
        pub per_signer_download_bytes: usize,
        /// Aggregate coordinator ingress + egress bytes across all `num_users` cosigners.
        pub total_coordinator_bytes: usize,
    }

    /// Estimate exact radix-`fanout` internal-node counts and Phase-3 MuSig2 cosigning bandwidth
    /// for `bark`'s `VtxoTreeSpec` (`fanout = 4` default; clamped to `>= 2` if `< 2`).
    pub fn estimate_radix4_cosign_budget(
        num_users: usize,
        outputs_per_user: usize,
        fanout: usize,
    ) -> Radix4TreeCosignBudget {
        let f = fanout.max(2);
        let total_leaves = num_users.saturating_mul(outputs_per_user);
        if total_leaves == 0 {
            return Radix4TreeCosignBudget {
                num_users,
                outputs_per_user,
                fanout: f,
                total_leaves: 0,
                tree_depth: 0,
                internal_nodes: 0,
                per_signer_upload_bytes: 0,
                per_signer_download_bytes: 0,
                total_coordinator_bytes: 0,
            };
        }

        // Bottom-up count of internal transactions in a radix-f tree with `total_leaves` outputs:
        // Level 0 groups `total_leaves` into ceil(total_leaves / f) parent txs, continuing up to 1 root tx.
        let mut internal_nodes = 0usize;
        let mut tree_depth = 0usize;
        let mut cur = total_leaves;
        loop {
            let parents = cur.div_ceil(f);
            internal_nodes = internal_nodes.saturating_add(parents);
            tree_depth += 1;
            if parents <= 1 {
                break;
            }
            cur = parents;
        }

        // BIP-327 raw per-node cosigning sizes: 66 B MuSig2PubNonce + 32 B partial sig = 98 B up;
        // 66 B MuSig2AggNonce down.
        let per_signer_upload_bytes = internal_nodes.saturating_mul(66 + 32);
        let per_signer_download_bytes = internal_nodes.saturating_mul(66);
        let total_coordinator_bytes = num_users
            .saturating_mul(per_signer_upload_bytes.saturating_add(per_signer_download_bytes));

        Radix4TreeCosignBudget {
            num_users,
            outputs_per_user,
            fanout: f,
            total_leaves,
            tree_depth,
            internal_nodes,
            per_signer_upload_bytes,
            per_signer_download_bytes,
            total_coordinator_bytes,
        }
    }

    /// Additive 3rd `oneof` arm on `bark`'s `PrepareLightningReceiveClaimRequest.lightning_receive_anti_dos`,
    /// replacing identity-linking `input_vtxo` / bearer `token` arms with single-use anonymous tickets.
    #[derive(Clone, Debug)]
    pub enum BarkAntiDosArm<G: PrimeGroup> {
        /// Compact CMZ14 KVAC anonymous ticket (`Secp256k1Group` or `P521Group`).
        BlindedKvac(AntiDosPresentation<G>),
        /// Post-quantum pure-SHA-256 KoalaBear WHIR-STARK anonymous ticket.
        #[cfg(feature = "pq-research")]
        PqWhirStark(PqAntiDosSpendProof),
    }

    pub const ANTIDOS_ARM_BLINDED_KVAC: u8 = 0x01;
    pub const ANTIDOS_ARM_PQ_WHIR_STARK: u8 = 0x02;

    impl<G: PrimeGroup> BarkAntiDosArm<G> {
        pub fn epoch_expiry(&self) -> u64 {
            match self {
                Self::BlindedKvac(p) => p.epoch_expiry,
                #[cfg(feature = "pq-research")]
                Self::PqWhirStark(p) => p.epoch_expiry,
            }
        }

        pub fn payment_hash(&self) -> [u8; 32] {
            match self {
                Self::BlindedKvac(p) => p.payment_hash,
                #[cfg(feature = "pq-research")]
                Self::PqWhirStark(p) => p.payment_hash,
            }
        }
    }

    impl<G: PrimeGroup> CanonicalWire for BarkAntiDosArm<G> {
        fn encode_body(&self, w: &mut WireWriter) {
            match self {
                Self::BlindedKvac(p) => {
                    w.write_u8(ANTIDOS_ARM_BLINDED_KVAC);
                    p.encode_body(w);
                }
                #[cfg(feature = "pq-research")]
                Self::PqWhirStark(p) => {
                    w.write_u8(ANTIDOS_ARM_PQ_WHIR_STARK);
                    p.encode_body(w);
                }
            }
        }

        fn decode_body(r: &mut WireReader<'_>) -> Result<Self, &'static str> {
            match r.read_u8()? {
                ANTIDOS_ARM_BLINDED_KVAC => {
                    Ok(Self::BlindedKvac(AntiDosPresentation::<G>::decode_body(r)?))
                }
                #[cfg(feature = "pq-research")]
                ANTIDOS_ARM_PQ_WHIR_STARK => {
                    Ok(Self::PqWhirStark(PqAntiDosSpendProof::decode_body(r)?))
                }
                _ => Err("invalid BarkAntiDosArm wire tag"),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::bark_adapter::{
        estimate_radix4_cosign_budget, BarkAntiDosArm, BarkProtocolVersion,
        BarkWalletPrivacyGuard, ConnectorGateOutcome, InteractiveConnectorForfeitGate,
    };
    use super::*;

    use bitcoin::hashes::Hash;
    use bitcoin::{OutPoint, Txid};
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[cfg(feature = "pq-research")]
    use crate::cred_backend::{PqAntiDosSpendProof, PqVoucherStarkStatement};
    use crate::kvac::{
        create_blind_issue_request, issuer_blind_issue, user_verify_and_unblind,
        AntiDosPresentation, IssuerSecretKey, KvacGens,
    };
    #[cfg(feature = "p521")]
    use crate::p521_group::P521Group;
    #[cfg(all(feature = "file-wal", feature = "pq-research"))]
    use crate::ptlc::LockMode;
    use crate::secp_group::Secp256k1Group;
    use crate::wallet_policy::{adaptive_wakeup_bucket, SpendPolicy, VtxoTaint};
    #[cfg(all(feature = "file-wal", feature = "pq-research"))]
    use crate::ws_ark::{proposal_digest, AnonOutputSpec, Radix4VtxoTree, WsArkCoordinator};

    #[cfg(feature = "file-wal")]
    fn unique_temp_wal_dir(label: &str) -> PathBuf {
        let seq = FILE_WAL_TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        std::env::temp_dir().join(format!("ark_shield_wal_test_{label}_{pid}_{seq}"))
    }

    #[cfg(feature = "file-wal")]
    #[test]
    fn file_wal_atomic_save_reload_and_key_sanitization() {
        let dir = unique_temp_wal_dir("atomic");
        let mut wal = FileWal::new(&dir).expect("create FileWal");
        assert_eq!(wal.load("state.wal").unwrap(), None);

        // Reject path traversal keys
        assert!(wal.save_atomic("../escape.wal", b"x").is_err());
        assert!(wal.save_atomic("sub/file.wal", b"x").is_err());
        assert!(wal.save_atomic("", b"x").is_err());
        assert!(wal.load("..").is_err());

        wal.save_atomic("state.wal", b"v1-payload").unwrap();
        assert_eq!(wal.load("state.wal").unwrap(), Some(b"v1-payload".to_vec()));

        wal.save_atomic("state.wal", b"v2-payload-updated").unwrap();
        assert_eq!(
            wal.load("state.wal").unwrap(),
            Some(b"v2-payload-updated".to_vec())
        );

        // Verify no leftover temp files remain in dir
        let entries: Vec<_> = fs::read_dir(&dir)
            .unwrap()
            .filter_map(|e| e.ok())
            .collect();
        assert_eq!(entries.len(), 1);
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(feature = "file-wal")]
    #[test]
    fn persistent_nonce_wal_crash_recovery_never_reuses_nonce() {
        let mut rng = StdRng::seed_from_u64(0xC0DE_AA01);
        let dir = unique_temp_wal_dir("nonces");

        let mut nwal = PersistentNonceWal::new(FileWal::new(&dir).unwrap());
        let (id0, _) = nwal.allocate_fresh_durable(&mut rng).unwrap();
        let (id1, _) = nwal.allocate_fresh_durable(&mut rng).unwrap();
        let (id2, _) = nwal.allocate_fresh_durable(&mut rng).unwrap();
        assert_eq!((id0, id1, id2), (0, 1, 2));

        let b_coef = Scalar::random(&mut rng);
        let k0 = nwal.consume_once_durable(id0, [0x11; 32], b_coef).unwrap();
        assert!(!k0.is_zero());

        assert!(nwal.consume_once_durable(id0, [0x22; 32], b_coef).is_err());

        drop(nwal);
        let mut reloaded = PersistentNonceWal::reload_after_crash(FileWal::new(&dir).unwrap())
            .expect("reload nonce WAL");

        assert!(reloaded
            .consume_once_durable(id0, [0x33; 32], b_coef)
            .is_err());
        assert!(reloaded
            .consume_once_durable(id1, [0x44; 32], b_coef)
            .is_err());
        assert!(reloaded
            .consume_once_durable(id2, [0x55; 32], b_coef)
            .is_err());

        let (id3, _) = reloaded.allocate_fresh_durable(&mut rng).unwrap();
        assert_eq!(id3, 3);
        let k3 = reloaded
            .consume_once_durable(id3, [0x66; 32], b_coef)
            .unwrap();
        assert!(!k3.is_zero());

        let mut mem = InMemoryWal::new();
        let mut mwal = PersistentNonceWal::new(mem.clone());
        let (mid, _) = mwal.allocate_fresh_durable(&mut rng).unwrap();
        mwal.wal_mut().set_fail_next_save(true);
        assert!(mwal.consume_once_durable(mid, [0x77; 32], b_coef).is_err());
        assert!(mwal.consume_once_durable(mid, [0x88; 32], b_coef).is_err());
        mem.set_fail_next_save(false);

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(all(feature = "file-wal", feature = "pq-research"))]
    #[test]
    fn persistent_shrincs_wal_crash_recovery_and_onetime_fors_fallback() {
        let mut rng = StdRng::seed_from_u64(0xC0DE_BB02);
        let dir = unique_temp_wal_dir("shrincs");
        let seed = [0x9E; 32];

        let signer = ShrincsHashSigner::from_seed(seed);
        let pk = signer.public_key_bytes();
        assert_eq!(ShrincsHashSigner::MAX_LEAVES, 2048);
        let mut swal = PersistentShrincsWal::new(FileWal::new(&dir).unwrap(), signer).unwrap();

        let mut seen_leaf_indices = HashSet::new();

        // Sign 5 messages, crashing and reloading after EVERY message!
        for i in 0u8..5 {
            let msg = [i + 1; 32];
            let sig = swal.sign_digest_durable(&mut rng, &msg).unwrap();
            assert_eq!(sig[0], 0x00, "stateful WOTS+C mode expected");
            assert_eq!(sig.len(), ShrincsHashSigner::STATEFUL_SIG_BYTES);
            assert_eq!(sig.len(), 1461);
            assert!(ShrincsHashSigner::verify_digest(&pk, &msg, &sig));
            let leaf_idx = u32::from_be_bytes(sig[1..5].try_into().unwrap());
            assert!(seen_leaf_indices.insert(leaf_idx), "leaf MUST never repeat!");
            drop(swal);
            swal = PersistentShrincsWal::reload_after_crash(FileWal::new(&dir).unwrap(), seed)
                .expect("reload SHRINCS WAL");
            assert_eq!(swal.next_leaf(), (i as usize) + 1);
            assert!(!swal.fors_spent());
        }

        // Wrong seed against existing WAL MUST be rejected!
        let wrong_seed = [0x01; 32];
        assert!(
            PersistentShrincsWal::reload_after_crash(FileWal::new(&dir).unwrap(), wrong_seed)
                .is_err()
        );

        // Jump to exhausted stateful state (next_leaf = 2,048) via fresh WAL to verify ONE-TIME FORS!
        let dir_fors = unique_temp_wal_dir("shrincs_fors");
        let exhausted =
            ShrincsHashSigner::from_seed_and_leaf(seed, ShrincsHashSigner::MAX_LEAVES).unwrap();
        let mut fors_wal =
            PersistentShrincsWal::new(FileWal::new(&dir_fors).unwrap(), exhausted).unwrap();
        assert_eq!(fors_wal.remaining_stateful_leaves(), 0);
        assert!(!fors_wal.fors_spent());

        // 1st emergency FORS signature succeeds (2,369 B)
        let fallback_msg1 = [0xFF; 32];
        let fors_sig = fors_wal
            .sign_digest_durable(&mut rng, &fallback_msg1)
            .unwrap();
        assert_eq!(fors_sig[0], 0x01, "one-time FORS fallback expected");
        assert_eq!(fors_sig.len(), 2369);
        assert!(fors_wal.fors_spent());
        assert!(ShrincsHashSigner::verify_digest(
            &pk,
            &fallback_msg1,
            &fors_sig
        ));

        // 2nd FORS signature in RAM MUST BE REJECTED!
        let fallback_msg2 = [0xEE; 32];
        assert_eq!(
            fors_wal.sign_digest_durable(&mut rng, &fallback_msg2),
            Err(SHRINCS_FORS_SPENT_ERR)
        );

        // Crash & reload from real FileWal -> 2nd FORS signature STILL REJECTED!
        drop(fors_wal);
        let mut reloaded_fors =
            PersistentShrincsWal::reload_after_crash(FileWal::new(&dir_fors).unwrap(), seed)
                .unwrap();
        assert!(reloaded_fors.fors_spent());
        assert_eq!(
            reloaded_fors.sign_digest_durable(&mut rng, &fallback_msg2),
            Err(SHRINCS_FORS_SPENT_ERR)
        );

        // Fault injection: WAL save failure prevents releasing any stateful signature!
        let mut mem_swal =
            PersistentShrincsWal::new(InMemoryWal::new(), ShrincsHashSigner::from_seed(seed))
                .unwrap();
        mem_swal.wal_mut().set_fail_next_save(true);
        assert!(mem_swal.sign_digest_durable(&mut rng, &[0x42; 32]).is_err());
        assert_eq!(mem_swal.next_leaf(), 0);

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&dir_fors);
    }

    #[cfg(all(feature = "file-wal", feature = "pq-research"))]
    #[test]
    fn persistent_wallet_journal_crash_recovery_and_fraud_proof() {
        let mut rng = StdRng::seed_from_u64(0xC0DE_CC03);
        let dir = unique_temp_wal_dir("journal");

        let mut signer = ShrincsHashSigner::from_seed([0x77; 32]);
        let asp_pk = signer.public_key_bytes();

        let mut journal = PersistentWalletJournal::new(FileWal::new(&dir).unwrap());
        let v1 = WalletVtxo {
            id: [0x10; 32],
            amount_sat: 100_000,
            pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            taint: VtxoTaint::Clean,
        };
        journal.add_vtxo_durable(v1.clone()).unwrap();

        let ph = [0xAB; 32];
        let spent = journal
            .inventory
            .select_for_ln_send(50_000, "gw-alpha", ph, false)
            .unwrap();
        assert_eq!(spent, v1);
        let v2 = WalletVtxo {
            id: [0x20; 32],
            amount_sat: 50_000,
            pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            taint: VtxoTaint::Clean,
        };
        journal.add_vtxo_durable(v2.clone()).unwrap();

        journal
            .set_round_phase(Some(42), 1, ClientRoundPhase::Phase2Registered)
            .unwrap();

        let alice_out = AnonOutputSpec {
            output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            amount_sat: 50_000,
            ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        };
        let mut rcpt = OutputInclusionReceipt {
            round_id: 42,
            attempt_seq: 1,
            output: alice_out.clone(),
            idempotency_nf: vec![0x02; 33],
            asp_sig: Vec::new(),
        };
        rcpt.asp_sig = signer.sign_digest(&mut rng, &rcpt.digest());
        journal.record_inclusion_receipt(rcpt.clone()).unwrap();

        let (_mb_sk, mb) = EphemeralMailbox::generate_for_cohort(&mut rng, 500);
        assert_eq!(mb.wakeup_prefix_bits, 6);
        journal.register_ephemeral_mailbox(mb.clone()).unwrap();

        drop(journal);
        let mut reloaded =
            PersistentWalletJournal::reload_after_crash(FileWal::new(&dir).unwrap())
                .expect("reload wallet journal");

        assert_eq!(reloaded.active_round_id, Some(42));
        assert_eq!(reloaded.active_attempt_seq, 1);
        assert_eq!(reloaded.round_phase, ClientRoundPhase::Phase2Registered);
        assert_eq!(reloaded.inventory.vtxos, vec![v2]);
        assert_eq!(reloaded.active_mailboxes, vec![mb.clone()]);
        assert_eq!(
            reloaded.active_wakeup_prefixes(),
            vec![(mb.wakeup_prefix_bits, mb.wakeup_bucket)]
        );

        assert!(reloaded
            .inventory
            .select_for_ln_send(10_000, "gw-alpha", ph, false)
            .is_err());

        let asp_sec = Scalar::random(&mut rng);
        let mut coord = WsArkCoordinator::<Secp256k1Group, ShrincsHashSigner>::new(
            &mut rng,
            42,
            1,
            1,
            1000,
            900_000,
            0,
            LockMode::PtlcAdaptor,
            asp_sec,
            signer,
            HashSet::new(),
        );
        let bob_out = AnonOutputSpec {
            output_pubkey: Point::GENERATOR.smul(Scalar::random(&mut rng)),
            amount_sat: 50_000,
            ephemeral_pk: Point::GENERATOR.smul(Scalar::random(&mut rng)),
        };
        coord.registered_outputs.push(bob_out.clone());
        let empty_tx = bitcoin::Transaction {
            version: bitcoin::transaction::Version(3),
            lock_time: bitcoin::absolute::LockTime::ZERO,
            input: Vec::new(),
            output: Vec::new(),
        };
        let mut proposal = RoundProposal {
            round_id: 42,
            attempt_seq: 1,
            tx_round: empty_tx.clone(),
            vtxo_tree: Radix4VtxoTree {
                fanout: 4,
                root_tx: empty_tx.clone(),
                root_sighash: [0u8; 32],
                nodes: Vec::new(),
                leaf_outpoints: Vec::new(),
            },
            vtxo_tree_root_tx: empty_tx,
            vtxo_tree_root_sighash: [0u8; 32],
            batch_tap_tweak: Scalar::ONE,
            cosigner_ctx: crate::ptlc::KeyAggContext::aggregate(vec![Point::GENERATOR]).unwrap(),
            outputs: vec![bob_out],
            connector_outpoints: HashMap::new(),
            asp_sig: Vec::new(),
        };
        let pd = proposal_digest(
            42,
            1,
            proposal.tx_round.compute_txid(),
            proposal.vtxo_tree.root_tx.compute_txid(),
            &proposal.outputs,
        );
        proposal.asp_sig = coord.receipt_signer.sign_digest(&mut rng, &pd);

        let fraud = reloaded
            .build_fraud_proof_if_omitted(&proposal)
            .expect("must detect omission from crash-recovered receipt");
        assert!(fraud.verify::<ShrincsHashSigner>(&asp_pk));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn bark_adapter_privacy_guard_connector_gate_radix4_and_antidos_arms() {
        let mut rng = StdRng::seed_from_u64(0xC0DE_DD04);

        // 1. BarkProtocolVersion wire & feature flags
        for v in [
            BarkProtocolVersion::V6ScriptArkoor,
            BarkProtocolVersion::V7BlindedAntiDos,
            BarkProtocolVersion::V8UnlinkableWsArk,
            BarkProtocolVersion::V9PrivateLnPtlc,
        ] {
            assert_eq!(
                BarkProtocolVersion::from_wire_bytes(&v.to_wire_bytes()).unwrap(),
                v
            );
        }
        assert!(!BarkProtocolVersion::V6ScriptArkoor.supports_blinded_antidos());
        assert!(BarkProtocolVersion::V7BlindedAntiDos.supports_blinded_antidos());
        assert!(BarkProtocolVersion::V8UnlinkableWsArk.supports_ws_ark());
        assert!(BarkProtocolVersion::V9PrivateLnPtlc.supports_ptlc());

        // 2. BarkWalletPrivacyGuard: 3 key-reuse guards + shield_mode recovery mailbox block + 4-output cap
        let mut inv = WalletInventory::new();
        let existing_pk = Point::GENERATOR.smul(Scalar::random(&mut rng));
        inv.add_vtxo(WalletVtxo {
            id: [0x01; 32],
            amount_sat: 50_000,
            pubkey: existing_pk,
            taint: VtxoTaint::Clean,
        });
        let guard = BarkWalletPrivacyGuard::new(inv);
        assert!(guard.shield_mode_forbids_recovery_mailbox_upload().is_err());

        let htlc_k = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let k_a = Point::GENERATOR.smul(Scalar::random(&mut rng));
        let k_b = Point::GENERATOR.smul(Scalar::random(&mut rng));

        assert!(guard.plan_ln_send_split_keys(htlc_k, &[k_a, htlc_k]).is_err());
        assert!(guard.plan_ln_send_split_keys(htlc_k, &[k_a, k_a]).is_err());
        assert!(guard.plan_ln_send_split_keys(htlc_k, &[existing_pk]).is_err());
        assert_eq!(
            guard.plan_ln_send_split_keys(htlc_k, &[k_a, k_b]).unwrap(),
            vec![k_a, k_b]
        );

        assert!(guard.plan_arkoor_split_keys(&[htlc_k], &[k_a, k_a]).is_err());
        assert!(guard.plan_arkoor_split_keys(&[htlc_k], &[k_a, htlc_k]).is_err());
        assert!(guard.plan_arkoor_split_keys(&[htlc_k], &[existing_pk]).is_err());
        assert_eq!(
            guard.plan_arkoor_split_keys(&[htlc_k], &[k_a, k_b]).unwrap(),
            vec![k_a, k_b]
        );

        assert!(guard.plan_ln_receive_claim_key(htlc_k, htlc_k).is_err());
        assert!(guard.plan_ln_receive_claim_key(htlc_k, existing_pk).is_err());
        assert_eq!(guard.plan_ln_receive_claim_key(htlc_k, k_a).unwrap(), k_a);

        // Canonical denomination planner capped at stock captaind default (4 outputs)!
        let q_vtxo = WalletVtxo {
            id: [0xAA; 32],
            amount_sat: 138_450,
            pubkey: k_a,
            taint: VtxoTaint::Quarantined,
        };
        let p_vtxo = WalletVtxo {
            id: [0xBB; 32],
            amount_sat: 50_000,
            pubkey: k_b,
            taint: VtxoTaint::PreMix,
        };
        assert!(guard
            .plan_refresh_participation_denoms(&[q_vtxo.clone(), p_vtxo], 1_000)
            .is_err());
        let (denoms, residual) = guard
            .plan_refresh_participation_denoms(&[q_vtxo.clone()], 1_000)
            .unwrap();
        assert_eq!(denoms, vec![100_000, 20_000, 10_000, 5_000]);
        assert_eq!(residual, 2_450);
        assert_eq!(denoms.iter().sum::<u64>() + residual, 137_450);

        // PR-1 stock captaind (zero KVAC!) planner NEVER drops satoshis (even on 3 BTC!)
        // AND avoids the greedy cliff on `1_000_200` (90% cleaned -> 3 clean + 100,200 quarantined)!
        let big_vtxo = WalletVtxo {
            id: [0xCC; 32],
            amount_sat: 300_000_000,
            pubkey: k_a,
            taint: VtxoTaint::PreMix,
        };
        let (pr1_clean, pr1_q) = guard
            .plan_pr1_stock_refresh_outputs(&[big_vtxo], 0)
            .unwrap();
        assert_eq!(
            pr1_clean.iter().sum::<u64>() + pr1_q.unwrap_or(0),
            300_000_000
        );
        assert!(pr1_clean.len() + usize::from(pr1_q.is_some()) <= 4);

        let cliff_vtxo = WalletVtxo {
            id: [0xCD; 32],
            amount_sat: 1_000_200,
            pubkey: k_a,
            taint: VtxoTaint::PreMix,
        };
        let (cliff_clean, cliff_q) = guard
            .plan_pr1_stock_refresh_outputs(&[cliff_vtxo.clone()], 0)
            .unwrap();
        assert_eq!(cliff_clean, vec![500_000, 200_000, 200_000]);
        assert_eq!(cliff_q, Some(100_200));

        // Expiry-weighted RefreshFees variant deducts exact fee before planning
        let exp_fees = crate::ws_ark::RefreshFees::expiry_weighted(500, 1_000);
        let (exp_clean, exp_q) = guard
            .plan_pr1_stock_refresh_outputs_with_fees(&[(cliff_vtxo, 1_000)], exp_fees)
            .unwrap();
        let expected_fee = exp_fees.refresh_fee(1_000_200, 1_000);
        assert_eq!(
            exp_clean.iter().sum::<u64>() + exp_q.unwrap_or(0),
            1_000_200 - expected_fee
        );
        if let Some(q) = exp_q {
            assert!(q >= ark_shield_verified_core::quarantine::P2TR_DUST_SAT);
        }

        let guard_wide = guard.with_max_round_outputs(8);
        let (denoms_wide, residual_wide) = guard_wide
            .plan_refresh_participation_denoms(&[q_vtxo], 1_000)
            .unwrap();
        assert_eq!(denoms_wide, vec![100_000, 20_000, 10_000, 5_000, 2_000]);
        assert_eq!(residual_wide, 450);

        // Adaptive wakeup buckets + SpendPolicy checks
        assert_eq!(adaptive_wakeup_bucket(b"alice-mb", 500).0, 6);
        assert_eq!(adaptive_wakeup_bucket(b"alice-mb", 2_500).0, 8);
        assert_eq!(adaptive_wakeup_bucket(b"alice-mb", 10_000).0, 10);
        assert_eq!(adaptive_wakeup_bucket(b"alice-mb", 50_000).0, 12);

        let mut sp_inv = WalletInventory::new();
        sp_inv.add_vtxo(WalletVtxo {
            id: [1; 32],
            amount_sat: 50_000,
            pubkey: k_a,
            taint: VtxoTaint::Clean,
        });
        sp_inv.add_vtxo(WalletVtxo {
            id: [2; 32],
            amount_sat: 50_000,
            pubkey: k_b,
            taint: VtxoTaint::Clean,
        });
        sp_inv.add_vtxo(WalletVtxo {
            id: [3; 32],
            amount_sat: 200_000,
            pubkey: htlc_k,
            taint: VtxoTaint::PreMix,
        });
        assert!(sp_inv
            .select_for_ln_send_with_policy(90_000, "gw1", [7; 32], true, SpendPolicy::StrictSingleClean)
            .is_err());
        let multi = sp_inv
            .select_for_ln_send_with_policy(90_000, "gw1", [7; 32], true, SpendPolicy::AllowMultiClean)
            .unwrap();
        assert_eq!(multi.len(), 2);
        let urgent = sp_inv
            .select_for_ln_send_with_policy(
                150_000,
                "gw1",
                [8; 32],
                true,
                SpendPolicy::ExplicitUrgentOverride,
            )
            .unwrap();
        assert_eq!(urgent.len(), 1);
        assert_eq!(urgent[0].taint, VtxoTaint::PreMix);

        // 3. Honest Pre-Broadcast InteractiveConnectorForfeitGate (pre-broadcast connector forfeit gate!)
        let root_op = OutPoint::new(Txid::from_byte_array([0xAA; 32]), 1);
        let in1 = [0x11; 32];
        let in2 = [0x22; 32];
        let in3 = [0x33; 32];
        let mut gate =
            InteractiveConnectorForfeitGate::new(77, root_op, vec![in1, in2, in3]).unwrap();
        assert_eq!(gate.connector_chain_root(), root_op);
        assert_eq!(gate.connector_chain_length(), 3);

        // 2 honest forfeits + 1 holdout -> PreBroadcastBlameAbort naming exact holdout `in3`!
        gate.submit_forfeit(in1, [0xA1; 32], true).unwrap();
        assert!(gate.submit_forfeit(in1, [0xA1; 32], true).is_err()); // duplicate rejected
        assert!(gate.submit_forfeit([0xFF; 32], [0xA9; 32], true).is_err()); // unknown rejected
        gate.submit_forfeit(in2, [0xA2; 32], true).unwrap();
        match gate.finalize_pre_broadcast() {
            ConnectorGateOutcome::PreBroadcastBlameAbort {
                round_id,
                culprit_vtxo_ids,
                ..
            } => {
                assert_eq!(round_id, 77);
                assert_eq!(culprit_vtxo_ids, vec![in3]);
            }
            ConnectorGateOutcome::BroadcastAuthorized { .. } => {
                panic!("holdout MUST block broadcast pre-broadcast!")
            }
        }

        // Invalid forfeit signature from in3 -> still PreBroadcastBlameAbort naming `in3`!
        assert!(gate.submit_forfeit(in3, [0xA3; 32], false).is_err());
        assert!(matches!(
            gate.finalize_pre_broadcast(),
            ConnectorGateOutcome::PreBroadcastBlameAbort { .. }
        ));

        // Valid forfeit from in3 -> BroadcastAuthorized!
        gate.submit_forfeit(in3, [0xA3; 32], true).unwrap();
        assert_eq!(
            gate.finalize_pre_broadcast(),
            ConnectorGateOutcome::BroadcastAuthorized {
                round_id: 77,
                connector_chain_root: root_op,
                forfeited_count: 3,
            }
        );

        // 4. Radix-4 VTXO Tree Cosign Budget estimator (e.g. 500 users × 2 outputs, fanout 4)
        let budget = estimate_radix4_cosign_budget(500, 2, 4);
        assert_eq!(budget.total_leaves, 1_000);
        assert_eq!(budget.internal_nodes, 250 + 63 + 16 + 4 + 1); // 334 internal txs
        assert_eq!(budget.tree_depth, 5);
        assert_eq!(budget.per_signer_upload_bytes, 334 * 98);
        assert_eq!(budget.per_signer_download_bytes, 334 * 66);

        // 5. BarkAntiDosArm wire roundtrip (BlindedKvac on Secp256k1 + optional P-521 & PqWhirStark)
        {
            let gens = KvacGens::<Secp256k1Group>::standard();
            let sk = IssuerSecretKey::<Secp256k1Group>::random(&mut rng);
            let pp = sk.public_params(&gens);
            let ad_serial = crate::group_trait::PrimeScalar::random(&mut rng);
            let (req, st) = create_blind_issue_request::<Secp256k1Group, _>(
                &mut rng,
                crate::group_trait::PrimeScalar::from_u64(100),
                ad_serial,
                true,
                b"ad-secp",
            );
            let resp = issuer_blind_issue(&mut rng, &gens, &sk, &req, b"ad-secp").unwrap();
            let cred = user_verify_and_unblind(&gens, &pp, &req, &resp, &st, b"ad-secp").unwrap();
            let pres = AntiDosPresentation::build(&mut rng, &gens, &pp, &cred, 100, [0x43; 32]);
            let arm_kvac = BarkAntiDosArm::<Secp256k1Group>::BlindedKvac(pres);
            let arm_kvac_dec =
                BarkAntiDosArm::<Secp256k1Group>::from_wire_bytes(&arm_kvac.to_wire_bytes())
                    .unwrap();
            assert_eq!(arm_kvac_dec.epoch_expiry(), 100);
            assert_eq!(arm_kvac_dec.payment_hash(), [0x43; 32]);
        }

        #[cfg(feature = "p521")]
        {
            let gens = KvacGens::<P521Group>::standard();
            let sk = IssuerSecretKey::<P521Group>::random(&mut rng);
            let pp = sk.public_params(&gens);
            let ad_p521_serial = crate::group_trait::PrimeScalar::random(&mut rng);
            let (req, st) = create_blind_issue_request::<P521Group, _>(
                &mut rng,
                crate::group_trait::PrimeScalar::from_u64(100),
                ad_p521_serial,
                true,
                b"ad",
            );
            let resp = issuer_blind_issue(&mut rng, &gens, &sk, &req, b"ad").unwrap();
            let cred = user_verify_and_unblind(&gens, &pp, &req, &resp, &st, b"ad").unwrap();
            let pres = AntiDosPresentation::build(&mut rng, &gens, &pp, &cred, 100, [0x44; 32]);
            let arm_kvac = BarkAntiDosArm::<P521Group>::BlindedKvac(pres);
            let arm_kvac_dec =
                BarkAntiDosArm::<P521Group>::from_wire_bytes(&arm_kvac.to_wire_bytes()).unwrap();
            assert_eq!(arm_kvac_dec.epoch_expiry(), 100);
            assert_eq!(arm_kvac_dec.payment_hash(), [0x44; 32]);
        }

        #[cfg(feature = "pq-research")]
        {
            let pq_ad = PqAntiDosSpendProof {
                epoch_expiry: 200,
                payment_hash: [0x55; 32],
                stmt: PqVoucherStarkStatement {
                    merkle_root: [0x01; 32],
                    nullifiers: vec![[0x02; 32]],
                    public_out_sat: 200,
                    fee_sat: 0,
                    change_leaf_commits: Vec::new(),
                    context_digest: [0x03; 32],
                },
                stark_proof_bytes: b"BSPQ\x01\x01\x0a".to_vec(),
            };
            let arm_pq = BarkAntiDosArm::<Secp256k1Group>::PqWhirStark(pq_ad);
            let arm_pq_dec =
                BarkAntiDosArm::<Secp256k1Group>::from_wire_bytes(&arm_pq.to_wire_bytes()).unwrap();
            assert_eq!(arm_pq_dec.epoch_expiry(), 200);
            assert_eq!(arm_pq_dec.payment_hash(), [0x55; 32]);
        }
    }
}
