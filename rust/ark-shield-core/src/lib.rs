//! `ark-shield-core`: Crypto-Agile, Post-Quantum Migration-Ready, Formally Verified
//! End-to-End Lightning Privacy Primitives for Ark (`Bark-Shield`).
//!
//! Maps 1-to-1 to the pure Lean 4 proofs in `lean/ArkPrivacyLean/`:
//! - [`group_trait`]: Abstract `PrimeGroup` (`ArkPrivacyLean.Group.PrimeGroup`)
//! - [`secp_group`]: `Secp256k1Group` (Bitcoin mainnet `bark`, cross-verified with `libsecp256k1`)
//! - [`p521_group`]: `P521Group` (NIST P-521 Mersenne prime `2^521 - 1`, off-chain immediately)
//! - [`signer`]: Pluggable `ReceiptSigner` (`Bip340SchnorrSigner`, `P521SchnorrSigner`, `ShrincsHashSigner`)
//! - [`kvac`]: Unified lock-optional `HA-KVAC` (locked OAFE + unlocked CMZ14 Anti-DoS & interactive mode)
//! - [`oafe`]: `[H1]` Oblivious Adaptor-for-Forfeit Exchange (zero-connector TRUC v3 `154 vB`, async Phase 1–4)
//! - [`bulletproof`]: Generic 64-slot / exact 51-bit IPA Bulletproofs (`BulletproofRange51<G>`)
//! - [`cred_backend`]: Pluggable `AnonCredentialBackend` (`CmzKvacBackend<G>` + `HashStarkVoucherBackend`)
//! - [`ptlc`]: BIP-340 / 2-of-2 MuSig2 Taproot `PtlcVtxoPolicy` + Generic `PrimeGroup` Adaptors + `LockMode`
//! - [`ws_ark`]: Crypto-Agile `WsArkCoordinator<G, S>` (TRUC v3 + P2A connectors, Blame Rounds, Fraud Proofs)
//! - [`wallet_policy`]: Strict Quarantine, Canonical Denoms, Boltzmann Entropy, Ephemeral Mailboxes, MPP Guard
//! - [`wire`]: Strict Canonical Versioned Binary Codecs (`BSHW` v1, zero panics on untrusted bytes)
//! - [`session`]: Crash-Safe WAL Persistence (`PersistentNonceWal`, `PersistentShrincsWal`, `PersistentWalletJournal`) & `bark_adapter`
//! - [`verified_core`]: Re-exported pure `#![no_std]`, zero-dependency Charon/Aeneas-ready verification core (`ark-shield-verified-core`)

pub use ark_shield_verified_core as verified_core;

pub mod bulletproof;
pub mod cred_backend;
pub mod group_trait;
pub mod kvac;
pub mod oafe;
#[cfg(feature = "p521")]
pub mod p521_group;
pub mod ptlc;
pub mod secp_group;
pub mod session;
pub mod signer;
#[cfg(feature = "simulator")]
pub mod simulator;
pub mod wallet_policy;
#[cfg(feature = "pq-research")]
pub mod whir_stark;
pub mod wire;
pub mod ws_ark;
