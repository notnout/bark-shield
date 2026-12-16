//! Zero-Dependency, Pure-SHA-256 KoalaBear `F_{p^5}` Zero-Knowledge WHIR-STARK Engine
//! for Bark-Shield's Post-Quantum `HashStarkVoucherBackend` (Stage 3 — ZERO ECC, ZERO Lattices!).
//!
//! Combines:
//!   - KoalaBear `F_p` (`p = 2^31 - 2^24 + 1`) & `F_{p^5}` (155-bit extension, `> 135` bits
//!     interactive field soundness),
//!   - Gruen `eq`-factored CFS17 masked Spartan + 5-ary/4-ary `LogUp-GKR` + WHIR PCS,
//!   - Structured 3.125% subcube blinding (`log_w = 19`, `ePrint 2026/391`-inspired),
//!   - FIPS 180-4 BIP-340 tagged-hash SHA-256 Sparse-Base4 circuit (`voucher_circuit.rs`),
//!   - Exact 51-bit two-limb conservation (`ArkPrivacyLean.Pq.koala_51bit_limb_conservation_exact`),
//!   - Whole-circuit structural unconstrained-wire auditor (`audit_pq_voucher_circuit_soundness`).

pub mod koala;
pub mod octopus_merkle;
pub mod r1cs;
pub mod rng;
pub mod sha;
pub mod sha256_gadget;
pub mod sha_hw;
pub mod spartan_whir;
pub mod transcript;
pub mod voucher_circuit;
pub mod whir_opt;
pub mod whir_pcs;
