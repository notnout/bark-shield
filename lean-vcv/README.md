# `lean-vcv/` — Split VCV-io Adaptive ROM Security Workspace

This separate Lake workspace (`leanprover/lean4:v4.36.0`, `VCVio` + Mathlib) proves **adaptive random-oracle, measure-theoretic, and VCV-io security reductions** for Bark-Shield while keeping [`../lean/`](../lean/) strictly zero-Mathlib (`< 2 s` incremental hot loop, 250 pure Lean 4 audited theorems).

## Why a Split Workspace (`srcDir = "../lean"`)

`lakefile.toml` imports pure-Lean modules directly from `../lean/` (`ArkPrivacyLean.Group`, `ArkPrivacyLean.P521OrderPrimeCert`, `ArkPrivacyLean.TranscriptFraming`, `ArkPrivacyLean.AxiomAudit`) without duplicating any definitions or reproving `P521_N` primality:

- `BarkShieldVcv/Core/Oracle.lean` — CALLA `Core/Oracle.lean` `game_liftComp` pattern + framed-domain RO disjointness bridged directly from `ArkPrivacy.TranscriptFraming.domain_inj`.
- `BarkShieldVcv/TwoRoleOracle.lean` — `Roasbeef/libp521` two-role split-vs-shared ROM equivalence (`two_role_split_eq_shared`, `two_role_split_output_eq_shared`).
- `BarkShieldVcv/AdaptiveSchnorrAndAdaptor.lean` — Unconditional `Fact (Nat.Prime ArkPrivacy.P521_N)` bridged from the 63-node pure-Lean Pratt/Lucas certificate (`P521OrderPrimeCert.lean`), adaptive Pointcheval–Stern ROM EUF-CMA for generic and concrete `ZMod ArkPrivacy.P521_N` Schnorr (`barkShield_schnorr_adaptive_euf_cma`, `p521_schnorr_adaptive_euf_cma`), and zero-loss VCV-io adaptor pre-signature completion $\le$ DLog (`adaptor_complete_le_dlog`).
- `BarkShieldVcv/PedersenAndBulletproofBridge.lean` — Measure-theoretic Vector-Pedersen perfect hiding (`vector_pedersen_perfect_hiding`), computational binding $\le$ DLog + $1 / |\mathbb{F}|$ for `BP51` (`64` slots) and `AggBP51` (`m = 4`, `256` slots), GGM binding bound `((q + 258).choose 2 + 1) / |F|`, and generic adaptive Fiat–Shamir Σ-protocol ROM extraction (`barkShield_sigma_adaptive_fs_bound`).
- `BarkShieldVcv/Audit.lean` — `#print axioms` + compile-time `run_cmd ArkPrivacy.AxiomAudit.assertStandardAxioms` gate across all **15 audited declarations**.

## Building & Auditing

If you are on a fresh clone (without `.lake/packages` pre-seeded), fetch Mathlib's precompiled `.olean` cache first so builds take seconds instead of compiling Mathlib from source:

```bash
cd lean-vcv
lake exe cache get
lake build BarkShieldVcv
lake env lean -DwarningAsError=true BarkShieldVcv/Audit.lean
```

On machines with an existing local `VCVio` / Mathlib cache matching `lake-manifest.json`, seed `.lake/packages` with APFS/reflink copy-on-write before running `lake build BarkShieldVcv`.
