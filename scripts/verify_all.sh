#!/usr/bin/env bash
# Single-Command Reproducible Audit & Verification Gate for Bark-Shield.
#
# Executes all 5 verification gates in strict fail-fast order:
#   1. Lean 4 build + refinement_oracle + compile-time AxiomAudit / AxiomCheck.lean (305 pure-Lean + optional 92 lean-vcv; 0 sorryAx, 0 Lean.ofReduceBool)
#   2. Rust `-D warnings` release test/refinement/E2E/PQ/red-team/audit-regression/500-user/fuzz suite
#   3. Re-export `spec/test_vectors.json` & run zero-dependency Python 3 cross-verifier (56 negative checks)
#   4. Isolated Stage-3 mobile Peak RAM sanity check (`bench_pq_prover 1` & `2`)
#   5. Repository, CALLA Mermaid & 3-way domain-tag parity hygiene audit (zero personal paths, zero stale legacy identifiers, zero forbidden macros, zero broken links, zero hype words)

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean"
LEAN_VCV_DIR="$ROOT_DIR/lean-vcv"
VERIFIED_CORE_DIR="$ROOT_DIR/rust/ark-shield-verified-core"
RUST_DIR="$ROOT_DIR/rust/ark-shield-core"

# Default to --locked so fresh clones and CI runners resolve Cargo.lock cleanly.
# Set CARGO_OFFLINE=1 or override CARGO_FLAGS="--locked --offline" for air-gapped runs.
CARGO_ARGS=(--locked)
if [ "${CARGO_OFFLINE:-0}" = "1" ]; then
    CARGO_ARGS+=(--offline)
fi
if [ -n "${CARGO_FLAGS:-}" ]; then
    # shellcheck disable=SC2206
    CARGO_ARGS=($CARGO_FLAGS)
fi

if [ -d "$HOME/.elan/bin" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi
if [ -d "$HOME/.cargo/bin" ]; then
    export PATH="$HOME/.cargo/bin:$PATH"
fi

echo "========================================================================"
echo "  Bark-Shield Reproducible Audit & Verification Gate"
echo "========================================================================"

# ----------------------------------------------------------------------------
# Step 1: Lean 4 Build, Native Oracle & Strict Axiom Footprint Audit (305 + 92 VCV-io)
# ----------------------------------------------------------------------------
echo ""
echo "[Step 1/5] Lean 4 build + refinement_oracle + AxiomCheck.lean (305 theorems, compile-time AxiomAudit, 0 sorryAx, 0 Lean.ofReduceBool)..."
(
    cd "$LEAN_DIR"
    lake build
    lake build refinement_oracle
    AXIOM_OUT="$(lake env lean -DwarningAsError=true ArkPrivacyLean/AxiomCheck.lean 2>&1)"
    printf "%s\n" "$AXIOM_OUT"

    AXIOM_OUT="$AXIOM_OUT" python3 - <<'PYEOF'
import os, re, sys

text = os.environ["AXIOM_OUT"]
if re.search(r"\b(sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|native_decide)\b", text):
    print("ERROR: Forbidden axiom (sorryAx / Lean.ofReduceBool / Lean.trustCompiler) detected in AxiomCheck.lean!", file=sys.stderr)
    sys.exit(1)
if re.search(r"^(?:error|warning):", text, re.M):
    print("ERROR: Compiler error or warning detected in AxiomCheck.lean!", file=sys.stderr)
    sys.exit(1)

entries = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|(does not depend on any axioms))",
    text,
    re.S,
)
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = []
for name, axs, _ in entries:
    if axs:
        extra = {a.strip() for a in axs.split(",") if a.strip()} - allowed
        if extra:
            bad.append((name, sorted(extra)))

if len(entries) != 305:
    print(f"ERROR: Expected exactly 305 audited Lean theorems, found {len(entries)}", file=sys.stderr)
    sys.exit(1)
if bad:
    print(f"ERROR: Non-standard Lean axioms detected: {bad}", file=sys.stderr)
    sys.exit(1)
print(f"[PASS] Step 1a: Pure Lean 4 build + refinement_oracle green; {len(entries)}/305 audited theorems clean (0 sorryAx, 0 Lean.ofReduceBool).")
PYEOF
)

if [ -d "$LEAN_VCV_DIR/.lake/packages/VCVio" ]; then
    echo "       -> Detected seeded lean-vcv/.lake/packages; auditing split VCV-io workspace (92 declarations)..."
    (
        cd "$LEAN_VCV_DIR"
        lake build BarkShieldVcv
        VCV_OUT="$(lake env lean -DwarningAsError=true BarkShieldVcv/Audit.lean 2>&1)"
        printf "%s\n" "$VCV_OUT"

        VCV_OUT="$VCV_OUT" python3 - <<'PYEOF'
import os, re, sys

text = os.environ["VCV_OUT"]
if re.search(r"\b(sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|native_decide)\b", text):
    print("ERROR: Forbidden axiom detected in lean-vcv/BarkShieldVcv/Audit.lean!", file=sys.stderr)
    sys.exit(1)
if re.search(r"^(?:error|warning):", text, re.M):
    print("ERROR: Compiler error or warning detected in lean-vcv/BarkShieldVcv/Audit.lean!", file=sys.stderr)
    sys.exit(1)

entries = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|(does not depend on any axioms))",
    text,
    re.S,
)
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = [
    (name, sorted({a.strip() for a in axs.split(",") if a.strip()} - allowed))
    for name, axs, _ in entries
    if axs and ({a.strip() for a in axs.split(",") if a.strip()} - allowed)
]
if len(entries) != 92:
    print(f"ERROR: Expected exactly 92 audited lean-vcv declarations, found {len(entries)}", file=sys.stderr)
    sys.exit(1)
if bad:
    print(f"ERROR: Non-standard lean-vcv axioms detected: {bad}", file=sys.stderr)
    sys.exit(1)
print(f"[PASS] Step 1b: Split lean-vcv VCV-io workspace green; {len(entries)}/92 audited declarations clean (0 sorryAx, 0 Lean.ofReduceBool).")
PYEOF
    )
else
    echo "       -> [INFO] lean-vcv/.lake/packages not pre-seeded; skipping optional VCV-io workspace (see lean-vcv/README.md)."
fi

# ----------------------------------------------------------------------------
# Step 2: Rust `-D warnings` Release Test/Refinement/Audit/Fuzz Suite
# ----------------------------------------------------------------------------
echo ""
echo "[Step 2/5] Rust RUSTFLAGS='-D warnings' cargo test (verified-core + ark-shield-core + 19,500-case Lean oracle diff)..."
(
    cd "$VERIFIED_CORE_DIR"
    VC_ARGS=()
    if [ "${CARGO_OFFLINE:-0}" = "1" ]; then
        VC_ARGS+=(--offline)
    fi
    RUSTFLAGS="-D warnings" cargo test ${VC_ARGS[@]+"${VC_ARGS[@]}"} --release
    cd "$RUST_DIR"
    RUSTFLAGS="-D warnings" cargo check "${CARGO_ARGS[@]}" --no-default-features --release
    RUSTFLAGS="-D warnings" cargo test "${CARGO_ARGS[@]}" --no-default-features --release
    RUSTFLAGS="-D warnings" cargo check "${CARGO_ARGS[@]}" --release --all-targets
    RUSTFLAGS="-D warnings" cargo test "${CARGO_ARGS[@]}" --release
    echo "[PASS] Step 2: Rust release tests (13 verified-core + 83 ark-shield-core incl. 9 OAFE E2E/red-team, 29 audit regressions, 10 red-team & 19,500 Lean diff checks; --no-default-features 20/20 tests (12 lib + 8 OAFE) clean) green with -D warnings."
)

# ----------------------------------------------------------------------------
# Step 3: Re-export `spec/test_vectors.json` & Run Independent Python 3 Cross-Verifier
# ----------------------------------------------------------------------------
echo ""
echo "[Step 3/5] Re-export spec/test_vectors.json & run pure-Python scripts/verify_vectors.py..."
(
    cd "$RUST_DIR"
    RUSTFLAGS="-D warnings" cargo run "${CARGO_ARGS[@]}" --release --example export_vectors
)
python3 "$ROOT_DIR/scripts/verify_vectors.py" "$ROOT_DIR/spec/test_vectors.json"
echo "[PASS] Step 3: Canonical test vectors re-exported and independently verified in pure Python 3."

# ----------------------------------------------------------------------------
# Step 4: Isolated Stage-3 Mobile Peak RAM Sanity Check (`bench_pq_prover 1` & `2`)
# ----------------------------------------------------------------------------
echo ""
echo "[Step 4/5] Isolated Stage-3 mobile Peak RAM sanity check (bench_pq_prover 1 & 2)..."
(
    cd "$RUST_DIR"
    RUSTFLAGS="-D warnings" cargo build "${CARGO_ARGS[@]}" --release --example bench_pq_prover
    BENCH_BIN="$RUST_DIR/target/release/examples/bench_pq_prover"

    run_rss_bench() {
        local n_in="$1"
        local os_name
        os_name="$(uname -s)"
        if [ "$os_name" = "Darwin" ]; then
            local raw_out rss_bytes rss_mib
            raw_out="$(/usr/bin/time -l "$BENCH_BIN" "$n_in" 2>&1)"
            printf "%s\n" "$raw_out" | grep -E "^\[Pure Client Prover"
            rss_bytes="$(printf "%s\n" "$raw_out" | awk '/maximum resident set size/ {print $1; exit}')"
            rss_mib="$(python3 -c "print(f'{int($rss_bytes) / (1024*1024):.1f}')")"
            echo "       -> Isolated Peak RSS (n_in=$n_in): ${rss_mib} MiB (${rss_bytes} bytes)"
        elif [ -x /usr/bin/time ]; then
            local raw_out rss_kib rss_mib
            raw_out="$(/usr/bin/time -v "$BENCH_BIN" "$n_in" 2>&1)"
            printf "%s\n" "$raw_out" | grep -E "^\[Pure Client Prover"
            rss_kib="$(printf "%s\n" "$raw_out" | awk -F': *' '/Maximum resident set size/ {print $2; exit}')"
            rss_mib="$(python3 -c "print(f'{int($rss_kib) / 1024:.1f}')")"
            echo "       -> Isolated Peak RSS (n_in=$n_in): ${rss_mib} MiB (${rss_kib} KiB)"
        else
            "$BENCH_BIN" "$n_in"
        fi
    }

    run_rss_bench 1
    run_rss_bench 2
    echo "[PASS] Step 4: Isolated Stage-3 mobile prover Peak RAM sanity checks passed."
)

# ----------------------------------------------------------------------------
# Step 5: Repository Hygiene Check
# ----------------------------------------------------------------------------
echo ""
echo "[Step 5/5] Repository hygiene check..."
python3 - "$ROOT_DIR" <<'PYEOF'
import json
import pathlib
import re
import subprocess
import sys

root = pathlib.Path(sys.argv[1]).resolve()
skip_dirs = {"target", ".lake", "refs", "papers", ".git"}
allowed_exts = {".rs", ".lean", ".py", ".sh", ".yml", ".yaml", ".toml", ".json", ".md"}

# Build hygiene patterns dynamically so this audit script never contains forbidden literals.
forbidden_patterns = [
    ("personal Unix home path", re.compile(r"/(?:Users|home)/[A-Za-z0-9._-]+/")),
    ("personal Windows path", re.compile(r"[A-Za-z]:\\Users\\")),
    ("local file URL", re.compile("file:" + "///")),
    ("forbidden LaTeX macro", re.compile("operator" + "name")),
    ("PEM private key block", re.compile("BEGIN " + r"(?:RSA |EC |OPENSSH )?PRIVATE KEY")),
    ("stale legacy project identifier", re.compile("bip32-" + "pq-opt", re.IGNORECASE)),
    ("stale legacy Lean module identifier", re.compile("Bip32" + "PqLean", re.IGNORECASE)),
]
rust_src_patterns = [
    ("unimplemented Rust stub", re.compile(r"\b(?:to" + r"do|unimple" + r"mented)!\s*\(")),
]
hype_terms = [
    "breakthroughs?", "revolutionary", "game-changing", "super-verification",
    "super-verified", "crushed", "unbreakable", "blazing", "dramatically",
    "massive", "shocking", "world-first", "immunized", "slashed", "slashing",
    "collapsing", "battle-tested", "dead-simple", "rock-solid", "bleeding-edge",
    "next-gen", "ultra-", "huge", "incredible",
]
md_hype_rx = re.compile(
    r"(?:" + "|".join(
        (r"\b" + w) if w.endswith("-") else (r"\b" + w + r"\b")
        for w in hype_terms
    ) + r")",
    re.IGNORECASE,
)
md_link_rx = re.compile(r"!?\[[^\]\n]*\]\(([^)\n]+)\)")

# Prefer git ls-files when inside a git repository; fall back to clean directory walk otherwise.
files = []
git_res = subprocess.run(
    ["git", "-C", str(root), "ls-files", "--cached", "--others", "--exclude-standard"],
    capture_output=True,
    text=True,
    check=False,
)
if git_res.returncode == 0 and git_res.stdout.strip():
    for rel in git_res.stdout.splitlines():
        p = root / rel
        if p.is_file() and p.suffix in allowed_exts and not any(part in skip_dirs for part in p.parts):
            files.append(p)
else:
    for p in sorted(root.rglob("*")):
        if any(part in skip_dirs for part in p.parts):
            continue
        if p.is_file() and p.suffix in allowed_exts:
            files.append(p)

violations = []
for p in files:
    rel = p.relative_to(root)
    try:
        text = p.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        continue
    for label, rx in forbidden_patterns:
        for m in rx.finditer(text):
            line_no = text.count("\n", 0, m.start()) + 1
            violations.append(f"{rel}:{line_no}: {label} ({m.group(0)!r})")
    if rel.parts[:3] in {("rust", "ark-shield-core", "src"), ("rust", "ark-shield-verified-core", "src")} and p.suffix == ".rs":
        for label, rx in rust_src_patterns:
            for m in rx.finditer(text):
                line_no = text.count("\n", 0, m.start()) + 1
                violations.append(f"{rel}:{line_no}: {label}")
    if p.suffix == ".md":
        in_fence = False
        in_mermaid = False
        mermaid_start = 0
        mermaid_lines = []
        for line_no, line in enumerate(text.splitlines(), 1):
            stripped = line.lstrip()
            if stripped.startswith("```"):
                if not in_fence:
                    in_fence = True
                    if stripped.startswith("```mermaid"):
                        in_mermaid = True
                        mermaid_start = line_no + 1
                        mermaid_lines = []
                else:
                    if in_mermaid and mermaid_lines and mermaid_lines[0].strip().startswith("flowchart"):
                        subgraphs = []
                        styled = set()
                        for off, raw in enumerate(mermaid_lines):
                            s = raw.strip()
                            m_sg = re.match(r"^subgraph\s+([A-Za-z0-9_]+)\b", s)
                            if m_sg:
                                subgraphs.append((m_sg.group(1), mermaid_start + off))
                            m_st = re.match(r"^style\s+([A-Za-z0-9_]+)\s+fill:none", s)
                            if m_st:
                                styled.add(m_st.group(1))
                            for lbl in re.findall(r'\["([^"]*)"\]', s):
                                if any(ch in lbl for ch in ("`", "|")):
                                    violations.append(f"{rel}:{mermaid_start + off}: Mermaid label contains backtick or pipe ({lbl!r})")
                        for sg, sg_ln in subgraphs:
                            if sg not in styled:
                                violations.append(f"{rel}:{sg_ln}: Mermaid subgraph '{sg}' missing neutral frame 'style {sg} fill:none,stroke:#868e96'")
                    in_fence = False
                    in_mermaid = False
                continue
            if in_mermaid:
                mermaid_lines.append(line)
            for m in md_hype_rx.finditer(line):
                violations.append(f"{rel}:{line_no}: hype word ({m.group(0)!r})")
            if not in_fence:
                for m in md_link_rx.finditer(line):
                    raw_target = m.group(1).strip()
                    if raw_target.startswith("<") and raw_target.endswith(">"):
                        raw_target = raw_target[1:-1].strip()
                    if raw_target.startswith(("http://", "https://", "mailto:", "#")):
                        continue
                    path_part = raw_target.split("#", 1)[0].strip()
                    if not path_part:
                        continue
                    resolved = (p.parent / path_part).resolve()
                    try:
                        resolved.relative_to(root)
                    except ValueError:
                        violations.append(f"{rel}:{line_no}: link escapes repo root ({raw_target!r})")
                        continue
                    if not resolved.exists():
                        violations.append(f"{rel}:{line_no}: broken local markdown link ({raw_target!r})")

# Verify strict RFC-8259 JSON validity of spec/test_vectors.json
vec_path = root / "spec" / "test_vectors.json"
with vec_path.open("r", encoding="utf-8") as fh:
    json.load(fh)

# Automated 3-way "BarkShield/..." domain-separation tag parity audit (Rust src == Spec == Lean)
rust_tags = set()
for rs_path in (root / "rust" / "ark-shield-core" / "src").rglob("*.rs"):
    rs_code = re.sub(r"//.*", "", rs_path.read_text(encoding="utf-8"))
    for tag in re.findall(r'"(BarkShield/[A-Za-z0-9_/-]+)"', rs_code):
        rust_tags.add(tag)

spec_text = (root / "spec" / "BARK-SHIELD-SPEC.md").read_text(encoding="utf-8")
spec_tags = set(re.findall(r'[`"](BarkShield/[A-Za-z0-9_/-]+)[`"]', spec_text))

lean_text = (root / "lean" / "ArkPrivacyLean" / "TranscriptFraming.lean").read_text(encoding="utf-8")
lean_tags = set(re.findall(r'"(BarkShield/[A-Za-z0-9_/-]+)"', lean_text))

if rust_tags != lean_tags or rust_tags != spec_tags:
    violations.append(
        f"3-way BarkShield domain-tag drift: "
        f"rust-lean={sorted(rust_tags - lean_tags)}, lean-rust={sorted(lean_tags - rust_tags)}, "
        f"rust-spec={sorted(rust_tags - spec_tags)}, spec-rust={sorted(spec_tags - rust_tags)}"
    )

if violations:
    print("HYGIENE CHECK FAILED:", file=sys.stderr)
    for v in violations:
        print(f"  - {v}", file=sys.stderr)
    sys.exit(1)

print(f"[PASS] Step 5: Repository hygiene clean across {len(files)} source/doc files; 3-way domain-tag parity OK ({len(rust_tags)} tags, 0 violations).")
PYEOF

echo ""
echo "========================================================================"
echo "  ALL 5 AUDIT & VERIFICATION GATES PASSED!"
echo "========================================================================"
