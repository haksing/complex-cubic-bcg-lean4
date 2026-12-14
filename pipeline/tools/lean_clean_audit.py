#!/usr/bin/env python3
"""Standalone clean-room verifier for the Hilbert12 Lean 4 package.

Checks performed:
1. Optional SHA-256 integrity verification against `audits/lean48_clean_report.json`.
2. Style check: zero lines exceeding 100 characters across all `.lean` files.
3. Zero banned escape-hatch tokens (`sorry`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `native_decide`, `decide_cbv`, `partial`, `opaque`,
   `extern`, `realize_const`, `trustCompiler`) in non-comment Lean code.
4. Full local build (`lake build`) and axiom check (`lake env lean Hilbert12/Audit.lean`)
   confirming zero errors, zero warnings, and 48/48 `#print axioms` strictly
   within `{propext, Classical.choice, Quot.sound}` (unless `--mechanical-only`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

BANNED_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "native_decide",
    "decide_cbv",
    "partial",
    "opaque",
    "extern",
    "realize_const",
    "trustCompiler",
)
BANNED_RE = re.compile(r"\b(" + "|".join(BANNED_TOKENS) + r")\b")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def strip_lean_comments(text: str) -> list[tuple[int, str]]:
    """Strip `--` line comments and nested `/- ... -/` block comments."""
    out: list[tuple[int, str]] = []
    depth = 0
    for lineno, line in enumerate(text.splitlines(), 1):
        buf: list[str] = []
        i = 0
        n = len(line)
        while i < n:
            if depth == 0 and line[i : i + 2] == "--":
                break
            if line[i : i + 2] == "/-":
                depth += 1
                i += 2
                continue
            if depth > 0 and line[i : i + 2] == "-/":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                buf.append(line[i])
            i += 1
        out.append((lineno, "".join(buf)))
    return out


def parse_axioms(output: str) -> list[dict[str, object]]:
    """Parse Lean 4 `#print axioms` output (single-line and multi-line)."""
    lines = output.splitlines()
    results: list[dict[str, object]] = []
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_none:
            results.append({"name": m_none.group(1), "axioms": []})
            i += 1
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms:\s*(.*)$", line)
        if m_dep:
            name = m_dep.group(1)
            rest = m_dep.group(2).strip()
            while "]" not in rest and i + 1 < len(lines):
                i += 1
                rest += " " + lines[i].strip()
            m_br = re.search(r"\[([^\]]*)\]", rest)
            axs = (
                sorted(a.strip() for a in m_br.group(1).split(",") if a.strip())
                if m_br
                else []
            )
            results.append({"name": name, "axioms": axs})
        i += 1
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room audit for lean/Hilbert12.")
    parser.add_argument(
        "--lean-dir",
        default="lean/Hilbert12",
        help="Path to the Lean 4 package root (default: lean/Hilbert12).",
    )
    parser.add_argument(
        "--expected-axioms",
        type=int,
        default=48,
        help="Expected count of audited declarations (default: 48).",
    )
    parser.add_argument(
        "--mechanical-only",
        action="store_true",
        help="Run SHA-256, line-length, and banned-token checks without invoking lake.",
    )
    parser.add_argument(
        "--clean",
        action="store_true",
        help="Delete `.lake/build/lib/lean/Hilbert12*` before running `lake build`.",
    )
    parser.add_argument(
        "--check-hashes",
        default="",
        help="Optional JSON report containing `file_sha256` digests to verify against.",
    )
    args = parser.parse_args()

    lean_dir = Path(args.lean_dir).resolve()
    if not (lean_dir / "lakefile.toml").exists():
        print(f"ERROR: lakefile.toml not found in {lean_dir}", file=sys.stderr)
        return 2

    lean_files = sorted(
        p for p in lean_dir.rglob("*.lean") if ".lake" not in p.parts
    )
    long_lines: list[dict[str, object]] = []
    banned_hits: list[dict[str, object]] = []
    hashes: dict[str, str] = {}

    for p in lean_files:
        rel = p.relative_to(lean_dir).as_posix()
        hashes[rel] = sha256_file(p)
        text = p.read_text(encoding="utf-8")
        for lineno, raw in enumerate(text.splitlines(), 1):
            if len(raw) > 100:
                long_lines.append({"file": rel, "line": lineno, "length": len(raw)})
        for lineno, code in strip_lean_comments(text):
            for m in BANNED_RE.finditer(code):
                if m.group(1) == "axiom" and "#print axioms" in code:
                    continue
                banned_hits.append({"file": rel, "line": lineno, "token": m.group(1)})

    hash_mismatches: list[str] = []
    if args.check_hashes:
        ref = json.loads(Path(args.check_hashes).read_text(encoding="utf-8-sig"))
        expected_hashes = ref.get("file_sha256", {})
        for rel, exp in expected_hashes.items():
            if hashes.get(rel) != exp:
                hash_mismatches.append(rel)

    mechanical_ok = not long_lines and not banned_hits and not hash_mismatches
    summary: dict[str, object] = {
        "lean_dir": str(lean_dir),
        "file_count": len(lean_files),
        "mechanical_passed": mechanical_ok,
        "long_lines_over_100": long_lines,
        "banned_hits": banned_hits,
        "hash_mismatches": hash_mismatches,
    }

    if args.mechanical_only:
        print(json.dumps(summary, indent=2))
        return 0 if mechanical_ok else 1

    if args.clean:
        build_dir = lean_dir / ".lake" / "build" / "lib" / "lean"
        if build_dir.exists():
            for item in build_dir.glob("Hilbert12*"):
                if item.is_dir():
                    shutil.rmtree(item)
                else:
                    item.unlink()

    build = subprocess.run(
        ["lake", "build"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    audit = subprocess.run(
        ["lake", "env", "lean", "Hilbert12/Audit.lean"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    combined = build.stdout + "\n" + build.stderr + "\n" + audit.stdout + "\n" + audit.stderr
    has_warning = "warning:" in combined.lower()
    parsed = parse_axioms(audit.stdout + "\n" + audit.stderr)
    disallowed = [
        entry
        for entry in parsed
        if not set(entry["axioms"]).issubset(ALLOWED_AXIOMS)  # type: ignore[arg-type]
    ]
    passed = (
        mechanical_ok
        and build.returncode == 0
        and audit.returncode == 0
        and not has_warning
        and len(parsed) == args.expected_axioms
        and not disallowed
    )
    summary.update(
        {
            "build_rc": build.returncode,
            "audit_rc": audit.returncode,
            "has_warning": has_warning,
            "axiom_count": len(parsed),
            "expected_axioms": args.expected_axioms,
            "disallowed_axioms": disallowed,
            "passed": passed,
        }
    )
    print(json.dumps(summary, indent=2))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
