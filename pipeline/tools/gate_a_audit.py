#!/usr/bin/env python3
"""Reusable Zero-Trust Gate A Audit Tool for Hilbert12.

Performs:
1. Python AST static verification on target files and directories:
   - Zero bare `assert` statements (`ast.Assert`, Trap #5).
   - Zero silent skips (`except` blocks containing only `pass`, `continue`, or `...`, Trap #5).
   - In `EXACT_CERT` mode (`--exact-cert` / `--mode EXACT_CERT`, Trap #3):
     * Zero float/complex literals (`ast.Constant` with `float` or `complex`),
     * Zero calls to `float(...)` or `complex(...)`,
     * Zero imports or references to `mpmath`.
   - Also records informational inventory of `math.*` / `numpy` / `scipy` usage.
2. Independent subprocess re-execution under `python -B -O -X utf8` (`PYTHONUTF8=1`,
   `PYTHONDONTWRITEBYTECODE=1`, `PYTHONOPTIMIZE=1`) verifying exit code 0.
3. Emits a reproducible JSON audit report (defaulting to `gate_a_audit_report.json`).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import shlex
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

EXCLUDED_DIR_NAMES = frozenset(
    {".git", ".lake", "__pycache__", ".venv", "venv", ".mypy_cache", ".pytest_cache"}
)

MATH_FLOAT_ATTRS = frozenset(
    {
        "acos",
        "acosh",
        "asin",
        "asinh",
        "atan",
        "atan2",
        "atanh",
        "cbrt",
        "cos",
        "cosh",
        "degrees",
        "erf",
        "erfc",
        "exp",
        "exp2",
        "expm1",
        "fabs",
        "fmod",
        "frexp",
        "fsum",
        "gamma",
        "hypot",
        "ldexp",
        "lgamma",
        "log",
        "log10",
        "log1p",
        "log2",
        "modf",
        "pi",
        "e",
        "tau",
        "inf",
        "nan",
        "pow",
        "radians",
        "sin",
        "sinh",
        "sqrt",
        "tan",
        "tanh",
    }
)


def sha256_bytes(data: bytes) -> str:
    h = hashlib.sha256()
    h.update(data)
    return h.hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def collect_python_files(targets: list[str], exclude_names: set[str]) -> list[Path]:
    collected: list[Path] = []
    seen: set[Path] = set()
    for raw in targets:
        p = Path(raw).resolve()
        if not p.exists():
            raise FileNotFoundError(f"Audit target does not exist: {raw}")
        if p.is_file():
            if p.name not in exclude_names and p not in seen:
                seen.add(p)
                collected.append(p)
        elif p.is_dir():
            for root, dirs, files in os.walk(p):
                dirs[:] = sorted(
                    d for d in dirs if d not in EXCLUDED_DIR_NAMES and d not in exclude_names
                )
                for fname in sorted(files):
                    if not fname.endswith(".py") or fname in exclude_names:
                        continue
                    fpath = (Path(root) / fname).resolve()
                    if fpath not in seen:
                        seen.add(fpath)
                        collected.append(fpath)
    return collected


def _is_noop_stmt(stmt: ast.stmt) -> bool:
    """Return True if a statement inside an except block is a silent no-op."""
    if isinstance(stmt, (ast.Pass, ast.Continue)):
        return True
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
        # Ellipsis `...` or pure string/constant comment inside except block
        if stmt.value.value is Ellipsis or isinstance(stmt.value.value, (str, bytes)):
            return True
    return False


def _source_line(lines: list[str], lineno: int | None) -> str:
    if lineno is None or lineno < 1 or lineno > len(lines):
        return ""
    return lines[lineno - 1].strip()


def audit_python_source(
    source: str,
    filename: str,
    exact_cert: bool = False,
) -> dict[str, Any]:
    lines = source.splitlines()
    violations: list[dict[str, Any]] = []
    warnings: list[dict[str, Any]] = []
    counts = {
        "syntax_error": 0,
        "bare_assert": 0,
        "silent_skip": 0,
        "float_literal": 0,
        "float_call": 0,
        "mpmath_usage": 0,
        "math_float_usage": 0,
    }

    try:
        tree = ast.parse(source, filename=filename)
    except SyntaxError as exc:
        counts["syntax_error"] += 1
        violations.append(
            {
                "rule": "SYNTAX_ERROR",
                "file": filename,
                "line": exc.lineno or 1,
                "col": exc.offset or 0,
                "message": f"SyntaxError: {exc.msg}",
                "snippet": _source_line(lines, exc.lineno),
            }
        )
        return {
            "file": filename,
            "sha256": sha256_bytes(source.encode("utf-8")),
            "line_count": len(lines),
            "counts": counts,
            "violations": violations,
            "warnings": warnings,
            "passed": False,
        }

    math_aliases: set[str] = set()
    direct_math_float_names: set[str] = set()
    mpmath_seen_lines: set[tuple[int, int]] = set()

    # First pass for imports so aliases are tracked accurately
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod = alias.name
                asname = alias.asname or mod
                if mod == "mpmath" or mod.startswith("mpmath."):
                    counts["mpmath_usage"] += 1
                    mpmath_seen_lines.add((node.lineno, node.col_offset))
                    entry = {
                        "rule": "MPMATH_USAGE",
                        "file": filename,
                        "line": node.lineno,
                        "col": node.col_offset,
                        "message": f"Import of mpmath ('{mod}')",
                        "snippet": _source_line(lines, node.lineno),
                    }
                    if exact_cert:
                        violations.append(entry)
                    else:
                        warnings.append(entry)
                elif mod == "math":
                    math_aliases.add(asname)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod == "mpmath" or mod.startswith("mpmath."):
                counts["mpmath_usage"] += 1
                mpmath_seen_lines.add((node.lineno, node.col_offset))
                entry = {
                    "rule": "MPMATH_USAGE",
                    "file": filename,
                    "line": node.lineno,
                    "col": node.col_offset,
                    "message": f"From-import of mpmath ('{mod}')",
                    "snippet": _source_line(lines, node.lineno),
                }
                if exact_cert:
                    violations.append(entry)
                else:
                    warnings.append(entry)
            elif mod == "math":
                for alias in node.names:
                    if alias.name in MATH_FLOAT_ATTRS:
                        direct_math_float_names.add(alias.asname or alias.name)

    # Second pass for AST rules
    for node in ast.walk(tree):
        # 1. Bare assert check
        if isinstance(node, ast.Assert):
            counts["bare_assert"] += 1
            violations.append(
                {
                    "rule": "BARE_ASSERT",
                    "file": filename,
                    "line": node.lineno,
                    "col": node.col_offset,
                    "message": "Bare `assert` statement is stripped under `python -O` (Trap #5).",
                    "snippet": _source_line(lines, node.lineno),
                }
            )

        # 2. Silent skip check (`except` handler whose body is purely pass / continue / ...)
        elif isinstance(node, ast.ExceptHandler):
            if not node.body or all(_is_noop_stmt(s) for s in node.body):
                counts["silent_skip"] += 1
                violations.append(
                    {
                        "rule": "SILENT_SKIP",
                        "file": filename,
                        "line": node.lineno,
                        "col": node.col_offset,
                        "message": "Silent skip in `except` block (only `pass`/`continue`/`...`, Trap #5).",
                        "snippet": _source_line(lines, node.lineno),
                    }
                )

        # 3. Float / complex literal check
        elif isinstance(node, ast.Constant):
            # Note: bool is subclass of int, not float; check float or complex explicitly.
            if isinstance(node.value, (float, complex)):
                counts["float_literal"] += 1
                entry = {
                    "rule": "FLOAT_LITERAL",
                    "file": filename,
                    "line": node.lineno,
                    "col": node.col_offset,
                    "message": f"Float/complex literal `{node.value!r}` in module.",
                    "snippet": _source_line(lines, node.lineno),
                }
                if exact_cert:
                    violations.append(entry)
                else:
                    warnings.append(entry)

        # 4. Calls to float() / complex()
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in ("float", "complex"):
                counts["float_call"] += 1
                entry = {
                    "rule": "FLOAT_CALL",
                    "file": filename,
                    "line": node.lineno,
                    "col": node.col_offset,
                    "message": f"Call to `{func.id}(...)`.",
                    "snippet": _source_line(lines, node.lineno),
                }
                if exact_cert:
                    violations.append(entry)
                else:
                    warnings.append(entry)
            elif isinstance(func, ast.Name) and func.id in direct_math_float_names:
                counts["math_float_usage"] += 1
                entry = {
                    "rule": "MATH_FLOAT_USAGE",
                    "file": filename,
                    "line": node.lineno,
                    "col": node.col_offset,
                    "message": f"Call to `math` float routine `{func.id}(...)`.",
                    "snippet": _source_line(lines, node.lineno),
                }
                if exact_cert:
                    violations.append(entry)
                else:
                    warnings.append(entry)

        # 5. Direct Name reference to mpmath or Attribute on math alias
        elif isinstance(node, ast.Name) and node.id == "mpmath":
            key = (node.lineno, node.col_offset)
            if key not in mpmath_seen_lines:
                counts["mpmath_usage"] += 1
                mpmath_seen_lines.add(key)
                entry = {
                    "rule": "MPMATH_USAGE",
                    "file": filename,
                    "line": node.lineno,
                    "col": node.col_offset,
                    "message": "Reference to `mpmath`.",
                    "snippet": _source_line(lines, node.lineno),
                }
                if exact_cert:
                    violations.append(entry)
                else:
                    warnings.append(entry)

        elif isinstance(node, ast.Attribute):
            if (
                isinstance(node.value, ast.Name)
                and node.value.id in math_aliases
                and node.attr in MATH_FLOAT_ATTRS
            ):
                counts["math_float_usage"] += 1
                entry = {
                    "rule": "MATH_FLOAT_USAGE",
                    "file": filename,
                    "line": node.lineno,
                    "col": node.col_offset,
                    "message": f"Usage of `{node.value.id}.{node.attr}` (IEEE-754 float).",
                    "snippet": _source_line(lines, node.lineno),
                }
                if exact_cert:
                    violations.append(entry)
                else:
                    warnings.append(entry)

    violations.sort(key=lambda item: (item["line"], item["col"], item["rule"]))
    warnings.sort(key=lambda item: (item["line"], item["col"], item["rule"]))

    return {
        "file": filename,
        "sha256": sha256_bytes(source.encode("utf-8")),
        "line_count": len(lines),
        "counts": counts,
        "violations": violations,
        "warnings": warnings,
        "passed": len(violations) == 0,
    }


def audit_python_file(path: Path, exact_cert: bool = False) -> dict[str, Any]:
    raw_bytes = path.read_bytes()
    source = raw_bytes.decode("utf-8")
    res = audit_python_source(source, filename=str(path), exact_cert=exact_cert)
    res["sha256"] = sha256_bytes(raw_bytes)
    return res


def parse_run_spec(spec: str) -> list[str]:
    """Parse a script path or script + args specification safely on Windows."""
    candidate = Path(spec)
    if candidate.exists() and candidate.is_file():
        return [str(candidate.resolve())]
    parts = shlex.split(spec, posix=False)
    cleaned: list[str] = []
    for tok in parts:
        if len(tok) >= 2 and tok[0] == tok[-1] and tok[0] in ("'", '"'):
            cleaned.append(tok[1:-1])
        else:
            cleaned.append(tok)
    if not cleaned:
        raise ValueError(f"Empty --run specification: {spec!r}")
    first = Path(cleaned[0])
    if first.exists():
        cleaned[0] = str(first.resolve())
    return cleaned


def run_under_strict_python(
    argv_tail: list[str],
    cwd: Path,
    timeout_sec: int,
) -> dict[str, Any]:
    cmd = [sys.executable, "-B", "-O", "-X", "utf8", *argv_tail]
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONOPTIMIZE"] = "1"

    script_sha = None
    first_path = Path(argv_tail[0])
    if first_path.exists() and first_path.is_file():
        script_sha = sha256_file(first_path)

    t0_ns = time.perf_counter_ns()
    timed_out = False
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
        )
        returncode = proc.returncode
        stdout_text = proc.stdout or ""
        stderr_text = proc.stderr or ""
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        returncode = 124
        stdout_text = (
            exc.stdout.decode("utf-8", "replace")
            if isinstance(exc.stdout, bytes)
            else (exc.stdout or "")
        )
        stderr_text = (
            exc.stderr.decode("utf-8", "replace")
            if isinstance(exc.stderr, bytes)
            else (exc.stderr or "")
        )

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    return {
        "cmd": cmd,
        "cwd": str(cwd),
        "script_sha256": script_sha,
        "returncode": returncode,
        "timed_out": timed_out,
        "elapsed_ms": elapsed_ms,
        "passed": (returncode == 0 and not timed_out),
        "stdout": stdout_text,
        "stderr": stderr_text,
    }


def run_self_test() -> dict[str, Any]:
    """Verify every AST detector catches bad constructs and passes clean constructs."""
    checks: list[dict[str, Any]] = []

    def record(name: str, ok: bool, detail: str) -> None:
        checks.append({"check": name, "passed": ok, "detail": detail})

    # 1. Bare assert must fail
    r_assert = audit_python_source("def f(x):\n    assert x > 0\n    return x\n", "<test_assert>")
    record(
        "detect_bare_assert",
        (not r_assert["passed"]) and r_assert["counts"]["bare_assert"] == 1,
        f"counts={r_assert['counts']}",
    )

    # 2. Silent skips (pass, continue, ellipsis) must fail
    r_pass = audit_python_source(
        "try:\n    x = 1\nexcept Exception:\n    pass\n", "<test_silent_pass>"
    )
    record(
        "detect_silent_pass",
        (not r_pass["passed"]) and r_pass["counts"]["silent_skip"] == 1,
        f"counts={r_pass['counts']}",
    )

    r_cont = audit_python_source(
        "for i in range(3):\n    try:\n        y = i\n    except ValueError:\n        'note'\n        continue\n",
        "<test_silent_continue>",
    )
    record(
        "detect_silent_continue",
        (not r_cont["passed"]) and r_cont["counts"]["silent_skip"] == 1,
        f"counts={r_cont['counts']}",
    )

    r_ell = audit_python_source(
        "try:\n    x = 1\nexcept RuntimeError:\n    ...\n", "<test_silent_ellipsis>"
    )
    record(
        "detect_silent_ellipsis",
        (not r_ell["passed"]) and r_ell["counts"]["silent_skip"] == 1,
        f"counts={r_ell['counts']}",
    )

    # 3. Non-silent except block (raises or records error) must pass
    r_raise = audit_python_source(
        "try:\n    x = 1\nexcept ValueError as exc:\n    raise RuntimeError('bad') from exc\n",
        "<test_nonsilent>",
    )
    record(
        "allow_nonsilent_except",
        r_raise["passed"] and r_raise["counts"]["silent_skip"] == 0,
        f"counts={r_raise['counts']}",
    )

    # 4. EXACT_CERT must reject float literal, float(), mpmath, and math.sqrt
    r_exact_bad = audit_python_source(
        "import mpmath\nimport math\nx = 1.25\ny = float(3)\nz = math.sqrt(2)\n",
        "<test_exact_bad>",
        exact_cert=True,
    )
    record(
        "detect_exact_cert_floats",
        (not r_exact_bad["passed"])
        and r_exact_bad["counts"]["float_literal"] == 1
        and r_exact_bad["counts"]["float_call"] == 1
        and r_exact_bad["counts"]["mpmath_usage"] == 1
        and r_exact_bad["counts"]["math_float_usage"] == 1,
        f"counts={r_exact_bad['counts']}",
    )

    # 5. Clean exact integer module must pass EXACT_CERT
    r_exact_ok = audit_python_source(
        "from fractions import Fraction\nimport math\nx = Fraction(3, 7)\ng = math.gcd(12, 18)\nif g != 6:\n    raise ValueError('gcd mismatch')\n",
        "<test_exact_ok>",
        exact_cert=True,
    )
    record(
        "allow_clean_exact_cert_incl_math_gcd",
        r_exact_ok["passed"],
        f"counts={r_exact_ok['counts']}",
    )

    # 6. Audit this file itself under EXACT_CERT
    self_path = Path(__file__).resolve()
    r_self = audit_python_file(self_path, exact_cert=True)
    record(
        "self_audit_exact_cert",
        r_self["passed"],
        f"violations={len(r_self['violations'])}",
    )

    all_passed = all(c["passed"] for c in checks)
    return {"all_passed": all_passed, "checks": checks}


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Zero-Trust Gate A AST & Subprocess Auditor for Hilbert12."
    )
    parser.add_argument(
        "targets",
        nargs="*",
        help="Python files or directories to scan with AST rules.",
    )
    parser.add_argument(
        "--mode",
        choices=("STANDARD", "EXACT_CERT"),
        default="STANDARD",
        help="Audit strictness mode (`EXACT_CERT` forbids float literals, float(), mpmath, math floats).",
    )
    parser.add_argument(
        "--exact-cert",
        action="store_true",
        help="Shortcut for `--mode EXACT_CERT`.",
    )
    parser.add_argument(
        "--exclude",
        action="append",
        default=[],
        help="File or directory basename to exclude from directory walk (repeatable).",
    )
    parser.add_argument(
        "--run",
        action="append",
        default=[],
        help="Script path (and optional args) to independently re-run under `python -B -O -X utf8` (repeatable).",
    )
    parser.add_argument(
        "--cwd",
        default=".",
        help="Working directory for `--run` subprocesses (default: current directory).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=600,
        help="Per-subprocess timeout in seconds (default: 600).",
    )
    parser.add_argument(
        "--out",
        default="gate_a_audit_report.json",
        help="Output JSON report path (default: gate_a_audit_report.json).",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in detector unit tests and self-audit.",
    )
    args = parser.parse_args()

    exact_cert = args.exact_cert or (args.mode == "EXACT_CERT")
    mode_label = "EXACT_CERT" if exact_cert else "STANDARD"

    if not args.targets and not args.run and not args.self_test:
        parser.error("Provide at least one target path, `--run <script>`, or `--self-test`.")

    self_test_result = None
    if args.self_test:
        self_test_result = run_self_test()

    files = collect_python_files(args.targets, set(args.exclude)) if args.targets else []
    file_reports: list[dict[str, Any]] = []
    total_counts = {
        "files_scanned": len(files),
        "syntax_error": 0,
        "bare_assert": 0,
        "silent_skip": 0,
        "float_literal": 0,
        "float_call": 0,
        "mpmath_usage": 0,
        "math_float_usage": 0,
        "total_violations": 0,
        "total_warnings": 0,
    }

    for fpath in files:
        frep = audit_python_file(fpath, exact_cert=exact_cert)
        file_reports.append(frep)
        for k, v in frep["counts"].items():
            total_counts[k] += v
        total_counts["total_violations"] += len(frep["violations"])
        total_counts["total_warnings"] += len(frep["warnings"])

    cwd_path = Path(args.cwd).resolve()
    run_reports: list[dict[str, Any]] = []
    for spec in args.run:
        argv_tail = parse_run_spec(spec)
        rrep = run_under_strict_python(argv_tail, cwd=cwd_path, timeout_sec=args.timeout)
        run_reports.append(rrep)

    ast_passed = all(fr["passed"] for fr in file_reports)
    runs_passed = all(rr["passed"] for rr in run_reports)
    self_passed = True if self_test_result is None else bool(self_test_result["all_passed"])
    gate_a_passed = ast_passed and runs_passed and self_passed

    report = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_executable": sys.executable,
        "python_version": sys.version,
        "python_flags": {
            "dont_write_bytecode": sys.dont_write_bytecode,
            "optimize": sys.flags.optimize,
            "utf8_mode": sys.flags.utf8_mode,
        },
        "mode": mode_label,
        "gate_a_passed": gate_a_passed,
        "summary_counts": total_counts,
        "self_test": self_test_result,
        "file_reports": file_reports,
        "subprocess_runs": run_reports,
    }

    out_path = Path(args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Print concise summary to stdout
    summary_line = {
        "gate_a_passed": gate_a_passed,
        "mode": mode_label,
        "files_scanned": total_counts["files_scanned"],
        "total_violations": total_counts["total_violations"],
        "subprocess_runs": len(run_reports),
        "subprocess_all_passed": runs_passed,
        "self_test_passed": self_passed if self_test_result is not None else None,
        "report_path": str(out_path),
    }
    print(json.dumps(summary_line, indent=2, ensure_ascii=False))
    return 0 if gate_a_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
