# Verification Pipeline

![Verification pipeline architecture](architecture.svg)

## Core design rules

1. **Strict write isolation (`attempts/` vs. repository state):**
   Exploratory search, proof drafting, and numerical prototyping happen exclusively in temporary `attempts/` folders. Exploratory workers have no write access to `verified/`, `data/`, `lean/`, `dead_ends/`, `TRAPS.md`, or `evidence/`.
2. **Independent verification before promotion (`verified/` · `data/` · `lean/`):**
   An independent verifier is the sole writer to repository state. Promotion requires mechanical checks tailored to the claim type:
   - **Exact Python certificates (`tools/gate_a_audit.py`):** static AST scan enforcing zero bare `assert` statements, zero silent `except: pass` skips, and zero floating-point literals/calls (`float`, `complex`, `mpmath`), followed by re-execution under `python -B -O -X utf8` and negative-control mutation tests (`8/8` caught).
   - **Number-field certificates:** independent `PARI/GP` verification (`bnfcertify = 1`, `rnfisabelian = 1`, conductor and maximal-order discriminant matches).
   - **Lean 4 formalizations (`tools/lean_clean_audit.py`):** SHA-256 verification of frozen baseline files, `≤ 100` chars/line, zero occurrences of 12 banned escape-hatch tokens, clean-room rebuild with zero warnings/errors, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`, concrete non-vacuity witnesses for every interface structure, and an independent semantic faithfulness audit (which caught and resolved occupied-point defect `CD-1` in Section IX).
3. **Counterexample-verified dead ends (`dead_ends/`):**
   Failed approaches are **not** logged on intuition or failed runs. An approach is registered in [`dead_ends.md`](dead_ends.md) only after the verifier checks **both** an explicit counterexample (or rigorous exclusion bound) **and** a working positive control showing the test harness succeeds on valid inputs. This prevents premature abandonment while permanently blocking genuinely impossible routes (`25` verified dead ends).
4. **Recurring guardrails (`traps.md`):**
   Only recurring environmental, mathematical, or citation pitfalls caught by the verifier are distilled into concise one-line rules ([`traps.md`](traps.md)).
5. **Quarantine of unverified numerical evidence (`evidence/`):**
   High-precision numerical clues and heuristic searches are kept strictly separate from verified facts and excluded from the proof-input feedback loop, preventing approximate matches from being cited as proved theorems.
6. **Closed feedback loop:**
   Each new exploration round starts by reading `verified/ + dead_ends/ + TRAPS.md`—building directly on checked lemmas while never re-entering verified dead ends or repeating logged mistakes.

## Included verification tools

- [`tools/gate_a_audit.py`](tools/gate_a_audit.py) — static Python AST auditor (`0` bare asserts, `0` silent skips, `0` floats in `--exact-cert` mode) + `python -B -O -X utf8` re-runner.
- [`tools/lean_clean_audit.py`](tools/lean_clean_audit.py) — standalone local Lean 4 SHA-256, style, banned-token, clean-build, and `#print axioms` auditor.
