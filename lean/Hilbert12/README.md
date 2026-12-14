# Hilbert12 — Lean 4 Formalization Package (`48/48`)

This package targets Lean `v4.36.0` and Mathlib `v4.36.0` (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

It contains **48 kernel-verified specifications** across **21 `.lean` files (`14,716` lines)** with zero `sorry`, zero custom `axiom`s, zero banned escape hatches, zero warnings, and zero errors. Every declaration in `Hilbert12/Audit.lean` satisfies `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (`audit_VII7` uses only `{propext, Quot.sound}`).

## Package overview

- **Sections I–VII (`Spec.lean` + 7 proof files, `31` declarations, `5,750` lines):** non-cyclotomic exclusions, simultaneous smoothing and Kummer phases, $B_{3,3}$ Bernoulli and Felder–Varchenko modularity, Kronecker rigidity, structural obstructions, algebraic elimination certificates (`-931`, `-243`, `-23`), and general algebraic machinery (`audit_I1`–`audit_VII7`).
- **Section VIII (`CoreSpec.lean` + 5 proof files, `12` declarations, `3,604` lines):** core proof chain of §§4–7.1 and conditional Master Theorem 1.1 (`audit_VIII_A1`–`audit_VIII_E2`), with a concrete nonconstant real quadratic unit witness ($3 + 2\sqrt{2}$ at $q = 3$).
- **Section IX (`CylinderSpec.lean`, `CylinderGeometry.lean`, `TraceSpec.lean`, `ResidueTraceAlgebra.lean`, `5` declarations, `5,053` lines):** §§2.3–3.2 primitive cylinder geometry, matched products, sheet correction on regular loci, odd-section Fourier uniqueness and contour-increment cancellation, and the direct bridge constructing `Hilbert12.ScaledTraceData` and invoking `CoreConvSupport` (`audit_IX_1`–`audit_IX_5`).
- **Integration (`3` files, `309` lines):** `Hilbert12.lean` (`12` lines), `Hilbert12/Proofs.lean` (`23` lines), and `Hilbert12/Audit.lean` (`274` lines).

See [`formalization.yaml`](formalization.yaml) for the machine-readable section map and [`audits/`](audits/) for the recorded clean-room build JSON (`lean48_clean_report.json`), full `#print axioms` transcript (`lean48_axioms_transcript.txt`), and Round 2 semantic faithfulness audit (`semantic_audit_section_ix.md`).

## Interface boundary (zero custom axioms)

External analytic facts and classical global number-theory theorems not yet present in Mathlib `v4.36.0` are isolated as explicit typed `structure` interfaces rather than `axiom` declarations, each paired with Lean-proved concrete non-vacuity witnesses:

1. **Analytic interfaces:** `ThetaGammaSystem` (`CylinderSpec.lean`), `CylinderContourInput` (`TraceSpec.lean`), `ScaledTraceData` and `ResidueTraceSystem` (`CoreSpec.lean`) isolate infinite-product theta/gamma functional equations, meromorphic Cauchy contour integration, and occupied-point velocity/residue evaluations.
2. **Classical number-theory interface:** `ClassicalArithmeticSystem` (`CoreSpec.lean`) isolates narrow ray class field existence, Chebotarev density realization, Kummer-disjoint fresh-prime existence (Lemma 6.3), and BCG Theorem 3.2 + $L'(0,\chi) \neq 0$.

## Building and auditing locally

From `lean/Hilbert12/`:

```bash
lake exe cache get
lake build
lake env lean Hilbert12/Audit.lean
```

Or run the standalone verification script from the repository root:

```bash
python -B -O -X utf8 pipeline/tools/lean_clean_audit.py \
  --lean-dir lean/Hilbert12 \
  --clean \
  --check-hashes lean/Hilbert12/audits/lean48_clean_report.json
```

Acceptance criteria: exit code `0`, `0` warnings, `0` errors, `0` lines over `100` characters, `0` banned tokens, `0` hash mismatches, and `48` `#print axioms` entries strictly inside `{propext, Classical.choice, Quot.sound}`.
