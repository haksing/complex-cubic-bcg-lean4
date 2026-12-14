**English** | [한국어](README.ko.md)

# Complex Cubic Elliptic Gamma Reciprocity — Research Data & Formal Verification Pipeline

This repository contains a mathematical manuscript, Lean 4 formalizations, independent `PARI/GP` and exact Python verifications, and the verification pipeline used to produce and audit them on the complex cubic Bergeron–Charollois–García (BCG) elliptic gamma conjecture.

This collection includes results at different stages of verification. The algebraic and structural core of the argument (§§2.3–7.1) and supporting obstructions are formalized in Lean 4 (`48/48` specifications, zero custom axioms), while analytic infinite-product / contour evaluations and classical global number-theory theorems not yet present in Mathlib are isolated as explicit typed interfaces with concrete non-vacuity witnesses. Unformalized parts of the manuscript—including complex-analytic convergence bounds and the full assembly of the absolute Kummer reciprocity law (§7.2)—have not undergone independent human peer review and could contain errors.

**In our view, this manuscript is best understood as a form of raw research data rather than a polished academic paper.** We defer to the mathematics community completely on matters of credit, precedence, and concurrent work. In particular, this repository concerns specifically the complex cubic BCG elliptic gamma conjecture for the explicit physical normalization in equation `(2.2)` and makes no claim regarding general number fields.

## Navigating the repository

- [`CONTENTS.md`](CONTENTS.md) — structured index mapping manuscript sections and theorems to Lean 4 specifications, `PARI/GP` certificates, and exact Python checks.
- [`preprints/complex-cubic-bcg/`](preprints/complex-cubic-bcg/) — 131-page LaTeX source, bibliography, compiled `main.pdf`, and build instructions.
- [`lean/Hilbert12/`](lean/Hilbert12/) — Lean `v4.36.0` + Mathlib `v4.36.0` package (`21` files, `14,716` lines, `48/48` kernel-verified declarations, `0` `sorry`, `0` custom axioms), [`formalization.yaml`](lean/Hilbert12/formalization.yaml), and clean-room audit logs.
- [`computations/`](computations/) — standalone zero-float Python verifier (`verify_paper_calculations.py`, `512` exact checks) and native `PARI/GP 2.19.1` scripts and transcripts (`12/12` certifications).
- [`pipeline/`](pipeline/) — the research and verification workflow used to separate exploration from promotion, enforce counterexample-verified dead ends, and audit outputs.
- [`history.md`](history.md) — chronological log of verification milestones.

## Verification status

| Layer | Scope | Recorded status |
|---|---|---|
| Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) | 48 specifications across §§2.3–7.1, obstructions, and elimination certificates (`21` files, `14,716` lines) | `48/48` passed, `0` warnings, `0` custom axioms, all `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` |
| Exact Python (`verify_paper_calculations.py`) | Integer/rational identities, finite searches, incidence graphs, Hensel lifts (§§1–11; standard library only, `0` floats) | `512/512` checks passed, `8/8` mutation controls caught |
| Native `PARI/GP 2.19.1` | 9 relative extension presentations (`bnfcertify=1`, `rnfisabelian=1`, conductors, discriminants) and 3 dyadic narrow ray groups | `12/12` passed |
| Manuscript-only analytic & global steps | Elliptic gamma infinite-product bounds, Cauchy contour integration, classical global CFT / Chebotarev / BCG Thm 3.2 inputs, and §7.2 assembly | Unformalized; isolated as explicit zero-axiom interfaces in Lean 4 |

## Verification pipeline

Rather than trusting single-pass model outputs, exploration and registration are strictly separated: exploratory workers write only to temporary scratch folders (`attempts/`) and have no write access to repository state. An independent verifier is the sole writer to `verified/`, `data/`, `lean/`, `dead_ends/`, `TRAPS.md`, and `evidence/`. Crucially, **failed approaches are also verified before registration**—an approach enters `dead_ends/` only with a checked counterexample and a working positive control—so later exploration rounds start by reading `verified/ + dead_ends/ + TRAPS.md` while unverified numerical clues (`evidence/`) stay excluded from proof inputs.

![Verification pipeline architecture](pipeline/architecture.svg)

See [`pipeline/README.md`](pipeline/README.md), [`pipeline/dead_ends.md`](pipeline/dead_ends.md) (`25` verified dead ends), and [`pipeline/traps.md`](pipeline/traps.md) for details.

## Reproducing the checks

### 1. Lean 4 kernel build & audit (Lean `v4.36.0`)

```bash
cd lean/Hilbert12
lake exe cache get
lake build
lake env lean Hilbert12/Audit.lean
```

Or run the standalone audit script (checks SHA-256 digests, `≤ 100` chars/line, `0` banned tokens, clean build, and `48/48` `#print axioms`):

```bash
python -B -O -X utf8 pipeline/tools/lean_clean_audit.py \
  --lean-dir lean/Hilbert12 \
  --clean \
  --check-hashes lean/Hilbert12/audits/lean48_clean_report.json
```

### 2. Exact Python verification & AST audit

```bash
python -B -O -X utf8 computations/verify_paper_calculations.py
python -B -O -X utf8 pipeline/tools/gate_a_audit.py \
  --exact-cert \
  --run computations/verify_paper_calculations.py \
  computations/verify_paper_calculations.py
```

### 3. Native `PARI/GP` certifications

```bash
cd computations/pari_gp
gp -q < certify_p8_pari.gp
gp -q < certify_p8d_deg18_and_4O.gp
gp -q < certify_p19.gp
```

## License

- Lean 4 code and verification scripts (`lean/`, `computations/`, `pipeline/tools/`): Apache License 2.0.
- Manuscript and documentation (`preprints/`, `*.md`, `pipeline/*.svg`): Creative Commons Attribution 4.0 International (CC BY 4.0).

See [`LICENSE`](LICENSE).
