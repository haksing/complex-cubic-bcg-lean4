# Recurring Traps & Guardrails

Concise one-line rules distilled from recurring pitfalls caught during independent verification. Exploratory workers read this list before each round to prevent repeating known mistakes.

1. **Literature scope:** Never search arXiv alone; check author homepages and public code repositories for companion preprints and errata.
2. **Primary source verification:** Never cite a paper from metadata or summaries before downloading the PDF and verifying its title, authors, and definitions on the source pages.
3. **Zero floats in exact certificates:** Never use binary64 `float` or uncertified `mpmath` in exact arithmetic verifiers; use exact integers/rationals or certified interval arithmetic with analytical tail bounds and outward rounding.
4. **Tail-bound sanity checks:** Every series or product truncation bound must have an independent small-cutoff and boundary-term test (catching omitted boundary strips and sign flips).
5. **No silent test bypasses:** Forbid bare `assert` statements (all checks must still execute under `python -B -O`) and forbid silent `except: pass` or `except: continue` blocks.
6. **Number-field certification:** For cubic and higher-degree rings of integers, units, and ray class fields, certify via `PARI/GP` (`bnfcertify = 1`, `rnfisabelian = 1` before `rnfconductor`) rather than stopping at polynomial factoring.
7. **Lean 4 kernel hygiene:** Enforce zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `decide_cbv`, `partial`, `opaque`, `extern`, `realize_const`, `trustCompiler`, zero warnings, `≤ 100` chars/line, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`, and frozen SHA-256 baseline specs.
8. **Write-permission isolation:** Only the independent verifier may promote artifacts into `verified/`, `data/`, `lean/`, `dead_ends/`, `evidence/`, or `TRAPS.md`.
9. **Separation of proof and evidence:** Never mix conditional results with unconditional theorems, or unverified numerical evidence with certified proofs, even within the same sentence.
10. **PDF extraction pitfalls:** Automated PDF text extractors drop fraction bars after leading minus signs and drop overlines; verify alleged print typos visually from rendered pages or LaTeX source.
11. **Cocycle winding domains:** Coplanar vanishing holds only on the common domain; analytic continuation across edges winding around zero introduces an explicit phase factor.
12. **Phase rigidity & orientation:** Fix Artin shifts, reciprocal branches, and radical orientations independently before testing, then certify the residual torsion kernel and absolute anchors before claiming global reciprocity.
13. **Trace & candidate normalizations:** Test proposed balanced-lift trace identities on non-opposite zero-residue lifts and verify algebraic candidate normalizations and maximal-order discriminants by exact quotient-ring checks.
14. **Clean-room builds & doc sync:** Delete pre-existing project `.olean` files before final Lean warning checks, and cross-check every summary statement line-by-line against the literal Lean specifications.
15. **Regular loci for meromorphic shift equations:** Restrict pointwise shift identities of meromorphic functions on the cylinder to an explicit regular locus (`Reg`) excluding zeros/poles, and verify non-vacuity with a concrete occupied-point witness (caught in Section IX Round 1 semantic audit).
