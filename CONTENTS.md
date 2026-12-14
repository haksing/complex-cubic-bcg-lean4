# Contents

This catalogue indexes the working manuscript, Lean 4 specifications, exact computations, and verified obstructions in this repository.

## 1. Manuscript

- **Title:** *Reciprocity, global unitness, and abelian generation for complex cubic elliptic gamma values*
- **Files:** [`preprints/complex-cubic-bcg/main.pdf`](preprints/complex-cubic-bcg/main.pdf) (`131` pages), [`preprints/complex-cubic-bcg/main.tex`](preprints/complex-cubic-bcg/main.tex), [`preprints/complex-cubic-bcg/sections/`](preprints/complex-cubic-bcg/sections/)
- **Scope:** Complex cubic number fields $k$ of signature $(1,1)$, proper nonzero integral ideals $\mathfrak{f} \subsetneq \mathcal{O}$, and admissible degree-one smoothing primes $\mathfrak{s}$ ($\operatorname{N}\mathfrak{s} = p \nmid 6\operatorname{N}\mathfrak{f}$) for the explicit physical normalization $F_{\mathfrak{f},\mathfrak{s}}(g) = J_{\mathfrak{s}^{-1}L_g}(-1;\mathscr{P})/J_{L_g}(-1;\mathscr{P})^p$.

## 2. Section-by-section verification map

| Manuscript section | Topic | Lean 4 coverage (`48/48`) | External / manuscript scope |
|---|---|---|---|
| §1 | Introduction & Main Theorem 1.1 | `audit_VIII_E2_MasterTheorem1_1` (conditional assembly of `(E)`, `(F)`, `(U)`, `(AR)`, `(G)` + non-vacuous witness) | Normalization scope (Remark 1.2); §7.2 `(K)` assembly in text |
| §2.1–§2.2 | Setup, generating paths, $B_{3,3}$ / FV modularity | `audit_III1`–`audit_III4` (`Bernoulli.lean`) | Complex-analytic elliptic gamma definitions |
| §2.3–§2.4 | Primitive cylinder (Prop. 2.3) & matched products (Prop. 2.4) | `audit_IX_1_PrimitiveCylinder`, `audit_IX_2_MatchedProducts` (`CylinderSpec.lean`, `CylinderGeometry.lean`) | Infinite-product theta/gamma laws isolated in `ThetaGammaSystem` |
| §3.1–§3.2 | Sheet correction (Lem. 3.1) & indexed finite-sheet residue trace (Thm. 3.2) | `audit_IX_3_SheetCorrection`, `audit_IX_4_OddSectionAndIncrements`, `audit_IX_5_ResidueTraceBridge` (`TraceSpec.lean`, `ResidueTraceAlgebra.lean`) | Meromorphic Cauchy contour evaluation isolated in `CylinderContourInput` |
| §4 | Scaled full-group convolution (Prop. 4.1) & arbitrary-depth cyclic-primary support (Thm. 4.2) | `audit_VIII_A1_PrimarySupport`, `audit_VIII_A2_ReciprocalConstancy`, `audit_VIII_A3_ScaledTraceConvolution` (`CoreConvSupport.lean`) | Complete in Lean 4 |
| §5.1–§5.4 | Uniform dyadic extremal descent (Prop. 5.1), $k_2$-removal & local translation `(LT)` (Thm. 5.2), Gauss algebraicity & `(F)`, `(U)` (Thm. 5.4) | `audit_VIII_B1`–`audit_VIII_B3` (`CoreExtremalDescent.lean`), `audit_VIII_C1`–`audit_VIII_C2` (`CoreGaussAlgebraicity.lean`) | Complete in Lean 4 given scaled trace input |
| §6.1–§6.4 | Index-2 density Artin reciprocity `(AR)` (Thm. 6.1), global unitness incl. ramified primes (Thm. 6.2 & Lem. 6.3), effective conductor descent (Thm. 6.4) | `audit_VIII_D1_ArtinReciprocity`, `audit_VIII_D2_GlobalUnitness` (`CoreReciprocityUnit.lean`), `audit_IV1`–`audit_IV3` (`KroneckerRigidity.lean`), `audit_VII4` | Narrow ray class field existence, Chebotarev density, and Lemma 6.3 Kummer prime existence isolated in `ClassicalArithmeticSystem` |
| §7.1 | Abelian tower generation `(G)` (Thm. 7.1) | `audit_VIII_E1_AbelianTowerGeneration` (`CoreMasterTheorem.lean`) | BCG Thm 3.2 and $L'(0,\chi) \neq 0$ isolated in `ClassicalArithmeticSystem` |
| §7.2 | Absolute Kummer reciprocity `(K)` (Thm. 7.2) | Supporting algebra: `audit_II1`–`audit_II5` (`Smoothing.lean`), `audit_VII2`, `audit_VII3`, `audit_VII6`, `audit_VII7` (`GeneralPhase7.lean`) | Full §7.2 assembly in manuscript text |
| §8–§10 | Explicit arithmetic models (`-283`, `-1371`, `-3267`, `-108`, `-588`), conductor-$4\mathcal{O}$ phase laws, degree-18 maximal-order certificates | `audit_I1`–`audit_I5` (`NonCyclotomic.lean`), `audit_VI1`–`audit_VI3` (`EliminationCerts.lean`) | Verified by `PARI/GP` (`12/12`) and `verify_paper_calculations.py` (`512` exact checks); complex enclosures separate |
| §11 | Seven canonical structural obstructions with positive controls | `audit_V1`–`audit_V4` (`GateBObstructions.lean`), `audit_VII1`, `audit_VII5`, plus `C₂ × C₂` sharpness witness in `audit_VIII_D1` | Full 25-entry dead-end log in [`pipeline/dead_ends.md`](pipeline/dead_ends.md) |

## 3. Lean 4 specification index (`48/48`)

Machine-readable manifest: [`lean/Hilbert12/formalization.yaml`](lean/Hilbert12/formalization.yaml)  
Full clean-room audit JSON and `#print axioms` transcript: [`lean/Hilbert12/audits/lean48_clean_report.json`](lean/Hilbert12/audits/lean48_clean_report.json), [`lean/Hilbert12/audits/lean48_axioms_transcript.txt`](lean/Hilbert12/audits/lean48_axioms_transcript.txt)  
Adversarial semantic audit of Section IX: [`lean/Hilbert12/audits/semantic_audit_section_ix.md`](lean/Hilbert12/audits/semantic_audit_section_ix.md)

## 4. Independent computations

- **Exact Python (`512` checks, `0` floats):** [`computations/verify_paper_calculations.py`](computations/verify_paper_calculations.py)
- **Native `PARI/GP 2.19.1` (`12/12` certifications):** [`computations/pari_gp/`](computations/pari_gp/)
  - `certify_p8_pari.gp` — $T_B, F_0$ (`-283`), $F_4, F_R$ (`-1371`), $F_{11}$ (`-3267`)
  - `certify_p19.gp` — $P_{19}$ (`-3267`, norm-19 quartic)
  - `certify_p8d_deg18_and_4O.gp` — $\Phi_9$ (`-108`), $f_{\mathrm{pub}}, g_{\mathrm{pub}}$ (`-588`, `#nfisisom = 18`), and $2\mathcal{O}, 4\mathcal{O}$ narrow ray groups at `-283`, `-1371`, `-3267`
