# Round 2 — Adversarial Mathematical Faithfulness Audit

**Result: All five Section IX specifications pass under the stated conditional-interface architecture. CD-1 is resolved.**

I reviewed the embedded TeX, Lean definitions and proofs, audit bindings, and clean-room JSON report independently of the Round 1 verdict.

## 1. CD-1 resolution

### `BalancedSheetShifts` — PASS

Both shift hypotheses and all four resulting shift identities are correctly restricted to `Reg`.

The strengthened per-sheet hypothesis supplies
\[
Z,\quad Z+\tau,\quad Z+\sigma\in\mathrm{Reg},
\qquad p(XZ)p(YZ)G_0(Z)\ne0.
\]

These are precisely the conditions needed for the commuting-shift argument. The proof legitimately cancels the nonzero product to obtain
\[
b_{j-\lambda}=b_j,
\qquad
b_j=\frac{\xi_{j+1}\gamma_j}{c_1\xi_j}.
\]

The single-cycle argument then establishes a sheet-independent multiplier. No shift identity is invoked at an unguarded source point.

### Third `SheetCorrectionWitnesses` witness — PASS

Direct evaluation confirms:

| Check | Result |
|---|---|
| Sheet modulus | \(K=3\) |
| Translation unit | \(\lambda=2\) |
| Nonconstant weights used in construction | \((1,1,-1)\) |
| Regular point on every sheet | \((1,1,j)\) |
| Both required translated points regular | Yes |
| \(Z_0=(0,0,0)\notin\mathrm{Reg}\) | Yes |
| \(p(X(Z_0))\) | \(0\) |
| \(G_0(Z_0+\tau)\) | \(1\ne0\) |

The witness explicitly invokes `balanced_sheet_shifts`. It reproduces the contradiction that the previous unrestricted formulation would have imposed, while satisfying the revised hypotheses.

### `AmplitudeShiftLaws` — PASS

The invariant-locus hypothesis supplies every translated and complementary argument used in the proof. All seven conclusions are restricted to `Reg`.

Although an empty `Reg` is permitted, the hypotheses admit genuinely nonempty, nonconstant models. For example, take
\[
\mathcal X=\mathbb Z^2,\quad
\sigma=(0,2),\quad\tau=(2,0),\quad U=0,
\]
with coordinate projections, \(\beta=1\), and `Reg` consisting of pairs of odd integers. Set
\[
G(m,n)=mn\quad\text{on Reg},\qquad
p(t)=\frac{t+2}{t}\quad(t\ne0),\qquad p(0)=0.
\]
Set \(G=1\) outside `Reg`.

Both shift equations hold on this invariant locus, and the resulting amplitudes are nonconstant. Moreover, \(G(\tau)=1\ne0\).

For the intended complex cylinder, an invariant locus can likewise be obtained by excluding the relevant divisors and their translates and reflections. These exclusions are countable on each sheet.

**CD-1 is completely resolved at the conditional-interface level.**

## 2. Per-specification verification

| Specification | Result | Verification |
|---|---|---|
| `Spec_IX_1_PrimitiveCylinder` | **PASS** | Goursat graph, period coefficients, determinant, norm, imaginary-part inequalities, projection increments, nontorsion, kernel and both quotient bijections agree with TeX. |
| `Spec_IX_2_MatchedProducts` | **PASS** | Ordered coordinates, matched moves, theta phases, compatible displacement, joint punctured limits, signed products, conversion multipliers and valuation conclusions agree. |
| `Spec_IX_3_SheetCorrection` | **PASS** | Sheet recurrence, normalized weights, commuting translations, reciprocal laws, Type II multiplier and signed local-order calculation are correct. All three witnesses succeed. |
| `Spec_IX_4_OddSectionAndIncrements` | **PASS** | Seven amplitude identities, determinant identities, odd Fourier recurrence, one-dimensional factorization, lift invariance, increments and contour cancellation are correct. |
| `Spec_IX_5_ResidueTraceBridge` | **PASS** | Horizontal and vertical sample exponents, residue normalization, contour cancellation, valuation bound and Stage 1 interface are correct under the supplied analytic hypotheses. |

### Sign and exponent cross-check

I independently checked the principal error-sensitive expressions.

- **Period matrix**
  \[
  E=-A-d_0,\qquad B=g_1+d_0E-cf_0,\qquad d_0g_1-bc=1.
  \]

- **Projection increments**
  \[
  (X(\sigma),Y(\tau),X(\tau),Y(\sigma))=(0,0,w,-w).
  \]

- **Theta translation and modular phases**
  \[
  -ny-\frac{n(n-1)}2S,\qquad
  \frac{(1-a)y+cay^2}{2}.
  \]

- **Compatible displacement**
  \[
  \kappa_h=(-1)^n
  \mathrm{ee}\!\left(\frac{(1-d_0)h+c(d_0-2)h^2}{2}\right).
  \]

- **Matched conversion** correctly uses \(\kappa_h\mathrm{ee}(-n_1h)\), the shifted-to-unshifted zero-factor quotient, and reciprocal factors for inverse moves.

- **Type II multiplier**
  \[
  (\kappa_h\kappa_{-h})^{-1}
  =\mathrm{ee}\bigl(c(2-d_0)h^2\bigr).
  \]

- **Amplitude translations**
  \[
  A(Z)=B(Z-\sigma),\quad
  A'(Z)=B(Z-\tau)=A(Z+\delta),\quad
  B'(Z)=B(Z-\delta').
  \]

- **Odd Fourier recurrence**
  \[
  c_{n+4}=\mathrm{ee}((n+2)S)c_n,\qquad c_{-n}=-c_n.
  \]
  The basis exponent \((n^2-1)/8\) and the negative sign on residue class three are correct.

- **Corrected increments**
  \[
  \begin{aligned}
  K\Delta_\delta C_-&=E-1-g_1-c(S-T),\\
  K\Delta_{\delta'}C_+&=-1-E-g_1+c(S+T).
  \end{aligned}
  \]
  Their sum is exactly \(-2(1+g_1-cT)\) after multiplication by \(K\).

- **Sample and residue signs** correctly use \(a^{\nu_H}\), \((-a)^{\nu_V}\), respectively, with positive contributions weighted by \((1-a)^{-1}\) and \((1+a)^{-1}\). The horizontal winding difference has the correct orientation.

## 3. Anti-vacuity and witnesses

| Witness | Independent check |
|---|---|
| Primitive cylinder | Genuine cubic example with \(K=17\), \(8\cdot15\equiv1\pmod{17}\), determinant one and strict imaginary-part inequalities. |
| Matched products | Unordered pair \((\sigma,-\tau)\), nontrivial \(\kappa_{1/3}=\mathrm{ee}(1/3)\), conversion multiplier \(a^{-1}\ne1\), and a genuine valuation above \(3\). |
| Sheet correction | Nonconstant three-sheet weights, nontrivial cubic torsion multiplier, and the occupied-point witness verified above. |
| Odd section | Gaussian period-matrix example satisfies the specified algebraic relations and has a nonzero normalized Fourier basis. |
| Residue trace | Nonzero horizontal and vertical contributions, nonzero residue function and genuine characteristic-three convolution. |

In particular, the residue witness gives
\[
H=\frac{3\cdot4}{1-4}=-4,\qquad
V=\frac{20}{1+4}=4.
\]
The vertical sample is independently consistent with
\[
(-4)^1(-5)=20.
\]
Thus cancellation occurs between two nonzero contributions.

The supplied `IsValUnit` definition technically also accepts zero because Lean totalizes inversion. This causes no defect here. The relevant roots of unity, cylinder generator and conversion multipliers are all independently established to be nonzero.

## 4. Analytic isolation and Stage 1 bridge

**PASS, within the declared conditional scope.**

`ThetaGammaSystem` isolates theta transformation, simple-zero, punctured shift and ordered-endpoint inputs. The general matched joint-germ conclusion is derived through the move argument.

`CylinderContourInput` explicitly supplies the analytic sample formulas, integral evaluations, integrated two-variable relation and Cauchy residue evaluations.

The integrated two-variable hypothesis deserves particular scrutiny. After substituting the six integral evaluations and simplifying the increment sum, it becomes equivalent to the final contour cancellation. This is the paper's genuine pre-cancellation integrated identity. I accept it as an explicit analytic premise under the stated architecture. Its analytic derivation remains outside this formalization.

The Stage 1 bridge is substantive and correctly wired:

| Declaration | Derivation |
|---|---|
| `a_residue` | \(a\equiv1\) in the residue field |
| `neg_a_zpow_mem` | Integrality of every signed power of \(-a\) |
| `B_u_bound` | Derived from `vert_sample` and `jointGerm_bound` |
| `final_contour` | Algebraic cancellation of the supplied integral identities |
| `indexed_trace` | Derived using both normalized residue evaluations |
| `toScaledTraceData` | Assigns the derived `B_u_bound` and `indexed_trace` |
| `scaled_trace_conclusion` | Invokes `scaled_trace_convolution` |
| `module_a_support` | Invokes `primary_support` |

Neither the final scaled convolution conclusion nor the primary-support conclusion is assumed in `CylinderContourInput`.

## 5. Audit bindings and clean-room verification

All five Section IX audit declarations bind directly to their corresponding specifications and proved theorems.

The supplied JSON report is internally consistent.

| Check | Result |
|---|---:|
| Audited declarations | **48/48** |
| Section IX declarations | **5/5** |
| Disallowed axioms | **0** |
| Banned hits | **0** |
| Warnings | **0** |
| Frozen mismatches | **0** |
| Build return code | **0** |
| Mechanical checks | **PASS** |

Every reported dependency set lies within
\[
\{\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}\}.
\]

No custom `axiom`, `sorry`, or `admit` appears in the supplied implementation.

This verification uses the embedded clean-room report. I did not independently rerun Lean or recompute the source hashes.

## CRITICAL DEFECTS (blocking)

**NONE**

## MINOR OBSERVATIONS (non-blocking)

1. `ThetaGammaSystem` remains an analytic interface. Its realization by the paper's infinite products is outside the supplied Lean proofs.
2. Type I wrap signs, elliptic divisor degree, contour construction, and analytic residue evaluations remain external inputs or unformalized analytic steps.
3. `AmplitudeShiftLaws` permits an empty regular locus, although meaningful nonempty invariant models exist.
4. The Gaussian period-matrix and rational residue-trace witnesses establish non-vacuity of their respective algebraic interfaces. They do not constitute a single geometric realization of the paper's cubic cylinder.
5. `DLaw` and `JLaw` use globally defined functions. At polar points, intended realizations require translation-compatible extensions, such as Laurent constant terms.
6. The vertical winding weights are supplied abstractly. Their geometric identification with \(I(W+\delta')-I(W)\) remains an analytic responsibility.

These boundaries are compatible with the declared zero-custom-axiom conditional architecture.

## FINAL VERDICT

VERDICT: PASS