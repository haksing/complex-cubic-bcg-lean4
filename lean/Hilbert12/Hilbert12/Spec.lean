/-
FROZEN SPECIFICATION FILE (`Hilbert12.Spec`) — STRICTLY MATHLIB-ONLY.

Rules (`lean/README.md` & `TRAPS.md` #9):
- Imports ONLY `Mathlib` modules (never any `Hilbert12.*` proof files).
- Every theorem statement is paired with a concrete non-vacuity witness target.
- Strictly <= 100 characters per line and zero compiler/linter warnings.
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Norm.Defs

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Coprime.Basic
@[expose] public section

/-!
# Formal Specifications for Complex Cubic Hilbert 12 (`Hilbert12.Spec`)

Organized into five unconditional specification blocks:
1. **Non-Cyclotomic `k(√(-ε))` & Benchmark Cubic Arithmetic**
2. **Simultaneous-Smoothing Ideal Theorem (`V-004a`) & Kummer Phase Algebra**
3. **Triple Bernoulli `B_{3,3}`, Felder–Varchenko Modular Polynomial, & `SL₃(ℤ)` Cocycles**
4. **Two-Place & Single-Complex-Place Kronecker Rigidity (`V-008` & `persist_2` Thm 5.2)**
5. **Gate-B Obstruction Theorems (`C₂ × S₄` Commutator, `DE-005`, Toric Corank & `-931` Torsion)**
-/

namespace Hilbert12.Spec

open Polynomial
open scoped BigOperators Matrix NumberField

noncomputable section

/-! ## I. Non-Cyclotomic `k(√(-ε))` Exclusion & Benchmark Cubic Arithmetic -/

/-- Arithmetic hypothesis package for a complex cubic field `K` (`[K : ℚ] = 3`, non-normal over `ℚ`)
equipped with a norm-one element `u` (`N_{K/ℚ}(u) = 1`) that is not a square in `K`. -/
def CubicNonSquareUnitData (K : Type) [Field K] [NumberField K] (u : K) : Prop :=
  Module.finrank ℚ K = 3 ∧
  ¬ Normal ℚ K ∧
  Algebra.norm ℚ u = 1 ∧
  ¬ ∃ x : K, x ^ 2 = u

/-- Canonical benchmark polynomial `X^3 - X - 1` of discriminant `Δ = -23`. -/
def poly23 : Polynomial ℚ :=
  X ^ 3 - X - 1

/-- `Spec I.1`: Norm-based rational square-class obstruction (`-u ≠ d * y^2` for all `d ∈ ℚ, y ∈ K`)
underlying `k(√(-ε)) ⊄ k · ℚ^{ab}`. -/
def Spec_I1_SquareClassObstruction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (u : K),
    CubicNonSquareUnitData K u →
    ¬ ∃ (d : ℚ) (y : K), -u = algebraMap ℚ K d * y ^ 2

/-- `Spec I.2`: Universal abelian-over-`ℚ` compositum exclusion (`k(√(-u)) ⊄ k · A` for every
finite Galois extension `A / ℚ` with commutative Galois group `Gal(A/ℚ)`). -/
def Spec_I2_AbelianCompositumExclusion : Prop :=
  ∀ (K A L : Type) [Field K] [NumberField K] [Field A] [NumberField A]
    [IsGalois ℚ A] [Field L] [Algebra ℚ L],
    (∀ σ τ : A ≃ₐ[ℚ] A, σ * τ = τ * σ) →
    ∀ (iK : K →ₐ[ℚ] L) (iA : A →ₐ[ℚ] L) (u : K),
      CubicNonSquareUnitData K u →
      ¬ ∃ z : ↥(iK.fieldRange ⊔ iA.fieldRange), (z : L) ^ 2 = -(iK u)

/-- `Spec I.3`: Cyclotomic exclusion (`k(√(-u)) ⊄ k(ζ_m)` for every `m ≥ 1`). -/
def Spec_I3_CyclotomicFieldExclusion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (u : K),
    CubicNonSquareUnitData K u →
    ∀ (m : ℕ) [NeZero m],
      ¬ ∃ z : CyclotomicField m K,
        z ^ 2 = -(algebraMap K (CyclotomicField m K) u)

/-- `Spec I.4`: Concrete non-vacuity witness on `Δ = -23` (`K = ℚ[X]/(X^3 - X - 1)`, `u = ρ`),
proving irreducibility, `CubicNonSquareUnitData`, cyclotomic exclusion across all `m ≥ 1`,
and real-place negativity (`σ(-ρ) < 0`, so `K(√(-ρ))` has no real embedding above `σ`). -/
def Spec_I4_Delta23NonVacuityWitness : Prop :=
  ∃ hIrr : Fact (Irreducible poly23),
    letI := hIrr
    let K23 := AdjoinRoot poly23
    let ρ : K23 := AdjoinRoot.root poly23
    CubicNonSquareUnitData K23 ρ ∧
    (∀ (m : ℕ) [NeZero m],
      ¬ ∃ z : CyclotomicField m K23,
        z ^ 2 = -(algebraMap K23 (CyclotomicField m K23) ρ)) ∧
    (∃ σ : K23 →+* ℝ, 0 < σ ρ ∧ ¬ ∃ t : ℝ, t ^ 2 = σ (-ρ))

/-- `Δ = -931` radical comparator `14 * Y_*` (`persist_1` Thm 13.2 / `persist_3` §33.6). -/
def candY14 {K : Type} [Field K] (u l s : K) : K :=
  (-8 + 2 * u + u ^ 2) +
  (10 + 3 * u + 3 * u ^ 2) * l +
  (4 - 2 * u) * l ^ 2 +
  s * ((8 - u + 2 * u ^ 2) + (-4 + 4 * u - u ^ 2) * l)

/-- `Δ = -931` radical comparator component `14 * Z_*`. -/
def candZ14 {K : Type} [Field K] (u l s : K) : K :=
  (-2 - 2 * u - 2 * u ^ 2) +
  (-2 - u + u ^ 2) * l +
  (-2 + u) * l ^ 2 +
  s * ((20 - 4 * u + 4 * u ^ 2) +
    (-16 - 3 * u ^ 2) * l +
    (-18 + u - 3 * u ^ 2) * l ^ 2)

/-- Order-3 cyclotomic trace automorphism `C_λ(l) = 1 - l - l^2` on `l^3 + l^2 - 2*l - 1 = 0`. -/
def cycShift7 {K : Type} [Field K] (l : K) : K :=
  1 - l - l ^ 2

/-- Relative-trace cubic `T^3 + (2 + u) T^2 + (2 + 5u) T + (2 + 5u)` on `Δ = -931`. -/
def relTraceCubic931 {K : Type} [Field K] (u T : K) : K :=
  T ^ 3 + (2 + u) * T ^ 2 + (2 + 5 * u) * T + (2 + 5 * u)

/-- `Spec I.5`: Exact radical candidate algebra & non-vacuous `ℂ` witness on `Δ = -931`. -/
def Spec_I5_RadicalCandidate931 : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (u l s : K),
    u ^ 3 + u ^ 2 + 5 * u + 6 = 0 →
    l ^ 3 + l ^ 2 - 2 * l - 1 = 0 →
    s ^ 2 = 1 + u →
      cycShift7 (cycShift7 (cycShift7 l)) = l ∧
      candY14 u l s * candY14 u l (-s) = 196 ∧
      candZ14 u l s * candZ14 u l (-s) = 196 ∧
      candY14 u l s * (candZ14 u l s) ^ 2 = 196 * candY14 u (cycShift7 l) s ∧
      candZ14 u l s * candZ14 u (cycShift7 l) s *
        candZ14 u (cycShift7 (cycShift7 l)) s = -2744 ∧
      relTraceCubic931 u ((candY14 u l s + candY14 u l (-s)) / 14) = 0) ∧
  (∃ u l s : ℂ,
    u ^ 3 + u ^ 2 + 5 * u + 6 = 0 ∧
    l ^ 3 + l ^ 2 - 2 * l - 1 = 0 ∧
    s ^ 2 = 1 + u ∧
    0 < u.im ∧ 0 < s.re)

/-! ## II. Simultaneous-Smoothing Ideal Theorem (`V-004a`) & Kummer Phase Algebra -/

/-- Integral group ring `ℤ[G]` for an abelian ray class group `G`. -/
abbrev IntGroupRing (G : Type) [CommGroup G] :=
  MonoidAlgebra ℤ G

/-- Group-ring basis element `[g] ∈ ℤ[G]`. -/
def grElem {G : Type} [CommGroup G] (g : G) : IntGroupRing G :=
  MonoidAlgebra.single g 1

/-- Even-part annihilation ideal `⟨1 + [j]⟩ ⊂ ℤ[G]`. -/
def minusIdeal {G : Type} [CommGroup G] (j : G) : Ideal (IntGroupRing G) :=
  Ideal.span {1 + grElem j}

/-- Simultaneous smoothing ideal `⟨{1 + [j]} ∪ {p_i - [s_i]}⟩ ⊂ ℤ[G]`. -/
def smoothingRelations {G I : Type} [CommGroup G]
    (j : G) (p : I → ℕ) (s : I → G) : Ideal (IntGroupRing G) :=
  Ideal.span
    (insert (1 + grElem j)
      (Set.range fun i => (p i : IntGroupRing G) - grElem (s i)))

/-- Finite Frobenius presentation package for `R / I ≃+* ℤ/wℤ` (`V-004a`). -/
def HasFiniteFrobeniusData {G I : Type} [CommGroup G]
    (j : G) (p : I → ℕ) (s : I → G)
    (w : ℕ) (φ : IntGroupRing G →+* ZMod w) : Prop :=
  0 < w ∧
  φ (grElem j) = -1 ∧
  (∀ i, φ (grElem (s i)) = (p i : ZMod w)) ∧
  Function.Surjective s ∧
  (w : IntGroupRing G) ∈ smoothingRelations j p s

/-- Equal-norm Frobenius difference ideal `⟨{[s_i] - [s_k] | p_i = p_k}⟩ ⊂ ℤ[G]`. -/
def equalNormDiffIdeal {G I : Type} [CommGroup G]
    (s : I → G) (p : I → ℕ) : Ideal (IntGroupRing G) :=
  Ideal.span {x | ∃ i k, p i = p k ∧ x = grElem (s i) - grElem (s k)}

/-- Subgroup generated by equal-norm Frobenius ratios `s_i * s_k⁻¹` (`p_i = p_k`). -/
def equalNormSubgroup {G I : Type} [CommGroup G]
    (s : I → G) (p : I → ℕ) : Subgroup G :=
  Subgroup.closure {x | ∃ i k, p i = p k ∧ x = s i * (s k)⁻¹}

/-- Fresh-prime Bézout avoidance property removing `(N a₁, N a₂) = 1` from cross-smoothing. -/
def HasFreshAvoidance {R I : Type} [CommRing R] (D : I → R) (p : I → ℕ) : Prop :=
  ∀ (i : I) (S : Finset ℕ),
    ∃ (J : Finset I) (b : I → R),
      (∀ k ∈ J, p k ∉ S) ∧ ∑ k ∈ J, b k * D k = D i

/-- `Spec II.1`: Simultaneous-Smoothing Quotient Ring Isomorphism `ℤ[G]/I ≃+* ℤ/wℤ` (`V-004a`),
paired with an explicit norm-59 `C₂` Frobenius witness (`w = 2`). -/
def Spec_II1_SimultaneousSmoothingQuotient : Prop :=
  (∀ (G I : Type) [CommGroup G]
    (j : G) (p : I → ℕ) (s : I → G) (w : ℕ)
    (φ : IntGroupRing G →+* ZMod w),
    HasFiniteFrobeniusData j p s w φ →
    Nonempty ((IntGroupRing G ⧸ smoothingRelations j p s) ≃+* ZMod w)) ∧
  (∃ (j : Multiplicative (ZMod 2))
     (p : Fin 2 → ℕ)
     (s : Fin 2 → Multiplicative (ZMod 2))
     (φ : IntGroupRing (Multiplicative (ZMod 2)) →+* ZMod 2),
     p 0 = 59 ∧ p 1 = 59 ∧ s 0 ≠ s 1 ∧
     HasFiniteFrobeniusData j p s 2 φ)

/-- `Spec II.2`: Equal-norm Frobenius difference ideal presentation and quotient ring isomorphism
(`CAND-E5` algebraic layer), paired with a nontrivial `s 0 ≠ s 1` witness. -/
def Spec_II2_EqualNormDifferenceQuotient : Prop :=
  (∀ (G I : Type) [CommGroup G] (j : G) (s : I → G) (p : I → ℕ),
    equalNormDiffIdeal s p =
      Ideal.span {x | ∃ d ∈ equalNormSubgroup s p, x = grElem d - 1} ∧
    Nonempty
      ((IntGroupRing G ⧸ (minusIdeal j ⊔ equalNormDiffIdeal s p)) ≃+*
        (IntGroupRing (G ⧸ equalNormSubgroup s p) ⧸
          minusIdeal (QuotientGroup.mk' (equalNormSubgroup s p) j)))) ∧
  (∃ (s : Fin 2 → Multiplicative (ZMod 2)) (p : Fin 2 → ℕ),
    p 0 = p 1 ∧ s 0 ≠ s 1 ∧
    equalNormSubgroup s p = ⊤)

/-- `Spec II.3`: Odd-tuple root-of-unity & Artin-equivariance rigidity (`V-004a` Part I.2–3):
any odd multiplicative tuple `X : G → A` (`X (j * g) = (X g)⁻¹`) annihilated by every smoothing
operator `p_i - T_{s_i}` under `HasFiniteFrobeniusData` takes values in `w`-th roots of unity and
is uniquely determined by `X 1` whenever an action on `μ_w` matches `s_i ↦ (· ^ p_i)`. -/
def Spec_II3_OddTupleRootOfUnityRigidity : Prop :=
  ∀ (G I A : Type) [CommGroup G] [CommGroup A]
    (j : G) (p : I → ℕ) (s : I → G) (w : ℕ)
    (φ : IntGroupRing G →+* ZMod w),
    HasFiniteFrobeniusData j p s w φ →
    ∀ X : G → A,
      (∀ g, X (j * g) = (X g)⁻¹) →
      (∀ i g, (X g) ^ (p i) = X (g * s i)) →
        (∀ g, (X g) ^ w = 1) ∧
        ∀ (ρ : G →* MulAut A),
          (∀ i (ζ : A), ζ ^ w = 1 → ρ (s i) ζ = ζ ^ (p i)) →
          ∀ g, X g = ρ g (X 1)

/-- `Spec II.4`: Same-rational-prime cross-smoothing exchange (`persist_2` Thm 7.6 / `persist_3`
Thm 11.8) removing `(p_i, p_k) = 1` via fresh-prime Bézout avoidance, plus infinite witness. -/
def Spec_II4_SameRationalPrimeExchange : Prop :=
  (∀ (R M I : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (D : I → R) (p : I → ℕ) (X : I → M),
    HasFreshAvoidance D p →
    (∀ i k, p i ≠ p k → D i • X k = D k • X i) →
      ∀ i k, D i • X k = D k • X i) ∧
  HasFreshAvoidance (fun _ : ℕ => (2 : ℤ)) (fun n => n + 5)

/-- Parity action of `Fin 6` on `ZMod 6` (`i` even acts by `+1`, `i` odd acts by `-1`). -/
def c6ParityAct (i : Fin 6) (x : ZMod 6) : ZMod 6 :=
  if i.val % 2 = 0 then x else -x

/-- Crossed 1-cocycle predicate on `Fin 6 → ZMod 6` for `c6ParityAct`. -/
def IsC6Cocycle (f : Fin 6 → ZMod 6) : Prop :=
  ∀ i k : Fin 6, f (i + k) = f i + c6ParityAct i (f k)

/-- `Spec II.5`: Finite `C₆` Kummer phase cohomology & mod-61 Frobenius injectivity (`V-004b`):
(1) explicit odd norm-annihilated tuple `![0, 3, 3, 0, 3, 3]` that is NOT a 1-cocycle,
(2) classification of 1-cocycles (`f = fun i => if even i then 0 else a`) & coboundaries (`a = 2b`),
(3) injectivity of `i ↦ 14^i mod 61` on `Fin 6` witnessing distinct `μ₆` roots on `Δ = -588`. -/
def Spec_II5_C6PhaseCohomologyAndMod61 : Prop :=
  let bad6 : Fin 6 → ZMod 6 := ![0, 3, 3, 0, 3, 3]
  let co6 (a : ZMod 6) (i : Fin 6) : ZMod 6 := if i.val % 2 = 0 then 0 else a
  (∀ i : Fin 6, bad6 (i + 3) = -bad6 i) ∧
  (∀ i : Fin 6, bad6 i + bad6 (i + 2) + bad6 (i + 4) = 0) ∧
  ¬ IsC6Cocycle bad6 ∧
  (∀ f : Fin 6 → ZMod 6, IsC6Cocycle f ↔ ∃ a : ZMod 6, f = co6 a) ∧
  (∀ a : ZMod 6,
    (∃ b : ZMod 6, ∀ i : Fin 6, co6 a i = b - c6ParityAct i b) ↔
      ∃ b : ZMod 6, a = 2 * b) ∧
  Function.Injective (fun i : Fin 6 => (14 : ZMod 61) ^ i.val)

/-! ## III. Triple Bernoulli `B_{3,3}`, Felder–Varchenko Polynomial, & `SL₃(ℤ)` Cocycles -/

/-- Triple multiple Bernoulli polynomial `B_{3,3}(x; a, b, c)` (Narukawa / Morain / `V-002`). -/
def b33 {K : Type} [Field K] (x a b c : K) : K :=
  let y := x - (a + b + c) / 2
  (y ^ 3 - y * (a ^ 2 + b ^ 2 + c ^ 2) / 4) / (a * b * c)

/-- Double multiple Bernoulli polynomial `B_{2,2}(x; b, c)`. -/
def b22 {K : Type} [Field K] (x b c : K) : K :=
  ((x - (b + c) / 2) ^ 2 - (b ^ 2 + c ^ 2) / 12) / (b * c)

/-- Felder–Varchenko Theorem 4.1 modular phase polynomial `Q(z; τ, σ)` (`V-002`). -/
def felderVarchenkoQ {K : Type} [Field K] (z tau sigma : K) : K :=
  z ^ 3 / (3 * tau * sigma) -
  (tau + sigma - 1) * z ^ 2 / (2 * tau * sigma) +
  (tau ^ 2 + sigma ^ 2 + 3 * tau * sigma - 3 * tau - 3 * sigma + 1) * z /
    (6 * tau * sigma) +
  (tau + sigma - 1) * (1 / tau + 1 / sigma - 1) / 12

/-- Finite forward difference `(Δ_a f)(x) = f(x + a) - f(x)`. -/
def fwdDiff {K : Type} [Field K] (f : K → K) (a x : K) : K :=
  f (x + a) - f x

/-- `Spec III.1`: Core `B_{3,3}` algebraic identities (reflection parity, degree-0 homogeneity,
first-shift reduction to `3 * B_{2,2}`, cone-sign reversal, constant third difference `= 6`,
vanishing fourth difference `= 0`, and non-vacuous evaluation `B_{3,3}(0; 1, 1, 1) = -9/4`). -/
def Spec_III1_B33CoreIdentities : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (x a b c t d : K),
    b33 (a + b + c - x) a b c = -b33 x a b c ∧
    (a ≠ 0 → b ≠ 0 → c ≠ 0 → t ≠ 0 →
      b33 (t * x) (t * a) (t * b) (t * c) = b33 x a b c) ∧
    (a ≠ 0 → b ≠ 0 → c ≠ 0 →
      b33 (x + a) a b c - b33 x a b c = 3 * b22 x b c) ∧
    (a ≠ 0 → b ≠ 0 → c ≠ 0 →
      b33 x a b c + b33 (x - a) (-a) b c = 0) ∧
    (a ≠ 0 → b ≠ 0 → c ≠ 0 →
      fwdDiff (fwdDiff (fwdDiff (fun y => b33 y a b c) a) b) c x = 6) ∧
    fwdDiff (fwdDiff (fwdDiff (fwdDiff (fun y => b33 y a b c) a) b) c) d x = 0) ∧
  b33 (0 : ℚ) 1 1 1 = -9 / 4

/-- `Spec III.2`: General `m`-term single-axis Raabe distribution and `m^3`-term triple-axis
multiplication identity for `B_{3,3}` across all positive `m : ℕ`. -/
def Spec_III2_B33GeneralDistribution : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (x a b c : K),
    a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ∀ m : ℕ, 0 < m →
      (∑ i ∈ Finset.range m,
        b33 (x + (i : K) * a) ((m : K) * a) b c) = b33 x a b c ∧
      (∑ i ∈ Finset.range m,
        ∑ j ∈ Finset.range m,
          ∑ k ∈ Finset.range m,
            b33 (x + ((i : K) * a + (j : K) * b + (k : K) * c) / (m : K))
              a b c) = b33 ((m : K) * x) a b c

/-- `Spec III.3`: Narukawa–Felder–Varchenko modular polynomial identities (`B_{3,3}(z; τ, σ, -1)
= -3 Q(z; τ, σ)`, reflection `Q(τ + σ - 1 - z; τ, σ) = -Q(z; τ, σ)`, unit-shift difference
`Q(z - 1; τ, σ) - Q(z; τ, σ) = -B_{2,2}(z; τ, σ)`, and `m`-fold Raabe distribution of `Q`). -/
def Spec_III3_FelderVarchenkoModularity : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (z tau sigma : K),
    tau ≠ 0 → sigma ≠ 0 →
      b33 z tau sigma (-1) = -3 * felderVarchenkoQ z tau sigma ∧
      felderVarchenkoQ (tau + sigma - 1 - z) tau sigma =
        -felderVarchenkoQ z tau sigma ∧
      felderVarchenkoQ (z - 1) tau sigma - felderVarchenkoQ z tau sigma =
        -b22 z tau sigma ∧
      ∀ m : ℕ, 0 < m →
        (∑ i ∈ Finset.range m,
          felderVarchenkoQ (z + (i : K) * tau) ((m : K) * tau) sigma) =
            felderVarchenkoQ z tau sigma) ∧
  felderVarchenkoQ (0 : ℚ) 1 1 = 1 / 12

/-- Group 1-cochain coboundary `(d⁰ x)(g) = g • x - x`. -/
def cochainD0 (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M]
    (x : M) (g : G) : M :=
  g • x - x

/-- Group 1-cocycle differential `(d¹ f)(g, h) = g • f(h) - f(gh) + f(g)`. -/
def cochainD1 (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M]
    (f : G → M) (g h : G) : M :=
  g • f h - f (g * h) + f g

/-- Group 2-cocycle differential `(d² f)(g, h, k) = g • f(h, k) - f(gh, k) + f(g, hk) - f(g, h)`. -/
def cochainD2 (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M]
    (f : G → G → M) (g h k : G) : M :=
  g • f h k - f (g * h) k + f g (h * k) - f g h

/-- `Spec III.4`: `SL₃`/group cochain smoothing commutation, `H²(ℤ, M) = 0` (`DE-005` rank-1 unit
cohomology vanishing with non-zero 2-cocycle witness), composite-conductor orbit distribution
(`V-006a`), and exact rational Bernoulli sign cancellations on `Δ = -23` (`V_7^3 = -V_5^4`,
`DE-004`) and `Δ = -931` (`V-004b` `-1` ratio). -/
def Spec_III4_CochainSmoothingAndRationalSigns : Prop :=
  (∀ (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (T : M →+ M),
    (∀ (g : G) (x : M), T (g • x) = g • T x) →
    (∀ (f : G → M) (g h : G),
      cochainD1 G M (fun s => n • f s - T (f s)) g h =
        n • cochainD1 G M f g h - T (cochainD1 G M f g h)) ∧
    (∀ (f : G → G → M) (g h k : G),
      cochainD2 G M (fun r s => n • f r s - T (f r s)) g h k =
        n • cochainD2 G M f g h k - T (cochainD2 G M f g h k))) ∧
  (∀ (M : Type) [AddCommGroup M] [DistribMulAction (Multiplicative ℤ) M]
    (f : Multiplicative ℤ → Multiplicative ℤ → M),
    (∀ g h k, cochainD2 (Multiplicative ℤ) M f g h k = 0) →
    (∀ g, f g 1 = 0 ∧ f 1 g = 0) →
      ∃ b : Multiplicative ℤ → M,
        ∀ g h, cochainD1 (Multiplicative ℤ) M b g h = f g h) ∧
  (∀ (X C H : Type) [Fintype X] [Fintype C] [CommMonoid H]
    (e δ : ℕ) (b : X ≃ (C × Fin e) ⊕ Fin δ) (f : X → H) (w : H),
    (∀ i, f (b.symm (Sum.inr i)) = w) →
      (∏ x, f x) =
        (∏ c, ∏ i : Fin e, f (b.symm (Sum.inl (c, i)))) * w ^ δ) ∧
  (∀ t x : ℂ,
    let ph5 := -1079 / 13718 - 15223 * t / 137180 - 1859 * t ^ 2 / 34295
    let ph7 := 12715 / 288078 - 15223 * t / 144039 - 7436 * t ^ 2 / 144039
    let ev (z : ℂ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
    (x ^ 8 * ev (-7 * ph7)) ^ 3 = -((x ^ 6 * ev (-5 * ph5)) ^ 4)) ∧
  (∀ t B L : ℂ, B ≠ 0 → L ≠ 0 →
    let e1 := (11613 - 731 * t + 4115 * t ^ 2) / 41344
    let e2 := (-22557 + 731 * t - 4115 * t ^ 2) / 41344
    let ev (z : ℂ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
    let A := B * ev (e1 + e2)
    A ^ 17 / L = -(B ^ 17 / L) ∧ A ^ 17 / L ≠ B ^ 17 / L)

/-! ## IV. Two-Place & Single-Complex-Place Kronecker Rigidity (`V-008` & `persist_2` Thm 5.2) -/

/-- A complex embedding `σ : B →+* ℂ` lies above a real place of `K` if `σ(K) ⊆ ℝ`. -/
def LiesAboveRealPlace {K B : Type} [Field K] [Field B] [Algebra K B]
    (σ : B →+* ℂ) : Prop :=
  ∀ a : K, (σ (algebraMap K B a)).im = 0

/-- `Spec IV.1`: Non-Abelian Two-Place Kronecker Rigidity (`V-008` Part I):
for any complex cubic field `K` (`[K : ℚ] = 3` with both a real and a nonreal complex place) and
ANY finite extension `B / K` (no abelianity assumed), any algebraic integer `x ∈ 𝓞_B` having
`‖σ x‖ = 1` at one nonreal-place lift and `‖τ x‖ = 1` at every real-place lift is a root of unity,
paired with a non-vacuous witness over `Δ = -23`. -/
def Spec_IV1_TwoPlaceNonAbelianRigidity : Prop :=
  (∀ (K B : Type) [Field K] [Field B]
    [NumberField K] [NumberField B] [Algebra K B],
    Module.finrank ℚ K = 3 →
    Nonempty (K →+* ℝ) →
    (∃ (σ₀ : K →+* ℂ) (a : K), (σ₀ a).im ≠ 0) →
    ∀ x : B, IsIntegral ℤ x →
      (∃ σ : B →+* ℂ, ¬ LiesAboveRealPlace (K := K) σ ∧ ‖σ x‖ = 1) →
      (∀ τ : B →+* ℂ, LiesAboveRealPlace (K := K) τ → ‖τ x‖ = 1) →
        ∃ n : ℕ, 0 < n ∧ x ^ n = 1) ∧
  (∃ hIrr : Fact (Irreducible poly23),
    letI := hIrr
    let K23 := AdjoinRoot poly23
    Module.finrank ℚ K23 = 3 ∧
    Nonempty (K23 →+* ℝ) ∧
    (∃ (σ₀ : K23 →+* ℂ) (a : K23), (σ₀ a).im ≠ 0) ∧
    IsIntegral ℤ (-1 : K23) ∧
    (∃ σ : K23 →+* ℂ, ¬ LiesAboveRealPlace (K := K23) σ ∧ ‖σ (-1 : K23)‖ = 1) ∧
    (∀ τ : K23 →+* ℂ, LiesAboveRealPlace (K := K23) τ → ‖τ (-1 : K23)‖ = 1))

/-- `Spec IV.2`: Single-Complex-Place Abelian Rigidity Outside the Normal Closure
(`persist_2` Theorem 5.2): for any complex cubic field `K` (`[K : ℚ] = 3`, `¬ Normal ℚ K`) and any
finite abelian Galois extension `E / K` not containing the normal closure of `K / ℚ` (intrinsically
characterized by `∀ f : K →+* E, f = algebraMap K E`), an algebraic integer `x ∈ 𝓞_E` with
`‖σ x‖ = 1` at a SINGLE nonreal complex place `σ : E →+* ℂ` is automatically a root of unity
(zero real-place hypothesis!), paired with a non-vacuous degree-2 witness `K₂₃(i)`. -/
def Spec_IV2_SingleComplexPlaceAbelianRigidity : Prop :=
  (∀ (K E : Type) [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] [IsGalois K E],
    Module.finrank ℚ K = 3 →
    ¬ Normal ℚ K →
    (∀ g h : E ≃ₐ[K] E, g * h = h * g) →
    (∀ f : K →+* E, f = algebraMap K E) →
    ∀ x : E, IsIntegral ℤ x →
      (∃ σ : E →+* ℂ, ¬ LiesAboveRealPlace (K := K) σ ∧ ‖σ x‖ = 1) →
        ∃ n : ℕ, 0 < n ∧ x ^ n = 1) ∧
  (∃ hIrr : Fact (Irreducible poly23),
    letI := hIrr
    let K23 := AdjoinRoot poly23
    let E := CyclotomicField 4 K23
    IsGalois K23 E ∧
    (∀ g h : E ≃ₐ[K23] E, g * h = h * g) ∧
    (∀ f : K23 →+* E, f = algebraMap K23 E) ∧
    ∃ x : E, x ≠ 1 ∧ x ≠ -1 ∧ IsIntegral ℤ x ∧
      ∃ σ : E →+* ℂ, ¬ LiesAboveRealPlace (K := K23) σ ∧ ‖σ x‖ = 1)

/-- `Spec IV.3`: Non-Cyclotomic Quadratic Trace Rigidity (`V-008` Part III / `C4DirectGoal`):
if `E` contains no irrational quadratic `ℚ`-subfield (`∀ z : E, ∀ q : ℚ, z^2 = q → z ∈ ℚ`) and
`σ(K) ∩ ℝ = ℚ`, then any `z ∈ Eˣ` with `‖σ z‖ = 1` and `z + z⁻¹ ∈ K` satisfies `z = ±1`. -/
def Spec_IV3_QuadraticTraceRigidity : Prop :=
  ∀ (K E : Type) [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] (σ : E →+* ℂ),
    (∀ w : E, ∀ q : ℚ, w ^ 2 = algebraMap ℚ E q →
      ∃ r : ℚ, w = algebraMap ℚ E r) →
    (∀ a : K, (σ (algebraMap K E a)).im = 0 →
      ∃ q : ℚ, a = algebraMap ℚ K q) →
    ∀ z : E, z ≠ 0 → ‖σ z‖ = 1 →
      (∃ t : K, z + z⁻¹ = algebraMap K E t) →
        z = 1 ∨ z = -1

/-! ## V. Gate-B Obstruction Theorems -/

/-- Group commutator `[a, b] = a b a⁻¹ b⁻¹`. -/
def grpComm {G : Type} [Group G] (a b : G) : G :=
  a * b * a⁻¹ * b⁻¹

/-- Six signed cubic embedding sheets `Fin 3 × Bool`. -/
abbrev SignedSheet := Fin 3 × Bool

/-- Even sign-flip involution flipping the signs of sheets `i` and `j`. -/
def sheetFlip (i j : Fin 3) : Equiv.Perm SignedSheet where
  toFun x := (x.1, if x.1 = i ∨ x.1 = j then !x.2 else x.2)
  invFun x := (x.1, if x.1 = i ∨ x.1 = j then !x.2 else x.2)
  left_inv x := by
    rcases x with ⟨k, b⟩
    dsimp
    split_ifs <;> simp
  right_inv x := by
    rcases x with ⟨k, b⟩
    dsimp
    split_ifs <;> simp

/-- Transposition of base sheets `i ↔ j` preserving sheet signs. -/
def baseSheetSwap (i j : Fin 3) : Equiv.Perm SignedSheet :=
  Equiv.prodCongr (Equiv.swap i j) (Equiv.refl Bool)

/-- `Spec V.1`: `C₂ × S₄` Double-Commutator Metabelian / RW26 Transfer Obstruction (`persist_3`
Thms 3.1, 3.3):
(1) every homomorphism into a metabelian group (`[[a,b],[c,d]] = 1`) annihilates double commutators;
(2) on `SignedSheet`, double commutators of `sheetFlip 0 2` with `S₃` base permutations generate
all three selective pair-flips `sheetFlip 0 1`, `sheetFlip 0 2`, `sheetFlip 1 2`;
(3) three multiplicatively independent units modulo torsion generate `12` distinct signed pair
products `x_i^{±n} x_j^{±n}` (`i < j`), with the exact quartic factor identity `fourRoots`. -/
def Spec_V1_MetabelianCommutatorAnd12Conjugates : Prop :=
  (∀ (G H : Type) [Group G] [Group H] (f : G →* H),
    (∀ a b c d : H, grpComm (grpComm a b) (grpComm c d) = 1) →
    ∀ a b c d : G, f (grpComm (grpComm a b) (grpComm c d)) = 1) ∧
  (let h := sheetFlip 0 2
   let c := baseSheetSwap 0 1
   let v := grpComm h c
   let t := baseSheetSwap 0 1 * baseSheetSwap 1 2
   v = sheetFlip 0 1 ∧
   grpComm v t = sheetFlip 0 2 ∧
   grpComm v t⁻¹ = sheetFlip 1 2) ∧
  (∀ (K : Type) [Field K] (x y T : K), x ≠ 0 → y ≠ 0 →
    (T - x * y) * (T - x / y) * (T - y / x) * (T - 1 / (x * y)) =
      T ^ 4 - (x + x⁻¹) * (y + y⁻¹) * T ^ 3 +
      ((x + x⁻¹) ^ 2 + (y + y⁻¹) ^ 2 - 2) * T ^ 2 -
      (x + x⁻¹) * (y + y⁻¹) * T + 1) ∧
  (∀ (K : Type) [Field K] (x : Fin 3 → Kˣ),
    (∀ a : Fin 3 → ℤ, IsOfFinOrder (∏ i, x i ^ a i) → ∀ i, a i = 0) →
    ∀ n : ℤ, n ≠ 0 →
      Set.ncard
        {z : Kˣ | ∃ i j : Fin 3, i < j ∧
          ∃ a b : ℤ, (a = n ∨ a = -n) ∧ (b = n ∨ b = -n) ∧
            z = x i ^ a * x j ^ b} = 12)

/-- Companion multiplication matrix of `X^3 - a X^2 + b X - 1` (`N(u) = +1`). -/
def cubicUnitMat (a b : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, 1;
     1, 0, -b;
     0, 1, a]

/-- `Spec V.2`: `DE-005` Cyclotomic Norm Annihilation & Cubic Bilinear-Form Obstruction:
(1) summing a character `χ : G →* ℂˣ` over a coset/subgroup `N` invariant under `a ∈ N` with
`χ(a) ≠ 1` gives `∑_{n ∈ N} χ(n) = 0` (with non-vacuous `ZMod 4` witness);
(2) exact `9 × 9` Kronecker determinant `det(U(a,b) ⊗ U(a,b) - I₉) = (a - b)^3 (a + b + 2)`
taking values `1, 5, 48013` on `ρ, ρ^2, ρ^9` at `Δ = -23`, ruling out non-zero `U`-invariant
rational bilinear forms `Vᵀ M V = M ↔ M = 0` whenever `a ≠ b` and `a + b + 2 ≠ 0`
(paired with `SL₂` symplectic positive control `Aᵀ J A = (ad - bc) • J`). -/
def Spec_V2_DE005NormAnnihilationAndTensorDet : Prop :=
  (∀ (G : Type) [CommGroup G] (N : Finset G) (χ : G →* ℂˣ),
    (∃ a ∈ N, (∀ n, n ∈ N ↔ a * n ∈ N) ∧ χ a ≠ 1) →
      (∑ n ∈ N, (χ n : ℂ)) = 0) ∧
  (∀ a b : ℤ,
    (Matrix.kroneckerMap (· * ·) (cubicUnitMat a b) (cubicUnitMat a b) - 1).det =
      (a - b) ^ 3 * (a + b + 2)) ∧
  (∀ a b : ℤ, a ≠ b → a + b + 2 ≠ 0 →
    ∀ M : Matrix (Fin 3) (Fin 3) ℚ,
      let V := (cubicUnitMat a b).map (Int.cast : ℤ → ℚ)
      V.transpose * M * V = M ↔ M = 0) ∧
  (let J : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
   ∀ a b c d : ℤ,
     let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
     A.transpose * J * A = (a * d - b * c) • J)

/-- Signed cyclic shift matrix on `Fin 3` (`s^3 = -I₃`). -/
def signedShift3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, -1;
     1, 0, 0;
     0, 1, 0]

/-- Four smoothing operator blocks `14 I₃`, `17 I₃ ± Pᵀ` on `Δ = -931`. -/
def d931Blocks : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![14 • (1 : Matrix (Fin 3) (Fin 3) ℤ),
    17 • (1 : Matrix (Fin 3) (Fin 3) ℤ) - signedShift3.transpose,
    17 • (1 : Matrix (Fin 3) (Fin 3) ℤ) - signedShift3.transpose,
    17 • (1 : Matrix (Fin 3) (Fin 3) ℤ) + signedShift3.transpose]

/-- Six unordered pairs among the `4` smoothings on `Δ = -931`. -/
def edgePairs4 : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- `18 × 12` pairwise compatibility matrix on `Δ = -931`. -/
def pairMatrix931 : Matrix (Fin 6 × Fin 3) (Fin 4 × Fin 3) ℤ :=
  Matrix.of fun r c =>
    let i := (edgePairs4 r.1).1
    let j := (edgePairs4 r.1).2
    if c.1 = i then d931Blocks j r.2 c.2
    else if c.1 = j then -(d931Blocks i r.2 c.2)
    else 0

/-- `12 × 3` simultaneous smoothing kernel generator matrix on `Δ = -931`. -/
def kernelMatrix931 : Matrix (Fin 4 × Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => d931Blocks r.1 r.2 c

/-- `21 × 24` unreduced reflection + cross-smoothing matrix on `Δ = -931`. -/
def rawMatrix931 :
    Matrix ((Fin 4 × Fin 3) ⊕ (Fin 3 × Fin 3)) (Fin 4 × Bool × Fin 3) ℤ :=
  Matrix.of fun r c =>
    match r with
    | .inl x => if c.1 = x.1 ∧ c.2.2 = x.2 then 1 else 0
    | .inr x =>
        if c.2.1 then 0
        else if c.1 = 0 then -(d931Blocks x.1.succ x.2 c.2.2)
        else if c.1 = x.1.succ then d931Blocks 0 x.2 c.2.2
        else 0

/-- `3 × 24` target projection onto the first smoothing's `3` classes on `Δ = -931`. -/
def rawTarget931 : Matrix (Fin 3) (Fin 4 × Bool × Fin 3) ℤ :=
  Matrix.of fun r c =>
    if c.1 = 0 ∧ c.2.1 = false ∧ c.2.2 = r then 1 else 0

/-- `24 × 3` nullspace basis of `rawMatrix931`. -/
def rawKernel931 : Matrix (Fin 4 × Bool × Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c =>
    if r.2.1 then -(d931Blocks r.1 r.2.2 c)
    else d931Blocks r.1 r.2.2 c

/-- Row-stacking helper for integer matrices cast to `ℚ`. -/
def stackRat {m n k : Type} (A : Matrix m n ℤ) (B : Matrix k n ℤ) :
    Matrix (m ⊕ k) n ℚ :=
  Matrix.of fun i j =>
    Sum.elim (fun r => (A r j : ℚ)) (fun r => (B r j : ℚ)) i

/-- `9 × 9` subminor extractor on `pairMatrix931`. -/
def minor931 (rows cols : Fin 9 → ℕ) : Matrix (Fin 9) (Fin 9) ℤ :=
  pairMatrix931.submatrix
    (fun a => (⟨(rows a / 3) % 6, Nat.mod_lt _ (by decide)⟩,
               ⟨rows a % 3, Nat.mod_lt _ (by decide)⟩))
    (fun b => (⟨(cols b / 3) % 4, Nat.mod_lt _ (by decide)⟩,
               ⟨cols b % 3, Nat.mod_lt _ (by decide)⟩))

/-- `Spec V.3`: `DE-001` / `V-007a` Toric Corank, Laurent Separation, & `Δ = -931` 8-Component
Smith Torsion Algebra:
(1) `4 × 4` shift-grid rank `3`, augmented target rank `4` (corank `δ = 1`) & `2 × 3` triangle
matrix rank `2`;
(2) fixed-point-free involution odd subspace dimension `2 * finrank ℚ (oddSpace j) = |G|`;
(3) zero holomorphic Laurent elimination ideal on `(S^1)^n` (`LaurentSeparationGoal`);
(4) exact `Δ = -931` ranks (`pairMatrix931` rank `9`, `kernelMatrix931` rank `3`,
`rawMatrix931` rank `21`, augmented target rank `24` -> `3` free toric dimensions,
`ZMod 2` rank `6`, and three `9 × 9` maximal minor determinants `-20661046784`, `5678272`,
`-113288` having `gcd = 8`, certifying `8` discrete torsion components!). -/
def Spec_V3_ToricCorankAnd931SmithTorsion : Prop :=
  (let grid : Matrix (Fin 4) (Fin 4) ℤ :=
     !![-1, 1, 0, 0; -1, 0, 1, 0; 0, -1, 0, 1; 0, 0, -1, 1]
   let first : Matrix (Fin 1) (Fin 4) ℤ := !![1, 0, 0, 0]
   let tri : Matrix (Fin 2) (Fin 3) ℤ := !![1, 1, -1; -1, 1, 0]
   (grid.map (Int.cast : ℤ → ℚ)).rank = 3 ∧
   (stackRat grid first).rank = 4 ∧
   (tri.map (Int.cast : ℤ → ℚ)).rank = 2) ∧
  (∀ (G : Type) [Group G] [Fintype G] (j : G),
    j * j = 1 → j ≠ 1 →
      2 * Module.finrank ℚ
        (LinearMap.ker
          ({ toFun := fun (f : G → ℚ) g => f (j * g) + f g
             map_add' := fun f₁ f₂ => by ext g; simp; ring
             map_smul' := fun c f => by ext g; simp; ring } :
            (G → ℚ) →ₗ[ℚ] (G → ℚ))) = Fintype.card G) ∧
  (∀ (n : ℕ) (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (u : Fin n → ℂˣ),
    (∀ z : Fin n → ℂˣ, (∀ i, ‖(z i : ℂ)‖ = 1) →
      (∑ a ∈ S, c a * ((∏ i, (u i * z i) ^ a i : ℂˣ) : ℂ)) = 0) →
        ∀ a ∈ S, c a = 0) ∧
  (pairMatrix931 * kernelMatrix931 = 0 ∧
   (pairMatrix931.map (Int.cast : ℤ → ℚ)).rank = 9 ∧
   (kernelMatrix931.map (Int.cast : ℤ → ℚ)).rank = 3 ∧
   rawMatrix931 * rawKernel931 = 0 ∧
   (rawMatrix931.map (Int.cast : ℤ → ℚ)).rank = 21 ∧
   (stackRat rawMatrix931 rawTarget931).rank = 24 ∧
   (pairMatrix931.map (Int.cast : ℤ → ZMod 2)).rank = 6 ∧
   (minor931 ![0, 1, 2, 3, 4, 5, 6, 7, 8]
             ![3, 4, 5, 6, 7, 8, 9, 10, 11]).det = -20661046784 ∧
   (minor931 ![0, 1, 6, 9, 10, 12, 13, 14, 15]
             ![0, 1, 2, 3, 4, 5, 6, 7, 8]).det = 5678272 ∧
   (minor931 ![0, 1, 9, 10, 12, 13, 2, 3, 6]
             ![0, 1, 3, 4, 6, 7, 2, 5, 9]).det = -113288 ∧
   Nat.gcd 20661046784 (Nat.gcd 5678272 113288) = 8)

/-- `Spec V.4`: Additional Gate-B Analytic-Algebraic Obstructions (`persist_3` §§6–10, §35):
(1) Exact `C₄` RW26 Fourier magnitude bound (`M < 4` and sharp `M^2 = 1 + √2 + √(2 + 2√2)`);
(2) FHRZ integral gerbe 3-cocycle `-(l₂ m₀ n₁)` non-exactness (`alt = -1 ≠ 0`);
(3) Coplanar winding non-periodic continuous integer-lift theorem & `(-1)^{n(c-1)}` `c`-smoothing
parity cancellation (`Trap #15`);
(4) `DE-002` algebraic `j`-invariant transfer (`J * s^2 (1-s)^2 = 256 (1 - s + s^2)^3`) and
`d = 2` five-shift nonlinear theta-addition polynomial eliminant `Q₄` (`Q₄(1,2,3,4) = -60 ≠ 0`). -/
def Spec_V4_FourierGerbeWindingAndShiftBoundary : Prop :=
  ((∀ r M : ℝ, r < 5 / 2 → 0 < M → 2 * M ≤ r + M + 1 + M⁻¹ → M < 4) ∧
   (∀ r M : ℝ, r = 1 + Real.sqrt 2 → 1 ≤ M → M ^ 4 - 2 * r * M ^ 2 + 1 = 0 →
      M ^ 2 = 1 + Real.sqrt 2 + Real.sqrt (2 + 2 * Real.sqrt 2))) ∧
  (let dd (l m n : Fin 3 → ℤ) : ℤ := -(l 2 * m 0 * n 1)
   let barDiff (b : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℤ) (l m n : Fin 3 → ℤ) : ℤ :=
     b m n - b (l + m) n + b l (m + n) - b l m
   (∀ l m n o : Fin 3 → ℤ,
     dd m n o - dd (l + m) n o + dd l (m + n) o - dd l m (n + o) + dd l m n = 0) ∧
   ¬ ∃ b : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℤ, dd = barDiff b) ∧
  ((∀ f : ℝ → ℝ, Continuous f →
      (∀ x : ℝ, ∃ n : ℤ, f x = (1 : ℝ) / 2 - x + n) → f 1 ≠ f 0) ∧
   (∀ (z : ℂˣ) (c n : ℕ), 0 < c →
      ((-z⁻¹) ^ n) ^ c / ((-((z ^ c)⁻¹)) ^ n) = (-1 : ℂˣ) ^ (n * (c - 1)))) ∧
  ((∀ J s : ℂ,
      J * (s ^ 2 * (1 - s) ^ 2) = 256 * (1 - s + s ^ 2) ^ 3 →
      s ≠ 0 → s ≠ 1 → IsAlgebraic ℚ s → IsAlgebraic ℚ J) ∧
   (∀ (R : Type) [CommRing R] (u v w z A : R),
      v ^ 2 - u * w = A * (1 - u * w * v ^ 2) →
      w ^ 2 - v * z = A * (1 - v * z * w ^ 2) →
        (v ^ 2 - u * w) * (1 - v * z * w ^ 2) -
          (w ^ 2 - v * z) * (1 - u * w * v ^ 2) = 0) ∧
   (((2 : ℤ) ^ 2 - 1 * 3) * (1 - 2 * 4 * 3 ^ 2) -
      (3 ^ 2 - 2 * 4) * (1 - 1 * 3 * 2 ^ 2) = -60))

end


/-! ## VI. Exact eliminants, modular certificates and trace reduction -/

noncomputable section

/-- Coefficients are always in ascending order unless a row is explicitly reversed. -/
def viPoly {T K : Type} [CommRing K] (f : T → K) : List T → Polynomial K
  | [] => 0
  | a :: l => C (f a) + X * viPoly f l

/-- A coefficient in the power basis of c. -/
abbrev Coord931 := ℤ × ℤ × ℤ

def read931 {K : Type} [CommRing K] (c : K) (v : Coord931) : K :=
  (v.1 : K) + (v.2.1 : K) * c + (v.2.2 : K) * c ^ 2

def pack931 {K : Type} [CommRing K] (c : K) : List Coord931 → Polynomial K :=
  viPoly (read931 c)

/-- Monic associate of the source quartic. -/
def aData931 : List Coord931 :=
  [(1, 0, 0), (-1, 1, 0), (0, -1, -1), (-1, 1, 0), (1, 0, 0)]

def qData931 : List Coord931 :=
  let h : List Coord931 :=
    [(1, 0, 0), (-8, 8, 0), (26, -31, 13), (-109, 355, 162),
     (1075, -6230, -421), (-4809, 30133, -2020), (51673, -327603, 6962),
     (-232667, 1536624, -401317), (708764, -4795932, 1929724),
     (-2244691, 15368120, -7219893), (4274384, -30456823, 21300111),
     (-9360620, 66605157, -46031809), (12471181, -94331051, 96781134),
     (-18134436, 139184955, -153512271), (15630223, -136058673, 234363338),
     (-17167684, 153521754, -283280294)]
  h ++ [(8304656, -103224429, 320667787)] ++ h.reverse

/-- Four shifts of (a,b,d,-a) and three of (a²,a*l,m,n,i), ascending in w. -/
def syl931 {R : Type} [CommRing R] (a b d l m n i : R) :
    Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) R :=
  Matrix.fromBlocks
    !![a, b, d, -a; 0, a, b, d; 0, 0, a, b; 0, 0, 0, a]
    !![0, 0, 0; -a, 0, 0; d, -a, 0; b, d, -a]
    !![a ^ 2, a * l, m, n; 0, a ^ 2, a * l, m; 0, 0, a ^ 2, a * l]
    !![i, 0, 0; n, i, 0; m, n, i]

/-- The cleared pair, using c(c+1)² = 1-5c in U and V. -/
def result931 {K : Type} [CommRing K] (c : K) : Polynomial K :=
  let a := -pack931 c aData931
  let B := pack931 c [(0, 0, 0), (0, 0, 0), (1, 2, 1)]
  let D := pack931 c [(0, 0, 0), (0, 0, 0), (-1, 0, 1)]
  let U := pack931 c [(0, 0, 0), (1, -5, 0), (0, 0, 0), (-1, -2, -1)]
  let V := pack931 c [(0, 0, 0), (1, 2, 1), (0, 0, 0), (-1, 5, 0)]
  let e := pack931 c [(-1, 1, 0)]
  (syl931 a (U - B) (V + B) (U + U) (U * U + (a + a) * B)
    ((U + U) * B - D * (e * a + (D + D))) (B * B)).det

def reciprocalVI {K : Type} [CommRing K] (p : Polynomial K) (n : ℕ) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ p.coeff 0 = 1 ∧ p ≠ 0 ∧
    ∀ i : Fin (n + 1), p.coeff i.val = p.coeff (n - i.val)

/-- The repeated factor is the square of the quartic. -/
def Spec_VI1_D931ResultantFactorizationAndMod181 : Prop :=
  (∀ (K : Type) [Field K] (c : K), c ^ 3 + 2 * c ^ 2 + 6 * c - 1 = 0 →
    let A := pack931 c aData931
    let Q := pack931 c qData931
    result931 c = A ^ 2 * Q ∧
    reciprocalVI A 4 ∧ reciprocalVI Q 32 ∧ reciprocalVI (result931 c) 40) ∧
  (let c : ZMod 181 := 175
   let A := pack931 c aData931
   let Q := pack931 c qData931
   c ^ 3 + 2 * c ^ 2 + 6 * c - 1 = 0 ∧
   IsCoprime Q (derivative Q) ∧ IsCoprime Q A ∧ IsCoprime A (derivative A) ∧
   ∀ d : Polynomial (ZMod 181),
     (d ∣ result931 c ∧ d ∣ derivative (result931 c)) ↔ d ∣ A)

/-! ### The sextic generator x = X₀ and the two eliminants -/

def six243 {R : Type} [CommRing R] (x : R) : R :=
  x ^ 6 - 6 * x ^ 5 + 6 * x ^ 4 + 10 * x ^ 3 + 6 * x ^ 2 - 6 * x + 1

def horner243 {R : Type} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a :: l => (a : R) + x * horner243 x l

/-- Numerators of r, ζ, Y and j(Y), with denominators 2, 8, 8 and 8. -/
def rNum243 : List ℤ := [10, -31, -35, -12, 17, -3]
def zNum243 : List ℤ := [27, -81, -105, -37, 51, -9]
def yNum243 : List ℤ := [-81, 267, 307, 111, -153, 27]
def jNum243 : List ℤ := [9, -19, -27, -15, 17, -3]

/-- Rows in the power basis of x, for the ascending coefficients of 256 p. -/
def pData243 : List (List ℤ) :=
  [[9909, -62010, 74025, 110430, -73755, 11070],
   [35880, -242256, 318408, 410736, -283224, 42864],
   [89036, -582232, 766588, 961608, -666868, 101064],
   [163352, -954160, 1074040, 1525520, -1023336, 153616],
   [229758, -1175516, 1047350, 1761204, -1131874, 167668],
   [163608, -921904, 931960, 1597456, -1033320, 153616],
   [92108, -539224, 588412, 1050696, -679156, 101064],
   [35112, -219984, 266952, 443760, -291672, 43632],
   [9909, -62010, 74025, 110430, -73755, 11070]]

/-- Rows for 512 times the conjugate reciprocal. -/
def dData243 : List (List ℤ) :=
  [[161859663, -928510785, 726098148, 1812158397, 1447442991, -594750186],
   [-202111848, 1152565296, -869364312, -2282598216, -1889976384, 657056280],
   [-4334784, 25400892, -22404908, -46937768, -32180764, 22730788],
   [7671848, -43946760, 34112144, 86313624, 69676888, -27224320],
   [2049894, -11364232, 7930318, 21176934, 17489956, -6858886],
   [-536816, 1267544, 2219928, 1412608, -474232, -37544],
   [1359348, -3250540, -4059952, -1612964, 2113044, -371928],
   [-1488840, 2886192, 3826248, 1647960, -2002944, 346104],
   [393048, 126765, -152505, -229590, 141435, -20205]]

def oct243 {K : Type} [Field K] (x d : K) (l : List (List ℤ)) : Polynomial K :=
  C d⁻¹ * viPoly (horner243 x) l

def splits243 {K : Type} [Field K] (x : K) (p : Polynomial K) : Prop :=
  p.natDegree = 8 ∧ p.eval x = 0 ∧
    ∃ q : Polynomial K, p = (X - C x) * q ∧ q.natDegree = 7

def f61 : List (ZMod 61) := [41, 20, 18, 11, 44, 6, 23, 8, 41]
def g61 : List (ZMod 61) := [16, 27, 18, 49, 17, 43, 42, 46, 34]

def syl61 : Matrix (Fin 16) (Fin 16) (ZMod 61) :=
  Matrix.of fun i j =>
    let k := i.val % 8
    let row := if i.val < 8 then f61 else g61
    if j.val < k then 0 else (row.reverse[j.val - k]?).getD 0

def minor61 : Matrix (Fin 15) (Fin 15) (ZMod 61) :=
  syl61.submatrix Fin.castSucc Fin.castSucc

def ker61 : Matrix (Fin 16) (Fin 1) (ZMod 61) :=
  Matrix.of fun i _ => (34 : ZMod 61) ^ (15 - i.val)

/-- Norm, common factors, Table 6, Bézout identity and descending Sylvester rows. -/
def Spec_VI2_D243EliminantMod61GcdAndSylvester : Prop :=
  (∃ x : ℂ, six243 x = 0) ∧
  (∀ (K : Type) [Field K] [CharZero K] (x : K), six243 x = 0 →
    let r := horner243 x rNum243 / 2
    let z := horner243 x zNum243 / 8
    let y := horner243 x yNum243 / 8
    let j := horner243 x jNum243 / 8
    r ^ 3 = 3 ∧ z ^ 2 + z + 1 = 0 ∧
    y = -z - r + (1 + 2 * z) * r ^ 2 / 3 ∧
    y + j = 1 - 2 * r ∧ y * j = 1 ∧ x * y = -z ∧
    y ^ 6 - 3 * y ^ 5 + 6 * y ^ 4 + 17 * y ^ 3 + 6 * y ^ 2 - 3 * y + 1 = 0 ∧
    splits243 x (oct243 x 256 pData243) ∧ splits243 x (oct243 x 512 dData243)) ∧
  (let x : ZMod 61 := 34
   let h := horner243 x
   six243 x = 0 ∧ h rNum243 = 2 * 4 ∧ h zNum243 = 8 * 13 ∧
   h yNum243 = 8 * 5 ∧ h jNum243 = 8 * 49 ∧
   pData243.map h = f61.map (fun a => 256 * a) ∧
   dData243.map h = g61.map (fun a => 512 * a)) ∧
  (let f := viPoly id f61
   let g := viPoly id g61
   let u := viPoly id ([13, 59, 48, 18, 6, 29, 42] : List (ZMod 61))
   let v := viPoly id ([37, 18, 14, 35, 40, 9, 57] : List (ZMod 61))
   f = (X - C 34) * viPoly id [58, 37, 49, 37, 59, 50, 60, 41] ∧
   g = (X - C 34) * viPoly id [39, 47, 17, 17, 0, 40, 43, 34] ∧
   u * f + v * g = X - C 34) ∧
  syl61 * ker61 = 0 ∧ ker61 ≠ 0 ∧ syl61.det = 0 ∧
  minor61.det = 45 ∧ minor61.det ≠ 0 ∧ syl61.rank = 15

/-! ### The two Cayley–Hamilton rows at discriminant −23 -/

def row23 {R : Type} [CommRing R] (s c u b d e : R) : Prop :=
  let s₂ := s * s - c * 2
  let s₃ := s * s₂ - c * s
  let s₄ := s * s₃ - c * s₂
  let s₅ := s * s₄ - c * s₃
  let s₆ := s * s₅ - c * s₄
  s₂ = b ∧ (u ^ 3 - 1) * s₃ = d ∧ (1 - u ^ 6) * s₆ = e

/-- Both factorizations retain all branches of the fourth-power equation. -/
def Spec_VI3_D23TraceFourthPowerReduction : Prop :=
  (∃ r : ℂ, r ^ 3 - r - 1 = 0) ∧
  ∀ (K : Type) [Field K] [CharZero K] (r : K), r ^ 3 - r - 1 = 0 →
    let u := 1 + r
    let c := r ^ 2 - r
    let t := 1 - r ^ 2
    let L := 2 * t * (t ^ 2 + t - 1)
    let D := 6 + 2 * t - 8 * t ^ 2 - 2 * t ^ 3
    let U := 4 - r - 2 * r ^ 2
    u * c = 1 ∧ (r - 1) * (u - 1) = c ∧ (r ^ 2 - 1) * (u - 1) = 1 ∧
    row23 (r - 1) c u t (3 + r - 5 * r ^ 2) (3 + 7 * r - 6 * r ^ 2) ∧
    row23 (r ^ 2 - 1) c u (1 + 3 * r - 3 * r ^ 2)
      (-5 + 3 * r - 3 * r ^ 2) (3 - 37 * r + 14 * r ^ 2) ∧
    (∀ A B : K, 3 * (A + B) = 3 + r - 5 * r ^ 2 - c ^ 3 →
      3 * (A * B - 3) = -5 + 3 * r - 3 * r ^ 2 - 1 → A = t ∧ B = t) ∧
    3 + 7 * r - 6 * r ^ 2 - (4 - 2 * c ^ 3 + c ^ 6) = 3 * (-6 + 4 * r) ∧
    L = 4 * r - 2 * r ^ 2 ∧ L ≠ 0 ∧
    (∀ T : K, L * T + D = -6 + 4 * r ↔ T = U) ∧
    U = r ^ 8 - 4 * r ^ 4 + 2 ∧
    (∀ S : K, S ^ 4 - 4 * S ^ 2 + 2 - U =
      (S - r ^ 2) * (S + r ^ 2) * (S ^ 2 + r ^ 4 - 4)) ∧
    (∀ W : K, W ^ 8 - U * W ^ 4 + 1 =
      (W ^ 2 - r ^ 2 * W + 1) * (W ^ 2 + r ^ 2 * W + 1) *
        (W ^ 4 + (r ^ 4 - 2) * W ^ 2 + 1)) ∧
    (∀ W : K, W ≠ 0 → L * (W ^ 4 + (W⁻¹) ^ 4) + D = -6 + 4 * r →
      W ^ 4 + (W⁻¹) ^ 4 = U ∧ W ^ 8 - U * W ^ 4 + 1 = 0)

/-! ## VII. General dyadic, valuation, reciprocity, and phase-extension machinery -/

def Ultra7 (N : ℚ → ℝ) : Prop :=
  N 1 = 1 ∧ (∀ x y, N (x * y) = N x * N y) ∧
    ∀ x y, N (x + y) ≤ max (N x) (N y)

def Peak7 {K I : Type} [CommRing K] (N : K → ℝ) (x a b : I → K)
    (e : K) (M : ℝ) : Prop :=
  (∃ i, N (x i) = M) ∧ N e < 1 ∧
  ∀ i, 0 ≤ N (x i) ∧ N (x i) ≤ M ∧ (∃ j, x i * x j = 1) ∧
    x i ^ 4 = a i + e * b i ∧ N (a i) ≤ 1 ∧ 0 ≤ N e ∧ N (b i) ≤ M ^ 4

def Rec7 (K : Type) {V : Type} [Field K] [AddCommGroup V] [Module K V]
    (f : ℤ → V) : Prop :=
  ∀ n, ∃ a b c d : K, a ≠ 0 ∧
    f (n + 4) = a • f n + (b • f (n + 1) + (c • f (n + 2) + d • f (n + 3)))

def Spec_VII1 : Prop :=
  (∀ (K I : Type) [CommRing K] (N : K → ℝ) (x a b : I → K) (e : K) (M : ℝ),
    N 1 = 1 → (∀ u v, N (u * v) = N u * N v) →
    (∀ u v, N (u + v) ≤ max (N u) (N v)) →
    Peak7 N x a b e M → ∀ i, N (x i) = 1) ∧
  (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (d : ℕ)
    (v : (Fin d → ℤ) → V),
    Submodule.span K (Set.range v) = ⊤ →
    (∀ a i, Rec7 K (fun n => v (Function.update a i n))) →
    Module.finrank K V ≤ 4 ^ d) ∧
  (∃ N : ℚ → ℝ, Ultra7 N ∧
    Peak7 N (fun _ : Unit => 1) (fun _ => 1) (fun _ => 0) 0 1) ∧
  (∃ v : (Fin 1 → ℤ) → ℚ, Submodule.span ℚ (Set.range v) = ⊤ ∧
    ∀ a i, Rec7 ℚ (fun n => v (Function.update a i n)))

def Spec_VII2 : Prop :=
  (∀ (R M I : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (D : I → R) (v : I → M) (w : R),
    w ∈ Ideal.span (Set.range D) → Function.Bijective (fun x : M => w • x) →
    (∀ i j, D i • v j = D j • v i) →
    ∃! x : M, ∀ i, D i • x = v i) ∧
  (∃ x : ℚ, (2 : ℚ) • x = (6 : ℚ) ∧ (3 : ℚ) • x = (9 : ℚ))

def Spec_VII3 : Prop :=
  (∀ (R M I : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (D : I → R) (v : I → M) (S : Set I) (N : Submodule R M),
    Ideal.span (D '' S) = Ideal.span (Set.range D) →
    (∀ i j, D i • v j = D j • v i) →
    (∀ x, (∀ i, D i • x = 0) → x ∈ N) →
    (∀ i ∈ S, v i ∈ N) → ∀ i, v i ∈ N) ∧
  (∀ (R : Type) [CommRing R] (J I : Ideal R), J ≤ I →
    (J = I ↔ ∀ (T : Type) [CommRing T] (f : R →+* T),
      (∀ x ∈ J, f x = 0) → ∀ x ∈ I, f x = 0)) ∧
  ((4 : ZMod 4) = 0 ∧ (2 : ZMod 4) ≠ 0)

def Spec_VII4 : Prop :=
  (∀ (G H : Type) [Group G] [Group H] (p : G →* H) (U : Subgroup G),
    (∃ g, p g ≠ 1) → (∀ g, p g ≠ 1 → g ∈ U) → U = ⊤) ∧
  (∃ g : Multiplicative (ZMod 2), g ≠ 1)

def comm7 {G : Type} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

def Sheets7 {G : Type} [Group G] (W J L : Subgroup G) : Prop :=
  (∀ g : G, ∃ k ∈ J ⊔ L, ∃ w ∈ W, g = k * w) ∧
  (∀ w ∈ W, ∀ j ∈ J, w * j * w⁻¹ ∈ J) ∧
  (∀ w ∈ W, ∀ l ∈ L, w * l * w⁻¹ ∈ L) ∧
  (∀ w ∈ W, ∀ z ∈ W, comm7 w z ∈ J) ∧
  (∀ l ∈ L, ∃ j ∈ J, ∃ c : G, l = c * j * c⁻¹)

def Spec_VII5 : Prop :=
  (∀ (G X : Type) [Group G] [MulAction G X] (W J L : Subgroup G),
    Sheets7 W J L → ∀ x : X, (∀ j ∈ J, j • x = x) →
      ((∀ l ∈ L, l • x = x) ↔ ∀ a b : G, comm7 a b • x = x)) ∧
  Sheets7 (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥ ⊥

def phaseMul7 {Q : Type} [AddCommGroup Q] {w : ℕ} (c : Q → Q → ZMod w)
    (x y : Q × ZMod w) : Q × ZMod w :=
  (x.1 + y.1, x.2 + y.2 + c x.1 y.1)

def Phase7 {B Q : Type} [AddCommGroup B] [AddCommGroup Q] {w : ℕ}
    (p : B →+ Q) (t : B → ZMod w) (c : Q → Q → ZMod w) : Prop :=
  Function.Surjective p ∧ t 0 = 0 ∧
  ∀ x y, t (x + y) = t x + t y + c (p x) (p y)

def Spec_VII6 : Prop :=
  (∀ (B Q : Type) [AddCommGroup B] [AddCommGroup Q] [Fintype B]
    (w : ℕ) (p : B →+ Q) (t : B → ZMod w) (c : Q → Q → ZMod w),
    0 < w → Phase7 p t c →
    (∀ x, c 0 x = 0) ∧ (∀ x y, c x y = c y x) ∧
    (∀ x y z, c x y + c (x + y) z = c y z + c x (y + z)) ∧
    (∀ x y z, phaseMul7 c (phaseMul7 c x y) z =
      phaseMul7 c x (phaseMul7 c y z)) ∧
    ((∃ u : Q → ZMod w, ∀ x y, c x y = u x + u y - u (x + y)) ↔
      ∀ x : B, p ((w : ℤ) • x) = 0 → t ((w : ℤ) • x) = 0)) ∧
  (∃ (p : ZMod 2 →+ ZMod 2) (t : ZMod 2 → ZMod 2),
    Phase7 p t (fun _ _ => 0) ∧ t 1 ≠ 0)

def Spec_VII7 : Prop :=
  (∀ (R : Type) [CommRing R] (n m r s x y z : R), n * r = 1 → m * s = 1 →
    r * s * (m * x + n * y + n * m * z) = r * x + s * y + z) ∧
  ((265 : ZMod 18) * 13 = 7 ∧ (17 : ZMod 18) * 17 = 1 ∧ (5 : ZMod 18) * 11 = 1)

end

end Hilbert12.Spec

end
