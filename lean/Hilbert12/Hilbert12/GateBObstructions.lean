module

public import Hilbert12.Spec
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace Hilbert12.GateBObstructions

open Hilbert12.Spec
open scoped BigOperators Matrix

noncomputable section

/-! ## V.1. Commutators and signed products -/

private abbrev Label := Fin 3 × Bool × Bool

private def signValue (b : Bool) : ℤ :=
  if b then 1 else -1

private def endpoints : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 2)]

private def exponentCode (p : Label) : Fin 3 → ℤ :=
  let a := signValue p.2.1
  let b := signValue p.2.2
  ![![a, b, 0], ![a, 0, b], ![0, a, b]] p.1

private theorem endpoints_lt :
    ∀ k : Fin 3, (endpoints k).1 < (endpoints k).2 := by
  decide

private theorem endpoints_cover :
    ∀ i j : Fin 3, i < j → ∃ k : Fin 3, endpoints k = (i, j) := by
  decide

private theorem exponentCode_unique :
    ∀ p q : Label,
      exponentCode p 0 = exponentCode q 0 →
      exponentCode p 1 = exponentCode q 1 →
      exponentCode p 2 = exponentCode q 2 →
      p = q := by
  decide +kernel

private theorem signValue_cases (n : ℤ) (b : Bool) :
    signValue b * n = n ∨ signValue b * n = -n := by
  cases b <;> simp [signValue]

private theorem signValue_exists (n a : ℤ) (h : a = n ∨ a = -n) :
    ∃ b : Bool, signValue b * n = a := by
  rcases h with h | h
  · exact ⟨true, by simp [signValue, h]⟩
  · exact ⟨false, by simp [signValue, h]⟩

private theorem twelveProducts
    (K : Type) [Field K] (x : Fin 3 → Kˣ)
    (hind : ∀ a : Fin 3 → ℤ, IsOfFinOrder (∏ i, x i ^ a i) → ∀ i, a i = 0)
    (n : ℤ) (hn : n ≠ 0) :
    Set.ncard
      {z : Kˣ | ∃ i j : Fin 3, i < j ∧
        ∃ a b : ℤ, (a = n ∨ a = -n) ∧ (b = n ∨ b = -n) ∧
          z = x i ^ a * x j ^ b} = 12 := by
  let F : Label → Kˣ := fun p =>
    ∏ k, x k ^ (exponentCode p k * n)
  have hval (p : Label) :
      F p =
        x (endpoints p.1).1 ^ (signValue p.2.1 * n) *
        x (endpoints p.1).2 ^ (signValue p.2.2 * n) := by
    rcases p with ⟨k, b, c⟩
    fin_cases k <;>
      simp [F, endpoints, exponentCode, Fin.prod_univ_three]
  have hinj : Function.Injective F := by
    intro p q hpq
    let d : Fin 3 → ℤ := fun k =>
      exponentCode p k * n - exponentCode q k * n
    have hd : (∏ k, x k ^ d k) = 1 := by
      have hdiv :
          (∏ k, x k ^ (exponentCode p k * n)) /
            (∏ k, x k ^ (exponentCode q k * n)) = 1 :=
        div_eq_one.mpr hpq
      rw [← Finset.prod_div_distrib] at hdiv
      simpa only [d, zpow_sub, div_eq_mul_inv] using hdiv
    have hz : ∀ k, d k = 0 := by
      apply hind d
      rw [hd]
      exact IsOfFinOrder.one
    have he (k : Fin 3) : exponentCode p k = exponentCode q k :=
      mul_right_cancel₀ hn (sub_eq_zero.mp (hz k))
    exact exponentCode_unique p q (he 0) (he 1) (he 2)
  have hrange :
      {z : Kˣ | ∃ i j : Fin 3, i < j ∧
        ∃ a b : ℤ, (a = n ∨ a = -n) ∧ (b = n ∨ b = -n) ∧
          z = x i ^ a * x j ^ b} = Set.range F := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨i, j, hij, a, b, ha, hb, rfl⟩
      obtain ⟨k, hk⟩ := endpoints_cover i j hij
      obtain ⟨u, hu⟩ := signValue_exists n a ha
      obtain ⟨v, hv⟩ := signValue_exists n b hb
      refine ⟨(k, u, v), ?_⟩
      rw [hval]
      change x (endpoints k).1 ^ (signValue u * n) *
        x (endpoints k).2 ^ (signValue v * n) = _
      rw [hk, hu, hv]
    · rintro ⟨p, rfl⟩
      exact ⟨(endpoints p.1).1, (endpoints p.1).2, endpoints_lt p.1,
        signValue p.2.1 * n, signValue p.2.2 * n,
        signValue_cases n p.2.1, signValue_cases n p.2.2, hval p⟩
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp [Label]

theorem proof_V1_MetabelianCommutatorAnd12Conjugates :
    Hilbert12.Spec.Spec_V1_MetabelianCommutatorAnd12Conjugates := by
  unfold Spec_V1_MetabelianCommutatorAnd12Conjugates
  refine ⟨?_, ?_, ?_, twelveProducts⟩
  · intro G H _ _ f hm a b c d
    simp only [grpComm, map_mul, map_inv]
    exact hm (f a) (f b) (f c) (f d)
  · refine ⟨?_, ?_, ?_⟩
    all_goals
      apply Equiv.ext
      rintro ⟨k, b⟩
      fin_cases k <;> cases b <;> decide +kernel
  · intro K _ x y T hx hy
    field_simp
    ring

/-! ## V.2. Tensor determinant and invariant forms -/

private abbrev Small := Matrix (Fin 3) (Fin 3) ℤ

private abbrev Blocks := Matrix (Fin 3) (Fin 3) Small

private abbrev TensorIndex := Fin 3 × Fin 3

private def pack (A : Blocks) : Matrix TensorIndex TensorIndex ℤ :=
  Matrix.of fun i j => A i.1 j.1 i.2 j.2

private theorem pack_mul (A B : Blocks) :
    pack (A * B) = pack A * pack B := by
  apply Matrix.ext
  rintro ⟨i, r⟩ ⟨j, s⟩
  simp only [pack, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.add_apply]

private theorem detPackUpper (A : Blocks)
    (h : ∀ i j : Fin 3, j < i → A i j = 0) :
    (pack A).det = ∏ i, (A i i).det := by
  have ht : (pack A).BlockTriangular Prod.fst := by
    rintro ⟨i, r⟩ ⟨j, s⟩ hij
    exact congrArg (fun M : Small => M r s) (h i j hij)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let e : Fin 3 ≃ {p : TensorIndex // p.1 = i} :=
    { toFun := fun j => ⟨(i, j), rfl⟩
      invFun := fun p => p.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, ha⟩
        change a = i at ha
        subst a
        rfl }
  exact (Matrix.det_submatrix_equiv_self e
    ((pack A).toSquareBlock Prod.fst i)).symm

private theorem detPackLower (A : Blocks)
    (h : ∀ i j : Fin 3, i < j → A i j = 0) :
    (pack A).det = ∏ i, (A i i).det := by
  let B : Blocks := Matrix.of fun i j => (A j i)ᵀ
  have he : (pack A)ᵀ = pack B := rfl
  have hb : ∀ i j : Fin 3, j < i → B i j = 0 := by
    intro i j hij
    change (A j i)ᵀ = 0
    rw [h j i hij, Matrix.transpose_zero]
  rw [← Matrix.det_transpose (pack A), he, detPackUpper B hb]
  apply Finset.prod_congr rfl
  intro i _
  exact Matrix.det_transpose (A i i)

set_option maxHeartbeats 2000000 in
-- Block-LU reduction of 9x9 Kronecker companion matrix over Z
private theorem tensorDet (a b : ℤ) :
    (Matrix.kroneckerMap (· * ·) (cubicUnitMat a b) (cubicUnitMat a b) - 1).det =
      (a - b) ^ 3 * (a + b + 2) := by
  let U := cubicUnitMat a b
  let T : Blocks :=
    !![-1, 0, U;
       U, -1, (-b) • U;
       0, U, a • U - 1]
  let L : Blocks :=
    !![1, 0, 0;
       U, 1, 0;
       U * U, U, 1]
  let D : Small := U * U * U + U * ((-b) • U) + (a • U - 1)
  let R : Blocks :=
    !![-1, 0, U;
       0, -1, U * U + (-b) • U;
       0, 0, D]
  have ht : Matrix.kroneckerMap (· * ·) U U - 1 = pack T := by
    apply Matrix.ext
    rintro ⟨i, r⟩ ⟨j, s⟩
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [pack, T, U, cubicUnitMat]
  have hl : ∀ i j : Fin 3, i < j → L i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hr : ∀ i j : Fin 3, j < i → R i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hmul : L * T = R := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [L, T, R, D, Matrix.mul_apply, Fin.sum_univ_three]
  have hL : (pack L).det = 1 := by
    rw [detPackLower L hl, Fin.prod_univ_three]
    change (1 : Small).det * (1 : Small).det * (1 : Small).det = 1
    simp
  have hD : D.det = (a - b) ^ 3 * (a + b + 2) := by
    simp [D, U, cubicUnitMat, Matrix.det_fin_three]
    ring
  change (Matrix.kroneckerMap (· * ·) U U - 1).det = _
  rw [ht, ← one_mul (pack T).det, ← hL, ← Matrix.det_mul,
    ← pack_mul, hmul, detPackUpper R hr, Fin.prod_univ_three]
  change (-1 : Small).det * (-1 : Small).det * D.det = _
  rw [hD, Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
  ring

private theorem characterSum
    (G : Type) [CommGroup G] (N : Finset G) (χ : G →* ℂˣ)
    (h : ∃ a ∈ N, (∀ n, n ∈ N ↔ a * n ∈ N) ∧ χ a ≠ 1) :
    (∑ n ∈ N, (χ n : ℂ)) = 0 := by
  obtain ⟨a, _, ha, hχ⟩ := h
  have he :
      (χ a : ℂ) * (∑ n ∈ N, (χ n : ℂ)) = ∑ n ∈ N, (χ n : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => a * n) ?_ ?_ ?_ ?_
    · intro n hn
      exact (ha n).mp hn
    · intro n _ m _ hnm
      exact mul_left_cancel hnm
    · intro m hm
      refine ⟨a⁻¹ * m, (ha _).mpr ?_, ?_⟩
      · simpa using hm
      · simp
    · intro n _
      rw [map_mul, Units.val_mul]
  have hne : (χ a : ℂ) ≠ 1 := fun e => hχ (Units.ext e)
  have hz : ((χ a : ℂ) - 1) * (∑ n ∈ N, (χ n : ℂ)) = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private theorem flattenForm
    (V M : Matrix (Fin 3) (Fin 3) ℚ) :
    (Matrix.kroneckerMap (· * ·) V V)ᵀ.mulVec
      (fun p : TensorIndex => M p.1 p.2) =
      fun p : TensorIndex => (Vᵀ * M * V) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem invariantForm (a b : ℤ) (hab : a ≠ b) (hs : a + b + 2 ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) ℚ) :
    let V := (cubicUnitMat a b).map (Int.cast : ℤ → ℚ)
    V.transpose * M * V = M ↔ M = 0 := by
  let V := (cubicUnitMat a b).map (Int.cast : ℤ → ℚ)
  let P := Matrix.kroneckerMap (· * ·) V V
  change Vᵀ * M * V = M ↔ M = 0
  have hc :
      P - 1 =
        (Matrix.kroneckerMap (· * ·) (cubicUnitMat a b) (cubicUnitMat a b) - 1).map
          (Int.cast : ℤ → ℚ) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [P, V, h]
  have hd : (Pᵀ - 1).det ≠ 0 := by
    have ht : Pᵀ - 1 = (P - 1)ᵀ := by simp
    rw [ht, Matrix.det_transpose, hc, ← Int.cast_det, tensorDet]
    exact_mod_cast mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr hab)) hs
  have hinj : Function.Injective (Pᵀ - 1).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  constructor
  · intro h
    let v : TensorIndex → ℚ := fun p => M p.1 p.2
    have hv : Pᵀ.mulVec v = fun p => (Vᵀ * M * V) p.1 p.2 :=
      flattenForm V M
    have hz : v = 0 := by
      apply hinj
      rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.one_mulVec, hv, h]
      exact sub_self v
    apply Matrix.ext
    intro i j
    exact congrFun hz (i, j)
  · rintro rfl
    simp

private theorem symplectic (a b c d : ℤ) :
    let J : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
    A.transpose * J * A = (a * d - b * c) • J := by
  dsimp
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem proof_V2_DE005NormAnnihilationAndTensorDet :
    Hilbert12.Spec.Spec_V2_DE005NormAnnihilationAndTensorDet := by
  unfold Spec_V2_DE005NormAnnihilationAndTensorDet
  refine ⟨characterSum, tensorDet, invariantForm, ?_⟩
  exact symplectic

/-! ## V.3. Rank bounds over the rationals -/

private def rat {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℚ :=
  A.map (Int.cast : ℤ → ℚ)

private def vertical {m n k : Type} (A : Matrix m n ℤ) (B : Matrix k n ℤ) :
    Matrix (m ⊕ k) n ℤ :=
  Matrix.of fun i j => Sum.elim (fun r => A r j) (fun r => B r j) i

private theorem ratVertical {m n k : Type} (A : Matrix m n ℤ) (B : Matrix k n ℤ) :
    rat (vertical A B) = stackRat A B := by
  apply Matrix.ext
  rintro (i | i) j <;> rfl

private theorem ratMinor {m n : Type} [Fintype n] {k : ℕ}
    (A : Matrix m n ℤ) (r : Fin k → m) (c : Fin k → n)
    (h : (A.submatrix r c).det ≠ 0) :
    k ≤ (rat A).rank := by
  have hd : ((rat A).submatrix r c).det ≠ 0 := by
    change ((A.submatrix r c).map (Int.cast : ℤ → ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast h
  have hl := (rat A).rank_submatrix_le r c
  rwa [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hl

private theorem triBound {m n : Type} [Fintype n] {k : ℕ}
    (A : Matrix m n ℤ) (r : Fin k → m) (c : Fin k → n)
    (h : ∀ i j, i < j → A (r i) (c j) = 0)
    (hd : ∀ i, A (r i) (c i) ≠ 0) :
    k ≤ (rat A).rank := by
  have ht : (A.submatrix r c).IsLowerTriangular := by
    intro i j hij
    exact h i j hij
  apply ratMinor A r c
  exact (Matrix.IsLowerTriangular.det_ne_zero_iff ht).mpr hd

private theorem ratRankAdd {m n k : Type} [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (B : Matrix n k ℤ) (h : A * B = 0) :
    (rat A).rank + (rat B).rank ≤ Fintype.card n := by
  have hp : rat A * rat B = 0 := by
    apply Matrix.ext
    intro i j
    have he := congrArg (fun C : Matrix m k ℤ => (C i j : ℚ)) h
    simpa [rat, Matrix.mul_apply] using he
  have hr := Matrix.rank_mul_ge (rat A) (rat B)
  rwa [hp, Matrix.rank_zero, zero_add] at hr

private def grid : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, 0, 0;
     -1, 0, 1, 0;
     0, -1, 0, 1;
     0, 0, -1, 1]

private def firstRow : Matrix (Fin 1) (Fin 4) ℤ :=
  !![1, 0, 0, 0]

private def triangle : Matrix (Fin 2) (Fin 3) ℤ :=
  !![1, 1, -1; -1, 1, 0]

private def gridKernel : Matrix (Fin 4) (Fin 1) ℤ :=
  Matrix.of fun _ _ => 1

private def gridRows : Fin 4 → Fin 4 ⊕ Fin 1 :=
  ![.inr 0, .inl 0, .inl 1, .inl 2]

private theorem gridFacts :
    (rat grid).rank = 3 ∧
    (stackRat grid firstRow).rank = 4 ∧
    (rat triangle).rank = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hl : 3 ≤ (rat grid).rank :=
      triBound grid ![0, 1, 2] ![1, 2, 3] (by decide) (by decide)
    have hk : 1 ≤ (rat gridKernel).rank :=
      triBound gridKernel (fun _ : Fin 1 => 0) id (by decide) (by decide)
    have hz : grid * gridKernel = 0 := by
      apply Matrix.ext
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
      decide
    have hu := ratRankAdd grid gridKernel hz
    rw [Fintype.card_fin] at hu
    omega
  · rw [← ratVertical]
    apply le_antisymm
    · simpa using (rat (vertical grid firstRow)).rank_le_card_width
    · exact triBound (vertical grid firstRow) gridRows id (by decide) (by decide)
  · apply le_antisymm
    · simpa using (rat triangle).rank_le_card_height
    · apply ratMinor triangle id ![0, 1]
      rw [Matrix.det_fin_two]
      decide

/-! ## Odd eigenspace of a free involution -/

private theorem oddDimension
    {G : Type} [Group G] [Fintype G] (j : G)
    (hj : j * j = 1) (hne : j ≠ 1)
    (P : (G → ℚ) →ₗ[ℚ] (G → ℚ))
    (hP : ∀ f g, P f g = f (j * g) + f g) :
    2 * Module.finrank ℚ (LinearMap.ker P) = Fintype.card G := by
  let e := Fintype.equivFin G
  let s : G → ℚ := fun g => if e g < e (j * g) then 1 else -1
  have hs (g : G) : s (j * g) = -s g := by
    have h : e g ≠ e (j * g) := by
      intro he
      apply hne
      exact mul_right_cancel ((e.injective he).symm.trans (one_mul g).symm)
    dsimp only [s]
    rw [← mul_assoc, hj, one_mul]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hgt, not_lt.mpr hgt.le]
  have hs0 (g : G) : s g ≠ 0 := by
    dsimp only [s]
    split <;> norm_num
  have hs2 (f : G → ℚ) : (fun g => s g * (s g * f g)) = f := by
    funext g
    dsimp only [s]
    split <;> simp
  let E : (G → ℚ) ≃ₗ[ℚ] (G → ℚ) :=
    { toFun := fun f g => s g * f g
      invFun := fun f g => s g * f g
      left_inv := hs2
      right_inv := hs2
      map_add' := by
        intro f h
        funext g
        exact mul_add (s g) (f g) (h g)
      map_smul' := by
        intro c f
        funext g
        exact mul_left_comm (s g) c (f g) }
  have heven (f : G → ℚ) :
      f ∈ LinearMap.range P ↔ ∀ g, f (j * g) = f g := by
    constructor
    · rintro ⟨u, rfl⟩ g
      rw [hP, hP, ← mul_assoc, hj, one_mul, add_comm]
    · intro hf
      refine ⟨fun g => f g / 2, ?_⟩
      funext g
      rw [hP, hf]
      ring
  have heq :
      (LinearMap.ker P).comap (E : (G → ℚ) →ₗ[ℚ] (G → ℚ)) =
        LinearMap.range P := by
    apply Submodule.ext
    intro f
    rw [heven]
    change P (E f) = 0 ↔ ∀ g, f (j * g) = f g
    rw [funext_iff]
    apply forall_congr'
    intro g
    rw [hP]
    change s (j * g) * f (j * g) + s g * f g = 0 ↔ f (j * g) = f g
    rw [hs, neg_mul, add_comm, ← sub_eq_add_neg, ← mul_sub, mul_eq_zero,
      or_iff_right (hs0 g), sub_eq_zero, eq_comm]
  have hdim := (E.ofSubmodule' (LinearMap.ker P)).finrank_eq
  rw [heq] at hdim
  have hr := P.finrank_range_add_finrank_ker
  rw [hdim, Module.finrank_pi, ← two_mul] at hr
  exact hr

/-! ## Laurent separation by translations on the circle -/

private def monoVal {n : ℕ} (a : Fin n → ℤ) (z : Fin n → ℂˣ) : ℂ :=
  ((∏ i, z i ^ a i : ℂˣ) : ℂ)

private theorem monoVal_mul {n : ℕ} (a : Fin n → ℤ) (z w : Fin n → ℂˣ) :
    monoVal a (z * w) = monoVal a z * monoVal a w := by
  simp only [monoVal, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, Units.val_mul]

private theorem monoVal_ne {n : ℕ} (a : Fin n → ℤ) (z : Fin n → ℂˣ) :
    monoVal a z ≠ 0 :=
  Units.ne_zero (∏ i, z i ^ a i : ℂˣ)

private theorem separateExponents {n : ℕ} {a b : Fin n → ℤ} (hab : a ≠ b) :
    ∃ z : Fin n → ℂˣ, (∀ i, ‖(z i : ℂ)‖ = 1) ∧ monoVal a z ≠ monoVal b z := by
  have hex : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨i, hi⟩ := hex
  let d := a i - b i
  have hd : d ≠ 0 := sub_ne_zero.mpr hi
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  let w := Circle.exp (Real.pi / (d : ℝ))
  have hw : w ^ d ≠ 1 := by
    have he : (d : ℝ) * (Real.pi / (d : ℝ)) = Real.pi := by
      rw [mul_comm, div_mul_cancel₀ _ hd']
    dsimp only [w]
    rw [← Circle.exp_intCast_mul, he]
    exact Circle.exp_pi_ne_one
  let z : Fin n → ℂˣ := fun j => if j = i then Circle.toUnits w else 1
  have heval (k : Fin n → ℤ) : monoVal k z = ((w ^ k i : Circle) : ℂ) := by
    unfold monoVal
    rw [Finset.prod_eq_single i]
    · have hz : z i = Circle.toUnits w := by simp [z]
      rw [hz]
      exact congrArg (fun u : ℂˣ => (u : ℂ)) (map_zpow Circle.toUnits w (k i)).symm
    · intro j _ hji
      simp [z, hji]
    · simp
  refine ⟨z, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · simp [z, hji]
    · simp [z, hji]
  · intro h
    rw [heval, heval] at h
    have hpow : w ^ a i = w ^ b i := Circle.ext h
    apply hw
    dsimp only [d]
    rw [zpow_sub, hpow]
    simp

private theorem laurentSeparation (n : ℕ)
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (u : Fin n → ℂˣ)
    (h : ∀ z : Fin n → ℂˣ, (∀ i, ‖(z i : ℂ)‖ = 1) →
      (∑ a ∈ S, c a * monoVal a (u * z)) = 0) :
    ∀ a ∈ S, c a = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert b S hb ih =>
    have hs (a : Fin n → ℤ) (ha : a ∈ S) : c a = 0 := by
      have hab : a ≠ b := by
        intro he
        exact hb (he ▸ ha)
      obtain ⟨w, hw, hsep⟩ := separateExponents hab
      let d : (Fin n → ℤ) → ℂ :=
        fun k => c k * (monoVal k w - monoVal b w)
      have hd (z : Fin n → ℂˣ) (hz : ∀ i, ‖(z i : ℂ)‖ = 1) :
          (∑ k ∈ S, d k * monoVal k (u * z)) = 0 := by
        have hzw : ∀ i, ‖((z * w) i : ℂ)‖ = 1 := by
          intro i
          rw [Pi.mul_apply, Units.val_mul, norm_mul, hz, hw, one_mul]
        have hh : (∑ k ∈ insert b S, d k * monoVal k (u * z)) = 0 := by
          calc
            _ = (∑ k ∈ insert b S, c k * monoVal k (u * (z * w))) -
                (∑ k ∈ insert b S, c k * monoVal k (u * z)) * monoVal b w := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro k _
              rw [← mul_assoc u z w, monoVal_mul k (u * z) w]
              dsimp only [d]
              ring
            _ = 0 := by rw [h _ hzw, h z hz, zero_mul, sub_zero]
        rw [Finset.sum_insert hb] at hh
        have hdb : d b = 0 := by simp [d]
        rwa [hdb, zero_mul, zero_add] at hh
      have ha0 := ih d hd a ha
      exact (mul_eq_zero.mp ha0).resolve_right (sub_ne_zero.mpr hsep)
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have hh := h 1 (fun _ => by simp)
      have ht : (∑ k ∈ S, c k * monoVal k (u * 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [hs k hk, zero_mul]
      rw [Finset.sum_insert hb, ht, add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right (monoVal_ne _ _)
    · exact hs a ha

/-! ## Integral elimination certificates for the three maximal minors -/

private abbrev Nine := Matrix (Fin 9) (Fin 9) ℤ

private def rowsA : Fin 9 → ℕ :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8]

private def colsA : Fin 9 → ℕ :=
  ![3, 4, 5, 6, 7, 8, 9, 10, 11]

private def rowsB : Fin 9 → ℕ :=
  ![0, 1, 6, 9, 10, 12, 13, 14, 15]

private def colsB : Fin 9 → ℕ :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8]

private def rowsC : Fin 9 → ℕ :=
  ![0, 1, 9, 10, 12, 13, 2, 3, 6]

private def colsC : Fin 9 → ℕ :=
  ![0, 1, 3, 4, 6, 7, 2, 5, 9]

private def leftB : Nine :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     -17, -2, 17, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, -17, -2, 17, 0, 0, 0;
     0, 0, 0, 17, 1, -17, 1, 0, 0;
     0, 0, 0, 0, 2456, 17, -2457, 289, 0;
     0, 0, 0, 41752, 4912, -41735, -1, 289, 41752]

private def leftC : Nine :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, -17, -2, 17, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 1, 0, 0, 0;
     -17, -1, 0, 0, -14, 0, 289, 0, 0;
     -289, 0, -238, -14, 0, 0, 0, 289, 0;
     0, -83521, 584528, 34384, -584528, -34398, -4913, -709784, 710073]

private theorem detByElimination (A L : Nine) (d : ℤ)
    (hl : ∀ i j, i < j → L i j = 0)
    (hu : ∀ i j, j < i → (L * A) i j = 0)
    (hn : (∏ i, L i i) ≠ 0)
    (hd : (∏ i, (L * A) i i) = (∏ i, L i i) * d) :
    A.det = d := by
  have hlo : L.IsLowerTriangular := by
    intro i j hij
    exact hl i j hij
  have hup : (L * A).IsUpperTriangular := by
    intro i j hij
    exact hu i j hij
  have hL := Matrix.det_of_isLowerTriangular L hlo
  have hne : L.det ≠ 0 := by rwa [hL]
  apply mul_left_cancel₀ hne
  rw [← Matrix.det_mul, Matrix.det_of_isUpperTriangular hup, hL]
  exact hd

set_option maxHeartbeats 1000000 in
-- Exact 9x9 diagonal evaluation of first -931 maximal minor
private theorem minorA :
    (minor931 rowsA colsA).det = -20661046784 := by
  have h : minor931 rowsA colsA = (-14 : ℤ) • (1 : Nine) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  rw [h, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
  decide

set_option maxHeartbeats 4000000 in
-- Fraction-free triangular elimination of second 9x9 maximal minor
private theorem minorB :
    (minor931 rowsB colsB).det = 5678272 := by
  refine detByElimination (minor931 rowsB colsB) leftB 5678272 ?_ ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)
  · intro i j hij
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    decide +kernel
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide +kernel

set_option maxHeartbeats 4000000 in
-- Fraction-free triangular elimination of third 9x9 maximal minor
private theorem minorC :
    (minor931 rowsC colsC).det = -113288 := by
  refine detByElimination (minor931 rowsC colsC) leftC (-113288) ?_ ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)
  · intro i j hij
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    decide +kernel
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide +kernel

/-! ## Rational ranks of the smoothing matrices -/

private abbrev BlockIndex := Fin 4 × Fin 3

private abbrev EdgeIndex := Fin 6 × Fin 3

private abbrev RawRow := BlockIndex ⊕ (Fin 3 × Fin 3)

private abbrev RawCol := Fin 4 × Bool × Fin 3

private def ix3 (i : ℕ) : Fin 3 :=
  ⟨i % 3, Nat.mod_lt _ (by decide)⟩

private def edgeAt (i : ℕ) : EdgeIndex :=
  (⟨(i / 3) % 6, Nat.mod_lt _ (by decide)⟩, ix3 i)

private def blockAt (i : ℕ) : BlockIndex :=
  (⟨(i / 3) % 4, Nat.mod_lt _ (by decide)⟩, ix3 i)

set_option maxHeartbeats 2000000 in
-- Finite 18x12 times 12x3 integer matrix annihilation check
private theorem pairZero :
    pairMatrix931 * kernelMatrix931 = 0 := by
  apply Matrix.ext
  rintro ⟨i, j⟩ k
  revert i j k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.sum_univ_three, Matrix.zero_apply]
  decide +kernel

private theorem kernelRank :
    (rat kernelMatrix931).rank = 3 := by
  apply le_antisymm
  · simpa using (rat kernelMatrix931).rank_le_card_width
  · exact triBound kernelMatrix931 (fun i => (0, i)) id
      (by decide +kernel) (by decide +kernel)

private theorem pairRank :
    (rat pairMatrix931).rank = 9 := by
  have hl : 9 ≤ (rat pairMatrix931).rank := by
    apply ratMinor pairMatrix931 (fun i => edgeAt (rowsA i))
      (fun i => blockAt (colsA i))
    change (minor931 rowsA colsA).det ≠ 0
    rw [minorA]
    decide
  have hu := ratRankAdd pairMatrix931 kernelMatrix931 pairZero
  rw [kernelRank, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hu
  omega

set_option maxHeartbeats 4000000 in
-- Finite 21x24 times 24x3 integer matrix annihilation check
private theorem rawZero :
    rawMatrix931 * rawKernel931 = 0 := by
  apply Matrix.ext
  rintro (⟨i, j⟩ | ⟨i, j⟩) k <;> revert i j k <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_four, Fin.sum_univ_three, Matrix.zero_apply] <;>
    decide +kernel

private def rawRowAt (i : ℕ) : RawRow :=
  if i < 9 then
    .inr (ix3 (i / 3), ix3 i)
  else
    .inl (blockAt (i - 9))

private def rawColAt (i : ℕ) : RawCol :=
  if i < 9 then
    ((ix3 (i / 3)).succ, false, ix3 i)
  else
    ((blockAt (i - 9)).1, true, (blockAt (i - 9)).2)

private def fullRowAt (i : Fin 24) : RawRow ⊕ Fin 3 :=
  if i.val < 3 then
    .inr (ix3 i.val)
  else
    .inl (rawRowAt (i.val - 3))

private def fullColAt (i : Fin 24) : RawCol :=
  if i.val < 3 then
    (0, false, ix3 i.val)
  else
    rawColAt (i.val - 3)

set_option maxHeartbeats 2000000 in
-- Finite 21x21 triangular rank witness on rawMatrix931
private theorem rawRank :
    (rat rawMatrix931).rank = 21 := by
  apply le_antisymm
  · simpa using (rat rawMatrix931).rank_le_card_height
  · exact triBound rawMatrix931 (fun i : Fin 21 => rawRowAt i.val)
      (fun i : Fin 21 => rawColAt i.val) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Finite 24x24 triangular rank witness on augmented rawMatrix931
private theorem fullRank :
    (stackRat rawMatrix931 rawTarget931).rank = 24 := by
  rw [← ratVertical]
  apply le_antisymm
  · simpa using (rat (vertical rawMatrix931 rawTarget931)).rank_le_card_width
  · exact triBound (vertical rawMatrix931 rawTarget931) fullRowAt fullColAt
      (by decide +kernel) (by decide +kernel)

/-! ## Binary rank certificates -/

private abbrev BinarySix := Matrix (Fin 6) (Fin 6) (ZMod 2)

private def binaryMatrix : Matrix EdgeIndex BlockIndex (ZMod 2) :=
  pairMatrix931.map (Int.cast : ℤ → ZMod 2)

private def binaryRows : Fin 6 → EdgeIndex :=
  fun i => edgeAt (![0, 1, 9, 10, 12, 13] i)

private def binaryCols : Fin 6 → BlockIndex :=
  fun i => blockAt (![0, 1, 3, 4, 6, 7] i)

private def binaryInverse : BinarySix :=
  !![1, 1, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 1;
     0, 0, 1, 1, 1, 1;
     0, 0, 0, 1, 0, 1]

private def binaryNullBlocks :
    Fin 4 → Matrix (Fin 3) (Fin 6) (ZMod 2) :=
  ![!![1, 0, 0, 0, 0, 0;
       1, 0, 0, 0, 0, 0;
       1, 0, 0, 0, 0, 0],
    !![0, 1, 0, 1, 0, 1;
       0, 1, 0, 0, 1, 1;
       0, 1, 0, 0, 0, 0],
    !![0, 0, 1, 1, 0, 1;
       0, 0, 1, 0, 1, 1;
       0, 0, 1, 0, 0, 0],
    !![0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1]]

private def binaryNull : Matrix BlockIndex (Fin 6) (ZMod 2) :=
  Matrix.of fun i j => binaryNullBlocks i.1 i.2 j

private def binaryNullRows : Fin 6 → BlockIndex :=
  fun i => blockAt (![0, 3, 4, 5, 6, 9] i)

private def binaryNullInverse : BinarySix :=
  !![1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 1, 1, 0, 0, 1;
     0, 1, 0, 1, 0, 1]

private theorem rankSix {m n : Type} [Fintype n]
    (A : Matrix m n (ZMod 2)) (r : Fin 6 → m) (c : Fin 6 → n)
    (B : BinarySix) (h : A.submatrix r c * B = 1) :
    6 ≤ A.rank := by
  have hh := Matrix.rank_mul_le_left (A.submatrix r c) B
  rw [h, Matrix.rank_one, Fintype.card_fin] at hh
  exact hh.trans (A.rank_submatrix_le r c)

set_option maxHeartbeats 1000000 in
-- Finite 6x6 inverse verification over ZMod 2
private theorem binaryLower :
    6 ≤ binaryMatrix.rank := by
  apply rankSix binaryMatrix binaryRows binaryCols binaryInverse
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 1000000 in
-- Finite 6x6 nullspace subblock inverse verification over ZMod 2
private theorem binaryNullLower :
    6 ≤ binaryNull.rank := by
  apply rankSix binaryNull binaryNullRows id binaryNullInverse
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 4000000 in
-- Finite 18x12 times 12x6 matrix annihilation over ZMod 2
private theorem binaryZero :
    binaryMatrix * binaryNull = 0 := by
  apply Matrix.ext
  rintro ⟨i, j⟩ k
  revert i j k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.sum_univ_three, Matrix.zero_apply]
  decide +kernel

private theorem binaryRank :
    binaryMatrix.rank = 6 := by
  have hl := binaryLower
  have hk := binaryNullLower
  have hu := Matrix.rank_mul_ge binaryMatrix binaryNull
  have hc : Fintype.card BlockIndex = 12 := by simp [BlockIndex]
  rw [binaryZero, Matrix.rank_zero, zero_add, hc] at hu
  omega

theorem proof_V3_ToricCorankAnd931SmithTorsion :
    Hilbert12.Spec.Spec_V3_ToricCorankAnd931SmithTorsion := by
  unfold Spec_V3_ToricCorankAnd931SmithTorsion
  refine ⟨gridFacts, ?_, ?_, pairZero, pairRank, kernelRank, rawZero, rawRank,
    fullRank, binaryRank, minorA, minorB, minorC, ?_⟩
  · intro G _ _ j hj hne
    apply oddDimension j hj hne
    intro f g
    rfl
  · intro n S c u h
    exact laurentSeparation n S c u h
  · decide

/-! ## V.4. Fourier inequalities -/

private theorem fourBound (r M : ℝ) (hr : r < 5 / 2) (_hM : 0 < M)
    (h : 2 * M ≤ r + M + 1 + M⁻¹) : M < 4 := by
  by_contra! hm
  have hi : M⁻¹ ≤ (1 : ℝ) / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hm
  linarith

private theorem sharpFourier (r M : ℝ) (hr : r = 1 + Real.sqrt 2)
    (hm : 1 ≤ M) (hp : M ^ 4 - 2 * r * M ^ 2 + 1 = 0) :
    M ^ 2 = 1 + Real.sqrt 2 + Real.sqrt (2 + 2 * Real.sqrt 2) := by
  subst r
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hm2 : 1 ≤ M ^ 2 := by nlinarith
  have he :
      (M ^ 2 - (1 + Real.sqrt 2)) ^ 2 = 2 + 2 * Real.sqrt 2 := by
    nlinarith only [hp, hs]
  have hpos : 0 ≤ M ^ 2 - (1 + Real.sqrt 2) := by
    by_contra! hneg
    have ha : 0 ≤ (M ^ 2 - 1) * (1 + Real.sqrt 2 - M ^ 2 + Real.sqrt 2) :=
      mul_nonneg (sub_nonneg.mpr hm2) (by linarith)
    nlinarith only [ha, he, hs, ht]
  rw [← he, Real.sqrt_sq hpos]
  ring

/-! ## Integral gerbe obstruction -/

private abbrev Lattice := Fin 3 → ℤ

private def volume (l m n : Lattice) : ℤ :=
  -(l 2 * m 0 * n 1)

private def bar (b : Lattice → Lattice → ℤ) (l m n : Lattice) : ℤ :=
  b m n - b (l + m) n + b l (m + n) - b l m

private def alt (f : Lattice → Lattice → Lattice → ℤ)
    (x y z : Lattice) : ℤ :=
  f x y z + f y z x + f z x y -
    f x z y - f z y x - f y x z

private theorem volumeCycle (l m n o : Lattice) :
    volume m n o - volume (l + m) n o + volume l (m + n) o -
      volume l m (n + o) + volume l m n = 0 := by
  simp only [volume, Pi.add_apply]
  ring

private theorem altBar (b : Lattice → Lattice → ℤ) (x y z : Lattice) :
    alt (bar b) x y z = 0 := by
  simp only [alt, bar]
  rw [add_comm y x, add_comm z x, add_comm z y]
  abel

private theorem volumeNonexact :
    ¬ ∃ b : Lattice → Lattice → ℤ, volume = bar b := by
  rintro ⟨b, hb⟩
  have h : alt volume ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] = -1 := by
    decide
  rw [hb, altBar] at h
  norm_num at h

/-! ## Winding and smoothing parity -/

private theorem winding (f : ℝ → ℝ) (hf : Continuous f)
    (hl : ∀ x : ℝ, ∃ n : ℤ, f x = (1 : ℝ) / 2 - x + n) :
    f 1 ≠ f 0 := by
  intro hper
  obtain ⟨n, hn⟩ := hl 0
  let g : ℝ → ℝ := fun x => f x - (1 / 2 - x)
  have hc : Continuous g := hf.sub (continuous_const.sub continuous_id)
  have hi : (n : ℝ) + 1 / 2 ∈ Set.Icc (g 0) (g 1) := by
    dsimp only [g]
    constructor <;> linarith
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn hi
  obtain ⟨k, hk⟩ := hl x
  dsimp only [g] at hx
  have he : (2 : ℝ) * k = 2 * n + 1 := by linarith
  have hei : (2 : ℤ) * k = 2 * n + 1 := by exact_mod_cast he
  omega

private theorem smoothingParity (z : ℂˣ) (c n : ℕ) (hc : 0 < c) :
    ((-z⁻¹) ^ n) ^ c / ((-((z ^ c)⁻¹)) ^ n) = (-1 : ℂˣ) ^ (n * (c - 1)) := by
  cases c with
  | zero => omega
  | succ m =>
    rw [← neg_one_mul (z⁻¹), ← neg_one_mul ((z ^ m.succ)⁻¹),
      div_eq_iff_eq_mul]
    simp only [mul_pow, ← inv_pow, ← pow_mul, Nat.succ_sub_one]
    rw [Nat.mul_comm m.succ n, Nat.mul_succ, pow_add, mul_assoc]

/-! ## Algebraic transfer and theta elimination -/

private theorem thetaAlgebraic (J s : ℂ)
    (h : J * (s ^ 2 * (1 - s) ^ 2) = 256 * (1 - s + s ^ 2) ^ 3)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hs : IsAlgebraic ℚ s) :
    IsAlgebraic ℚ J := by
  have hd : s ^ 2 * (1 - s) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hs0) (pow_ne_zero 2 (sub_ne_zero.mpr hs1.symm))
  have h1 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have h256 : IsAlgebraic ℚ (256 : ℂ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 256)
  have hs2 := hs.pow 2
  have ht := h1.sub hs
  have hnum := h256.mul ((ht.add hs2).pow 3)
  have hden := hs2.mul (ht.pow 2)
  rw [(eq_div_iff hd).mpr h, div_eq_mul_inv]
  exact hnum.mul hden.inv

private theorem nonlinearElimination
    (R : Type) [CommRing R] (u v w z A : R)
    (h1 : v ^ 2 - u * w = A * (1 - u * w * v ^ 2))
    (h2 : w ^ 2 - v * z = A * (1 - v * z * w ^ 2)) :
    (v ^ 2 - u * w) * (1 - v * z * w ^ 2) -
      (w ^ 2 - v * z) * (1 - u * w * v ^ 2) = 0 := by
  rw [h1, h2]
  ring

theorem proof_V4_FourierGerbeWindingAndShiftBoundary :
    Hilbert12.Spec.Spec_V4_FourierGerbeWindingAndShiftBoundary := by
  unfold Spec_V4_FourierGerbeWindingAndShiftBoundary
  exact ⟨⟨fourBound, sharpFourier⟩,
    ⟨volumeCycle, volumeNonexact⟩,
    ⟨winding, smoothingParity⟩,
    thetaAlgebraic, nonlinearElimination, by decide⟩

end

end Hilbert12.GateBObstructions

end
