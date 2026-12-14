module

public import Mathlib
public import Hilbert12.CoreSpec

@[expose] public section

namespace Hilbert12

noncomputable section

open Filter Topology

def ee (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

def IsRootOfUnity (z : ℂ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ z ^ N = 1

def InMuPowGroup (a z : ℂ) : Prop :=
  ∃ ζ : ℂ, ∃ k : ℤ, IsRootOfUnity ζ ∧ z = ζ * a ^ k

def pureSLattice (S : ℂ) : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (1 : ℂ) ⊔ AddSubgroup.zmultiples S

def dividedLattice (S T : ℂ) (K : ℕ) (lam : ℤ) : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (1 : ℂ) ⊔ AddSubgroup.zmultiples S ⊔
    AddSubgroup.zmultiples T ⊔
    AddSubgroup.zmultiples (((lam : ℂ) * S + T) / K)

abbrev ComplexModZ := ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)

abbrev Cylinder (K : ℕ) := ComplexModZ × ZMod K

abbrev EllipticCurve (S : ℂ) := ℂ ⧸ pureSLattice S

def zClass : ℂ →+ ComplexModZ :=
  QuotientAddGroup.mk' _

theorem zClass_zero_iff (z : ℂ) :
    zClass z = 0 ↔ ∃ m : ℤ, (m : ℂ) = z := by
  change (z : ComplexModZ) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp [zsmul_eq_mul]

theorem pureSLattice_mem (S z : ℂ) :
    z ∈ pureSLattice S ↔ ∃ m n : ℤ, z = m + n * S := by
  rw [pureSLattice, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    exact ⟨m, n, by simp [zsmul_eq_mul]⟩
  · rintro ⟨m, n, rfl⟩
    refine ⟨m • (1 : ℂ), ?_, n • S, ?_, by simp [zsmul_eq_mul]⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩

theorem dividedLattice_mem (S T : ℂ) (K : ℕ) (lam : ℤ) (z : ℂ) :
    z ∈ dividedLattice S T K lam ↔
      ∃ r s t u : ℤ,
        z = r + s * S + t * T + u * (((lam : ℂ) * S + T) / K) := by
  change z ∈ (pureSLattice S ⊔ AddSubgroup.zmultiples T) ⊔
    AddSubgroup.zmultiples _ ↔ _
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨v, hv, w, hw, rfl⟩
    obtain ⟨u, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hv
    obtain ⟨r, s, rfl⟩ := (pureSLattice_mem S x).mp hx
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨r, s, t, u, by simp [zsmul_eq_mul]⟩
  · rintro ⟨r, s, t, u, rfl⟩
    refine ⟨(r : ℂ) + s * S + t * T, ?_,
      u • (((lam : ℂ) * S + T) / (K : ℂ)), ?_, ?_⟩
    · exact AddSubgroup.mem_sup.mpr
        ⟨_, (pureSLattice_mem S _).mpr ⟨r, s, rfl⟩, t • T,
          AddSubgroup.mem_zmultiples_iff.mpr ⟨t, rfl⟩, by simp [zsmul_eq_mul]⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨u, rfl⟩
    · simp [zsmul_eq_mul]

structure PrimitiveCylinderData where
  A : ℤ
  B : ℤ
  d₀ : ℤ
  c : ℤ
  b : ℤ
  g₁ : ℤ
  f₀ : ℤ
  E : ℤ
  a_R : ℝ
  a_R_pos : 0 < a_R
  a_R_lt_one : a_R < 1
  a : ℂ
  S : ℂ
  T : ℂ
  γ : ℂ
  γ_ne_zero : γ ≠ 0
  S_im_pos : 0 < S.im
  a_im_ne_zero : a.im ≠ 0
  cubic_split :
    (Polynomial.X - Polynomial.C (a_R : ℂ)) *
      (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C (starRingEnd ℂ a)) =
    Polynomial.X ^ 3 + Polynomial.C (A : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (B : ℂ) * Polynomial.X - 1
  linIndep : LinearIndependent ℚ ![(1 : ℂ), S, T]
  a_eq : a = (d₀ : ℂ) + (c : ℂ) * S
  aT_eq : a * T = (b : ℂ) + (g₁ : ℂ) * S
  aS_eq : a * S = (f₀ : ℂ) + (E : ℂ) * S - T
  K : ℕ
  K_pos : 0 < K
  lam : ℤ
  nu : ℤ
  nu_lam : (K : ℤ) ∣ 1 - nu * lam
  K_one_norm : K = 1 → lam = 1 ∧ nu = 1
  a_preserves_w : a * (((lam : ℂ) * S + T) / K) ∈ dividedLattice S T K lam

def perturb {K : ℕ} (Z : Cylinder K) (t : ℂ) : Cylinder K :=
  (Z.1 + zClass t, Z.2)

namespace PrimitiveCylinderData

variable (C : PrimitiveCylinderData)

def S₀ : ℂ := C.S / C.K

def T₀ : ℂ := C.T / C.K

def w : ℂ := ((C.lam : ℂ) * C.S + C.T) / C.K

def Lambda : AddSubgroup ℂ := dividedLattice C.S C.T C.K C.lam

def L : AddSubgroup ℂ :=
  C.Lambda.map (AddMonoidHom.mulLeft C.γ)

def kSubspace : Submodule ℚ ℂ :=
  Submodule.span ℚ {(1 : ℂ), C.S, C.T}

def kL : AddSubgroup ℂ :=
  C.kSubspace.toAddSubgroup.map (AddMonoidHom.mulLeft C.γ)

def InEePowGroup (z : ℂ) : Prop :=
  ∃ x ∈ C.kSubspace, ∃ k : ℤ, z = ee x * C.a ^ k

theorem K_ne : (C.K : ℂ) ≠ 0 := by
  exact_mod_cast C.K_pos.ne'

theorem K_rat_ne : (C.K : ℚ) ≠ 0 := by
  exact_mod_cast C.K_pos.ne'

theorem a_ne : C.a ≠ 0 := by
  intro h
  exact C.a_im_ne_zero (by rw [h]; rfl)

theorem a_ne_one : C.a ≠ 1 := by
  intro h
  exact C.a_im_ne_zero (by rw [h]; rfl)

theorem a_ne_neg_one : C.a ≠ -1 := by
  intro h
  exact C.a_im_ne_zero (by rw [h]; simp)

theorem c_ne : C.c ≠ 0 := by
  intro h
  apply C.a_im_ne_zero
  rw [C.a_eq, h]
  simp

theorem scaleS : (C.K : ℂ) * C.S₀ = C.S := by
  unfold S₀
  field_simp [C.K_ne]

theorem scaleT : (C.K : ℂ) * C.T₀ = C.T := by
  unfold T₀
  field_simp [C.K_ne]

theorem scaleW : (C.K : ℂ) * C.w = C.lam * C.S + C.T := by
  unfold w
  field_simp [C.K_ne]

theorem w_eq : C.w = C.lam * C.S₀ + C.T₀ := by
  unfold w S₀ T₀
  ring

theorem cubicAt (z : ℂ) :
    (z - C.a_R) * (z - C.a) * (z - starRingEnd ℂ C.a) =
      z ^ 3 + C.A * z ^ 2 + C.B * z - 1 := by
  have h := congrArg (Polynomial.eval z) C.cubic_split
  simpa using h

theorem cubic :
    C.a ^ 3 + C.A * C.a ^ 2 + C.B * C.a - 1 = 0 := by
  have h := C.cubicAt C.a
  simpa using h.symm

def form (r s t : ℚ) : ℂ :=
  (r : ℂ) + (s : ℂ) * C.S + (t : ℂ) * C.T

theorem form_zero (r s t : ℚ) (h : C.form r s t = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 := by
  let f : Fin 3 → ℚ := ![r, s, t]
  have hf : ∑ i : Fin 3, f i • ![(1 : ℂ), C.S, C.T] i = 0 := by
    simpa [f, Fin.sum_univ_succ, Algebra.smul_def, form, add_assoc] using h
  have hz := Fintype.linearIndependent_iff.mp C.linIndep f hf
  exact ⟨hz 0, hz 1, hz 2⟩

theorem k_one : (1 : ℂ) ∈ C.kSubspace :=
  Submodule.subset_span (by simp)

theorem k_S : C.S ∈ C.kSubspace :=
  Submodule.subset_span (by simp)

theorem k_T : C.T ∈ C.kSubspace :=
  Submodule.subset_span (by simp)

theorem k_scale (q : ℚ) {z : ℂ} (hz : z ∈ C.kSubspace) :
    (q : ℂ) * z ∈ C.kSubspace := by
  simpa [Algebra.smul_def] using C.kSubspace.smul_mem q hz

theorem k_rat (q : ℚ) : (q : ℂ) ∈ C.kSubspace := by
  simpa using C.k_scale q C.k_one

theorem k_int (n : ℤ) : (n : ℂ) ∈ C.kSubspace := by
  simpa using C.k_rat n

theorem k_int_mul (n : ℤ) {z : ℂ} (hz : z ∈ C.kSubspace) :
    (n : ℂ) * z ∈ C.kSubspace := by
  simpa using C.k_scale n hz

theorem k_div (q : ℚ) {z : ℂ} (hz : z ∈ C.kSubspace) :
    z / (q : ℂ) ∈ C.kSubspace := by
  simpa [div_eq_mul_inv, mul_comm] using C.k_scale q⁻¹ hz

theorem k_S₀ : C.S₀ ∈ C.kSubspace := by
  simpa [S₀] using C.k_div C.K C.k_S

theorem k_T₀ : C.T₀ ∈ C.kSubspace := by
  simpa [T₀] using C.k_div C.K C.k_T

theorem k_w : C.w ∈ C.kSubspace := by
  rw [C.w_eq]
  exact add_mem (C.k_int_mul _ C.k_S₀) C.k_T₀

theorem k_form (r s t : ℚ) : C.form r s t ∈ C.kSubspace :=
  add_mem (add_mem (C.k_rat r) (C.k_scale s C.k_S)) (C.k_scale t C.k_T)

theorem exists_form {z : ℂ} (hz : z ∈ C.kSubspace) :
    ∃ r s t : ℚ, z = C.form r s t := by
  change z ∈ Submodule.span ℚ {(1 : ℂ), C.S, C.T} at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by simp [form]⟩
    · exact ⟨0, 1, 0, by simp [form]⟩
    · exact ⟨0, 0, 1, by simp [form]⟩
  | zero => exact ⟨0, 0, 0, by simp [form]⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, s, t, rfl⟩ := hx
    obtain ⟨u, v, w, rfl⟩ := hy
    refine ⟨r + u, s + v, t + w, ?_⟩
    simp only [form, Rat.cast_add]
    ring
  | smul q x _ hx =>
    obtain ⟨r, s, t, rfl⟩ := hx
    refine ⟨q * r, q * s, q * t, ?_⟩
    simp [form, Algebra.smul_def]
    ring

theorem k_a : C.a ∈ C.kSubspace := by
  rw [C.a_eq]
  exact add_mem (C.k_int _) (C.k_int_mul _ C.k_S)

theorem k_a_mul {z : ℂ} (hz : z ∈ C.kSubspace) :
    C.a * z ∈ C.kSubspace := by
  obtain ⟨r, s, t, rfl⟩ := C.exists_form hz
  have hs : C.a * C.S ∈ C.kSubspace := by
    rw [C.aS_eq]
    exact sub_mem (add_mem (C.k_int _) (C.k_int_mul _ C.k_S)) C.k_T
  have ht : C.a * C.T ∈ C.kSubspace := by
    rw [C.aT_eq]
    exact add_mem (C.k_int _) (C.k_int_mul _ C.k_S)
  have he :
      C.a * C.form r s t =
        (r : ℂ) * C.a + (s : ℂ) * (C.a * C.S) + (t : ℂ) * (C.a * C.T) := by
    unfold form
    ring
  rw [he]
  exact add_mem (add_mem (C.k_scale _ C.k_a) (C.k_scale _ hs)) (C.k_scale _ ht)

theorem k_mul {x y : ℂ} (hx : x ∈ C.kSubspace) (hy : y ∈ C.kSubspace) :
    x * y ∈ C.kSubspace := by
  have hs : C.S * y ∈ C.kSubspace := by
    have hc : (C.c : ℂ) ≠ 0 := by exact_mod_cast C.c_ne
    have he : C.S * y = (C.a * y - C.d₀ * y) / (C.c : ℂ) := by
      rw [C.a_eq]
      field_simp
      ring
    rw [he]
    simpa using C.k_div C.c (sub_mem (C.k_a_mul hy) (C.k_int_mul C.d₀ hy))
  have ht : C.T * y ∈ C.kSubspace := by
    have he :
        C.T * y = C.f₀ * y + C.E * (C.S * y) - C.a * (C.S * y) := by
      linear_combination y * C.aS_eq
    rw [he]
    exact sub_mem (add_mem (C.k_int_mul _ hy) (C.k_int_mul _ hs)) (C.k_a_mul hs)
  obtain ⟨r, s, t, rfl⟩ := C.exists_form hx
  have he :
      C.form r s t * y =
        (r : ℂ) * y + (s : ℂ) * (C.S * y) + (t : ℂ) * (C.T * y) := by
    unfold form
    ring
  rw [he]
  exact add_mem (add_mem (C.k_scale _ hy) (C.k_scale _ hs)) (C.k_scale _ ht)

theorem k_cancel {x z : ℂ} (hx : x ∈ C.kSubspace) (hne : x ≠ 0)
    (h : x * z ∈ C.kSubspace) : z ∈ C.kSubspace := by
  let f : C.kSubspace →ₗ[ℚ] C.kSubspace :=
    { toFun := fun y => ⟨x * y.1, C.k_mul hx y.2⟩
      map_add' := by
        intro y w
        apply Subtype.ext
        exact mul_add x y.1 w.1
      map_smul' := by
        intro q y
        apply Subtype.ext
        change x * (q • y.1) = q • (x * y.1)
        simp [Algebra.smul_def]
        ring }
  have hfin : Set.Finite ({(1 : ℂ), C.S, C.T} : Set ℂ) := by simp
  let : FiniteDimensional ℚ C.kSubspace :=
    FiniteDimensional.span_of_finite ℚ hfin
  have hinj : Function.Injective f := by
    intro y w he
    apply Subtype.ext
    exact mul_left_cancel₀ hne (congrArg Subtype.val he)
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨x * z, h⟩
  have he : (y : ℂ) = z := mul_left_cancel₀ hne (congrArg Subtype.val hy)
  exact he ▸ y.property

theorem lambda_mem (z : ℂ) :
    z ∈ C.Lambda ↔ ∃ r s n : ℤ, z = r + s * C.S + n * C.w := by
  rw [Lambda, dividedLattice_mem]
  constructor
  · rintro ⟨r, s, t, u, rfl⟩
    refine ⟨r, s - t * C.lam, u + t * (C.K : ℤ), ?_⟩
    change (r : ℂ) + s * C.S + t * C.T + u * C.w = _
    push_cast
    linear_combination - (t : ℂ) * C.scaleW
  · rintro ⟨r, s, n, rfl⟩
    exact ⟨r, s, 0, n, by simp [w]⟩

theorem lambda_one : (1 : ℂ) ∈ C.Lambda :=
  (C.lambda_mem _).mpr ⟨1, 0, 0, by simp⟩

theorem lambda_S : C.S ∈ C.Lambda :=
  (C.lambda_mem _).mpr ⟨0, 1, 0, by simp⟩

theorem lambda_T : C.T ∈ C.Lambda := by
  rw [Lambda, dividedLattice_mem]
  exact ⟨0, 0, 1, 0, by simp⟩

theorem lambda_w : C.w ∈ C.Lambda :=
  (C.lambda_mem _).mpr ⟨0, 0, 1, by simp⟩

theorem lambda_int (n : ℤ) : (n : ℂ) ∈ C.Lambda := by
  simpa [zsmul_eq_mul] using C.Lambda.zsmul_mem C.lambda_one n

theorem lambda_scale (n : ℤ) {z : ℂ} (hz : z ∈ C.Lambda) :
    (n : ℂ) * z ∈ C.Lambda := by
  simpa [zsmul_eq_mul] using C.Lambda.zsmul_mem hz n

theorem lambda_k {z : ℂ} (hz : z ∈ C.Lambda) : z ∈ C.kSubspace := by
  obtain ⟨r, s, n, rfl⟩ := (C.lambda_mem z).mp hz
  exact add_mem (add_mem (C.k_int _) (C.k_int_mul _ C.k_S)) (C.k_int_mul _ C.k_w)

theorem pure_lambda {z : ℂ} (hz : z ∈ pureSLattice C.S) : z ∈ C.Lambda := by
  obtain ⟨r, s, rfl⟩ := (pureSLattice_mem _ _).mp hz
  exact (C.lambda_mem _).mpr ⟨r, s, 0, by simp⟩

theorem lambda_a_mul {z : ℂ} (hz : z ∈ C.Lambda) : C.a * z ∈ C.Lambda := by
  have ha : C.a ∈ C.Lambda := by
    rw [C.a_eq]
    exact add_mem (C.lambda_int _) (C.lambda_scale _ C.lambda_S)
  have hs : C.a * C.S ∈ C.Lambda := by
    rw [C.aS_eq]
    exact sub_mem (add_mem (C.lambda_int _) (C.lambda_scale _ C.lambda_S)) C.lambda_T
  have hw : C.a * C.w ∈ C.Lambda := C.a_preserves_w
  obtain ⟨r, s, n, rfl⟩ := (C.lambda_mem z).mp hz
  have he :
      C.a * ((r : ℂ) + s * C.S + n * C.w) =
        r * C.a + s * (C.a * C.S) + n * (C.a * C.w) := by ring
  rw [he]
  exact add_mem (add_mem (C.lambda_scale _ ha) (C.lambda_scale _ hs))
    (C.lambda_scale _ hw)

def pt (z : ℂ) (j : ℤ) : Cylinder C.K := (zClass z, (j : ZMod C.K))

def sigma : Cylinder C.K := (zClass C.S₀, 1)

def tau : Cylinder C.K := (zClass C.T₀, -(C.lam : ZMod C.K))

def delta : Cylinder C.K := C.sigma - C.tau

def deltaPrime : Cylinder C.K := C.sigma + C.tau

theorem pt_add (x y : ℂ) (i j : ℤ) :
    C.pt (x + y) (i + j) = C.pt x i + C.pt y j := by
  simp [pt]

theorem pt_zsmul (n : ℤ) (x : ℂ) (j : ℤ) :
    n • C.pt x j = C.pt (n * x) (n * j) := by
  ext
  · change n • zClass x = zClass ((n : ℂ) * x)
    rw [← zsmul_eq_mul, map_zsmul]
  · change n • (j : ZMod C.K) = ((n * j : ℤ) : ZMod C.K)
    simp [zsmul_eq_mul]

theorem cast_val (j : ZMod C.K) : ((j.val : ℤ) : ZMod C.K) = j := by
  let : NeZero C.K := ⟨C.K_pos.ne'⟩
  simp

theorem exists_pt (Z : Cylinder C.K) : ∃ z : ℂ, ∃ j : ℤ, Z = C.pt z j := by
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective
    (AddSubgroup.zmultiples (1 : ℂ)) Z.1
  exact ⟨z, Z.2.val, Prod.ext hz.symm (C.cast_val _).symm⟩

def ell : ℂ →+ EllipticCurve C.S := QuotientAddGroup.mk' _

theorem ell_zero (z : ℂ) : C.ell z = 0 ↔ z ∈ pureSLattice C.S :=
  QuotientAddGroup.eq_zero_iff z

theorem ell_eq (x y : ℂ) :
    C.ell x = C.ell y ↔ ∃ m n : ℤ, x - y = m + n * C.S := by
  rw [← sub_eq_zero, ← map_sub, C.ell_zero, pureSLattice_mem]

theorem ell_period (m n : ℤ) : C.ell (m + n * C.S) = 0 :=
  (C.ell_zero _).mpr ((pureSLattice_mem _ _).mpr ⟨m, n, rfl⟩)

theorem ell_int (n : ℤ) : C.ell n = 0 := by
  simpa using C.ell_period n 0

theorem ell_S : C.ell C.S = 0 := by
  simpa using C.ell_period 0 1

theorem ell_a : C.ell C.a = 0 := by
  rw [C.a_eq]
  exact C.ell_period _ _

theorem ell_aT : C.ell (C.a * C.T) = 0 := by
  rw [C.aT_eq]
  exact C.ell_period _ _

theorem ell_zmul (n : ℤ) (z : ℂ) :
    C.ell (n * z) = n • C.ell z := by
  rw [← zsmul_eq_mul, map_zsmul]

private theorem sheet_val_smul (v : EllipticCurve C.S) (hv : (C.K : ℤ) • v = 0)
    (n : ℤ) : ((n : ZMod C.K).val : ℤ) • v = n • v := by
  have hd : (C.K : ℤ) ∣ ((n : ZMod C.K).val : ℤ) - n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, C.cast_val, sub_self]
  obtain ⟨q, hq⟩ := hd
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, ← sub_zsmul, hq, mul_comm, mul_zsmul, hv, smul_zero]

def sheetHom (v : EllipticCurve C.S) (hv : (C.K : ℤ) • v = 0) :
    ZMod C.K →+ EllipticCurve C.S where
  toFun j := (j.val : ℤ) • v
  map_zero' := by simp
  map_add' := by
    intro i j
    have h := C.sheet_val_smul v hv ((i.val : ℤ) + j.val)
    rw [Int.cast_add, C.cast_val, C.cast_val, add_zsmul] at h
    exact h

theorem sheetHom_cast (v : EllipticCurve C.S) (hv : (C.K : ℤ) • v = 0)
    (n : ℤ) : C.sheetHom v hv (n : ZMod C.K) = n • v :=
  C.sheet_val_smul v hv n

def axisHom (u : ℂ) (hu : C.ell u = 0) : ComplexModZ →+ EllipticCurve C.S :=
  QuotientAddGroup.lift _ (C.ell.comp (AddMonoidHom.mulLeft u)) (by
    intro z hz
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    change C.ell (u * (n • (1 : ℂ))) = 0
    rw [zsmul_eq_mul, mul_one, mul_comm, C.ell_zmul, hu, smul_zero])

def projection (u v : ℂ) (hu : C.ell u = 0)
    (hv : C.ell ((C.K : ℂ) * v) = 0) : Cylinder C.K →+ EllipticCurve C.S :=
  let h : (C.K : ℤ) • C.ell v = 0 := by
    rw [← C.ell_zmul]
    simpa using hv
  (C.axisHom u hu).comp (AddMonoidHom.fst _ _) +
    (C.sheetHom (C.ell v) h).comp (AddMonoidHom.snd _ _)

theorem projection_pt (u v : ℂ) (hu : C.ell u = 0)
    (hv : C.ell ((C.K : ℂ) * v) = 0) (z : ℂ) (j : ℤ) :
    C.projection u v hu hv (C.pt z j) = C.ell (u * z + j * v) := by
  have h : (C.K : ℤ) • C.ell v = 0 := by
    rw [← C.ell_zmul]
    simpa using hv
  change C.ell (u * z) + C.sheetHom (C.ell v) h (j : ZMod C.K) =
    C.ell (u * z + j * v)
  rw [C.sheetHom_cast, map_add, C.ell_zmul]

theorem projX_period : C.ell ((C.K : ℂ) * (-C.S₀)) = 0 := by
  rw [mul_neg, C.scaleS, map_neg, C.ell_S, neg_zero]

theorem projY_period :
    C.ell ((C.K : ℂ) * (C.a * (C.nu * C.T₀))) = 0 := by
  have h :
      (C.K : ℂ) * (C.a * (C.nu * C.T₀)) = C.nu * (C.a * C.T) := by
    linear_combination C.a * (C.nu : ℂ) * C.scaleT
  rw [h, C.ell_zmul, C.ell_aT, smul_zero]

def projX : Cylinder C.K →+ EllipticCurve C.S :=
  C.projection 1 (-C.S₀) (by simpa using C.ell_int 1) C.projX_period

def projY : Cylinder C.K →+ EllipticCurve C.S :=
  C.projection C.a (C.a * (C.nu * C.T₀)) C.ell_a C.projY_period

theorem X_pt (z : ℂ) (j : ℤ) :
    C.projX (C.pt z j) = C.ell (z - j * C.S₀) := by
  unfold projX
  rw [C.projection_pt]
  congr 1
  ring

theorem Y_pt (z : ℂ) (j : ℤ) :
    C.projY (C.pt z j) = C.ell (C.a * (z + C.nu * j * C.T₀)) := by
  unfold projY
  rw [C.projection_pt]
  congr 1
  ring

def scaled : ℂ →+ ℂ ⧸ C.L :=
  (QuotientAddGroup.mk' C.L).comp (AddMonoidHom.mulLeft C.γ)

theorem scaled_zero (z : ℂ) : C.scaled z = 0 ↔ z ∈ C.Lambda := by
  change ((C.γ * z : ℂ) : ℂ ⧸ C.L) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨x, hx, he⟩
    have h : x = z := mul_left_cancel₀ C.γ_ne_zero he
    exact h ▸ hx
  · intro hz
    exact ⟨z, hz, rfl⟩

def down : EllipticCurve C.S →+ ℂ ⧸ C.L :=
  QuotientAddGroup.lift _ C.scaled (by
    intro z hz
    exact (C.scaled_zero z).mpr (C.pure_lambda hz))

theorem down_ell (z : ℂ) : C.down (C.ell z) = C.scaled z := rfl

def pi : Cylinder C.K →+ ℂ ⧸ C.L := C.down.comp C.projX

def piY : Cylinder C.K →+ ℂ ⧸ C.L := C.down.comp C.projY

theorem L_a_mul {z : ℂ} (hz : z ∈ C.L) : C.a * z ∈ C.L := by
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨C.a * x, C.lambda_a_mul hx, ?_⟩
  change C.γ * (C.a * x) = C.a * (C.γ * x)
  ring

def mulA : ℂ ⧸ C.L →+ ℂ ⧸ C.L :=
  QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' C.L).comp (AddMonoidHom.mulLeft C.a)) (by
      intro z hz
      change ((C.a * z : ℂ) : ℂ ⧸ C.L) = 0
      exact (QuotientAddGroup.eq_zero_iff (C.a * z)).mpr (C.L_a_mul hz))

def mulOneAddA : ℂ ⧸ C.L →+ ℂ ⧸ C.L := AddMonoidHom.id _ + C.mulA

theorem mulA_scaled (z : ℂ) : C.mulA (C.scaled z) = C.scaled (C.a * z) := by
  change ((C.a * (C.γ * z) : ℂ) : ℂ ⧸ C.L) =
    ((C.γ * (C.a * z) : ℂ) : ℂ ⧸ C.L)
  congr 1
  ring

theorem pi_pt (z : ℂ) (j : ℤ) :
    C.pi (C.pt z j) = C.scaled (z - j * C.S₀) := by
  change C.down (C.projX (C.pt z j)) = _
  rw [C.X_pt, C.down_ell]

theorem piY_pt (z : ℂ) (j : ℤ) :
    C.piY (C.pt z j) = C.scaled (C.a * (z + C.nu * j * C.T₀)) := by
  change C.down (C.projY (C.pt z j)) = _
  rw [C.Y_pt, C.down_ell]

theorem mixed_lambda : C.S₀ + C.nu * C.T₀ ∈ C.Lambda := by
  obtain ⟨q, hq⟩ := C.nu_lam
  have hqc : (1 : ℂ) - C.nu * C.lam = C.K * (q : ℂ) := by
    exact_mod_cast hq
  have he : C.S₀ + C.nu * C.T₀ = C.nu * C.w + q * C.S := by
    rw [C.w_eq]
    linear_combination C.S₀ * hqc + (q : ℂ) * C.scaleS
  rw [he]
  exact add_mem (C.lambda_scale _ C.lambda_w) (C.lambda_scale _ C.lambda_S)

theorem piY_eq (Z : Cylinder C.K) : C.piY Z = C.mulA (C.pi Z) := by
  obtain ⟨z, j, rfl⟩ := C.exists_pt Z
  rw [C.piY_pt, C.pi_pt, C.mulA_scaled, ← sub_eq_zero, ← map_sub, C.scaled_zero]
  have he :
      C.a * (z + C.nu * j * C.T₀) - C.a * (z - j * C.S₀) =
        C.a * (j * (C.S₀ + C.nu * C.T₀)) := by ring
  rw [he]
  exact C.lambda_a_mul (C.lambda_scale _ C.mixed_lambda)

theorem sigma_pt : C.sigma = C.pt C.S₀ 1 := by simp [sigma, pt]

theorem tau_pt : C.tau = C.pt C.T₀ (-C.lam) := by simp [tau, pt]

theorem X_sigma : C.projX C.sigma = 0 := by
  rw [C.sigma_pt, C.X_pt]
  simp

theorem Y_tau : C.projY C.tau = 0 := by
  obtain ⟨q, hq⟩ := C.nu_lam
  have hqc : (1 : ℂ) - C.nu * C.lam = C.K * (q : ℂ) := by
    exact_mod_cast hq
  rw [C.tau_pt, C.Y_pt]
  have he :
      C.a * (C.T₀ + C.nu * ((-C.lam : ℤ) : ℂ) * C.T₀) =
        q * (C.a * C.T) := by
    push_cast
    linear_combination C.a * C.T₀ * hqc + C.a * (q : ℂ) * C.scaleT
  rw [he, C.ell_zmul, C.ell_aT, smul_zero]

theorem X_tau : C.projX C.tau = C.ell C.w := by
  rw [C.tau_pt, C.X_pt, C.w_eq]
  congr 1
  push_cast
  ring

theorem pi_sigma : C.pi C.sigma = 0 := by
  change C.down (C.projX C.sigma) = 0
  rw [C.X_sigma, map_zero]

theorem pi_tau : C.pi C.tau = 0 := by
  change C.down (C.projX C.tau) = 0
  rw [C.X_tau, C.down_ell, C.scaled_zero]
  exact C.lambda_w

theorem w_nontorsion (m : ℤ) (hm : m • C.ell C.w = 0) : m = 0 := by
  rw [← C.ell_zmul, C.ell_zero, pureSLattice_mem] at hm
  obtain ⟨r, s, hs⟩ := hm
  have he :
      C.form (-(C.K : ℚ) * r) ((m : ℚ) * C.lam - C.K * (s : ℚ)) m = 0 := by
    unfold form
    push_cast
    linear_combination (C.K : ℂ) * hs - (m : ℂ) * C.scaleW
  have h := (C.form_zero _ _ _ he).2.2
  exact_mod_cast h

theorem down_zero_iff (v : EllipticCurve C.S) :
    C.down v = 0 ↔ ∃ n : ℤ, v = n • C.ell C.w := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (pureSLattice C.S) v
  change C.down (C.ell z) = 0 ↔ ∃ n : ℤ, C.ell z = n • C.ell C.w
  rw [C.down_ell, C.scaled_zero, C.lambda_mem]
  constructor
  · rintro ⟨r, s, n, rfl⟩
    exact ⟨n, by rw [map_add, C.ell_period, zero_add, C.ell_zmul]⟩
  · rintro ⟨n, hn⟩
    rw [← C.ell_zmul, C.ell_eq] at hn
    obtain ⟨r, s, h⟩ := hn
    exact ⟨r, s, n, by linear_combination h⟩

theorem Y_sigma : C.projY C.sigma = -C.ell C.w := by
  have hd : C.down (C.projY C.sigma + C.ell C.w) = 0 := by
    rw [map_add, C.down_ell, (C.scaled_zero _).mpr C.lambda_w, add_zero]
    change C.piY C.sigma = 0
    rw [C.piY_eq, C.pi_sigma, map_zero]
  obtain ⟨n, hn⟩ := (C.down_zero_iff _).mp hd
  have hz : (C.K : ℤ) • (C.projY C.sigma + C.ell C.w) = 0 := by
    rw [C.sigma_pt, C.Y_pt, ← map_add, ← C.ell_zmul]
    have he :
        ((C.K : ℤ) : ℂ) * (C.a * (C.S₀ + C.nu * ((1 : ℤ) : ℂ) * C.T₀) + C.w) =
          ((C.f₀ + C.nu * C.b : ℤ) : ℂ) +
            ((C.E + C.nu * C.g₁ + C.lam : ℤ) : ℂ) * C.S := by
      push_cast
      linear_combination C.a * C.scaleS + C.a * (C.nu : ℂ) * C.scaleT +
        C.scaleW + C.aS_eq + (C.nu : ℂ) * C.aT_eq
    rw [he, C.ell_period]
  rw [hn, ← mul_zsmul] at hz
  have hn0 : n = 0 := (mul_eq_zero.mp (C.w_nontorsion _ hz)).resolve_left
    (by exact_mod_cast C.K_pos.ne')
  rw [hn0, zero_smul] at hn
  exact eq_neg_of_add_eq_zero_left hn

def IsRationalPt (Z : Cylinder C.K) : Prop :=
  ∃ z ∈ C.kSubspace, zClass z = Z.1

def RatCylinder : AddSubgroup (Cylinder C.K) where
  carrier := {Z | C.IsRationalPt Z}
  zero_mem' := ⟨0, zero_mem _, map_zero zClass⟩
  add_mem' := by
    rintro P Q ⟨x, hx, he⟩ ⟨y, hy, hf⟩
    exact ⟨x + y, add_mem hx hy, by rw [map_add, he, hf]; rfl⟩
  neg_mem' := by
    rintro P ⟨x, hx, he⟩
    exact ⟨-x, neg_mem hx, by rw [map_neg, he]; rfl⟩

def sigmaRat : C.RatCylinder := ⟨C.sigma, C.S₀, C.k_S₀, rfl⟩

def tauRat : C.RatCylinder := ⟨C.tau, C.T₀, C.k_T₀, rfl⟩

def deltaRat : C.RatCylinder := C.sigmaRat - C.tauRat

def ratAxisPt (h : ℚ) : C.RatCylinder :=
  ⟨(zClass h, 0), h, C.k_rat h, rfl⟩

def horizSubgroup : AddSubgroup (Cylinder C.K) := (C.projX - C.projY).ker

def vertSet (U : Cylinder C.K) : Set (Cylinder C.K) :=
  {W | C.projX W + C.projY W = C.projX U}

def GaL : AddSubgroup (ℂ ⧸ C.L) := (C.mulA - AddMonoidHom.id _).ker

def vertTarget (U : Cylinder C.K) : Set (ℂ ⧸ C.L) :=
  {s | (∃ y ∈ C.kL, (y : ℂ ⧸ C.L) = s) ∧ C.mulOneAddA s = C.pi U}

theorem horiz_iff (Z : Cylinder C.K) :
    Z ∈ C.horizSubgroup ↔ C.projX Z = C.projY Z := by
  change C.projX Z - C.projY Z = 0 ↔ _
  exact sub_eq_zero

theorem GaL_iff (s : ℂ ⧸ C.L) : s ∈ C.GaL ↔ C.mulA s = s := by
  change C.mulA s - s = 0 ↔ _
  exact sub_eq_zero

theorem horiz_pi {Z : Cylinder C.K} (hZ : Z ∈ C.horizSubgroup) :
    C.pi Z ∈ C.GaL := by
  rw [C.GaL_iff, ← C.piY_eq]
  exact congrArg C.down ((C.horiz_iff Z).mp hZ).symm

theorem vert_pi {U W : Cylinder C.K} (hW : W ∈ C.vertSet U) :
    C.mulOneAddA (C.pi W) = C.pi U := by
  change C.pi W + C.mulA (C.pi W) = C.pi U
  rw [← C.piY_eq]
  change C.down (C.projX W) + C.down (C.projY W) = C.down (C.projX U)
  rw [← map_add, show C.projX W + C.projY W = C.projX U from hW]

theorem rat_pt_iff (z : ℂ) (j : ℤ) :
    C.IsRationalPt (C.pt z j) ↔ z ∈ C.kSubspace := by
  constructor
  · rintro ⟨x, hx, he⟩
    change zClass x = zClass z at he
    rw [← sub_eq_zero, ← map_sub, zClass_zero_iff] at he
    obtain ⟨m, hm⟩ := he
    have hz : z = x - m := by linear_combination hm
    rw [hz]
    exact sub_mem hx (C.k_int _)
  · intro hz
    exact ⟨z, hz, rfl⟩

theorem rat_scaled {Z : Cylinder C.K} (hZ : C.IsRationalPt Z) :
    ∃ x ∈ C.kSubspace, C.scaled x = C.pi Z := by
  obtain ⟨z, j, rfl⟩ := C.exists_pt Z
  rw [C.rat_pt_iff] at hZ
  exact ⟨_, sub_mem hZ (C.k_int_mul j C.k_S₀), (C.pi_pt z j).symm⟩

theorem horiz_rat (Z : Cylinder C.K) (hZ : Z ∈ C.horizSubgroup) :
    C.IsRationalPt Z := by
  have h := (C.GaL_iff _).mp (C.horiz_pi hZ)
  obtain ⟨z, j, rfl⟩ := C.exists_pt Z
  rw [C.pi_pt, C.mulA_scaled, ← sub_eq_zero, ← map_sub, C.scaled_zero] at h
  have hk : (C.a - 1) * (z - j * C.S₀) ∈ C.kSubspace := by
    rw [sub_mul, one_mul]
    exact C.lambda_k h
  have hq := C.k_cancel (sub_mem C.k_a C.k_one) (sub_ne_zero.mpr C.a_ne_one) hk
  rw [C.rat_pt_iff]
  exact (sub_add_cancel z ((j : ℂ) * C.S₀)) ▸
    add_mem hq (C.k_int_mul j C.k_S₀)

theorem vert_rat (U : C.horizSubgroup) (W : Cylinder C.K)
    (hW : W ∈ C.vertSet U.1) : C.IsRationalPt W := by
  obtain ⟨x, hx, he⟩ := C.rat_scaled (C.horiz_rat _ U.2)
  have h := C.vert_pi hW
  obtain ⟨z, j, rfl⟩ := C.exists_pt W
  change C.pi (C.pt z j) + C.mulA (C.pi (C.pt z j)) = C.pi U.1 at h
  rw [C.pi_pt, C.mulA_scaled, ← he, ← map_add, ← sub_eq_zero, ← map_sub,
    C.scaled_zero] at h
  have hk : (1 + C.a) * (z - j * C.S₀) ∈ C.kSubspace := by
    rw [add_mul, one_mul]
    simpa only [sub_add_cancel] using add_mem (C.lambda_k h) hx
  have hn : 1 + C.a ≠ 0 := by
    intro hh
    exact C.a_ne_neg_one (by linear_combination hh)
  have hq := C.k_cancel (add_mem C.k_one C.k_a) hn hk
  rw [C.rat_pt_iff]
  simpa only [sub_add_cancel] using add_mem hq (C.k_int_mul j C.k_S₀)

theorem delta_mem : C.delta ∈ C.horizSubgroup := by
  rw [C.horiz_iff, delta, map_sub, map_sub, C.X_sigma, C.X_tau, C.Y_sigma, C.Y_tau]
  simp

def deltaHoriz : C.horizSubgroup := ⟨C.delta, C.delta_mem⟩

def deltaSubgroup : AddSubgroup C.horizSubgroup :=
  AddSubgroup.zmultiples C.deltaHoriz

def piHoriz : C.horizSubgroup →+ C.GaL where
  toFun Z := ⟨C.pi Z.1, C.horiz_pi Z.2⟩
  map_zero' := Subtype.ext (map_zero C.pi)
  map_add' X Y := Subtype.ext (map_add C.pi X.1 Y.1)

theorem pi_delta : C.pi C.delta = 0 := by
  rw [delta, map_sub, C.pi_sigma, C.pi_tau, sub_zero]

theorem pi_deltaPrime : C.pi C.deltaPrime = 0 := by
  rw [deltaPrime, map_add, C.pi_sigma, C.pi_tau, add_zero]

def piHorizQuot : C.horizSubgroup ⧸ C.deltaSubgroup →+ C.GaL :=
  QuotientAddGroup.lift _ C.piHoriz (by
    intro Z hZ
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hZ
    change C.piHoriz (n • C.deltaHoriz) = 0
    rw [map_zsmul]
    have h : C.piHoriz C.deltaHoriz = 0 := Subtype.ext C.pi_delta
    rw [h, smul_zero])

def vertSetoid (U : Cylinder C.K) : Setoid (C.vertSet U) :=
  Setoid.ker fun W : C.vertSet U =>
    QuotientAddGroup.mk' (AddSubgroup.zmultiples C.deltaPrime) W.1

theorem vertSetoid_iff (U : Cylinder C.K) (W W' : C.vertSet U) :
    (C.vertSetoid U).r W W' ↔ W.1 - W'.1 ∈ AddSubgroup.zmultiples C.deltaPrime := by
  change QuotientAddGroup.mk' (AddSubgroup.zmultiples C.deltaPrime) W.1 =
    QuotientAddGroup.mk' (AddSubgroup.zmultiples C.deltaPrime) W'.1 ↔ _
  rw [← sub_eq_zero, ← map_sub]
  exact QuotientAddGroup.eq_zero_iff (W.1 - W'.1)

def piVert (U : C.horizSubgroup) (W : C.vertSet U.1) : C.vertTarget U.1 :=
  ⟨C.pi W.1, by
    obtain ⟨x, hx, he⟩ := C.rat_scaled (C.vert_rat U W.1 W.2)
    exact ⟨⟨C.γ * x, ⟨x, hx, rfl⟩, he⟩, C.vert_pi W.2⟩⟩

def piVertQuot (U : C.horizSubgroup) :
    Quotient (C.vertSetoid U.1) → C.vertTarget U.1 :=
  Quotient.lift (C.piVert U) (by
    intro W W' h
    apply Subtype.ext
    change C.pi W.1 = C.pi W'.1
    rw [← sub_eq_zero, ← map_sub]
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((C.vertSetoid_iff _ _ _).mp h)
    rw [← hn, map_zsmul, C.pi_deltaPrime, smul_zero])

theorem exists_coords (Z : C.RatCylinder) :
    ∃ p : ℚ × ℚ, ∃ r : ℚ, zClass (C.form r p.1 p.2) = Z.1.1 := by
  obtain ⟨x, hx, he⟩ := Z.property
  obtain ⟨r, s, t, rfl⟩ := C.exists_form hx
  exact ⟨(s, t), r, he⟩

def rawCoords (Z : C.RatCylinder) : ℚ × ℚ :=
  Classical.choose (C.exists_coords Z)

theorem rawCoords_spec (Z : C.RatCylinder) :
    ∃ r : ℚ, zClass (C.form r (C.rawCoords Z).1 (C.rawCoords Z).2) = Z.1.1 :=
  Classical.choose_spec (C.exists_coords Z)

theorem rawCoords_unique (Z : C.RatCylinder) (r s t : ℚ)
    (h : zClass (C.form r s t) = Z.1.1) : C.rawCoords Z = (s, t) := by
  obtain ⟨u, hu⟩ := C.rawCoords_spec Z
  rw [← h, ← sub_eq_zero, ← map_sub, zClass_zero_iff] at hu
  obtain ⟨n, hn⟩ := hu
  have he :
      C.form (u - r - n) ((C.rawCoords Z).1 - s) ((C.rawCoords Z).2 - t) = 0 := by
    unfold form at hn ⊢
    push_cast
    linear_combination -hn
  obtain ⟨_, hs, ht⟩ := C.form_zero _ _ _ he
  exact Prod.ext (sub_eq_zero.mp hs) (sub_eq_zero.mp ht)

def rawCoordHom : C.RatCylinder →+ ℚ × ℚ where
  toFun := C.rawCoords
  map_zero' := C.rawCoords_unique 0 0 0 0 (by simp [form])
  map_add' := by
    intro P Q
    obtain ⟨r, hr⟩ := C.rawCoords_spec P
    obtain ⟨s, hs⟩ := C.rawCoords_spec Q
    apply C.rawCoords_unique (P + Q) (r + s)
    have he :
        C.form (r + s) ((C.rawCoords P).1 + (C.rawCoords Q).1)
          ((C.rawCoords P).2 + (C.rawCoords Q).2) =
        C.form r (C.rawCoords P).1 (C.rawCoords P).2 +
          C.form s (C.rawCoords Q).1 (C.rawCoords Q).2 := by
      unfold form
      push_cast
      ring
    rw [he, map_add, hr, hs]
    rfl

def coordRho : C.RatCylinder →+ ℚ :=
  (AddMonoidHom.mulLeft (C.K : ℚ)).comp
    ((AddMonoidHom.fst ℚ ℚ).comp C.rawCoordHom)

def coordTauC : C.RatCylinder →+ ℚ :=
  (AddMonoidHom.mulLeft (C.K : ℚ)).comp
    ((AddMonoidHom.snd ℚ ℚ).comp C.rawCoordHom)

theorem coordRho_eq (Z : C.RatCylinder) :
    C.coordRho Z = C.K * (C.rawCoords Z).1 := rfl

theorem coordTauC_eq (Z : C.RatCylinder) :
    C.coordTauC Z = C.K * (C.rawCoords Z).2 := rfl

def IsOrderedRep (Z : C.RatCylinder) : Prop :=
  0 ≤ C.coordRho Z ∧ C.coordRho Z < 1 ∧
    -1 < C.coordTauC Z ∧ C.coordTauC Z ≤ 0

def IsMatched (P Q : C.RatCylinder) : Prop :=
  C.projX P.1 = C.projY Q.1 ∧ C.projY P.1 = C.projX Q.1

def IsCompatibleDisp (h : ℚ) : Prop :=
  (∃ n : ℤ, (C.c : ℚ) * h = n) ∧
    (∃ m : ℤ, ((C.d₀ : ℚ) - 1) * h = m)

def kappaH (h : ℚ) : ℂ :=
  (-1 : ℂ) ^ ⌊(C.c : ℚ) * h⌋ *
    ee (((((1 - C.d₀ : ℤ) : ℚ) * h +
      ((C.c * (C.d₀ - 2) : ℤ) : ℚ) * h ^ 2) / 2 : ℚ) : ℂ)

def xArg (z : ℂ) (j : ZMod C.K) : ℂ :=
  z + ((-j).val : ℂ) * C.S₀

def yArg (z : ℂ) (j : ZMod C.K) : ℂ :=
  z + (1 + (((C.nu : ZMod C.K) * (j - C.lam)).val : ℂ)) * C.T₀

def ratLift (Z : C.RatCylinder) : ℂ :=
  if Z = 0 then 0 else Classical.choose Z.property

theorem ratLift_spec (Z : C.RatCylinder) :
    C.ratLift Z ∈ C.kSubspace ∧ zClass (C.ratLift Z) = Z.1.1 := by
  unfold ratLift
  split
  · next h =>
      subst Z
      exact ⟨zero_mem _, map_zero zClass⟩
  · exact Classical.choose_spec Z.property

theorem ratLift_zero : C.ratLift 0 = 0 := by simp [ratLift]

def ordered (Z : C.RatCylinder) : C.RatCylinder :=
  Z - ⌊C.coordRho Z⌋ • C.sigmaRat + ⌊-C.coordTauC Z⌋ • C.tauRat

def moveP (P : C.RatCylinder) (i : ℤ) : C.RatCylinder :=
  P + i • C.sigmaRat

def moveQ (Q : C.RatCylinder) (i : ℤ) : C.RatCylinder :=
  Q - i • C.tauRat

def stepX (Q : C.RatCylinder) : ℂ :=
  C.xArg (C.ratLift Q) Q.1.2

def stepY (P : C.RatCylinder) : ℂ :=
  C.yArg (C.ratLift P) P.1.2

def periodIndex (y x : ℂ) : ℤ :=
  ⌊(C.a * y - x).im / C.S.im⌋

open Classical in
def zeroFactor (α β x : ℂ) : ℂ :=
  if x ∈ pureSLattice C.S then C.a * α / β else 1

def stepConversion (α β : ℂ) (P Q : C.RatCylinder) (h : ℚ) : ℂ :=
  let x := C.stepX Q
  let n := C.periodIndex (C.stepY P) x
  C.kappaH h * ee (-(n : ℂ) * h) *
    (C.zeroFactor α β (x + h) / C.zeroFactor α β x)

def signedProduct (f : ℤ → ℂ) : ℤ → ℂ
  | .ofNat n => ∏ i ∈ Finset.range n, f i
  | .negSucc n => ∏ i ∈ Finset.range (n + 1), (f (-(i : ℤ) - 1))⁻¹

def moveProduct (α β : ℂ) (P Q : C.RatCylinder) (h : ℚ) (k : ℤ) : ℂ :=
  signedProduct
    (fun i => C.stepConversion α β (C.moveP P i) (C.moveQ Q i) h) k

def matchedConversionMult (α β : ℂ) (P Q : C.RatCylinder) (h : ℚ) : ℂ :=
  let k₁ := ⌊C.coordRho P⌋
  let k₂ := ⌊C.coordRho Q⌋
  let P₀ := C.ordered P
  let Q₀ := C.ordered Q
  C.moveProduct β α (C.moveQ Q₀ k₁) (C.moveP P₀ k₁) h k₂ *
    C.moveProduct α β P₀ Q₀ h k₁

end PrimitiveCylinderData

def IsCylinderSign (α : ℂ) : Prop := α = 1 ∨ α = -1

def cylinderFilter : Filter ℂ := 𝓝[≠] (0 : ℂ)

structure ThetaGammaSystem (C : PrimitiveCylinderData) where
  thetaS : ℂ → ℂ
  thetaT : ℂ → ℂ
  C_a : ℂ
  C_a_mem : ∃ x ∈ C.kSubspace, C_a = ee x
  thetaS_trans : ∀ (y : ℂ) (m n : ℤ),
    thetaS (y + m + n * C.S) =
      (-1 : ℂ) ^ n *
        ee (-(n : ℂ) * y - (n : ℂ) * (n - 1) / 2 * C.S) * thetaS y
  thetaT_mod : ∀ y : ℂ,
    thetaT y =
      C_a * ee (((1 - C.a) * y + C.c * C.a * y ^ 2) / 2) * thetaS (C.a * y)
  thetaS_zero_iff : ∀ x : ℂ, thetaS x = 0 ↔ x ∈ pureSLattice C.S
  thetaS_cont_of_not_mem : ∀ x : ℂ, x ∉ pureSLattice C.S → ContinuousAt thetaS x
  thetaS_simple_zero : ∀ x : ℂ, x ∈ pureSLattice C.S →
    ∃ d : ℂ, d ≠ 0 ∧
      Tendsto (fun t : ℂ => thetaS (x + t) / t) cylinderFilter (𝓝 d)
  phi : Cylinder C.K → ℂ
  phi_sigma : ∀ (z : ℂ) (j : ZMod C.K) (s : ℂ), s ≠ 0 →
    ∀ᶠ t in cylinderFilter,
      phi (perturb ((zClass z, j) + C.sigma) (s * t)) =
        thetaT (C.yArg z j + s * t) * phi (perturb (zClass z, j) (s * t))
  phi_tau : ∀ (z : ℂ) (j : ZMod C.K) (s : ℂ), s ≠ 0 →
    ∀ᶠ t in cylinderFilter,
      phi (perturb (zClass z, j) (s * t)) =
        thetaS (C.xArg z j + s * t) *
          phi (perturb ((zClass z, j) - C.tau) (s * t))
  phi_ordered_ne_zero : ∀ Z : C.RatCylinder, C.IsOrderedRep Z → phi Z.1 ≠ 0
  phi_ordered_tendsto : ∀ (Z : C.RatCylinder), C.IsOrderedRep Z →
    ∀ s : ℂ, s ≠ 0 →
      Tendsto (fun t => phi (perturb Z.1 (s * t))) cylinderFilter (𝓝 (phi Z.1))

namespace ThetaGammaSystem

variable {C : PrimitiveCylinderData} (F : ThetaGammaSystem C)

def joint (α β : ℂ) (P Q : C.RatCylinder) (t : ℂ) : ℂ :=
  F.phi (perturb P.1 (α * t)) * F.phi (perturb Q.1 (β * t))

def physical (P Q : C.RatCylinder) : ℂ :=
  F.phi (C.ordered P).1 * F.phi (C.ordered Q).1

def JointConclusion (α β : ℂ) (P Q : C.RatCylinder) (h : ℚ) : Prop :=
  let H := C.ratAxisPt h
  ∃ l l' : ℂ,
    l ≠ 0 ∧ l' ≠ 0 ∧
    Tendsto (F.joint α β P Q) cylinderFilter (𝓝 l) ∧
    Tendsto (F.joint α β (P + H) (Q + H)) cylinderFilter (𝓝 l') ∧
    C.InEePowGroup (l / F.physical P Q) ∧
    C.InEePowGroup (l' / F.physical (P + H) (Q + H)) ∧
    l' / l / (F.physical (P + H) (Q + H) / F.physical P Q) =
      C.matchedConversionMult α β P Q h ∧
    InMuPowGroup C.a (C.matchedConversionMult α β P Q h)

end ThetaGammaSystem

def CylinderGoursat : Prop :=
  ∀ M : AddSubgroup (ℤ × ℤ),
    (∀ x : ℤ, ∃ y : ℤ, (x, y) ∈ M) →
    (∀ y : ℤ, ∃ x : ℤ, (x, y) ∈ M) →
    (∃ m : ℤ, m ≠ 0 ∧ (m, 0) ∈ M) →
    (∃ n : ℤ, n ≠ 0 ∧ (0, n) ∈ M) →
    ∃ K : ℕ, 0 < K ∧ ∃ lam : ℤ, IsCoprime lam (K : ℤ) ∧
      (∀ m : ℤ, (m, 0) ∈ M ↔ (K : ℤ) ∣ m) ∧
      (∀ n : ℤ, (0, n) ∈ M ↔ (K : ℤ) ∣ n) ∧
      (∀ x y : ℤ, (x, y) ∈ M ↔ (K : ℤ) ∣ x - lam * y)

def CylinderPeriodStatement (C : PrimitiveCylinderData) : Prop :=
  C.E = -C.A - C.d₀ ∧
  C.B = C.g₁ + C.d₀ * C.E - C.c * C.f₀ ∧
  C.d₀ * C.g₁ - C.b * C.c = 1 ∧
  C.a_R * Complex.normSq C.a = 1 ∧
  C.T = ((C.b : ℂ) + C.g₁ * C.S) / ((C.d₀ : ℂ) + C.c * C.S) ∧
  0 < C.T.im ∧ C.T.im = C.a_R * C.S.im ∧ C.T.im < C.S.im

def CylinderProjectionStatement (C : PrimitiveCylinderData) : Prop :=
  C.projX C.sigma = 0 ∧
  C.projY C.tau = 0 ∧
  C.projX C.tau = (C.w : EllipticCurve C.S) ∧
  C.projY C.sigma = -(C.w : EllipticCurve C.S) ∧
  (∀ m : ℤ, m • (C.w : EllipticCurve C.S) = 0 → m = 0) ∧
  (∀ Z : Cylinder C.K, C.piY Z = C.mulA (C.pi Z)) ∧
  C.pi.ker = AddSubgroup.zmultiples C.sigma ⊔ AddSubgroup.zmultiples C.tau

def CylinderFiberStatement (C : PrimitiveCylinderData) : Prop :=
  ((∀ Z ∈ C.horizSubgroup, C.IsRationalPt Z) ∧ Function.Bijective C.piHorizQuot) ∧
  ∀ U : C.horizSubgroup,
    (∀ W ∈ C.vertSet U.1, C.IsRationalPt W) ∧ Function.Bijective (C.piVertQuot U)

def CylinderExampleConstants (C : PrimitiveCylinderData) : Prop :=
  C.A = 2 ∧ C.B = 1 ∧ C.d₀ = 4 ∧ C.c = 3 ∧ C.b = 1 ∧ C.g₁ = 1 ∧
  C.f₀ = -8 ∧ C.E = -6 ∧ C.K = 17 ∧ C.lam = 15 ∧ C.nu = 8

def Spec_IX_1_PrimitiveCylinder : Prop :=
  CylinderGoursat ∧
  (∀ C : PrimitiveCylinderData, CylinderPeriodStatement C) ∧
  (∀ C : PrimitiveCylinderData, CylinderProjectionStatement C) ∧
  (∀ C : PrimitiveCylinderData, CylinderFiberStatement C) ∧
  ∃ C : PrimitiveCylinderData, CylinderExampleConstants C ∧
    1 < C.K ∧ C.d₀ * C.g₁ - C.b * C.c = 1 ∧ 0 < C.T.im ∧ C.T.im < C.S.im

def CylinderCoordinateStatement (C : PrimitiveCylinderData) : Prop :=
  (∀ Z : C.RatCylinder,
    ∃ r : ℚ, zClass ((r : ℂ) + (C.coordRho Z : ℂ) * C.S₀ +
      (C.coordTauC Z : ℂ) * C.T₀) = Z.1.1) ∧
  (∀ (Z : C.RatCylinder) (r s t : ℚ),
    zClass ((r : ℂ) + (s : ℂ) * C.S₀ + (t : ℂ) * C.T₀) = Z.1.1 →
      C.coordRho Z = s ∧ C.coordTauC Z = t) ∧
  (∀ P Q : C.RatCylinder, C.coordRho (P + Q) = C.coordRho P + C.coordRho Q ∧
    C.coordTauC (P + Q) = C.coordTauC P + C.coordTauC Q) ∧
  C.coordRho C.sigmaRat = 1 ∧ C.coordTauC C.sigmaRat = 0 ∧
  C.coordRho C.tauRat = 0 ∧ C.coordTauC C.tauRat = 1 ∧
  C.coordRho C.deltaRat = 1 ∧
  (∀ h : ℚ, C.coordRho (C.ratAxisPt h) = 0 ∧ C.coordTauC (C.ratAxisPt h) = 0) ∧
  ∀ Z : C.RatCylinder, ∃! R : C.RatCylinder, C.pi R.1 = C.pi Z.1 ∧ C.IsOrderedRep R

def CylinderMatchedStatement (C : PrimitiveCylinderData) : Prop :=
  ∀ P Q : C.RatCylinder, C.IsMatched P Q →
    C.coordRho P = -C.coordTauC Q ∧ C.coordRho Q = -C.coordTauC P ∧
    (∀ i : ℤ, C.IsMatched (C.moveP P i) (C.moveQ Q i)) ∧
    (∀ i : ℤ, C.IsMatched (C.moveQ P i) (C.moveP Q i)) ∧
    C.IsOrderedRep (C.ordered P) ∧ C.IsOrderedRep (C.ordered Q) ∧
    C.IsMatched (C.ordered P) (C.ordered Q) ∧
    (let k₁ := ⌊C.coordRho P⌋
     let k₂ := ⌊C.coordRho Q⌋
     C.moveQ (C.moveP (C.ordered P) k₁) k₂ = P ∧
       C.moveP (C.moveQ (C.ordered Q) k₁) k₂ = Q)

def CylinderCompatibleStatement (C : PrimitiveCylinderData) : Prop :=
  ∀ h : ℚ, C.IsCompatibleDisp h →
    C.projX (C.ratAxisPt h).1 = C.projY (C.ratAxisPt h).1 ∧
    IsRootOfUnity (C.kappaH h) ∧
    ∀ (F : ThetaGammaSystem C) (y : ℂ),
      F.thetaT (y + h) / F.thetaT y =
        C.kappaH h * (F.thetaS (C.a * y + h) / F.thetaS (C.a * y))

def CylinderGermStatement (C : PrimitiveCylinderData) : Prop :=
  ∀ (α β : ℂ), IsCylinderSign α → IsCylinderSign β →
    ∀ (P Q : C.RatCylinder) (h : ℚ),
      InMuPowGroup C.a (C.matchedConversionMult α β P Q h) ∧
      (C.IsMatched P Q → C.IsCompatibleDisp h →
        ∀ F : ThetaGammaSystem C, F.JointConclusion α β P Q h)

def CylinderValuationStatement (C : PrimitiveCylinderData) : Prop :=
  (∀ V : ValuationSubring ℂ, (∀ n : ℤ, (n : ℂ) ∈ V) →
    IsValUnit V C.a ∧ ∀ z : ℂ, InMuPowGroup C.a z → IsValUnit V z) ∧
  ∀ (k : Type) [Field k] [Algebra k ℂ] (V₀ : ValuationSubring k),
    (∀ n : ℤ, (n : k) ∈ V₀) →
    ∀ V : ValuationSubring ℂ, ExtendsVal V₀ V →
      (∀ z : ℂ, InMuPowGroup C.a z → IsValUnit V z) ∧
      (∀ (α β : ℂ), IsCylinderSign α → IsCylinderSign β →
        ∀ (P Q : C.RatCylinder) (h : ℚ),
          IsValUnit V (C.matchedConversionMult α β P Q h)) ∧
      (∀ h : ℚ, IsValUnit V (C.kappaH h))

def CylinderMatchedExample : Prop :=
  ∃ (C : PrimitiveCylinderData) (P Q : C.RatCylinder)
    (V₀ : ValuationSubring ℚ) (V : ValuationSubring ℂ),
    C.K = 17 ∧ C.IsCompatibleDisp (1 / 3) ∧
    C.kappaH (1 / 3) ≠ 1 ∧ C.kappaH (1 / 3) ^ 3 = 1 ∧
    C.IsMatched P Q ∧ ¬ C.IsOrderedRep P ∧
    C.matchedConversionMult 1 1 P Q (1 / 3) = C.a⁻¹ ∧
    C.matchedConversionMult 1 1 P Q (1 / 3) ≠ 1 ∧
    InMuPowGroup C.a (C.matchedConversionMult 1 1 P Q (1 / 3)) ∧
    (3 : ℚ) ∈ V₀.nonunits ∧ ExtendsVal V₀ V ∧
    IsValUnit V (C.matchedConversionMult 1 1 P Q (1 / 3)) ∧
    IsValUnit V (C.kappaH (1 / 3))

def Spec_IX_2_MatchedProducts : Prop :=
  (∀ C : PrimitiveCylinderData, CylinderCoordinateStatement C) ∧
  (∀ C : PrimitiveCylinderData, CylinderMatchedStatement C) ∧
  (∀ C : PrimitiveCylinderData, CylinderCompatibleStatement C) ∧
  (∀ C : PrimitiveCylinderData, CylinderGermStatement C) ∧
  (∀ C : PrimitiveCylinderData, CylinderValuationStatement C) ∧
  CylinderMatchedExample

end

end Hilbert12

end
