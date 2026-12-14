module

public import Hilbert12.CoreSpec
public import Hilbert12.CoreConvSupport
public import Hilbert12.CoreExtremalDescent
public import Hilbert12.CoreGaussAlgebraicity
public import Hilbert12.CoreReciprocityUnit
public import Mathlib

@[expose] public section

namespace Hilbert12

/-! ## E1. Character components and stabilizers -/

section Characters

variable {G : Type*} [CommGroup G] [Fintype G]

omit [Fintype G] in
theorem smoothing_factor_ne_zero [Finite G] (χ : G →* ℂˣ) (s : G) (p : ℕ) (hp : 2 ≤ p) :
    (χ s : ℂ)⁻¹ - (p : ℂ) ≠ 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  intro h
  have hs : ((χ s : ℂ)⁻¹) ^ Fintype.card G = 1 := by
    rw [inv_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one]
    simp
  rw [sub_eq_zero.mp h] at hs
  have he : p ^ Fintype.card G = 1 := by exact_mod_cast hs
  have hn : Fintype.card G ≠ 0 := Fintype.card_pos.ne'
  exact (one_lt_pow₀ (show 1 < p from hp) hn).ne' he

private theorem component_translate (χ : G →* ℂˣ) (s : G) (z : G → ℝ) :
    logComponent χ z = (χ s : ℂ) * logComponent χ (fun g ↦ z (g * s)) := by
  unfold logComponent
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun g ↦ ?_
  change (χ s : ℂ) * ((χ g : ℂ) * (z (g * s) : ℂ)) =
    (χ (g * s) : ℂ) * (z (g * s) : ℂ)
  rw [map_mul, Units.val_mul, mul_comm (χ g : ℂ) (χ s : ℂ), mul_assoc]

theorem bcg_character_component (χ : G →* ℂˣ) (s : G) (p : ℕ) (z : G → ℝ)
    (F : G → ℂ) (h : SmoothedLog s p z F) :
    logComponent χ (fun g ↦ Real.log (‖F g‖ ^ 2)) =
      ((χ s : ℂ)⁻¹ - (p : ℂ)) * logComponent χ z := by
  have ht : (χ s : ℂ)⁻¹ * logComponent χ z =
      logComponent χ (fun g ↦ z (g * s)) := by
    rw [component_translate χ s z, inv_mul_cancel_left₀ (χ s).ne_zero]
  rw [sub_mul, ht]
  unfold logComponent
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  dsimp only
  rw [h g, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

theorem bcg_character_component_ne_zero (χ : G →* ℂˣ) (s : G) (p : ℕ)
    (z : G → ℝ) (F : G → ℂ) (hp : 2 ≤ p) (h : SmoothedLog s p z F)
    (hz : logComponent χ z ≠ 0) :
    logComponent χ (fun g ↦ Real.log (‖F g‖ ^ 2)) ≠ 0 := by
  rw [bcg_character_component χ s p z F h]
  exact mul_ne_zero (smoothing_factor_ne_zero χ s p hp) hz

theorem stabilizer_le_ker_of_bcg_log (χ : G →* ℂˣ) (s : G) (p : ℕ)
    (z : G → ℝ) (F : G → ℂ) (hp : 2 ≤ p) (h : SmoothedLog s p z F)
    (hz : logComponent χ z ≠ 0) (x : G) (hx : ∀ g, F (g * x) = F g) :
    χ x = 1 := by
  have ht := component_translate χ x (fun g ↦ Real.log (‖F g‖ ^ 2))
  simp only [hx] at ht
  apply Units.ext
  apply mul_right_cancel₀ (bcg_character_component_ne_zero χ s p z F hp h hz)
  rw [Units.val_one, one_mul]
  exact ht.symm

theorem fixedField_ker_le_adjoin_of_bcg_log {k H : Type*} [Field k] [Field H]
    [Algebra k H] [FiniteDimensional k H] [IsGalois k H] [Algebra H ℂ]
    (σ : G ≃* (H ≃ₐ[k] H)) (χ : G →* ℂˣ) (s : G) (p : ℕ) (z : G → ℝ)
    (F : G → H) (hp : 2 ≤ p) (horb : ∀ g, F g = σ g (F 1))
    (h : SmoothedLog s p z (fun g ↦ algebraMap H ℂ (F g)))
    (hz : logComponent χ z ≠ 0) :
    IntermediateField.fixedField (χ.ker.map σ.toMonoidHom) ≤
      IntermediateField.adjoin k {F 1} := by
  apply IsGalois.fixedField_le_iff_fixingSubgroup_le.mpr
  intro τ hτ
  obtain ⟨x, rfl⟩ := σ.surjective τ
  have hx : σ x (F 1) = F 1 :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ _
      (IntermediateField.subset_adjoin k _ (Set.mem_singleton _))
  refine ⟨x, ?_, rfl⟩
  apply stabilizer_le_ker_of_bcg_log χ s p z _ hp h hz x
  intro g
  exact congrArg (algebraMap H ℂ) <| calc
    F (g * x) = σ (g * x) (F 1) := horb _
    _ = σ g (σ x (F 1)) := by rw [map_mul, AlgEquiv.mul_apply]
    _ = F g := (congrArg (σ g) hx).trans (horb g).symm

end Characters

/-! ## E1. Real embeddings and finite character duality -/

theorem real_embedding_sq_ne_neg_one {k L : Type*} [Field k] [Field L] [Algebra k L]
    (e : k →+* ℝ) (i : L) (hi : i ^ 2 = -1) : i ∉ Set.range (algebraMap k L) := by
  rintro ⟨a, rfl⟩
  have ha : a ^ 2 = -1 := by
    apply (algebraMap k L).injective
    rw [map_pow, map_neg, map_one, hi]
  have he := congrArg e ha
  rw [map_pow, map_neg, map_one] at he
  linarith [sq_nonneg (e a)]

theorem finite_abelian_char_separation {A : Type*} [CommGroup A] [Finite A]
    (a : A) (h : ∀ ψ : A →* ℂˣ, ψ a = 1) : a = 1 := by
  change Additive.ofMul a = (0 : Additive A)
  apply AddChar.forall_apply_eq_zero.mp
  intro ψ
  let f : A →* ℂ :=
    { toFun := fun x ↦ ψ (Additive.ofMul x)
      map_one' := ψ.map_zero_eq_one
      map_mul' := fun x y ↦ ψ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y) }
  exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) (h f.toHomUnits)

theorem exists_separating_character {A : Type*} [CommGroup A] [Finite A]
    (a : A) (ha : a ≠ 1) : ∃ ψ : A →* ℂˣ, ψ a ≠ 1 := by
  by_contra! h
  exact ha (finite_abelian_char_separation a h)

private theorem character_sign {A : Type*} [Group A] (c : A) (hc : c * c = 1)
    (ψ : A →* ℂˣ) : ψ c = 1 ∨ ψ c = -1 := by
  have hs : (ψ c : ℂ) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, ← map_mul, hc, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp hs with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

/-! ## E1. Quadratic twisting and generation -/

theorem even_character_twist_and_generation {k L : Type*} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    (c : L ≃ₐ[k] L) (η : (L ≃ₐ[k] L) →* ℂˣ) (K : IntermediateField k L)
    (hc_comm : ∀ a b : L ≃ₐ[k] L, a * b = b * a) (hc : c * c = 1)
    (hη : η c = -1) (_hquad : ∀ g, η g ^ 2 = 1)
    (hodd : ∀ χ : (L ≃ₐ[k] L) →* ℂˣ, χ c = -1 →
      IntermediateField.fixedField χ.ker ≤ K) : K = ⊤ := by
  let : CommGroup (L ≃ₐ[k] L) :=
    { (inferInstance : Group (L ≃ₐ[k] L)) with mul_comm := hc_comm }
  have hK : K.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro τ hτ
    have hker (ψ : (L ≃ₐ[k] L) →* ℂˣ) (hψ : ψ c = -1) : ψ τ = 1 :=
      IsGalois.fixedField_le_iff_fixingSubgroup_le.mp (hodd ψ hψ) hτ
    apply Subgroup.mem_bot.mpr
    apply finite_abelian_char_separation τ
    intro ψ
    rcases character_sign c hc ψ with h | h
    · have ht := hker (ψ * η) (by rw [MonoidHom.mul_apply, h, one_mul, hη])
      rw [MonoidHom.mul_apply, hker η hη, mul_one] at ht
      exact ht
    · exact hker ψ h
  exact (IsGalois.fixedField_eq_iff_fixingSubgroup_eq.mpr hK).symm.trans
    (IntermediateField.fixedField_bot (F := k) (E := L))

/-! ## E1. Concrete quadratic example -/

theorem odd_twist_example : OddTwistExample := by
  let : Algebra.IsQuadraticExtension ℝ ℂ :=
    { finrank_eq_two' := Complex.finrank_real_complex }
  have casesC (g : ℂ ≃ₐ[ℝ] ℂ) : g = 1 ∨ g = Complex.conjAe := by
    rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h | h
    · exact Or.inl (AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x)
    · exact Or.inr (AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x)
  have hcomm (a b : ℂ ≃ₐ[ℝ] ℂ) : a * b = b * a := by
    rcases casesC a with rfl | rfl <;> rcases casesC b with rfl | rfl <;> simp
  have hc : Complex.conjAe * Complex.conjAe = 1 := by
    apply AlgEquiv.ext
    intro z
    simp [AlgEquiv.mul_apply]
  have hn : Complex.conjAe ≠ 1 := by
    intro h
    have hi := congrArg (fun g : ℂ ≃ₐ[ℝ] ℂ ↦ (g Complex.I).im) h
    norm_num at hi
  let : CommGroup (ℂ ≃ₐ[ℝ] ℂ) :=
    { (inferInstance : Group (ℂ ≃ₐ[ℝ] ℂ)) with mul_comm := hcomm }
  obtain ⟨η, hη⟩ := exists_separating_character Complex.conjAe hn
  refine ⟨Algebra.IsQuadraticExtension.isGalois ℝ ℂ, hc, hcomm, η,
    (character_sign _ hc η).resolve_left hη, ?_, ?_⟩
  · intro g
    rw [sq, ← map_mul]
    rcases casesC g with rfl | rfl
    · rw [one_mul, map_one]
    · rw [hc, map_one]
  · have hk : η.ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro g hg
      rcases casesC g with h | h
      · exact Subgroup.mem_bot.mpr h
      · exact (hη (h ▸ (show η g = 1 from hg))).elim
    rw [hk, IntermediateField.fixedField_bot]

theorem spec_VIII_E1_abelianTowerGeneration : Spec_VIII_E1_AbelianTowerGeneration := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, odd_twist_example⟩
  · intro G _ _ χ s p hp
    exact smoothing_factor_ne_zero χ s p hp
  · intro G _ _ χ s p z F hp h hz
    exact ⟨bcg_character_component χ s p z F h,
      bcg_character_component_ne_zero χ s p z F hp h hz,
      stabilizer_le_ker_of_bcg_log χ s p z F hp h hz⟩
  · intro k H _ _ _ _ _ _ G _ _ σ χ s p z F hp ho h hz
    exact fixedField_ker_le_adjoin_of_bcg_log σ χ s p z F hp ho h hz
  · intro k L _ _ _ e i hi
    exact real_embedding_sq_ne_neg_one e i hi
  · intro A _ _ a h
    exact finite_abelian_char_separation a h
  · intro k L _ _ _ _ _ c η K hcomm hc hη hq ho
    exact even_character_twist_and_generation c η K hcomm hc hη hq ho

/-! ## E2. Local translation and arithmetic -/

section Master

variable {k Level : Type} [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
variable (R : ResidueTraceSystem k Level)

theorem trace_translation : TraceTranslation R := by
  intro t V e
  exact ⟨extremal_descent_eq_zero (R.E_dyadic t V e),
    fun g i ↦ inOneAddMax_of_typeII (R.T_orb t V e g i) 1,
    fun g i ↦ inOneAddMax_of_typeII (R.T_diag t V e g i) 1⟩

theorem translated_products (h : TraceTranslation R) (t : Level)
    (V : ValuationSubring ℂ) (e : ExtendsVal (R.V₀ t) V) (g : R.G t) :
    (∃ r : Fin (R.m t) → ℂ, (∀ i, InOneAddMax V (r i)) ∧
      (∏ i, r i) = R.F t (g * R.b t) / R.F t g ^ R.q t) ∧
    (∃ r : Fin (R.m_diag t) → ℂ, (∀ i, InOneAddMax V (r i)) ∧
      (∏ i, r i) = R.F_diag t g) := by
  exact ⟨⟨fun i ↦ (R.T_orb t V e g i).r 1, (h t V e).2.1 g, R.ratio t V e g⟩,
    ⟨fun i ↦ (R.T_diag t V e g i).r 1, (h t V e).2.2 g, R.diagonal t V e g⟩⟩

theorem arithmetic_at_level (h : TraceTranslation R) (t : Level) :
    ArithmeticAtLevel R t := by
  have hf := theorem5_4_algebraicity_and_F (k := k) (R.V₀ t) (R.π t) (R.π_mem t)
    (R.b t) (R.q t) (R.m t) (R.F t) (R.π_ne t) (R.π_max t) (R.q_ge t) (R.F_ne_zero t)
    (fun V e g ↦ (translated_products R h t V e g).1)
  have hu := theorem5_4_diagonal_U (k := k) (R.V₀ t) (R.π t) (R.π_mem t)
    (R.F_diag t) (R.m_diag t) (R.π_ne t) (R.π_max t)
    (fun V e g ↦ (translated_products R h t V e g).2)
  refine ⟨hf.1, ?_, hu.1, ?_⟩
  · intro E _ _ _ _ _ f he
    exact hf.2 E f he
  · intro E _ _ _ _ _ f he
    exact hu.2 E f he

variable {L : Type} [Field L] [Algebra k L] [Algebra L ℂ] [IsScalarTower k L ℂ]
variable [FiniteDimensional k L] [IsGalois k L]
variable (C : ClassicalArithmeticSystem k Level R L)

/-! ## E2. Global unitness from the Artin orbit -/

theorem unit_orbit_of_generator (t : Level)
    (har : ArtinReciprocity (C.H t) (C.σ t) (C.F_Ω t))
    (x : C.H t) (hx : ∀ g, (C.σ t g x : C.Ω t) = C.F_Ω t g) : UnitOrbit R C t := by
  have hn (g : R.G t) : C.σ t g x ≠ 0 := by
    intro h
    apply R.F_ne_zero t g
    rw [← C.lift_eq, ← hx, h]
    exact map_zero (algebraMap (C.Ω t) ℂ)
  let U (g : R.G t) : (C.H t)ˣ := Units.mk0 _ (hn g)
  have hu (g : R.G t) : ((U g : C.H t) : C.Ω t) = C.F_Ω t g := hx g
  refine ⟨U, hu, ?_, ?_⟩
  · intro g
    change C.σ t g x = C.σ t g (C.σ t 1 x)
    rw [map_one, AlgEquiv.one_apply]
  · intro v hv
    exact global_unitness_from_auxiliary_levels (R.j t) U v (C.auxiliary t har U hu v hv)

/-! ## E2. Generation in an arbitrary target extension -/

theorem tower_generation (hU : ∀ t, UnitOrbit R C t) : K_gen R L = ⊤ := by
  apply even_character_twist_and_generation C.c C.η _ C.comm C.c_sq C.odd C.quadratic
  intro χ hχ
  obtain ⟨t, ι, res, ψ, s, p, z, he, hr, rfl, hp, hlog, hz⟩ := C.bcg χ hχ
  obtain ⟨U, hu, ho, _⟩ := hU t
  let u : C.H t := U 1
  have hmem : ι u ∈ K_gen R L := by
    refine IntermediateField.subset_adjoin k _ ⟨t, ?_⟩
    exact (he u).trans ((congrArg (algebraMap (C.Ω t) ℂ) (hu 1)).trans (C.lift_eq t 1))
  apply IsGalois.fixedField_le_iff_fixingSubgroup_le.mpr
  intro τ hτ
  have hfix : τ (ι u) = ι u :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ _ hmem
  have huτ : C.σ t (res τ) u = u := ι.injective ((hr τ u).symm.trans hfix)
  change ψ (res τ) = 1
  apply stabilizer_le_ker_of_bcg_log ψ s p z (R.F t) hp hlog hz
  intro g
  have hf (x : R.G t) :
      R.F t x = algebraMap (C.Ω t) ℂ ((C.σ t x u : C.H t) : C.Ω t) := by
    rw [← C.lift_eq, ← hu]
    exact congrArg (fun y : C.H t ↦ algebraMap (C.Ω t) ℂ (y : C.Ω t)) (ho x)
  rw [hf (g * res τ), hf g, map_mul, AlgEquiv.mul_apply, huτ]

theorem every_subextension_le_generated (hU : ∀ t, UnitOrbit R C t)
    (M : IntermediateField k L) : M ≤ K_gen R L := by
  rw [tower_generation R C hU]
  exact le_top

end Master

/-! ## E2. The master theorem -/

/-- The five conclusions follow from the two systems and Modules A through E1. -/
theorem master_theorem_1_1 {k Level L : Type} [Field k] [Algebra ℚ k]
    [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ] [Field L] [Algebra k L] [Algebra L ℂ]
    [IsScalarTower k L ℂ] [FiniteDimensional k L] [IsGalois k L]
    (R : ResidueTraceSystem k Level) (C : ClassicalArithmeticSystem k Level R L) :
    MasterTheoremConclusion R C := by
  have ht := trace_translation R
  have ha := arithmetic_at_level R ht
  have har (t : Level) : ArtinReciprocity (C.H t) (C.σ t) (C.F_Ω t) := by
    have hf := (ha t).2.1 (C.Ω t) (C.F_Ω t) (C.lift_eq t)
    exact artin_reciprocity_of_coset_congruences (k := k) (Ω := C.Ω t) (G := R.G t)
      (H := C.H t) (σ := C.σ t) (ρ := C.ρ t) (C.O t) (C.A t) (C.F_Ω t)
      (C.ρ_surj t) (C.restricts t) (C.index_two t) (C.chebotarev_F_to_coset t hf)
  have hu (t : Level) : UnitOrbit R C t := by
    obtain ⟨hx, he⟩ := har t
    exact unit_orbit_of_generator R C t (har t) ⟨C.F_Ω t 1, hx⟩ (fun g ↦ (he g).symm)
  exact ⟨ht, ha, har, hu, tower_generation R C hu,
    every_subextension_le_generated R C hu⟩

/-! ## E2. Arithmetic calculations for the quadratic model -/

theorem quadratic_unit_checks :
    let a : ℂ := (Real.sqrt 2 : ℂ)
    let u := 3 + 2 * a
    let v := 3 - 2 * a
    u * v = 1 ∧ u ^ 3 - v = 3 * (32 + 24 * a) ∧
    v ^ 3 - u = 3 * (32 - 24 * a) ∧
    Real.log (‖u‖ ^ 2) - Real.log (‖v‖ ^ 2) ≠ 0 ∧
    IntermediateField.adjoin ℚ {u} = IntermediateField.adjoin ℚ {a} := by
  intro a u v
  have ha : a ^ 2 = 2 := by
    dsimp only [a]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have huv : u * v = 1 := by
    dsimp only [u, v]
    linear_combination -4 * ha
  refine ⟨huv, ?_, ?_, ?_, ?_⟩
  · dsimp only [u, v]
    linear_combination (36 + 8 * a) * ha
  · dsimp only [u, v]
    linear_combination (36 - 8 * a) * ha
  · have hu : 1 < ‖u‖ := by
      have he : u = ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) := by
        simp [u, a]
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.sqrt_nonneg 2]
    have hv : v = u⁻¹ := by
      have hn : u ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hu)
      apply mul_left_cancel₀ hn
      rw [huv, mul_inv_cancel₀ hn]
    have hp := Real.log_pos (one_lt_pow₀ hu (by decide : (2 : ℕ) ≠ 0))
    rw [hv, norm_inv, inv_pow, Real.log_inv]
    intro h
    linarith
  · have h₂ (K : IntermediateField ℚ ℂ) : (2 : ℂ) ∈ K := by
      rw [← one_add_one_eq_two]
      exact K.add_mem K.one_mem K.one_mem
    have h₃ (K : IntermediateField ℚ ℂ) : (3 : ℂ) ∈ K := by
      rw [show (3 : ℂ) = 2 + 1 by norm_num]
      exact K.add_mem (h₂ K) K.one_mem
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      have hm : a ∈ IntermediateField.adjoin ℚ ({a} : Set ℂ) :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      change 3 + 2 * a ∈ IntermediateField.adjoin ℚ ({a} : Set ℂ)
      exact add_mem (h₃ _) (mul_mem (h₂ _) hm)
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      have hm : u ∈ IntermediateField.adjoin ℚ ({u} : Set ℂ) :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      have he : (u - 3) / 2 = a := by
        dsimp only [u]
        ring
      rw [← he]
      exact div_mem (sub_mem hm (h₃ _)) (h₂ _)

/-! ## E2. The quadratic model at three -/

namespace QuadraticModel

/-! ### Valuation rings and the constant residue trace -/

private theorem valUnit_of_sum {K : Type} [Field K] (V : ValuationSubring K)
    (x : K) (hs : x + x⁻¹ = 6) : IsValUnit V x := by
  have h6 : x + x⁻¹ ∈ V := by
    rw [hs]
    exact ofNat_mem V 6
  rcases V.mem_or_inv_mem x with h | h
  · exact ⟨h, by simpa only [add_sub_cancel_left] using sub_mem h6 h⟩
  · exact ⟨by simpa only [add_sub_cancel_right] using sub_mem h6 h, h⟩

private theorem three_max (V : ValuationSubring ℂ) (h : (3 : ℂ) ∈ V.nonunits) :
    (3 : V) ∈ IsLocalRing.maximalIdeal V := by
  apply ValuationSubring.coe_mem_nonunits_iff.mp
  change V.subtype ((3 : ℕ) : V) ∈ V.nonunits
  rw [map_natCast]
  exact h

private theorem trace_at_three (V : ValuationSubring ℂ) (h : (3 : ℂ) ∈ V.nonunits) :
    ∃ D : ScaledTraceData ℂ V (ZMod 3) 3, ∀ x, D.f x = 1 := by
  have hm := three_max V h
  have hc : CharP (IsLocalRing.ResidueField V) 3 := by
    apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
    rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff]
    exact hm
  let I (z : ZMod 3 × ℤ) : ℤ := if 0 ≤ z.2 then 1 else 0
  have hj (x : ZMod 3) (n : ℤ) : windingJump I x n = if n = 0 then 1 else 0 := by
    simp only [windingJump, I]
    split_ifs <;> omega
  have hs (N : ℕ) (x : ZMod 3) :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (windingJump I x n : ℂ)) = 1 := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single_of_mem 0 h0]
    · simp [hj]
    · intro n _ hn
      simp [hj, hn]
  let D : ScaledTraceData ℂ V (ZMod 3) 3 :=
    { q_prime := by decide
      q_ne_two := by decide
      char_res := hc
      a := 4
      a_mem := ofNat_mem V 4
      one_sub_a_ne_zero := by norm_num
      one_add_a_ne_zero := by norm_num
      one_sub_a_mem_max := by
        have he : (⟨1 - 4, sub_mem V.one_mem (ofNat_mem V 4)⟩ : V) = -3 := by
          apply Subtype.ext
          change (1 : ℂ) - 4 = -V.subtype ((3 : ℕ) : V)
          rw [map_natCast]
          norm_num
        rw [he]
        exact (IsLocalRing.maximalIdeal V).neg_mem hm
      ω := 1
      ω_ne_zero := one_ne_zero
      β := 1
      β_mem := V.one_mem
      β_inv_mem := by
        rw [inv_one]
        exact V.one_mem
      G_circ := fun _ ↦ 1
      χ := fun _ ↦ 1
      nu := fun _ ↦ 0
      χ_ne_zero := fun _ ↦ one_ne_zero
      χ_mem := fun _ ↦ V.one_mem
      χ_inv_mem := fun _ ↦ by
        rw [inv_one]
        exact V.one_mem
      χ_shift := by simp
      G_circ_shift := by simp
      G_circ_bound := fun _ ↦ by
        rw [one_mul]
        exact V.one_mem
      U_n := fun _ ↦ 0
      comp := fun u z ↦ (u - z.1, 0)
      comp_proj := fun _ _ ↦ rfl
      χ_comp := by simp
      ord_u := fun _ _ ↦ 0
      I_u := fun _ ↦ I
      I_u_bound := by
        intro _
        refine ⟨1, fun x n ↦ ⟨fun hlo ↦ ?_, fun hhi ↦ ?_⟩⟩
        · exact ite_eq_right (by omega : ¬0 ≤ n)
        · exact ite_eq_left (by omega : 0 ≤ n)
      Vert := fun _ ↦ Unit
      Vert_fin := fun _ ↦ inferInstance
      w_V := fun _ _ ↦ 1
      B_u := fun _ _ ↦ 5
      B_u_bound := by
        intro _ _
        rw [one_pow, one_mul]
        exact ofNat_mem V 5
      trace_eq := by
        intro u N _
        simp only [zpow_zero, mul_one, hs, Finset.sum_const, Finset.card_univ,
          ZMod.card, Fintype.card_unit, nsmul_eq_mul]
        norm_num }
  refine ⟨D, fun x ↦ ?_⟩
  have he : D.scaledVal (x, 0) = 1 := by
    apply Subtype.ext
    change (1 : ℂ) * 1 * 1⁻¹ = 1
    simp
  exact (congrArg (IsLocalRing.residue V) he).trans (map_one _)

/-! ### The fourth-power congruence -/

private def ReducesToOne (V : ValuationSubring ℂ) (x : ℂ) : Prop :=
  ∃ h : IsValUnit V x, IsLocalRing.residue V ⟨x, h.1⟩ = 1

private theorem reduces_one (V : ValuationSubring ℂ) : ReducesToOne V 1 := by
  refine ⟨⟨V.one_mem, ?_⟩, ?_⟩
  · rw [inv_one]
    exact V.one_mem
  · exact map_one (IsLocalRing.residue V)

private theorem reduces_fourth (V : ValuationSubring ℂ) (h : (3 : ℂ) ∈ V.nonunits)
    (x : ℂ) (hx : x ≠ 0) (hs : x + x⁻¹ = 6) : ReducesToOne V (x ^ 4) := by
  have hu := valUnit_of_sum V x hs
  have hi : (x ^ 4)⁻¹ ∈ V := by
    rw [← inv_pow]
    exact pow_mem hu.2 4
  refine ⟨⟨pow_mem hu.1 4, hi⟩, ?_⟩
  let X : V := ⟨x, hu.1⟩
  have he : X ^ 2 + 1 = 6 * X := by
    apply Subtype.ext
    change x ^ 2 + 1 = 6 * x
    rw [← hs, add_mul, inv_mul_cancel₀ hx, sq]
  have h3 := (IsLocalRing.residue_eq_zero_iff _).mpr (three_max V h)
  have h6 : IsLocalRing.residue V 6 = 0 := by
    rw [show (6 : V) = 3 + 3 by norm_num, map_add, h3, zero_add]
  have hr := congrArg (IsLocalRing.residue V) he
  rw [map_add, map_pow, map_one, map_mul, h6, zero_mul] at hr
  change IsLocalRing.residue V (X ^ 4) = 1
  rw [map_pow, show 4 = 2 * 2 from rfl, pow_mul, eq_neg_iff_add_eq_zero.mpr hr,
    neg_sq, one_pow]

/-! ### Type II bundles -/

private noncomputable def bundle (V : ValuationSubring ℂ) (h : (3 : ℂ) ∈ V.nonunits)
    (r : ZMod 3 → ℂ) (h0 : r 0 = 1) (hr : ∀ i, ReducesToOne V (r i)) :
    TypeIITraceBundle ℂ V (ZMod 3) 3 1 := by
  let D := (trace_at_three V h).choose
  have hd : ∀ x, D.f x = 1 := (trace_at_three V h).choose_spec
  have hu (i) : IsValUnit V (r i) := (hr i).choose
  have he (i) : IsLocalRing.residue V ⟨r i, (hu i).1⟩ = 1 := (hr i).choose_spec
  exact
    { q_prime := ⟨by decide⟩
      q_ne_two := by decide
      h_pos := le_rfl
      hg := ⟨1, by simp [ZMod.card], by decide, 1, by rw [ZMod.addOrderOf_one, pow_one]⟩
      D_fwd := D
      D_inv := D
      fwd_ne_zero := fun x ↦ by
        rw [hd]
        exact one_ne_zero
      inv_eq := fun x ↦ by rw [hd, inv_one]
      g₀ := 0
      x₀ := 1
      hx₀ := by decide
      r := r
      r_zero := h0
      r_mem := fun i ↦ (hu i).1
      r_inv_mem := fun i ↦ (hu i).2
      c₀ := 1
      c₀_ne_zero := one_ne_zero
      coset_ratio := by
        intro i
        simp only [hd, he, one_pow, one_mul, inv_one] }

/-! ### The dyadic descent witness -/

private def zeroDescent : ExtremalDescentData ℤ (ZMod 3) 3 where
  q_prime := ⟨by decide⟩
  q_ne_two := by decide
  B := fun _ ↦ 0
  B_finite := Set.finite_range _
  rev := id
  B_rev := by simp
  shift := (· + ·)
  shift_zero := add_zero
  shift_add := add_assoc
  shift_rev := fun _ _ ↦ rfl
  ref := id
  B_ref := by simp
  conv_at_min := by
    intro d hd _ _ he
    change (0 : ℤ) = -d at he
    omega

/-! ### The residue trace system -/

private noncomputable def system {G : Type} [CommGroup G] [Fintype G]
    (j : G) (hj : j * j = 1) (F : G → ℂ)
    (hm : ∀ g, F (j * g) * F g = 1) (hs : ∀ g, F (j * g) + F g = 6) :
    ResidueTraceSystem ℚ Unit := by
  let V₀ := spec_VIII_C1_GaussAlgebraicity.2.2.2.2.choose
  have h3 : (3 : ℚ) ∈ V₀.nonunits :=
    spec_VIII_C1_GaussAlgebraicity.2.2.2.2.choose_spec.choose_spec.2.1
  have hπ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp h3
  have hv (V : ValuationSubring ℂ) (e : ExtendsVal V₀ V) : (3 : ℂ) ∈ V.nonunits := by
    simpa using (e.nonunits_iff 3).mpr h3
  have hn (g) : F g ≠ 0 := by
    intro he
    have hh := hm g
    rw [he, mul_zero] at hh
    exact zero_ne_one hh
  have hi (g) : F (j * g) = (F g)⁻¹ :=
    mul_right_cancel₀ (hn g) ((hm g).trans (inv_mul_cancel₀ (hn g)).symm)
  let r (g : G) (i : ZMod 3) := if i = 1 then F (j * g) ^ 4 else 1
  have hr (V : ValuationSubring ℂ) (e : ExtendsVal V₀ V) (g : G) (i : ZMod 3) :
      ReducesToOne V (r g i) := by
    unfold r
    split
    · apply reduces_fourth V (hv V e) _ (hn _)
      have ht := hs (j * g)
      rw [hi (j * g), add_comm] at ht
      exact ht
    · exact reduces_one V
  refine
    { G := fun _ ↦ G
      j := fun _ ↦ j
      j_sq := fun _ ↦ hj
      F := fun _ ↦ F
      F_ne_zero := fun _ ↦ hn
      inertia := fun _ ↦ hi
      q := fun _ ↦ 3
      q_ge := fun _ ↦ by decide
      q_prime := fun _ ↦ by decide
      b := fun _ ↦ j
      V₀ := fun _ ↦ V₀
      π := fun _ ↦ 3
      π_mem := fun _ ↦ hπ.choose
      π_ne := fun _ ↦ by norm_num
      π_max := fun _ ↦ hπ.choose_spec
      m := fun _ ↦ 1
      m_diag := fun _ ↦ 1
      F_diag := fun _ _ ↦ 1
      F_diag_ne := fun _ _ ↦ one_ne_zero
      Γ := fun _ ↦ ℤ
      Idx := fun _ ↦ ZMod 3
      E_dyadic := fun _ _ _ ↦ zeroDescent
      D := fun _ ↦ ZMod 3
      h := fun _ ↦ 1
      T_orb := fun _ V e g _ ↦ bundle V (hv V e) (r g) (by simp [r]) (hr V e g)
      T_diag := fun _ V e _ _ ↦
        bundle V (hv V e) (fun _ ↦ 1) rfl (fun _ ↦ reduces_one V)
      ratio := ?_
      diagonal := ?_ }
  · intro _ V e g
    change (∏ _i : Fin 1, r g 1) = F (g * j) / F g ^ 3
    rw [Fintype.prod_unique, mul_comm g j]
    change (if (1 : ZMod 3) = 1 then F (j * g) ^ 4 else 1) = _
    rw [ite_eq_left rfl, hi, div_eq_mul_inv, ← inv_pow]
    ring
  · intro _ V e g
    change (∏ _i : Fin 1, (1 : ℂ)) = 1
    simp

/-! ### Infinitely many height-one primes -/

open IsDedekindDomain

private theorem infinite_spectrum (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    [Algebra.IsIntegral ℤ O] : Infinite (HeightOneSpectrum O) := by
  let : Infinite (HeightOneSpectrum ℤ) :=
    Infinite.of_surjective _ (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).surjective
  apply Infinite.of_surjective (HeightOneSpectrum.under ℤ)
  intro p
  have hk : RingHom.ker (Int.castRingHom O) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot (Int.castRingHom O)).mp Int.cast_injective
  obtain ⟨Q, hQ, he⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := O) p.asIdeal
      (hk.le.trans bot_le)
  have hn : Q ≠ ⊥ := by
    intro h
    apply p.ne_bot
    rw [← he, h]
    exact hk
  exact ⟨⟨Q, hQ, hn⟩, HeightOneSpectrum.ext he⟩

/-! ### Auxiliary residue degrees and unit levels -/

private theorem degree_data {r : ℕ} (hr : r.Prime) : ResidueDegreeData r r := by
  let B := GaloisField 2 r
  have hd : Module.finrank (ZMod 2) B = r := GaloisField.finrank 2 hr.ne_zero
  refine ⟨ZMod 2, ZMod 2, B, B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 1, hr.not_dvd_one,
    ?_, ?_, hd⟩
  · simp
  · rw [hd]

private theorem levels {H G : Type} [Field H] [CommGroup G] [Finite G]
    (j : G) (hj : j * j = 1) (U : G → Hˣ) (v : Additive Hˣ →+ ℤ)
    (hv : IsFinitePrimeMap v) (e : H →+* ℂ)
    (hm : ∀ g, e (U (j * g) : H) * e (U g : H) = 1)
    (hs : ∀ g, e (U (j * g) : H) + e (U g : H) = 6) :
    AuxiliaryUnitLevelData j U v := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hi (g) : U (j * g) = (U g)⁻¹ := by
    have hh : U (j * g) * U g = 1 := by
      apply Units.ext
      apply e.injective
      rw [Units.val_mul, Units.val_one, map_mul, map_one, hm]
    exact mul_right_cancel (hh.trans (inv_mul_cancel (U g)).symm)
  obtain ⟨W, _, hw⟩ := hv
  have hn (g) : 0 ≤ v (Additive.ofMul (U g)) := by
    apply (hw _).mpr
    have ht : (U g : H) + (U g : H)⁻¹ = 6 := by
      rw [← Units.val_inv_eq_inv_val, ← hi g, add_comm]
      apply e.injective
      rw [map_add, map_ofNat, hs]
    exact (valUnit_of_sum W _ ht).1
  have hz (g) : v (Additive.ofMul (U g)) = 0 := by
    have hn' := hn (j * g)
    rw [hi, ofMul_inv, map_neg] at hn'
    exact le_antisymm (neg_nonneg.mp hn') (hn g)
  refine ⟨hj, hi, ?_⟩
  intro _ N g
  obtain ⟨r, hr, hp⟩ := Nat.exists_infinite_primes (N + 1)
  let π := MonoidHom.id G
  have hk (u : π.ker) : u = 1 := Subtype.ext u.property
  let : Unique π.ker := { default := 1, uniq := hk }
  have ht (τ : H ≃ₐ[H] H) : τ = 1 := AlgEquiv.ext fun x ↦ τ.commutes x
  let φ : (H ≃ₐ[H] H) ≃* π.ker :=
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun τ ↦ (ht τ).symm
      right_inv := fun u ↦ (hk u).symm
      map_mul' := fun _ _ ↦ (one_mul _).symm }
  let Z (a : G) := U a ^ 2
  have ha (τ : H ≃ₐ[H] H) (a : G) : τ (Z a : H) = (Z (a * (φ τ : G)) : H) := by
    rw [ht τ, AlgEquiv.one_apply]
    change (Z a : H) = (Z (a * 1) : H)
    rw [mul_one]
  have hd : FreshDistribution π j U Z := by
    intro a
    rw [Fintype.prod_unique]
    change ((U (a * 1) ^ 2 : Hˣ) : H) = ((U a / U (a * j⁻¹) : Hˣ) : H)
    have he : j⁻¹ = j := mul_right_cancel ((inv_mul_cancel j).trans hj.symm)
    rw [mul_one, he, mul_comm a j, hi, div_inv_eq_mul, sq]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, G,
    inferInstance, inferInstance, π, φ, Z, g, r, Unit, inferInstance,
    fun _ ↦ r, fun _ ↦ 0, rfl, ha, hd, hp, hr, fun _ ↦ degree_data hp, ?_⟩
  have he : Units.map (Algebra.norm H) (Z g) = U g ^ 2 := by
    apply Units.ext
    exact rel_norm_eq_sq_of_fresh_dist π φ j U Z hj hi ha hd g
  rw [he, sq, ofMul_mul, map_add, hz]
  simp

/-! ### The degree of the real quadratic field -/

private theorem sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem sqrt_irr (q : ℚ) : algebraMap ℚ ℂ q ≠ (Real.sqrt 2 : ℂ) := by
  intro h
  apply irrational_sqrt_two.ne_rat q
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast]
  exact h.symm

open Polynomial in
private theorem degree_two :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)}) = 2 := by
  let a : ℂ := Real.sqrt 2
  let p : Polynomial ℚ := X ^ 2 - C 2
  have hm : p.Monic := monic_X_pow_sub_C 2 (by decide : (2 : ℕ) ≠ 0)
  have he : aeval a p = 0 := by
    rw [show p = X ^ 2 - C 2 from rfl, map_sub, map_pow, aeval_X, aeval_C, map_ofNat]
    exact sub_eq_zero.mpr sqrt_sq
  have hi : IsIntegral ℚ a := ⟨p, hm, he⟩
  rw [IntermediateField.adjoin.finrank hi]
  apply le_antisymm
  · exact (natDegree_le_of_dvd (minpoly.dvd ℚ a he) hm.ne_zero).trans_eq
      (natDegree_X_pow_sub_C (2 : ℚ))
  · apply (minpoly.two_le_natDegree_iff hi).mpr
    rintro ⟨q, hq⟩
    exact sqrt_irr q hq

/-! ### The odd logarithmic component -/

private theorem odd_log {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (j : G) (hj : 1 ≠ j) (hall : (Finset.univ : Finset G) = {1, j})
    (F : G → ℂ) (hu : F 1 = 3 + 2 * (Real.sqrt 2 : ℂ))
    (hw : F j = 3 - 2 * (Real.sqrt 2 : ℂ)) (χ : G →* ℂˣ) (hχ : χ j = -1) :
    logComponent χ (fun g ↦ -Real.log (‖F g‖ ^ 2)) ≠ 0 := by
  have he : logComponent χ (fun g ↦ -Real.log (‖F g‖ ^ 2)) =
      -((Real.log (‖F 1‖ ^ 2) - Real.log (‖F j‖ ^ 2) : ℝ) : ℂ) := by
    unfold logComponent
    rw [hall, Finset.sum_pair hj, map_one, hχ, Units.val_one,
      show ((-1 : ℂˣ) : ℂ) = -1 from rfl]
    simp only [Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  rw [he, hu, hw]
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr quadratic_unit_checks.2.2.2.1)

/-! ### Construction of the classical arithmetic system -/

set_option maxHeartbeats 1200000 in
-- Elaborating the arithmetic system witness exceeds the default heartbeat limit.
private theorem witness {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [IsScalarTower ℚ L ℂ] [Algebra.IsQuadraticExtension ℚ L]
    (a : L) (ha : algebraMap L ℂ a = (Real.sqrt 2 : ℂ)) : MasterTheoremNonVacuous := by
  classical
  let G := L ≃ₐ[ℚ] L
  let : CommGroup G := IsCyclic.commGroup
  let : Fintype G := Fintype.ofFinite G
  have hc : Nat.card G = 2 :=
    (IsGalois.card_aut_eq_finrank ℚ L).trans
      (Algebra.IsQuadraticExtension.finrank_eq_two ℚ L)
  have hc' : Fintype.card G = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hc
  have hm : ¬∀ τ : G, τ a = a := by
    intro h
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) a).mpr h
    exact sqrt_irr q ((RingHom.map_rat_algebraMap (algebraMap L ℂ) q).symm.trans
      ((congrArg (algebraMap L ℂ) hq).trans ha))
  obtain ⟨j, hj⟩ := not_forall.mp hm
  have hn : (1 : G) ≠ j := by
    intro e
    exact hj (congrArg (fun τ : G ↦ τ a) e.symm)
  have hs : a ^ 2 = 2 := by
    apply (algebraMap L ℂ).injective
    rw [map_pow, ha, map_ofNat, sqrt_sq]
  have hja : j a = -a := by
    have he : j a ^ 2 = a ^ 2 := by rw [← map_pow, hs, map_ofNat]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hj
  have hall : (Finset.univ : Finset G) = {1, j} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hc', hn]
  have casesG (g : G) : g = 1 ∨ g = j := by
    have h := Finset.mem_univ g
    rw [hall, Finset.mem_insert, Finset.mem_singleton] at h
    exact h
  have h2 (g : G) : g * g = 1 := by
    have h : g ^ Fintype.card G = 1 := pow_card_eq_one
    rw [hc', sq] at h
    exact h
  have hcomm (x y : G) : x * y = y * x := mul_comm x y
  let f (g : G) := g (3 + 2 * a)
  let F (g : G) := algebraMap L ℂ (f g)
  have hu : F 1 = 3 + 2 * (Real.sqrt 2 : ℂ) := by
    change algebraMap L ℂ (3 + 2 * a) = _
    rw [map_add, map_mul, map_ofNat, map_ofNat, ha]
  have hw : F j = 3 - 2 * (Real.sqrt 2 : ℂ) := by
    simp only [F, f, map_add, map_mul, map_ofNat, hja, map_neg, ha]
    ring
  have hmul (g : G) : F (j * g) * F g = 1 := by
    rcases casesG g with rfl | rfl
    · rw [mul_one, mul_comm, hu, hw]
      exact quadratic_unit_checks.1
    · rw [h2, hu, hw]
      exact quadratic_unit_checks.1
  have hadd (g : G) : F (j * g) + F g = 6 := by
    rcases casesG g with rfl | rfl
    · rw [mul_one, hw, hu]
      ring
    · rw [h2, hu, hw]
      ring
  let R := system j (h2 j) F hmul hadd
  let H : IntermediateField ℚ L := ⊤
  let σ : G ≃* (H ≃ₐ[ℚ] H) :=
    (IntermediateField.topEquiv (F := ℚ) (E := L)).symm.autCongr
  have hr : RestrictsAs H σ (MonoidHom.id G) := fun _ _ ↦ rfl
  obtain ⟨η, hη⟩ := exists_separating_character j hn.symm
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, R, ?_, rfl, rfl, hu⟩
  refine
    { Ω := fun _ ↦ L
      O := fun _ ↦ NumberField.RingOfIntegers L
      H := fun _ ↦ H
      galoisH := fun _ ↦ isGalois_iff_isGalois_top.mpr (inferInstance : IsGalois ℚ L)
      σ := fun _ ↦ σ
      ρ := fun _ ↦ MonoidHom.id G
      ρ_surj := fun _ g ↦ ⟨g, rfl⟩
      restricts := fun _ ↦ hr
      A := fun _ ↦ ⊥
      index_two := fun _ ↦ Subgroup.index_bot.trans hc
      F_Ω := fun _ ↦ f
      lift_eq := fun _ _ ↦ rfl
      chebotarev_F_to_coset := ?_
      auxiliary := ?_
      comm := hcomm
      c := j
      c_sq := h2 j
      η := η
      odd := (character_sign j (h2 j) η).resolve_left hη
      quadratic := fun g ↦ by rw [sq, ← map_mul, h2, map_one]
      bcg := ?_ }
  · intro _ _ τ _ g
    change G at g
    let : Infinite (HeightOneSpectrum (NumberField.RingOfIntegers L)) :=
      infinite_spectrum _
    apply Set.infinite_univ.mono
    intro P _
    change P.valuation L (τ (f g) - f (g * τ)) < 1
    have he : τ (f g) = f (g * τ) := by
      rw [hcomm g τ]
      rfl
    rw [he, sub_self, map_zero]
    exact zero_lt_one
  · intro _ _ U hU v hv
    let e := (algebraMap L ℂ).comp H.val.toRingHom
    have he (g : G) : e (U g : H) = F g := congrArg (algebraMap L ℂ) (hU g)
    apply levels j (h2 j) U v hv e
    · intro g
      rw [he, he, hmul]
    · intro g
      rw [he, he, hadd]
  · intro χ hχ
    refine ⟨(), H.val, MonoidHom.id G, χ, 1, 2, fun g ↦ -Real.log (‖F g‖ ^ 2),
      fun _ ↦ rfl, hr, rfl, le_rfl, ?_, odd_log j hn hall F hu hw χ hχ⟩
    intro g
    change G at g
    change Real.log (‖F g‖ ^ 2) = -Real.log (‖F (g * 1)‖ ^ 2) -
      ((2 : ℕ) : ℝ) * -Real.log (‖F g‖ ^ 2)
    rw [mul_one]
    ring

end QuadraticModel

/-! ## E2. Nonvacuity and final specification -/

/-- The real quadratic unit at three supplies a nonconstant model. -/
theorem master_theorem_nonvacuous : MasterTheoremNonVacuous := by
  let K := IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)}
  let : Algebra.IsQuadraticExtension ℚ K :=
    { finrank_eq_two' := QuadraticModel.degree_two }
  let a : K := ⟨(Real.sqrt 2 : ℂ), IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let : NumberField K := NumberField.of_module_finite ℚ K
  exact QuadraticModel.witness (L := K) a rfl

theorem spec_VIII_E2_MasterTheorem1_1 : Spec_VIII_E2_MasterTheorem1_1 :=
  ⟨@master_theorem_1_1, master_theorem_nonvacuous⟩

end Hilbert12

end
