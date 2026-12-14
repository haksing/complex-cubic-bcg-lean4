module

public import Hilbert12.CoreSpec
public import Hilbert12.CoreGaussAlgebraicity
public import Mathlib

@[expose] public section

namespace Hilbert12

theorem index2_complement_generates {Γ : Type*} [Group Γ] (A S : Subgroup Γ)
    (hA : A.index = 2) (h : ∀ t, t ∉ A → t ∈ S) : S = ⊤ := by
  obtain ⟨a, ha, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hA
  apply top_unique
  intro b _
  by_cases hb : b ∈ A
  · have hn : b * a ∉ A := fun e =>
      ha (((Subgroup.mul_mem_iff_of_index_two hA).mp e).mp hb)
    exact (S.mul_mem_cancel_right (h a ha)).mp (h _ hn)
  exact h b hb

private theorem mem_dCoset {Γ : Type*} [Group Γ] [Fintype Γ] {A : Subgroup Γ} {t : Γ} :
    t ∈ dCoset A ↔ t ∉ A := by
  simp [dCoset]

private theorem mem_dCore {Γ : Type*} [Group Γ] [Fintype Γ] {A S : Subgroup Γ} {t : Γ} :
    t ∈ dCore A S ↔ t ∈ dCoset A ∧ t ∈ S.normalCore := by
  classical
  unfold dCore
  exact Finset.mem_filter

private theorem dCoset_card {Γ : Type*} [Group Γ] [Fintype Γ] (A : Subgroup Γ)
    (hA : A.index = 2) : 2 * (dCoset A).card = Fintype.card Γ := by
  classical
  have h := A.index_mul_card
  rw [hA, Nat.card_eq_fintype_card (α := Γ)] at h
  have e : (dCoset A).card = Fintype.card Γ - Nat.card A := by
    calc
      _ = Fintype.card {x : Γ // x ∉ A} :=
        (Fintype.card_subtype (fun x : Γ => x ∉ A)).symm
      _ = Fintype.card Γ - Fintype.card {x : Γ // x ∈ A} :=
        Fintype.card_subtype_compl (fun x : Γ => x ∈ A)
      _ = _ := congrArg (Fintype.card Γ - ·) Fintype.card_eq_nat_card
  omega

private theorem dCore_card {Γ : Type*} [Group Γ] [Fintype Γ] (A S : Subgroup Γ)
    (hA : A.index = 2) (hit : ∃ t ∈ dCoset A, t ∈ S.normalCore) :
    2 * (dCore A S).card = Nat.card S.normalCore := by
  classical
  obtain ⟨a, ha, hs⟩ := hit
  have hn : a ∉ A := mem_dCoset.mp ha
  have hr : A.relIndex S.normalCore = 2 := by
    refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨a, hs, hn, ?_⟩
    intro b _
    by_cases hb : b ∈ A
    · exact Or.inr hb
    exact Or.inl ((Subgroup.mul_mem_iff_of_index_two hA).mpr (iff_of_false hb hn))
  have e : (dCoset (A.subgroupOf S.normalCore)).card = (dCore A S).card := by
    refine Finset.card_bij (fun (x : S.normalCore) _ => (x : Γ)) ?_ ?_ ?_
    · intro x hx
      have hx' := mem_dCoset.mp hx
      exact mem_dCore.mpr ⟨mem_dCoset.mpr hx', x.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      obtain ⟨hd, hs'⟩ := mem_dCore.mp hx
      have hx' := mem_dCoset.mp hd
      exact ⟨⟨x, hs'⟩, mem_dCoset.mpr hx', rfl⟩
  rw [← e, dCoset_card (A.subgroupOf S.normalCore) hr, Fintype.card_eq_nat_card]

theorem index2_normalCore_density_gt_half {Γ : Type*} [Group Γ] [Fintype Γ]
    (A S : Subgroup Γ) (hA : A.index = 2) :
    2 * (dCoset A).card = Fintype.card Γ ∧
    ((∃ t ∈ dCoset A, t ∈ S.normalCore) → 2 * (dCore A S).card = Nat.card S.normalCore) ∧
    ((dCoset A).card < 2 * (dCore A S).card → S.normalCore = ⊤ ∧ S = ⊤) := by
  have hd := dCoset_card A hA
  have hc := dCore_card A S hA
  refine ⟨hd, hc, fun h => ?_⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < (dCore A S).card by omega)
  obtain ⟨ha, hs⟩ := mem_dCore.mp ht
  have he := hc ⟨t, ha, hs⟩
  have ht' : S.normalCore = ⊤ := by
    by_contra hn
    have hi : 2 ≤ S.normalCore.index := Subgroup.one_lt_index_of_ne_top hn
    have hb := Nat.mul_le_mul_right (Nat.card S.normalCore) hi
    rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card (α := Γ)] at hb
    omega
  exact ⟨ht', top_unique (ht'.ge.trans S.normalCore_le)⟩

theorem index2_density_half_sharp :
    ∃ A S : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      A.index = 2 ∧ S ≠ ⊤ ∧ 2 * (dCore A S).card = (dCoset A).card := by
  let C := Multiplicative (ZMod 2)
  have hc : Nat.card C = 2 :=
    (Nat.card_congr (Multiplicative.toAdd : C ≃ ZMod 2)).trans (Nat.card_zmod 2)
  have hi (p : C × C →* C) (hp : Function.Surjective p) : p.ker.index = 2 := by
    rw [Subgroup.index_ker, p.range_eq_top_of_surjective hp, Subgroup.card_top, hc]
  let A := (MonoidHom.fst C C).ker
  let S := (MonoidHom.snd C C).ker
  have hA : A.index = 2 := hi (MonoidHom.fst C C) fun x => ⟨(x, 1), rfl⟩
  have hS : S.index = 2 := hi (MonoidHom.snd C C) fun x => ⟨(1, x), rfl⟩
  have hn : S ≠ ⊤ := fun h => by
    rw [h, Subgroup.index_top] at hS
    contradiction
  obtain ⟨x, hx⟩ := exists_ne (1 : C)
  have hit : ∃ t ∈ dCoset A, t ∈ S.normalCore := by
    rw [Subgroup.normalCore_eq_self]
    exact ⟨(x, 1), mem_dCoset.mpr hx, rfl⟩
  refine ⟨A, S, hA, hn, ?_⟩
  rw [dCore_card A S hA hit, Subgroup.normalCore_eq_self]
  have hd := dCoset_card A hA
  have hs := S.index_mul_card
  rw [hS, Nat.card_eq_fintype_card (α := C × C)] at hs
  omega

theorem eq_zero_of_infinite_valuation_lt_one (𝒪 : Type*) [CommRing 𝒪]
    [IsDedekindDomain 𝒪] {Ω : Type*} [Field Ω] [Algebra 𝒪 Ω] [IsFractionRing 𝒪 Ω]
    (x : Ω) (h : {P : IsDedekindDomain.HeightOneSpectrum 𝒪 |
      P.valuation Ω x < 1}.Infinite) : x = 0 := by
  by_contra hx
  apply h
  refine (IsDedekindDomain.HeightOneSpectrum.Support.finite 𝒪 x⁻¹).subset ?_
  intro P hp
  exact ((P.valuation Ω).val_lt_one_iff hx).mp hp

section Reciprocity

variable {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [FiniteDimensional k Ω]
  [IsGalois k Ω] [CommGroup G] (H : IntermediateField k Ω)
  (σ : G ≃* (H ≃ₐ[k] H)) (ρ : (Ω ≃ₐ[k] Ω) →* G)

private theorem artin_of_equiv_top (F : G → Ω) (hs : Function.Surjective ρ)
    (hr : RestrictsAs H σ ρ) (ht : equivSubgroup ρ F = ⊤) : ArtinReciprocity H σ F := by
  have hall (τ : Ω ≃ₐ[k] Ω) (g : G) : τ (F g) = F (g * ρ τ) := by
    have hτ : τ ∈ equivSubgroup ρ F := ht.symm ▸ Subgroup.mem_top τ
    exact hτ g
  have h1 : F 1 ∈ H := by
    rw [← IsGalois.fixedField_fixingSubgroup H, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have he : ρ τ = 1 := by
      apply σ.injective
      rw [map_one]
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      exact (hr τ x).symm.trans
        ((IntermediateField.mem_fixingSubgroup_iff H τ).mp hτ x x.property)
    rw [hall, he, mul_one]
  refine ⟨h1, fun g => ?_⟩
  obtain ⟨τ, rfl⟩ := hs g
  have e := hall τ 1
  rw [one_mul] at e
  exact e.symm.trans (hr τ ⟨F 1, h1⟩)

theorem artin_reciprocity_of_coset_congruences (𝒪 : Type*) [CommRing 𝒪]
    [IsDedekindDomain 𝒪] [Algebra 𝒪 Ω] [IsFractionRing 𝒪 Ω]
    (A : Subgroup (Ω ≃ₐ[k] Ω)) (F : G → Ω) (hs : Function.Surjective ρ)
    (hr : RestrictsAs H σ ρ) (hA : A.index = 2) (hc : CosetCongruences 𝒪 ρ A F) :
    ArtinReciprocity H σ F := by
  apply artin_of_equiv_top H σ ρ F hs hr
  apply index2_complement_generates A _ hA
  intro τ hτ g
  exact sub_eq_zero.mp (eq_zero_of_infinite_valuation_lt_one 𝒪 _ (hc τ hτ g))

theorem artin_reciprocity_of_density_gt_half (A : Subgroup (Ω ≃ₐ[k] Ω)) (F : G → Ω)
    (hs : Function.Surjective ρ) (hr : RestrictsAs H σ ρ) (hA : A.index = 2)
    (hd : CoreDensityGtHalf A (equivSubgroup ρ F)) : ArtinReciprocity H σ F := by
  obtain ⟨δ, hlo, hhi⟩ := hd
  obtain ⟨hc, _, htop⟩ := index2_normalCore_density_gt_half A (equivSubgroup ρ F) hA
  have hp : 0 < (dCoset A).card := by
    have hp' : 0 < Fintype.card (Ω ≃ₐ[k] Ω) := Fintype.card_pos
    omega
  have hp' : 0 < ((dCoset A).card : ℝ) := by exact_mod_cast hp
  have he := (lt_div_iff₀ hp').mp (hlo.trans_le hhi)
  have h : ((dCoset A).card : ℝ) < 2 * ((dCore A (equivSubgroup ρ F)).card : ℝ) := by
    linarith only [he]
  exact artin_of_equiv_top H σ ρ F hs hr (htop (by exact_mod_cast h)).2

end Reciprocity

theorem quadratic_artin_example : QuadraticArtinExample := by
  let L := GaloisField 2 2
  let G := L ≃ₐ[ZMod 2] L
  let _ : CommGroup G := IsCyclic.commGroup
  let H : IntermediateField (ZMod 2) L := ⊤
  let ρ := MonoidHom.id G
  let A : Subgroup G := ⊥
  let e : H ≃ₐ[ZMod 2] L := IntermediateField.topEquiv
  have hc : Nat.card G = 2 :=
    (IsGalois.card_aut_eq_finrank (ZMod 2) L).trans
      (GaloisField.finrank 2 (n := 2) (by decide))
  have ha : A.index = 2 := Subgroup.index_bot.trans hc
  have hs : Function.Surjective ρ := fun g => ⟨g, rfl⟩
  have hr : RestrictsAs H e.symm.autCongr ρ := by
    intro τ x
    exact (e.apply_symm_apply (τ (e x))).symm
  refine ⟨ha, e.symm.autCongr, hs, hr, fun x => ?_⟩
  let F : G → L := fun g => g x
  have ht : equivSubgroup ρ F = ⊤ := by
    apply top_unique
    intro τ _ g
    change τ (g x) = (g * τ) x
    rw [mul_comm g, AlgEquiv.mul_apply]
  have hd : CoreDensityGtHalf A (equivSubgroup ρ F) := by
    have hc' := dCoset_card A ha
    rw [Fintype.card_eq_nat_card, hc] at hc'
    have h1 : (dCoset A).card = 1 := by omega
    have hd' : dCore A (equivSubgroup ρ F) = dCoset A := by
      ext t
      rw [mem_dCore, ht, Subgroup.normalCore_eq_self]
      exact and_iff_left (Subgroup.mem_top t)
    refine ⟨1, by norm_num, ?_⟩
    rw [hd', h1]
    norm_num
  exact ⟨hd, artin_reciprocity_of_density_gt_half H _ ρ A F hs hr ha hd⟩

theorem spec_VIII_D1_ArtinReciprocity : Spec_VIII_D1_ArtinReciprocity := by
  refine ⟨@index2_complement_generates, @index2_normalCore_density_gt_half,
    index2_density_half_sharp, ?_, ?_, quadratic_artin_example⟩
  · intro 𝒪 Ω _ _ _ _ _ x
    exact eq_zero_of_infinite_valuation_lt_one 𝒪 x
  · intro k Ω G _ _ _ _ _ _ _ H σ ρ A F hs hr hA
    refine ⟨?_, artin_reciprocity_of_density_gt_half H σ ρ A F hs hr hA⟩
    intro 𝒪 _ _ _ _
    exact artin_reciprocity_of_coset_congruences H σ ρ 𝒪 A F hs hr hA

theorem prime_dvd_of_power_residue_obstruction {R : Type*} [CommGroup R]
    (r b h : ℕ) (n : ℤ) (α ε δ : R) (hr : r.Prime)
    (he : α ^ b = ε ^ n * δ ^ h) (hδ : δ = 1) (hε : ∃ e : R, e ^ r = ε)
    (hα : ¬∃ a : R, a ^ r = α) : r ∣ b := by
  by_contra hn
  have hg : Nat.gcd r b = 1 := hr.coprime_iff_not_dvd.mpr hn
  obtain ⟨e, he'⟩ := hε
  have hp : α ^ (b : ℤ) = (e ^ n) ^ (r : ℤ) := by
    rw [zpow_natCast, he, hδ, one_pow, mul_one, ← he', zpow_comm e n, zpow_natCast]
  apply hα
  refine ⟨α ^ Nat.gcdA r b * (e ^ n) ^ Nat.gcdB r b, ?_⟩
  calc
    _ = α ^ (Nat.gcd r b : ℤ) := by
      rw [← zpow_natCast, mul_zpow, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul,
        hp, zpow_comm α (Nat.gcdA r b), zpow_comm (e ^ n) (Nat.gcdB r b)]
    _ = α := by rw [hg, Nat.cast_one, zpow_one]

theorem residue_degree_dvd_of_auxiliary_field (k A B E : Type*)
    [Field k] [Field A] [Field B] [Field E]
    [Algebra k A] [Algebra A E] [Algebra k E] [IsScalarTower k A E]
    [Algebra k B] [Algebra B E] [IsScalarTower k B E]
    [FiniteDimensional k A] [FiniteDimensional A E]
    [FiniteDimensional k B] [FiniteDimensional B E]
    (r d : ℕ) (hr : r.Prime) (hd : ¬r ∣ d) (ha : Module.finrank k A ∣ d)
    (hb : r ∣ Module.finrank k B) : r ∣ Module.finrank A E := by
  have he : r ∣ Module.finrank k E := by
    rw [← Module.finrank_mul_finrank k B E]
    exact dvd_mul_of_dvd_left hb _
  rw [← Module.finrank_mul_finrank k A E] at he
  exact (hr.dvd_mul.mp he).resolve_left (fun h => hd (h.trans ha))

theorem rel_norm_eq_sq_of_fresh_dist {H E G T : Type*}
    [Field H] [Field E] [Algebra H E] [FiniteDimensional H E] [IsGalois H E]
    [CommGroup G] [CommGroup T] [Fintype T]
    (π : T →* G) (φ : (E ≃ₐ[H] E) ≃* π.ker) (j : G) (F : G → Hˣ) (U : T → Eˣ)
    (hj : j * j = 1) (hi : ∀ g, F (j * g) = (F g)⁻¹)
    (ha : ∀ (τ : E ≃ₐ[H] E) (a : T), τ (U a : E) = (U (a * (φ τ : T)) : E))
    (hd : FreshDistribution π j F U) :
    ∀ t, Algebra.norm H (U t : E) = ((F (π t) ^ 2 : Hˣ) : H) := by
  classical
  intro t
  apply (algebraMap H E).injective
  rw [Algebra.norm_eq_prod_automorphisms]
  have hj' : j⁻¹ = j := inv_eq_of_mul_eq_one_right hj
  have hq : F (π t) / F (π t * j⁻¹) = F (π t) ^ 2 := by
    rw [hj', mul_comm (π t) j, hi, div_eq_mul_inv, inv_inv, pow_two]
  have he := hd t
  rw [hq] at he
  refine Eq.trans ?_ he
  exact Fintype.prod_equiv φ.toEquiv _ _ (fun τ => ha τ t)

theorem val_eq_zero_of_trivial_inertia {H G : Type*} [Field H] [CommGroup G]
    (j : G) (F : G → Hˣ) (v : Additive (Hˣ) →+ ℤ) (hj : j = 1)
    (hi : ∀ g, F (j * g) = (F g)⁻¹) : ∀ g, v (Additive.ofMul (F g)) = 0 := by
  intro g
  have he := hi g
  rw [hj, one_mul] at he
  have hv : v (Additive.ofMul (F g)) = -v (Additive.ofMul (F g)) := by
    rw [← map_neg, ← ofMul_inv, ← he]
  omega

theorem val_eq_zero_of_arb_large_prime_div_two (z : ℤ) (h : PrimeDescent z) : z = 0 := by
  obtain ⟨r, _, _, _, _, _, hr, hf, he⟩ := h (2 * z).natAbs
  have hd : (r : ℤ) ∣ 2 * z := by
    rw [he]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hf i)) _
  have hz : 2 * z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hr
  omega

theorem global_unitness_from_auxiliary_levels {H G : Type*} [Field H] [CommGroup G]
    (j : G) (F : G → Hˣ) (v : Additive (Hˣ) →+ ℤ)
    (D : AuxiliaryUnitLevelData j F v) : ∀ g, v (Additive.ofMul (F g)) = 0 := by
  by_cases hj : j = 1
  · exact val_eq_zero_of_trivial_inertia j F v hj D.real_inertia
  intro g
  apply val_eq_zero_of_arb_large_prime_div_two
  intro N
  obtain ⟨E, _, _, _, _, T, _, _, π, φ, U, t, r, I, hI, f, w, ht, ha, hd,
    hr, hN, hf, hv⟩ := D.levels hj N g
  have hn := rel_norm_eq_sq_of_fresh_dist π φ j F U D.j_sq D.real_inertia ha hd t
  rw [ht] at hn
  have hu : Units.map (Algebra.norm H) (U t) = F g ^ 2 := Units.ext hn
  refine ⟨r, I, hI, f, w, hr, hN, ?_, ?_⟩
  · intro i
    obtain ⟨k, A, B, L, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d, h₁, h₂, h₃, h₄⟩ :=
      hf i
    rw [← h₄]
    exact residue_degree_dvd_of_auxiliary_field k A B L r d hr h₁ h₂ h₃
  · rw [hu, pow_two, ofMul_mul, map_add, ← two_mul] at hv
    exact hv

private def secondFactorKer (G A : Type*) [Group G] [Group A] :
    A ≃* (MonoidHom.fst G A).ker where
  toFun a := ⟨(1, a), rfl⟩
  invFun b := b.val.2
  left_inv _ := rfl
  right_inv b := by
    have hb : b.val.1 = 1 := b.property
    exact Subtype.ext (Prod.ext hb.symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul (1 : G)).symm rfl)

private theorem finite_field_residue_data (r : ℕ) (hr : r.Prime) :
    ResidueDegreeData r r := by
  let k := ZMod 2
  let E := GaloisField 2 r
  have h : Module.finrank k E = r := GaloisField.finrank 2 hr.ne_zero
  exact ⟨k, k, E, E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    1, hr.not_dvd_one, by simp, dvd_of_eq h.symm, h⟩

theorem auxiliary_unit_example : AuxiliaryUnitExample := by
  let G := Multiplicative (ZMod 2)
  let j : G := Multiplicative.ofAdd (1 : ZMod 2)
  let F : G → (ZMod 2)ˣ := fun _ => 1
  have hj : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  refine ⟨hj, fun v => ?_⟩
  have D : AuxiliaryUnitLevelData j F v := by
    refine ⟨?_, ?_, ?_⟩
    · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1
      decide
    · intro g
      simp [F]
    intro _ N g
    obtain ⟨r, hN, hr⟩ := Nat.exists_infinite_primes (N + 1)
    let E := GaloisField 2 r
    let A := E ≃ₐ[ZMod 2] E
    let _ : CommGroup A := IsCyclic.commGroup
    refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
      G × A, inferInstance, inferInstance, MonoidHom.fst G A, secondFactorKer G A,
      (fun _ => 1), (g, 1), r, Unit, inferInstance, (fun _ => r), (fun _ => 0),
      rfl, ?_, ?_, hr, hN, (fun _ => finite_field_residue_data r hr), ?_⟩
    · intro τ a
      simp
    · intro a
      simp [F]
    · simp
  exact ⟨D, global_unitness_from_auxiliary_levels j F v D⟩

theorem spec_VIII_D2_GlobalUnitness : Spec_VIII_D2_GlobalUnitness := by
  refine ⟨@prime_dvd_of_power_residue_obstruction, @residue_degree_dvd_of_auxiliary_field,
    ?_, @val_eq_zero_of_trivial_inertia, val_eq_zero_of_arb_large_prime_div_two,
    ?_, auxiliary_unit_example⟩
  · intro H E G T _ _ _ _ _ _ _ _ _ π φ j F U
    exact rel_norm_eq_sq_of_fresh_dist π φ j F U
  · intro H G _ _ _ j F v
    exact global_unitness_from_auxiliary_levels j F v

end Hilbert12

end
