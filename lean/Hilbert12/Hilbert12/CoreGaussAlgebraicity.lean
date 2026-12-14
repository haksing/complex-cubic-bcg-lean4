module

public import Hilbert12.CoreSpec
public import Hilbert12.CoreExtremalDescent
public import Mathlib

@[expose] public section

namespace Hilbert12

section Places

variable {L : Type*} [Field L]

theorem exists_valuationSubring_dominating_prime (A : Subring L) (P : Ideal A)
    [P.IsPrime] :
    ∃ V : ValuationSubring L, ∀ a : A,
      (a : L) ∈ V ∧ ((a : L) ∈ V.nonunits ↔ a ∈ P) := by
  obtain ⟨V, hV⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hV
  refine ⟨V, fun a => ?_⟩
  have ha : (a : L) ∈ V := hle (LocalSubring.le_ofPrime A P a.property)
  refine ⟨ha, ?_⟩
  have hc : algebraMap A (LocalSubring.ofPrime A P).toSubring a ∈
      (IsLocalRing.maximalIdeal V.toLocalSubring.toSubring).comap
        (Subring.inclusion hle) ↔ a ∈ P := by
    rw [IsLocalRing.maximalIdeal_comap]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff
      (LocalSubring.ofPrime A P).toSubring P a
  exact (ValuationSubring.coe_mem_nonunits_iff (a := (⟨a, ha⟩ : V))).trans hc

private theorem exists_place_of_embedding {R D : Type*} [CommRing R] [CommRing D]
    [IsDomain D] (f : R →+* L) (hf : Function.Injective f) (s : R →+* D) :
    ∃ V : ValuationSubring L, ∀ a, f a ∈ V ∧ (f a ∈ V.nonunits ↔ s a = 0) := by
  let e : R ≃+* f.range :=
    RingEquiv.ofLeftInverse (f := f) (Function.leftInverse_invFun hf)
  let r := s.comp e.symm.toRingHom
  have hP : (RingHom.ker r).IsPrime := RingHom.ker_isPrime r
  obtain ⟨V, hV⟩ := exists_valuationSubring_dominating_prime f.range (RingHom.ker r)
  refine ⟨V, fun a => ⟨(hV (e a)).1, (hV (e a)).2.trans ?_⟩⟩
  rw [RingHom.mem_ker]
  change s (e.symm (e a)) = 0 ↔ s a = 0
  rw [e.symm_apply_apply]

end Places

section Extension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {V₀ : ValuationSubring K} {V : ValuationSubring L}

theorem ExtendsVal.trans {E : Type*} [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] {W : ValuationSubring E} (h : ExtendsVal V₀ W)
    (h' : ExtendsVal W V) : ExtendsVal V₀ V := by
  intro x
  rw [IsScalarTower.algebraMap_apply K E L, h' _, h x]

theorem ExtendsVal.nonunits_iff (h : ExtendsVal V₀ V) (x : K) :
    algebraMap K L x ∈ V.nonunits ↔ x ∈ V₀.nonunits := by
  rw [V.mem_nonunits_iff_or, V₀.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀, h x⁻¹]

theorem ExtendsVal.isValUnit_iff (h : ExtendsVal V₀ V) (x : K) :
    IsValUnit V (algebraMap K L x) ↔ IsValUnit V₀ x := by
  unfold IsValUnit
  rw [← map_inv₀, h x, h x⁻¹]

private theorem extends_of_residue
    (h : ∀ a : V₀, algebraMap K L (a : K) ∈ V ∧
      (algebraMap K L (a : K) ∈ V.nonunits ↔ IsLocalRing.residue V₀ a = 0)) :
    ExtendsVal V₀ V := by
  intro x
  refine ⟨fun hx => ?_, fun hx => (h ⟨x, hx⟩).1⟩
  by_contra h0
  have hi : x⁻¹ ∈ V₀.nonunits := V₀.inv_mem_nonunits_iff.mpr (.inr h0)
  obtain ⟨hm, hp⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hi
  have hh : algebraMap K L x⁻¹ ∈ V.nonunits :=
    (h ⟨x⁻¹, hm⟩).2.mpr ((IsLocalRing.residue_eq_zero_iff _).mpr hp)
  rw [map_inv₀, V.inv_mem_nonunits_iff, map_eq_zero] at hh
  rcases hh with rfl | hn
  · exact h0 V₀.zero_mem
  · exact hn hx

theorem exists_valuationSubring_extends (V₀ : ValuationSubring K) :
    ∃ V : ValuationSubring L, ExtendsVal V₀ V := by
  let f := (algebraMap K L).comp V₀.subtype
  have hf : Function.Injective f := (algebraMap K L).injective.comp V₀.subtype_injective
  obtain ⟨V, hV⟩ := exists_place_of_embedding f hf (IsLocalRing.residue V₀)
  exact ⟨V, extends_of_residue hV⟩

open Polynomial in
private theorem exists_place_of_transcendental (V₀ : ValuationSubring K) (t : L)
    (ht : Transcendental K t) :
    ∃ V : ValuationSubring L, ExtendsVal V₀ V ∧ IsValUnit V t := by
  let f := (aeval (R := K) t).toRingHom.comp (mapRingHom V₀.subtype)
  let s := mapRingHom (IsLocalRing.residue V₀)
  have hf : Function.Injective f :=
    (transcendental_iff_injective.mp ht).comp
      (Polynomial.map_injective V₀.subtype V₀.subtype_injective)
  obtain ⟨V, hV⟩ := exists_place_of_embedding f hf s
  refine ⟨V, extends_of_residue ?_, ?_⟩
  · intro a
    have hc : f (C a) = algebraMap K L (a : K) := by
      change aeval t ((C a).map V₀.subtype) = _
      rw [map_C, aeval_C, ValuationSubring.subtype_apply]
    have hs : s (C a) = C (IsLocalRing.residue V₀ a) :=
      map_C (a := a) (IsLocalRing.residue V₀)
    have ha := hV (C a)
    rw [hc, hs, C_eq_zero] at ha
    exact ha
  · have he : f X = t := by
      change aeval t (X.map V₀.subtype) = t
      rw [map_X, aeval_X]
    have hs : s X = X := map_X (IsLocalRing.residue V₀)
    have hx := hV X
    rw [he, hs] at hx
    refine ⟨hx.1, ?_⟩
    by_contra hn
    exact X_ne_zero (hx.2.mp (V.mem_nonunits_iff_or.mpr (.inr hn)))

theorem exists_gauss_valuation_extension (V₀ : ValuationSubring K)
    (π : K) (hπ : π ∈ V₀) (x : L) (h0 : π ≠ 0)
    (hm : (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀) (hx : Transcendental K x) :
    ∃ V : ValuationSubring L, ExtendsVal V₀ V ∧ IsValUnit V (x / algebraMap K L π) ∧
      ∃ h : x ∈ V, (⟨x, h⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
  have hp : algebraMap K L π ≠ 0 := (map_ne_zero (algebraMap K L)).mpr h0
  have ht : Transcendental K (x / algebraMap K L π) := by
    intro ha
    apply hx
    have h := ha.mul (isAlgebraic_algebraMap (A := L) π)
    rwa [div_mul_cancel₀ _ hp] at h
  obtain ⟨V, he, hu⟩ := exists_place_of_transcendental V₀ _ ht
  have hs : algebraMap K L π ∈ V.nonunits :=
    (he.nonunits_iff π).mpr (ValuationSubring.coe_mem_nonunits_iff.mpr hm)
  have hn : x⁻¹ ∉ V := by
    intro hi
    apply (V.mem_nonunits_iff_or.mp hs).resolve_left hp
    have h := mul_mem hi hu.1
    rwa [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hx.ne_zero, one_mul] at h
  refine ⟨V, he, hu, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp ?_⟩
  exact V.mem_nonunits_iff_or.mpr (.inr hn)

theorem isAlgebraic_of_forall_valUnit (V₀ : ValuationSubring K)
    (π : K) (hπ : π ∈ V₀) (x : L) (h0 : π ≠ 0)
    (hm : (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀)
    (hu : ∀ V : ValuationSubring L, ExtendsVal V₀ V → IsValUnit V x) :
    IsAlgebraic K x := by
  by_contra ht
  obtain ⟨V, he, -, hs⟩ := exists_gauss_valuation_extension V₀ π hπ x h0 hm ht
  have hn := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mpr hs
  exact ((V.mem_nonunits_iff_or.mp hn).resolve_left (Transcendental.ne_zero ht)) (hu V he).2

end Extension

theorem isAlgebraic_rat_of_forall_complex_valUnit {k : Type*} [Field k]
    [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
    (V₀ : ValuationSubring k) (π : k) (hπ : π ∈ V₀) (x : ℂ) (h0 : π ≠ 0)
    (hm : (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀)
    (hu : ∀ V : ValuationSubring ℂ, ExtendsVal V₀ V → IsValUnit V x) :
    IsAlgebraic k x ∧ IsAlgebraic ℚ x := by
  have ht : IsScalarTower ℚ k ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have ha := isAlgebraic_of_forall_valUnit V₀ π hπ x h0 hm hu
  exact ⟨ha, ha.restrictScalars ℚ⟩

theorem spec_VIII_C1_GaussAlgebraicity : Spec_VIII_C1_GaussAlgebraicity := by
  unfold Spec_VIII_C1_GaussAlgebraicity
  refine ⟨@exists_valuationSubring_extends, @exists_gauss_valuation_extension,
    @isAlgebraic_of_forall_valUnit, @isAlgebraic_rat_of_forall_complex_valUnit, ?_⟩
  obtain ⟨V₀, hc⟩ := rational_three_place
  obtain ⟨V, he⟩ := exists_valuationSubring_extends (L := ℂ) V₀
  have h3 : (3 : V₀) ∈ IsLocalRing.maximalIdeal V₀ := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_ofNat]
    exact CharP.ofNat_eq_zero _ 3
  have hQ : (3 : ℚ) ∈ V₀.nonunits := by
    rw [← map_ofNat V₀.subtype 3]
    exact ValuationSubring.coe_mem_nonunits_iff.mpr h3
  refine ⟨V₀, V, hc, hQ, he, ?_⟩
  rw [← map_ofNat (algebraMap ℚ ℂ) 3, he.nonunits_iff]
  exact hQ

section Units

variable {L : Type*} [Field L]

private theorem oneAdd_iff (V : ValuationSubring L) (x : L) :
    InOneAddMax V x ↔ x - 1 ∈ V.nonunits := by
  constructor
  · rintro ⟨hx, hm⟩
    exact ValuationSubring.coe_mem_nonunits_iff.mpr hm
  · intro h
    obtain ⟨hs, hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp h
    have hx := add_mem hs V.one_mem
    rw [sub_add_cancel] at hx
    exact ⟨hx, hm⟩

theorem InOneAddMax.valuation_eq_one {V : ValuationSubring L} {x : L}
    (hx : InOneAddMax V x) : V.valuation x = 1 := by
  have hs := V.mem_nonunits_iff.mp ((oneAdd_iff V x).mp hx)
  simpa only [add_sub_cancel] using V.valuation.map_one_add_of_lt hs

private theorem isValUnit_of_value_one {V : ValuationSubring L} {x : L}
    (hx : V.valuation x = 1) : IsValUnit V x := by
  have hi : V.valuation x⁻¹ = 1 := by rw [map_inv₀, hx, inv_one]
  exact ⟨V.mem_of_valuation_le_one x hx.le, V.mem_of_valuation_le_one _ hi.le⟩

theorem inOneAddMax_one (V : ValuationSubring L) : InOneAddMax V 1 := by
  rw [oneAdd_iff, sub_self]
  exact V.nonunits.zero_mem

theorem inOneAddMax_prod (V : ValuationSubring L) {m : ℕ} (Z : Fin m → L)
    (hZ : ∀ i, InOneAddMax V (Z i)) : InOneAddMax V (∏ i, Z i) := by
  refine Finset.prod_induction Z (InOneAddMax V) ?_ (inOneAddMax_one V) (fun i _ => hZ i)
  intro x y hx hy
  have he : x * y - 1 = (x - 1) * y + (y - 1) := by
    rw [sub_mul, one_mul, sub_add_sub_cancel]
  rw [oneAdd_iff, he]
  refine add_mem ?_ ((oneAdd_iff V y).mp hy)
  rw [V.mem_nonunits_iff, map_mul, hy.valuation_eq_one, mul_one]
  exact V.mem_nonunits_iff.mp ((oneAdd_iff V x).mp hx)

theorem valuation_unit_of_cycle_congruence (V : ValuationSubring L)
    {G : Type*} [Group G] [Finite G] (b : G) (q : ℕ) (F : G → L)
    (hq : 2 ≤ q) (hF : ∀ g, F g ≠ 0)
    (hc : ∀ g, InOneAddMax V (F (g * b) / F g ^ q)) :
    ∀ g, IsValUnit V (F g) ∧ ∃ h : F g ^ q - F (g * b) ∈ V,
      (⟨F g ^ q - F (g * b), h⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
  have step (g : G) : V.valuation (F (g * b)) = V.valuation (F g) ^ q := by
    calc
      _ = V.valuation (F (g * b) / F g ^ q * F g ^ q) :=
        congrArg V.valuation (div_mul_cancel₀ _ (pow_ne_zero q (hF g))).symm
      _ = _ := by rw [map_mul, (hc g).valuation_eq_one, one_mul, map_pow]
  intro g
  have iter (n : ℕ) :
      V.valuation (F (g * b ^ n)) = V.valuation (F g) ^ (q ^ n) := by
    induction n with
    | zero => rw [pow_zero, mul_one, pow_zero, pow_one]
    | succ n ih => rw [pow_succ b, ← mul_assoc, step, ih, pow_succ q, pow_mul]
  have hv : V.valuation (F g) = 1 := by
    have he := iter (orderOf b)
    rw [pow_orderOf_eq_one, mul_one] at he
    have hn : 1 < q ^ orderOf b := one_lt_pow₀ (show 1 < q from hq) (orderOf_pos b).ne'
    by_contra h
    apply hn.ne
    apply pow_right_injective₀ (V.valuation.pos_iff.mpr (hF g)) h
    dsimp only
    rw [pow_one]
    exact he
  refine ⟨isValUnit_of_value_one hv, ?_⟩
  have he : F (g * b) - F g ^ q = (F (g * b) / F g ^ q - 1) * F g ^ q := by
    rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero q (hF g)), one_mul]
  apply ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
  rw [V.mem_nonunits_iff, V.valuation.map_sub_swap, he, map_mul, map_pow,
    hv, one_pow, mul_one]
  exact V.mem_nonunits_iff.mp ((oneAdd_iff V _).mp (hc g))

end Units

theorem ExtendsVal.inOneAddMax_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V₀ : ValuationSubring K} {V : ValuationSubring L} (he : ExtendsVal V₀ V) (x : K) :
    InOneAddMax V (algebraMap K L x) ↔ InOneAddMax V₀ x := by
  rw [oneAdd_iff, oneAdd_iff, ← map_one (algebraMap K L), ← map_sub, he.nonunits_iff]

section Contraction

variable {k : Type*} [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]

theorem theorem5_4_algebraicity_and_F (V₀ : ValuationSubring k) (π : k) (hπ : π ∈ V₀)
    {G : Type*} [Group G] [Finite G] (b : G) (q m : ℕ) (F : G → ℂ)
    (h0 : π ≠ 0) (hm : (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀)
    (hq : 2 ≤ q) (hF : ∀ g, F g ≠ 0)
    (hz : ∀ V : ValuationSubring ℂ, ExtendsVal V₀ V → ∀ g,
      ∃ Z : Fin m → ℂ, (∀ i, InOneAddMax V (Z i)) ∧ (∏ i, Z i) = F (g * b) / F g ^ q) :
    (∀ g, IsAlgebraic k (F g) ∧ IsAlgebraic ℚ (F g)) ∧
    ∀ (E : Type*) [Field E] [Algebra k E] [Algebra E ℂ] [IsScalarTower k E ℂ]
      (F_E : G → E), (∀ g, algebraMap E ℂ (F_E g) = F g) →
      ∀ V_B : ValuationSubring E, ExtendsVal V₀ V_B → ∀ g,
        IsValUnit V_B (F_E g) ∧ ∃ h : F_E g ^ q - F_E (g * b) ∈ V_B,
          (⟨F_E g ^ q - F_E (g * b), h⟩ : V_B) ∈ IsLocalRing.maximalIdeal V_B := by
  have hc (V : ValuationSubring ℂ) (hV : ExtendsVal V₀ V) (g : G) :
      InOneAddMax V (F (g * b) / F g ^ q) := by
    obtain ⟨Z, hZ, he⟩ := hz V hV g
    rw [← he]
    exact inOneAddMax_prod V Z hZ
  have cycle (V : ValuationSubring ℂ) (hV : ExtendsVal V₀ V) :=
    valuation_unit_of_cycle_congruence V b q F hq hF (hc V hV)
  constructor
  · intro g
    exact isAlgebraic_rat_of_forall_complex_valUnit V₀ π hπ (F g) h0 hm
      (fun V hV => (cycle V hV g).1)
  · intro E _ _ _ _ F_E hE V_B hB g
    obtain ⟨V, he⟩ := exists_valuationSubring_extends (L := ℂ) V_B
    obtain ⟨hu, hd⟩ := cycle V (hB.trans he) g
    constructor
    · rw [← he.isValUnit_iff, hE g]
      exact hu
    · apply ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      rw [← he.nonunits_iff, map_sub, map_pow, hE g, hE (g * b)]
      exact ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mpr hd

theorem theorem5_4_diagonal_U (V₀ : ValuationSubring k) (π : k) (hπ : π ∈ V₀)
    {G : Type*} (F : G → ℂ) (m : ℕ) (h0 : π ≠ 0)
    (hm : (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀)
    (ho : ∀ V : ValuationSubring ℂ, ExtendsVal V₀ V → ∀ g,
      ∃ O : Fin m → ℂ, (∀ i, InOneAddMax V (O i)) ∧ (∏ i, O i) = F g) :
    (∀ g, IsAlgebraic k (F g) ∧ IsAlgebraic ℚ (F g)) ∧
    ∀ (E : Type*) [Field E] [Algebra k E] [Algebra E ℂ] [IsScalarTower k E ℂ]
      (F_E : G → E), (∀ g, algebraMap E ℂ (F_E g) = F g) →
      ∀ V_B : ValuationSubring E, ExtendsVal V₀ V_B → ∀ g, InOneAddMax V_B (F_E g) := by
  have hu (V : ValuationSubring ℂ) (hV : ExtendsVal V₀ V) (g : G) :
      InOneAddMax V (F g) := by
    obtain ⟨O, hO, he⟩ := ho V hV g
    rw [← he]
    exact inOneAddMax_prod V O hO
  constructor
  · intro g
    exact isAlgebraic_rat_of_forall_complex_valUnit V₀ π hπ (F g) h0 hm
      (fun V hV => isValUnit_of_value_one (hu V hV g).valuation_eq_one)
  · intro E _ _ _ _ F_E hE V_B hB g
    obtain ⟨V, he⟩ := exists_valuationSubring_extends (L := ℂ) V_B
    rw [← he.inOneAddMax_iff, hE g]
    exact hu V (hB.trans he) g

end Contraction

theorem inOneAddMax_of_typeII {K : Type} [Field K] {V : ValuationSubring K}
    {G : Type} [AddCommGroup G] [Fintype G] {q h : ℕ} (T : TypeIITraceBundle K V G q h)
    (i : ZMod q) : InOneAddMax V (T.r i) := by
  refine ⟨T.r_mem i, ?_⟩
  apply local_translation_of_typeII

theorem spec_VIII_C2_Theorem5_4 : Spec_VIII_C2_Theorem5_4 := by
  unfold Spec_VIII_C2_Theorem5_4
  refine ⟨?_, @inOneAddMax_prod, ?_, @theorem5_4_diagonal_U, @inOneAddMax_of_typeII, ?_⟩
  · intro L _ V G _ _ b
    exact valuation_unit_of_cycle_congruence V b
  · intro k _ _ _ _ V₀ π hπ G _ _ b
    exact theorem5_4_algebraicity_and_F V₀ π hπ b
  · obtain ⟨V₀, V, hc, h3, he, -⟩ := spec_VIII_C1_GaussAlgebraicity.2.2.2.2
    refine ⟨V₀, V, fun _ => 1, hc, h3, he, fun _ => rfl, ?_, ?_⟩
    · intro W _ g
      refine ⟨fun _ => 1, fun _ => inOneAddMax_one W, ?_, ?_⟩ <;> simp
    · have hcycle := valuation_unit_of_cycle_congruence V
        (Multiplicative.ofAdd (1 : ZMod 3)) 3 (fun _ => 1) (by norm_num)
        (fun _ => one_ne_zero)
        (fun _ => by simpa only [one_pow, div_one] using inOneAddMax_one V)
      intro g
      obtain ⟨hu, hm⟩ := hcycle (Multiplicative.ofAdd g)
      exact ⟨isAlgebraic_one, hu, inOneAddMax_one V,
        ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mpr hm⟩

end Hilbert12

end
