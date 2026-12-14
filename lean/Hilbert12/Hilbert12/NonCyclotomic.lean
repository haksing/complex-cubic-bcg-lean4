module

public import Hilbert12.Spec
public import Mathlib

@[expose] public section

namespace Hilbert12.NonCyclotomic

open Hilbert12.Spec Polynomial
open scoped BigOperators

noncomputable section

theorem proof_I1_SquareClassObstruction :
    Hilbert12.Spec.Spec_I1_SquareClassObstruction := by
  intro K _ _ u hu
  rintro ⟨d, y, hy⟩
  let q : ℚ := -d
  have he : u = algebraMap ℚ K q * y ^ 2 := by
    dsimp [q]
    rw [map_neg, neg_mul, ← hy, neg_neg]
  have hn : q ^ 3 * (Algebra.norm ℚ y) ^ 2 = 1 := by
    have h := hu.2.2.1
    rw [he, map_mul, map_pow, Algebra.norm_algebraMap, hu.1] at h
    exact h
  have hs : (q ^ 2 * Algebra.norm ℚ y) ^ 2 = q := by
    calc
      _ = q * (q ^ 3 * (Algebra.norm ℚ y) ^ 2) := by ring
      _ = q := by rw [hn, mul_one]
  apply hu.2.2.2
  refine ⟨algebraMap ℚ K (q ^ 2 * Algebra.norm ℚ y) * y, ?_⟩
  rw [mul_pow, ← map_pow, hs, ← he]

abbrev Qbar := ↥(algebraicClosure ℚ ℂ)

abbrev QAut := Qbar ≃ₐ[ℚ] Qbar

abbrev QEmb (K : Type) [Field K] [NumberField K] :=
  K →ₐ[ℚ] Qbar

def onEmb {K : Type} [Field K] [NumberField K]
    (g : QAut) (i : QEmb K) : QEmb K :=
  g.toAlgHom.comp i

theorem onEmb_apply {K : Type} [Field K] [NumberField K]
    (g : QAut) (i : QEmb K) (x : K) :
    onEmb g i x = g (i x) := rfl

theorem onEmb_mul {K : Type} [Field K] [NumberField K]
    (g h : QAut) (i : QEmb K) :
    onEmb (g * h) i = onEmb g (onEmb h i) := rfl

theorem onEmb_one {K : Type} [Field K] [NumberField K]
    (i : QEmb K) : onEmb 1 i = i := rfl

theorem aut_back (g : QAut) (x : Qbar) :
    g⁻¹ (g x) = x :=
  g.symm_apply_apply x

theorem aut_forward (g : QAut) (x : Qbar) :
    g (g⁻¹ x) = x :=
  g.apply_symm_apply x

theorem onEmb_back {K : Type} [Field K] [NumberField K]
    (g : QAut) (i : QEmb K) :
    onEmb g⁻¹ (onEmb g i) = i := by
  rw [← onEmb_mul, inv_mul_cancel, onEmb_one]

theorem onEmb_forward {K : Type} [Field K] [NumberField K]
    (g : QAut) (i : QEmb K) :
    onEmb g (onEmb g⁻¹ i) = i := by
  rw [← onEmb_mul, mul_inv_cancel, onEmb_one]

theorem onEmb_injective {K : Type} [Field K] [NumberField K]
    (g : QAut) : Function.Injective (onEmb (K := K) g) := by
  intro i j h
  have e := congrArg (onEmb g⁻¹) h
  rwa [onEmb_back, onEmb_back] at e

def embPerm (K : Type) [Field K] [NumberField K] (g : QAut) :
    Equiv.Perm (QEmb K) where
  toFun := onEmb g
  invFun := onEmb g⁻¹
  left_inv := onEmb_back g
  right_inv := onEmb_forward g

theorem embCard (K : Type) [Field K] [NumberField K] :
    Fintype.card (QEmb K) = Module.finrank ℚ K := by
  have : IsAlgClosed Qbar := (inferInstance : IsAlgClosure ℚ Qbar).1
  exact AlgHom.card ℚ K Qbar

theorem threeCases {α : Type} [Fintype α]
    (hc : Fintype.card α = 3) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : α) :
    x = a ∨ x = b ∨ x = c := by
  classical
  have he : ({a, b, c} : Finset α) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · rw [Finset.card_singleton, hc]
    · simpa using hbc
    · simp [hab, hac]
  have hx : x ∈ ({a, b, c} : Finset α) := he.symm ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

theorem thirdPoint {α : Type} [Fintype α]
    (hc : Fintype.card α = 3) {a b : α} (hab : a ≠ b) :
    ∃ c : α, a ≠ c ∧ b ≠ c := by
  classical
  by_contra! h
  have hs : (Finset.univ : Finset α) ⊆ {a, b} := by
    intro x _
    by_cases ha : a = x
    · exact Finset.mem_insert.mpr (Or.inl ha.symm)
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (h x ha).symm))
  have hh := Finset.card_le_card hs
  rw [Finset.card_univ, hc, Finset.card_insert_of_notMem] at hh
  · rw [Finset.card_singleton] at hh
    omega
  · simpa using hab

theorem memFix {K : Type} [Field K] [NumberField K]
    (i : QEmb K) (g : QAut) :
    g ∈ i.fieldRange.fixingSubgroup ↔ onEmb g i = i := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    exact AlgHom.ext fun x => h (i x) ⟨x, rfl⟩
  · intro h
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x

theorem rangeFixed {K : Type} [Field K] [NumberField K]
    (i : QEmb K) (x : Qbar)
    (h : ∀ g : QAut, onEmb g i = i → g x = x) :
    ∃ a : K, i a = x := by
  change x ∈ i.fieldRange
  rw [← InfiniteGalois.fixedField_fixingSubgroup i.fieldRange,
    IntermediateField.mem_fixedField_iff]
  intro g hg
  exact h g ((memFix i g).mp hg)

theorem betweenEmb {K : Type} [Field K] [NumberField K]
    (i j : QEmb K) : ∃ g : QAut, onEmb g i = j := by
  let e := i.equivFieldRange.symm.trans j.equivFieldRange
  refine ⟨e.liftNormal Qbar, ?_⟩
  apply AlgHom.ext
  intro x
  change e.liftNormal Qbar
    (algebraMap i.fieldRange Qbar (i.equivFieldRange x)) = j x
  rw [AlgEquiv.liftNormal_commutes]
  exact congrArg j (i.equivFieldRange.symm_apply_apply x)

theorem restrictOver {K E : Type} [Field K] [Field E] [NumberField E]
    [Algebra K E] [Normal K E] (i : QEmb E) (g : QAut)
    (h : ∀ x : K, g (i (algebraMap K E x)) = i (algebraMap K E x)) :
    ∃ s : E ≃ₐ[K] E, ∀ x : E, i (s x) = g (i x) := by
  let _algE : Algebra E Qbar := i.toRingHom.toAlgebra
  let _algK : Algebra K Qbar :=
    (i.toRingHom.comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E Qbar :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : Qbar →ₐ[K] Qbar :=
    { g.toAlgHom.toRingHom with
      commutes' := h }
  exact ⟨f.restrictNormal' E, f.restrictNormal_commutes E⟩

theorem commuteOn {K E : Type} [Field K] [Field E] [NumberField E]
    [Algebra K E] [Normal K E]
    (hc : ∀ s t : E ≃ₐ[K] E, s * t = t * s)
    (i : QEmb E) (g h : QAut)
    (hg : ∀ x : K, g (i (algebraMap K E x)) = i (algebraMap K E x))
    (hh : ∀ x : K, h (i (algebraMap K E x)) = i (algebraMap K E x))
    (x : E) : g (h (i x)) = h (g (i x)) := by
  obtain ⟨s, hs⟩ := restrictOver (K := K) i g hg
  obtain ⟨t, ht⟩ := restrictOver (K := K) i h hh
  calc
    _ = i ((s * t) x) := by rw [AlgEquiv.mul_apply, hs, ht]
    _ = i ((t * s) x) := by rw [hc s t]
    _ = _ := by rw [AlgEquiv.mul_apply, ht, hs]

private theorem commuteAbelian {A : Type} [Field A] [NumberField A]
    [IsGalois ℚ A] (hc : ∀ s t : A ≃ₐ[ℚ] A, s * t = t * s)
    (j : QEmb A) (g h : QAut) (x : A) :
    g (h (j x)) = h (g (j x)) := by
  apply commuteOn hc j g h _ _ x
  · intro q
    rw [j.commutes, g.commutes]
  · intro q
    rw [j.commutes, h.commutes]

private theorem moveOverAbelian {K A : Type}
    [Field K] [NumberField K] [Field A] [NumberField A]
    [IsGalois ℚ A] (hn : ¬ Normal ℚ K)
    (hc : ∀ s t : A ≃ₐ[ℚ] A, s * t = t * s)
    (j : QEmb A) (i : QEmb K) :
    ∃ g ∈ j.fieldRange.fixingSubgroup, onEmb g i ≠ i := by
  by_contra! h
  have hle : j.fieldRange.fixingSubgroup ≤ i.fieldRange.fixingSubgroup := by
    intro g hg
    exact (memFix i g).mpr (h g hg)
  have hnormal : i.fieldRange.fixingSubgroup.Normal := by
    constructor
    intro n hn' g
    have he : g * n * g⁻¹ * n⁻¹ ∈ j.fieldRange.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨x, rfl⟩
      change g (n (g⁻¹ (n⁻¹ (j x)))) = j x
      rw [commuteAbelian hc j g⁻¹ n⁻¹ x, aut_forward, aut_forward]
    have hm := i.fieldRange.fixingSubgroup.mul_mem (hle he) hn'
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm
  have : IsGalois ℚ i.fieldRange :=
    (InfiniteGalois.normal_iff_isGalois i.fieldRange).mp hnormal
  exact hn (Normal.of_algEquiv i.equivFieldRange.symm)

private theorem moveToEveryEmb {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) (H : Subgroup QAut)
    (hm : ∀ i : QEmb K, ∃ g ∈ H, onEmb g i ≠ i)
    (i e : QEmb K) :
    ∃ g ∈ H, onEmb g i = e := by
  have hc := (embCard K).trans hd
  by_cases hi : e = i
  · exact ⟨1, H.one_mem, (onEmb_one i).trans hi.symm⟩
  obtain ⟨g, hg, hgi⟩ := hm i
  by_cases he : e = onEmb g i
  · exact ⟨g, hg, he.symm⟩
  obtain ⟨k, hk, hke⟩ := hm e
  rcases threeCases hc hgi.symm (Ne.symm hi) (Ne.symm he) (onEmb k e) with h | h | h
  · refine ⟨k⁻¹, H.inv_mem hk, ?_⟩
    rw [← h, onEmb_back]
  · refine ⟨k⁻¹ * g, H.mul_mem (H.inv_mem hk) hg, ?_⟩
    rw [onEmb_mul, ← h, onEmb_back]
  · exact (hke h).elim

private theorem agreeOnSup {K A : Type}
    [Field K] [NumberField K] [Field A] [NumberField A]
    (i : QEmb K) (j : QEmb A) (g h : QAut)
    (hi : onEmb g i = onEmb h i)
    (hj : onEmb g j = onEmb h j)
    {z : Qbar} (hz : z ∈ i.fieldRange ⊔ j.fieldRange) :
    g z = h z := by
  have hm : h⁻¹ * g ∈
      (i.fieldRange ⊔ j.fieldRange).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    constructor
    · change h⁻¹ * g ∈ i.fieldRange.fixingSubgroup
      rw [memFix, onEmb_mul, hi, onEmb_back]
    · change h⁻¹ * g ∈ j.fieldRange.fixingSubgroup
      rw [memFix, onEmb_mul, hj, onEmb_back]
  have he :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hm z hz
  change h⁻¹ (g z) = z at he
  have hh := congrArg h he
  rwa [aut_forward] at hh

private theorem excludeInClosure {K A : Type}
    [Field K] [NumberField K] [Field A] [NumberField A]
    [IsGalois ℚ A] (hc : ∀ s t : A ≃ₐ[ℚ] A, s * t = t * s)
    (i : QEmb K) (j : QEmb A) (u : K)
    (hu : CubicNonSquareUnitData K u)
    (z : Qbar) (hm : z ∈ i.fieldRange ⊔ j.fieldRange)
    (hz : z ^ 2 = -(i u)) : False := by
  classical
  have hcard := (embCard K).trans hu.1
  have hmove := moveToEveryEmb hu.1 j.fieldRange.fixingSubgroup
    (moveOverAbelian hu.2.1 hc j) i
  choose s hs ha using hmove
  let Y : QEmb K → Qbar := fun e => s e z
  let P : Qbar := ∏ e : QEmb K, Y e
  have hy (e : QEmb K) : Y e ^ 2 = -(e u) := by
    change (s e z) ^ 2 = _
    rw [← map_pow, hz, map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun (ha e) u)
  have hzn : z ≠ 0 := by
    intro h
    have h0 : i u = 0 := by
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
      exact neg_eq_zero.mp hz.symm
    have hu0 : u = 0 := i.injective (h0.trans (map_zero i).symm)
    exact hu.2.2.2 ⟨0, by rw [hu0, zero_pow (by decide : 2 ≠ 0)]⟩
  have hpn : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e _ h
    exact hzn ((s e).injective (h.trans (map_zero (s e)).symm))
  have hp2 (g : QAut) : g (P ^ 2) = P ^ 2 := by
    dsimp only [P]
    rw [pow_two, ← Finset.prod_mul_distrib, map_prod]
    refine Fintype.prod_equiv (embPerm K g) _ _ ?_
    intro e
    change g (Y e * Y e) = Y (onEmb g e) * Y (onEmb g e)
    rw [← pow_two, ← pow_two, hy, hy, map_neg, onEmb_apply]
  have hr : P ^ 2 ∈ Set.range (algebraMap ℚ Qbar) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hp2
  obtain ⟨d, hd⟩ := hr
  have hquot : ∀ g : QAut, onEmb g i = i → g (z / P) = z / P := by
    intro g hg
    have haction (e : QEmb K) :
        g (Y e) = s (onEmb g e) (g z) := by
      apply agreeOnSup i j (g * s e) (s (onEmb g e) * g) _ _ hm
      · rw [onEmb_mul, onEmb_mul, ha, hg, ha]
      · apply AlgHom.ext
        intro x
        change g (s e (j x)) = s (onEmb g e) (g (j x))
        rw [commuteAbelian hc j (s (onEmb g e)) g x]
        have h1 := DFunLike.congr_fun ((memFix j _).mp (hs e)) x
        have h2 := DFunLike.congr_fun
          ((memFix j _).mp (hs (onEmb g e))) x
        change s e (j x) = j x at h1
        change s (onEmb g e) (j x) = j x at h2
        rw [h1, h2]
    have hsq : (g z) ^ 2 = z ^ 2 := by
      rw [← map_pow, hz, map_neg]
      exact congrArg Neg.neg (DFunLike.congr_fun hg u)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have hp : g P = P := by
        dsimp only [P]
        rw [map_prod]
        refine Fintype.prod_equiv (embPerm K g) _ _ ?_
        intro e
        rw [haction, hpos]
        rfl
      rw [map_div₀, hp, hpos]
    · have hp : g P = -P := by
        calc
          g P = ∏ e : QEmb K, -Y e := by
            dsimp only [P]
            rw [map_prod]
            refine Fintype.prod_equiv (embPerm K g) _ _ ?_
            intro e
            rw [haction, hneg, map_neg]
            rfl
          _ = -P := by
            rw [Finset.prod_neg, Finset.card_univ, hcard]
            norm_num [P]
      rw [map_div₀, hp, hneg, neg_div_neg_eq]
  obtain ⟨y, hyy⟩ := rangeFixed i (z / P) hquot
  apply proof_I1_SquareClassObstruction K u hu
  refine ⟨d, y, i.injective ?_⟩
  change i (-u) = i (algebraMap ℚ K d * y ^ 2)
  rw [map_neg, map_mul, map_pow, i.commutes, hd, hyy, ← hz]
  field_simp

theorem proof_I2_AbelianCompositumExclusion :
    Hilbert12.Spec.Spec_I2_AbelianCompositumExclusion := by
  intro K A L _ _ _ _ _ _ _ hc iK iA u hu
  rintro ⟨z, hz⟩
  have : CharZero L :=
    ⟨fun a b hab =>
      Nat.cast_injective (R := ℚ)
        ((algebraMap ℚ L).injective (by simpa only [map_natCast] using hab))⟩
  let IF := iK.fieldRange ⊔ iA.fieldRange
  let S : Subfield L := IF.toSubfield
  let kR : K →+* ↥S := iK.toRingHom.codRestrict S fun x =>
    (show iK.fieldRange ≤ IF from le_sup_left) ⟨x, rfl⟩
  let aR : A →+* ↥S := iA.toRingHom.codRestrict S fun x =>
    (show iA.fieldRange ≤ IF from le_sup_right) ⟨x, rfl⟩
  let k : K →ₐ[ℚ] ↥S := kR.toRatAlgHom
  let a : A →ₐ[ℚ] ↥S := aR.toRatAlgHom
  let Malg : Subfield ↥S :=
    { carrier := {w : ↥S | IsAlgebraic ℚ w}
      mul_mem' := fun ha' hb' => ha'.mul hb'
      one_mem' := isAlgebraic_one
      add_mem' := fun ha' hb' => ha'.add hb'
      zero_mem' := by simpa using isAlgebraic_one.sub (isAlgebraic_one (R := ℚ) (A := ↥S))
      neg_mem' := fun ha' => by
        simpa using (isAlgebraic_one.sub (isAlgebraic_one (R := ℚ) (A := ↥S))).sub ha'
      inv_mem' := fun _ ha' => ha'.inv }
  let Falg : IntermediateField ℚ L :=
    (Malg.map S.subtype).toIntermediateField fun q => by
      refine ⟨k (algebraMap ℚ K q), ?_, ?_⟩
      · exact IsAlgebraic.algHom k (Algebra.IsAlgebraic.isAlgebraic _)
      · change iK (algebraMap ℚ K q) = algebraMap ℚ L q
        exact iK.commutes q
  have hIF_alg : IF ≤ Falg := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact ⟨k x, IsAlgebraic.algHom k (Algebra.IsAlgebraic.isAlgebraic x), rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨a y, IsAlgebraic.algHom a (Algebra.IsAlgebraic.isAlgebraic y), rfl⟩
  have : Algebra.IsAlgebraic ℚ ↥S := by
    refine ⟨fun w => ?_⟩
    obtain ⟨w', hw', hweq⟩ := hIF_alg w.2
    have hsub : w' = w := S.subtype_injective hweq
    exact hsub ▸ hw'
  have : IsAlgClosed Qbar := (inferInstance : IsAlgClosure ℚ Qbar).1
  let e : ↥S →ₐ[ℚ] Qbar := IsAlgClosed.lift
  let i : QEmb K := e.comp k
  let j : QEmb A := e.comp a
  let D := i.fieldRange ⊔ j.fieldRange
  let MD : Subfield ↥S := D.toSubfield.comap e.toRingHom
  let FD : IntermediateField ℚ L :=
    (MD.map S.subtype).toIntermediateField fun q => by
      refine ⟨k (algebraMap ℚ K q), ?_, iK.commutes q⟩
      change i (algebraMap ℚ K q) ∈ D
      exact (show i.fieldRange ≤ D from le_sup_left) ⟨algebraMap ℚ K q, rfl⟩
  have hIF_D : IF ≤ FD := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      refine ⟨k x, ?_, rfl⟩
      change i x ∈ D
      exact (show i.fieldRange ≤ D from le_sup_left) ⟨x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨a y, ?_, rfl⟩
      change j y ∈ D
      exact (show j.fieldRange ≤ D from le_sup_right) ⟨y, rfl⟩
  let zS : ↥S := ⟨z.1, z.2⟩
  have hm : e zS ∈ D := by
    obtain ⟨w', hw', hweq⟩ := hIF_D z.2
    have hsub : w' = zS := S.subtype_injective hweq
    exact hsub ▸ hw'
  have hs : zS ^ 2 = -(k u) := Subtype.ext hz
  have he : (e zS) ^ 2 = -(i u) := by
    rw [← map_pow, hs, map_neg]
    rfl
  exact excludeInClosure hc i j u hu (e zS) hm he

theorem cyclotomicComm (m : ℕ) [NeZero m]
    (K E : Type) [Field K] [Field E] [Algebra K E]
    [IsCyclotomicExtension {m} K E] (g h : E ≃ₐ[K] E) :
    g * h = h * g := by
  have hζ := IsCyclotomicExtension.zeta_spec m K E
  apply IsPrimitiveRoot.autToPow_injective K hζ
  rw [map_mul, map_mul, mul_comm]

theorem proof_I3_CyclotomicFieldExclusion :
    Hilbert12.Spec.Spec_I3_CyclotomicFieldExclusion := by
  intro K _ _ u hu m _
  rintro ⟨z, hz⟩
  let E := CyclotomicField m K
  let R : Set E := {x | ∃ n ∈ ({m} : Set ℕ), n ≠ 0 ∧ x ^ n = 1}
  let A := IntermediateField.adjoin ℚ R
  have hr : ∀ n ∈ ({m} : Set ℕ), n ≠ 0 → ∃ x : E, IsPrimitiveRoot x n := by
    intro n hn hne
    exact IsCyclotomicExtension.exists_isPrimitiveRoot K E hn hne
  have : IsCyclotomicExtension {m} ℚ A :=
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      {m} ℚ E hr
  have : NumberField A := IsCyclotomicExtension.numberField {m} ℚ A
  have : IsGalois ℚ A := IsCyclotomicExtension.isGalois {m} ℚ A
  let i := IsScalarTower.toAlgHom ℚ K E
  let j := A.val
  let D := i.fieldRange ⊔ j.fieldRange
  have hD : ∀ x : E, x ∈ D := by
    intro x
    have hx : x ∈ Algebra.adjoin K R :=
      (inferInstance : IsCyclotomicExtension {m} K E).adjoin_roots x
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      have hyA : y ∈ A := IntermediateField.subset_adjoin ℚ R hy
      exact (show j.fieldRange ≤ D from le_sup_right) ⟨⟨y, hyA⟩, rfl⟩
    | algebraMap y =>
      exact (show i.fieldRange ≤ D from le_sup_left) ⟨y, rfl⟩
    | add _ _ _ _ hx hy => exact D.add_mem hx hy
    | mul _ _ _ _ hx hy => exact D.mul_mem hx hy
  apply proof_I2_AbelianCompositumExclusion K A E
    (cyclotomicComm m ℚ A) i j u hu
  exact ⟨⟨z, hD z⟩, hz⟩

theorem degree23 : poly23.natDegree = 3 := by
  unfold poly23
  compute_degree!

theorem monic23 : poly23.Monic := by
  unfold poly23
  monicity!

private theorem noRatRoot23 (x : ℚ) (hx : x ^ 3 - x - 1 = 0) :
    False := by
  have hi : IsIntegral ℤ x := by
    refine ⟨X ^ 3 - X - 1, by monicity!, ?_⟩
    change aeval x (X ^ 3 - X - 1 : Polynomial ℤ) = 0
    simpa using hx
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (n : ℚ) = x at hn
  rw [← hn] at hx
  have he : n ^ 3 - n - 1 = 0 := by exact_mod_cast hx
  have hmod := congrArg (Int.castRingHom (ZMod 2)) he
  have hh : (n : ZMod 2) ^ 3 - n - 1 = 0 := by
    simpa using hmod
  exact (show ∀ t : ZMod 2, t ^ 3 - t - 1 ≠ 0 by decide) n hh

theorem irreducible23 : Irreducible poly23 := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree23]
    decide
  · intro x hx
    apply noRatRoot23 x
    simpa [Polynomial.IsRoot, poly23] using hx

instance factIrreducible23 : Fact (Irreducible poly23) :=
  ⟨irreducible23⟩

abbrev K23 := AdjoinRoot poly23

abbrev rho23 : K23 := AdjoinRoot.root poly23

theorem rhoEquation : rho23 ^ 3 - rho23 - 1 = 0 := by
  change (AdjoinRoot.mk poly23 X) ^ 3 - AdjoinRoot.mk poly23 X - 1 = 0
  rw [← map_pow, ← map_one (AdjoinRoot.mk poly23), ← map_sub, ← map_sub]
  exact AdjoinRoot.mk_self

theorem rootEquation {F : Type} [Field F] (f : K23 →+* F) :
    f rho23 ^ 3 - f rho23 - 1 = 0 := by
  have h := congrArg f rhoEquation
  simpa using h

theorem rank23 : Module.finrank ℚ K23 = 3 := by
  let p := AdjoinRoot.powerBasis monic23.ne_zero
  exact p.finrank.trans degree23

theorem norm23 : Algebra.norm ℚ rho23 = 1 := by
  let p := AdjoinRoot.powerBasis monic23.ne_zero
  have hd : p.dim = 3 := degree23
  let B := p.basis.reindex (finCongr hd)
  have hb (i : Fin 3) : B i = rho23 ^ (i : ℕ) := by
    dsimp only [B]
    rw [Module.Basis.reindex_apply, p.basis_eq_pow]
    rfl
  have hb0 : B 0 = 1 := by simpa using hb 0
  have hb1 : B 1 = rho23 := by simpa using hb 1
  have hb2 : B 2 = rho23 ^ 2 := by simpa using hb 2
  let M : Matrix (Fin 3) (Fin 3) ℚ :=
    !![(0 : ℚ), 0, 1; 1, 0, 1; 0, 1, 0]
  have hM : LinearMap.toMatrix B B (Algebra.lmul ℚ K23 rho23) = M := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    change (B.repr (rho23 * B j)) i = M i j
    fin_cases j
    · change (B.repr (rho23 * B 0)) i = M i 0
      have hm : rho23 * B 0 = B 1 := by rw [hb0, hb1, mul_one]
      rw [hm, B.repr_self]
      fin_cases i <;> simp [M]
    · change (B.repr (rho23 * B 1)) i = M i 1
      have hm : rho23 * B 1 = B 2 := by rw [hb1, hb2]; ring
      rw [hm, B.repr_self]
      fin_cases i <;> simp [M]
    · change (B.repr (rho23 * B 2)) i = M i 2
      have hm : rho23 * B 2 = B 0 + B 1 := by
        rw [hb2, hb0, hb1]
        linear_combination rhoEquation
      rw [hm, map_add, B.repr_self, B.repr_self]
      fin_cases i <;> simp [M]
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix B, hM]
  norm_num [M, Matrix.det_fin_three]

private theorem noQuartic (x : ℚ) (hx : x ^ 4 + 8 * x + 4 = 0) :
    False := by
  have hi : IsIntegral ℤ x := by
    refine ⟨X ^ 4 + 8 * X + 4, by monicity!, ?_⟩
    change aeval x (X ^ 4 + 8 * X + 4 : Polynomial ℤ) = 0
    simpa only [map_add, map_mul, map_pow, aeval_X, map_ofNat] using hx
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (n : ℚ) = x at hn
  rw [← hn] at hx
  have he : n ^ 4 + 8 * n + 4 = 0 := by exact_mod_cast hx
  have hmod := congrArg (Int.castRingHom (ZMod 5)) he
  have hh : (n : ZMod 5) ^ 4 + 8 * n + 4 = 0 := by
    simpa using hmod
  exact (show ∀ t : ZMod 5, t ^ 4 + 8 * t + 4 ≠ 0 by decide) n hh

private theorem squareCoordinatesImpossible (a b c : ℚ)
    (h0 : a ^ 2 + 2 * b * c = 0)
    (h1 : 2 * a * b + 2 * b * c + c ^ 2 = 1)
    (h2 : b ^ 2 + 2 * a * c + c ^ 2 = 0) :
    False := by
  by_cases hc : c = 0
  · subst c
    have ha : a = 0 := by nlinarith
    subst a
    norm_num at h1
  · apply noQuartic (a / c)
    field_simp
    linear_combination (a ^ 2 - 2 * b * c) * h0 + 4 * c ^ 2 * h2

theorem nonsquare23 : ¬ ∃ x : K23, x ^ 2 = rho23 := by
  rintro ⟨x, hx⟩
  let p := AdjoinRoot.powerBasis monic23.ne_zero
  have hd : p.dim = 3 := degree23
  let B := p.basis.reindex (finCongr hd)
  have hb (i : Fin 3) : B i = rho23 ^ (i : ℕ) := by
    dsimp only [B]
    rw [Module.Basis.reindex_apply, p.basis_eq_pow]
    rfl
  let f := algebraMap ℚ K23
  have expand (w : Fin 3 → ℚ) :
      B.equivFun.symm w =
        f (w 0) + f (w 1) * rho23 + f (w 2) * rho23 ^ 2 := by
    rw [B.equivFun_symm_apply, Fin.sum_univ_three, hb, hb, hb]
    norm_num [Algebra.smul_def, f]
  let a := B.equivFun x 0
  let b := B.equivFun x 1
  let c := B.equivFun x 2
  have he : x = f a + f b * rho23 + f c * rho23 ^ 2 := by
    have h := expand (B.equivFun x)
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  rw [he] at hx
  let d0 := a ^ 2 + 2 * b * c
  let d1 := 2 * a * b + 2 * b * c + c ^ 2
  let d2 := b ^ 2 + 2 * a * c + c ^ 2
  have hl : f d0 + f d1 * rho23 + f d2 * rho23 ^ 2 = rho23 := by
    dsimp only [d0, d1, d2]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination hx - (2 * f b * f c + f c ^ 2 * rho23) * rhoEquation
  have hv : ![d0, d1, d2] = ![(0 : ℚ), 1, 0] := by
    apply B.equivFun.symm.injective
    rw [expand, expand]
    change f d0 + f d1 * rho23 + f d2 * rho23 ^ 2 =
      f 0 + f 1 * rho23 + f 0 * rho23 ^ 2
    rw [hl, map_zero, map_one]
    ring
  exact squareCoordinatesImpossible a b c
    (congrFun hv 0) (congrFun hv 1) (congrFun hv 2)

theorem real23 :
    ∃ r : K23 →+* ℝ, (6 : ℝ) / 5 ≤ r rho23 := by
  let f : ℝ → ℝ := fun t => t ^ 3 - t - 1
  have hc : Continuous f := by
    unfold f
    fun_prop
  have hab : (6 : ℝ) / 5 ≤ 4 / 3 := by norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f (6 / 5)) (f (4 / 3)) := by
    constructor <;> norm_num [f]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hc.continuousOn hmem
  have hroot : poly23.eval₂ (algebraMap ℚ ℝ) t = 0 := by
    change aeval t poly23 = 0
    simpa [poly23, f] using he
  refine ⟨AdjoinRoot.lift (algebraMap ℚ ℝ) t hroot, ?_⟩
  rw [AdjoinRoot.lift_root]
  exact ht.1

private theorem uniqueReal23 (x r : ℝ)
    (hr : (6 : ℝ) / 5 ≤ r)
    (hx : x ^ 3 - x - 1 = 0)
    (he : r ^ 3 - r - 1 = 0) : x = r := by
  have h : (x - r) * (x ^ 2 + r * x + r ^ 2 - 1) = 0 := by
    linear_combination hx - he
  have hp : 0 < x ^ 2 + r * x + r ^ 2 - 1 := by
    nlinarith [sq_nonneg (2 * x + r), sq_nonneg (r - 6 / 5)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')

theorem complex23 : ∃ s : K23 →+* ℂ, (s rho23).im ≠ 0 := by
  classical
  obtain ⟨r, hr⟩ := real23
  let e := (Complex.ofRealHom.comp r).toRatAlgHom
  by_contra! h
  have hall (g : K23 →ₐ[ℚ] ℂ) : g = e := by
    apply AdjoinRoot.algHom_ext
    let w := g rho23
    have hw : w.im = 0 := h g.toRingHom
    have hreal : (w.re : ℂ) = w :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hw)
    have hroot : w.re ^ 3 - w.re - 1 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      rw [hreal]
      exact rootEquation g.toRingHom
    have he := uniqueReal23 w.re (r rho23) hr hroot (rootEquation r)
    change w = (r rho23 : ℂ)
    rw [← he, hreal]
  have hs : (Finset.univ : Finset (K23 →ₐ[ℚ] ℂ)) ⊆ {e} := by
    intro g _
    exact Finset.mem_singleton.mpr (hall g)
  have hh := Finset.card_le_card hs
  rw [Finset.card_univ, Finset.card_singleton, AlgHom.card, rank23] at hh
  omega

theorem notNormal23 : ¬ Normal ℚ K23 := by
  intro hn
  have : Normal ℚ K23 := hn
  obtain ⟨r, _⟩ := real23
  obtain ⟨s, hs⟩ := complex23
  let e := (Complex.ofRealHom.comp r).toRatAlgHom
  let _algC : Algebra K23 ℂ := e.toRingHom.toAlgebra
  have : IsScalarTower ℚ K23 ℂ :=
    IsScalarTower.of_algebraMap_eq fun q => (e.commutes q).symm
  let t := s.toRatAlgHom.restrictNormal K23
  have h : (r (t rho23) : ℂ) = s rho23 :=
    s.toRatAlgHom.restrictNormal_commutes K23 rho23
  apply hs
  rw [← h, Complex.ofReal_im]

theorem data23 : CubicNonSquareUnitData K23 rho23 :=
  ⟨rank23, notNormal23, norm23, nonsquare23⟩

theorem proof_I4_Delta23NonVacuityWitness :
    Hilbert12.Spec.Spec_I4_Delta23NonVacuityWitness := by
  refine ⟨factIrreducible23, data23,
    proof_I3_CyclotomicFieldExclusion K23 rho23 data23, ?_⟩
  obtain ⟨r, hr⟩ := real23
  refine ⟨r, by linarith, ?_⟩
  rintro ⟨t, ht⟩
  rw [map_neg] at ht
  nlinarith [sq_nonneg t]

set_option maxHeartbeats 4000000 in
-- Multivariate polynomial normal-form reductions on -931 radical comparator
private theorem radicalAlgebra (K : Type) [Field K] [CharZero K]
    (u l s : K)
    (hu : u ^ 3 + u ^ 2 + 5 * u + 6 = 0)
    (hl : l ^ 3 + l ^ 2 - 2 * l - 1 = 0)
    (hs : s ^ 2 = 1 + u) :
    cycShift7 (cycShift7 (cycShift7 l)) = l ∧
    candY14 u l s * candY14 u l (-s) = 196 ∧
    candZ14 u l s * candZ14 u l (-s) = 196 ∧
    candY14 u l s * candZ14 u l s ^ 2 =
      196 * candY14 u (cycShift7 l) s ∧
    candZ14 u l s * candZ14 u (cycShift7 l) s *
      candZ14 u (cycShift7 (cycShift7 l)) s = -2744 ∧
    relTraceCubic931 u ((candY14 u l s + candY14 u l (-s)) / 14) = 0 := by
  have u3 : u ^ 3 = -6 - 5 * u - u ^ 2 := by
    linear_combination hu
  have u4 : u ^ 4 = 6 - u - 4 * u ^ 2 := by
    linear_combination (u - 1) * hu
  have u5 : u ^ 5 = 24 + 26 * u + 3 * u ^ 2 := by
    linear_combination u * u4 - 4 * hu
  have u6 : u ^ 6 = -18 + 9 * u + 23 * u ^ 2 := by
    linear_combination u * u5 + 3 * hu
  have l3 : l ^ 3 = 1 + 2 * l - l ^ 2 := by
    linear_combination hl
  have l4 : l ^ 4 = -1 - l + 3 * l ^ 2 := by
    linear_combination (l - 1) * hl
  have l5 : l ^ 5 = 3 + 5 * l - 4 * l ^ 2 := by
    linear_combination l * l4 + 3 * hl
  have l6 : l ^ 6 = -4 - 5 * l + 9 * l ^ 2 := by
    linear_combination l * l5 - 4 * hl
  have hcy2 : cycShift7 (cycShift7 l) = l ^ 2 - 2 := by
    unfold cycShift7
    linear_combination (-l - 1) * hl
  have hcy3 : cycShift7 (cycShift7 (cycShift7 l)) = l := by
    rw [hcy2]
    unfold cycShift7
    linear_combination (1 - l) * hl
  have hroot : (l ^ 2 - 2) ^ 3 + (l ^ 2 - 2) ^ 2 -
      2 * (l ^ 2 - 2) - 1 = 0 := by
    linear_combination (l ^ 3 - l ^ 2 - 2 * l + 1) * hl
  have hY : candY14 u l s * candY14 u l (-s) = 196 := by
    unfold candY14
    ring_nf
    rw [hs]
    ring_nf
    rw [u3, u4, u5, l3, l4]
    ring
  have hZ (r : K) (hr : r ^ 3 + r ^ 2 - 2 * r - 1 = 0) :
      candZ14 u r s * candZ14 u r (-s) = 196 := by
    have r3 : r ^ 3 = 1 + 2 * r - r ^ 2 := by
      linear_combination hr
    have r4 : r ^ 4 = -1 - r + 3 * r ^ 2 := by
      linear_combination (r - 1) * hr
    unfold candZ14
    ring_nf
    rw [hs]
    ring_nf
    rw [u3, u4, u5, r3, r4]
    ring
  have hYZ : candY14 u l s * candZ14 u l s =
      candY14 u (cycShift7 l) s * candZ14 u l (-s) := by
    unfold candY14 candZ14 cycShift7
    ring_nf
    rw [hs]
    ring_nf
    rw [u3, u4, u5, l3, l4, l5, l6]
    ring
  have hZZ : candZ14 u l s * candZ14 u (cycShift7 l) s =
      -14 * candZ14 u (l ^ 2 - 2) (-s) := by
    unfold candZ14 cycShift7
    ring_nf
    rw [hs]
    ring_nf
    rw [u3, u4, u5, l3, l4, l5, l6]
    ring
  refine ⟨hcy3, hY, hZ l hl, ?_, ?_, ?_⟩
  · rw [pow_two, ← mul_assoc, hYZ]
    calc
      _ = candY14 u (cycShift7 l) s *
          (candZ14 u l s * candZ14 u l (-s)) := by ring
      _ = _ := by rw [hZ l hl, mul_comm]
  · rw [hcy2, hZZ]
    calc
      _ = -14 * (candZ14 u (l ^ 2 - 2) s *
          candZ14 u (l ^ 2 - 2) (-s)) := by ring
      _ = -2744 := by rw [hZ _ hroot]; norm_num
  · unfold relTraceCubic931 candY14
    ring_nf
    rw [u3, u4, u5, u6, l3, l4, l5, l6]
    ring

private theorem radicalWitness :
    ∃ u l s : ℂ,
      u ^ 3 + u ^ 2 + 5 * u + 6 = 0 ∧
      l ^ 3 + l ^ 2 - 2 * l - 1 = 0 ∧
      s ^ 2 = 1 + u ∧ 0 < u.im ∧ 0 < s.re := by
  let f : ℝ → ℝ := fun x => x ^ 3 + x ^ 2 + 5 * x + 6
  let g : ℝ → ℝ := fun x => x ^ 3 + x ^ 2 - 2 * x - 1
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hfm : (0 : ℝ) ∈ Set.Icc (f (-2)) (f (-1)) := by
    constructor <;> norm_num [f]
  have hgm : (0 : ℝ) ∈ Set.Icc (g 1) (g 2) := by
    constructor <;> norm_num [g]
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc
    (by norm_num : (-2 : ℝ) ≤ -1) hf.continuousOn hfm
  obtain ⟨l, _, hl⟩ := intermediate_value_Icc
    (by norm_num : (1 : ℝ) ≤ 2) hg.continuousOn hgm
  change r ^ 3 + r ^ 2 + 5 * r + 6 = 0 at hr
  change l ^ 3 + l ^ 2 - 2 * l - 1 = 0 at hl
  let D := 3 * r ^ 2 + 2 * r + 19
  have hD : 0 < D := by
    dsimp [D]
    nlinarith [sq_nonneg (3 * r + 1)]
  let t := Real.sqrt D
  have ht : 0 < t := Real.sqrt_pos.2 hD
  have ht2 : t ^ 2 = 3 * r ^ 2 + 2 * r + 19 :=
    Real.sq_sqrt hD.le
  have htC : (t : ℂ) ^ 2 = 3 * (r : ℂ) ^ 2 + 2 * r + 19 := by
    exact_mod_cast ht2
  have hrC : (r : ℂ) ^ 3 + (r : ℂ) ^ 2 + 5 * r + 6 = 0 := by
    exact_mod_cast hr
  have hlC : (l : ℂ) ^ 3 + (l : ℂ) ^ 2 - 2 * l - 1 = 0 := by
    exact_mod_cast hl
  let v : ℂ := (t : ℂ) * Complex.I
  have hv : v ^ 2 = -(3 * (r : ℂ) ^ 2 + 2 * r + 19) := by
    dsimp only [v]
    rw [mul_pow, Complex.I_sq, htC]
    ring
  let u : ℂ := (v - (1 + (r : ℂ))) / 2
  have hq : u ^ 2 + (1 + (r : ℂ)) * u +
      ((r : ℂ) ^ 2 + r + 5) = 0 := by
    dsimp only [u]
    linear_combination hv / 4
  have hu : u ^ 3 + u ^ 2 + 5 * u + 6 = 0 := by
    linear_combination (u - (r : ℂ)) * hq + hrC
  have hui : 0 < u.im := by
    have he : u = (v - (1 + (r : ℂ))) * ((1 / 2 : ℝ) : ℂ) := by
      dsimp only [u]
      push_cast
      ring
    rw [he]
    simpa [v] using (mul_pos ht (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 + u) (by decide : 0 < 2)
  have hwr : w.re ≠ 0 := by
    intro h
    have hi := congrArg Complex.im hw
    simp [pow_two, h] at hi
    linarith
  rcases lt_or_gt_of_ne hwr with h | h
  · refine ⟨u, l, -w, hu, hlC, ?_, hui, ?_⟩
    · rw [neg_sq, hw]
    · rw [Complex.neg_re]
      exact neg_pos.mpr h
  · exact ⟨u, l, w, hu, hlC, hw, hui, h⟩

theorem proof_I5_RadicalCandidate931 :
    Hilbert12.Spec.Spec_I5_RadicalCandidate931 :=
  ⟨radicalAlgebra, radicalWitness⟩

end

end Hilbert12.NonCyclotomic

end
