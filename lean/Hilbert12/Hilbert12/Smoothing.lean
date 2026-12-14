module

public import Hilbert12.Spec
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Hilbert12.Smoothing

open Hilbert12.Spec
open scoped BigOperators

noncomputable section

variable {G I : Type} [CommGroup G]

private def extendZG {B : Type} [Ring B] (f : G →* B) :
    IntGroupRing G →+* B :=
  (MonoidAlgebra.lift ℤ B G f).toRingHom

private theorem extendZG_gr {B : Type} [Ring B] (f : G →* B) (g : G) :
    extendZG f (grElem g) = f g :=
  MonoidAlgebra.lift_of (R := ℤ) f g

private theorem single_as_mul (g : G) (n : ℤ) :
    MonoidAlgebra.single g n = (n : IntGroupRing G) * grElem g := by
  change MonoidAlgebra.single g n =
    MonoidAlgebra.single (1 : G) n * MonoidAlgebra.single g (1 : ℤ)
  rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]

private theorem smoothing_mem (j : G) (p : I → ℕ) (s : I → G) (i : I) :
    (p i : IntGroupRing G) - grElem (s i) ∈ smoothingRelations j p s := by
  unfold smoothingRelations
  apply Ideal.subset_span
  exact Or.inr ⟨i, rfl⟩

private theorem odd_mem (j : G) (p : I → ℕ) (s : I → G) :
    1 + grElem j ∈ smoothingRelations j p s := by
  unfold smoothingRelations
  apply Ideal.subset_span
  exact Or.inl rfl

private theorem integer_representative (j : G) (p : I → ℕ) (s : I → G)
    (hs : Function.Surjective s)
    (q : IntGroupRing G ⧸ smoothingRelations j p s) :
    ∃ n : ℤ, q = n := by
  let J := smoothingRelations j p s
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    exact ⟨0, by rw [map_zero, Int.cast_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, Int.cast_add]⟩
  | single g n =>
    obtain ⟨i, rfl⟩ := hs g
    have he :
        Ideal.Quotient.mk J (p i : IntGroupRing G) =
          Ideal.Quotient.mk J (grElem (s i)) :=
      Ideal.Quotient.eq.mpr (smoothing_mem j p s i)
    refine ⟨n * (p i : ℤ), ?_⟩
    rw [single_as_mul, map_mul, ← he, map_intCast, map_natCast]
    rw [Int.cast_mul, Int.cast_natCast]

private theorem smoothing_equiv (j : G) (p : I → ℕ) (s : I → G)
    (w : ℕ) (φ : IntGroupRing G →+* ZMod w)
    (h : HasFiniteFrobeniusData j p s w φ) :
    Nonempty ((IntGroupRing G ⧸ smoothingRelations j p s) ≃+* ZMod w) := by
  obtain ⟨_hw, hj, hp, hs, hw⟩ := h
  let J := smoothingRelations j p s
  have hJ : J ≤ RingHom.ker φ := by
    unfold J smoothingRelations
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i, rfl⟩)
    · change φ (1 + grElem j) = 0
      rw [map_add, map_one, hj, add_neg_cancel]
    · change φ ((p i : IntGroupRing G) - grElem (s i)) = 0
      rw [map_sub, map_natCast, hp, sub_self]
  let ψ := Ideal.Quotient.lift J φ (fun _ hx => hJ hx)
  have hwq : (w : IntGroupRing G ⧸ J) = 0 := by
    have he : Ideal.Quotient.mk J (w : IntGroupRing G) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hw
    rw [map_natCast] at he
    exact he
  refine ⟨RingEquiv.ofBijective ψ ⟨?_, ?_⟩⟩
  · intro a b hab
    apply sub_eq_zero.mp
    obtain ⟨n, hn⟩ := integer_representative j p s hs (a - b)
    have hz : (n : ZMod w) = 0 := by
      rw [← map_intCast ψ, ← hn, map_sub, hab, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n w).mp hz
    rw [hn, hk, Int.cast_mul, Int.cast_natCast, hwq, zero_mul]
  · intro z
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨n, map_intCast ψ n⟩

private abbrev SampleGroup := Multiplicative (ZMod 2)

private def sample (i : Fin 2) : SampleGroup :=
  Multiplicative.ofAdd (show ZMod 2 from i)

private theorem sample_onto : Function.Surjective sample := by
  intro g
  exact ⟨show Fin 2 from g.toAdd, rfl⟩

private theorem sample_distinct : sample 0 ≠ sample 1 := by
  decide

private theorem sample_relations :
    (2 : IntGroupRing SampleGroup) ∈
      smoothingRelations (sample 1) (fun _ : Fin 2 => 59) sample := by
  let p : Fin 2 → ℕ := fun _ => 59
  let J := smoothingRelations (sample 1) p sample
  have ha := smoothing_mem (sample 1) p sample 0
  have hb := smoothing_mem (sample 1) p sample 1
  have hj := odd_mem (sample 1) p sample
  have hz := J.sub_mem (J.add_mem hb hj) ha
  change (59 : IntGroupRing SampleGroup) - grElem (sample 1) +
    (1 + grElem (sample 1)) - (59 - 1) ∈ J at hz
  have he :
      (59 : IntGroupRing SampleGroup) - grElem (sample 1) +
        (1 + grElem (sample 1)) - (59 - 1) = 2 := by
    ring
  rw [he] at hz
  exact hz

theorem proof_II1_SimultaneousSmoothingQuotient :
    Hilbert12.Spec.Spec_II1_SimultaneousSmoothingQuotient := by
  constructor
  · intro G I _ j p s w φ h
    exact smoothing_equiv j p s w φ h
  · let p : Fin 2 → ℕ := fun _ => 59
    let φ := extendZG (1 : SampleGroup →* ZMod 2)
    have hφ (g : SampleGroup) : φ (grElem g) = 1 :=
      extendZG_gr (1 : SampleGroup →* ZMod 2) g
    refine ⟨sample 1, p, sample, φ, rfl, rfl, sample_distinct, ?_⟩
    refine ⟨by decide, ?_, ?_, sample_onto, sample_relations⟩
    · exact (hφ (sample 1)).trans (show (1 : ZMod 2) = -1 by decide)
    · intro i
      exact (hφ (sample i)).trans (show (1 : ZMod 2) = 59 by decide)

private def basis (J : Ideal (IntGroupRing G)) :
    G →* (IntGroupRing G ⧸ J) :=
  (Ideal.Quotient.mk J).toMonoidHom.comp (MonoidAlgebra.of ℤ G)

private theorem ratio_iff (J : Ideal (IntGroupRing G)) (a b : G) :
    a * b⁻¹ ∈ (basis J).ker ↔ grElem a - grElem b ∈ J := by
  change basis J (a * b⁻¹) = 1 ↔ grElem a - grElem b ∈ J
  rw [← Ideal.Quotient.eq]
  change basis J (a * b⁻¹) = 1 ↔ basis J a = basis J b
  constructor
  · intro h
    calc
      basis J a = basis J (a * b⁻¹ * b) := by
        rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = basis J b := by rw [map_mul, h, one_mul]
  · intro h
    rw [map_mul, h, ← map_mul, mul_inv_cancel, map_one]

private theorem difference_le (s : I → G) (p : I → ℕ)
    (J : Ideal (IntGroupRing G)) :
    equalNormDiffIdeal s p ≤ J ↔ equalNormSubgroup s p ≤ (basis J).ker := by
  unfold equalNormDiffIdeal equalNormSubgroup
  rw [Ideal.span_le, Subgroup.closure_le]
  constructor
  · intro h
    rintro _ ⟨i, k, he, rfl⟩
    exact (ratio_iff J (s i) (s k)).mpr (h ⟨i, k, he, rfl⟩)
  · intro h
    rintro _ ⟨i, k, he, rfl⟩
    exact (ratio_iff J (s i) (s k)).mp (h ⟨i, k, he, rfl⟩)

private theorem difference_presentation (s : I → G) (p : I → ℕ) :
    equalNormDiffIdeal s p =
      Ideal.span {x | ∃ d ∈ equalNormSubgroup s p, x = grElem d - 1} := by
  apply le_antisymm
  · apply (difference_le s p _).mpr
    intro d hd
    change Ideal.Quotient.mk _ (grElem d) = 1
    apply (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr
    apply Ideal.subset_span
    exact ⟨d, hd, rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨d, hd, rfl⟩
    have h :
        equalNormSubgroup s p ≤ (basis (equalNormDiffIdeal s p)).ker :=
      (difference_le s p _).mp le_rfl
    have he :
        Ideal.Quotient.mk (equalNormDiffIdeal s p) (grElem d) = 1 :=
      h hd
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp he

private theorem minus_zero (j : G) (J : Ideal (IntGroupRing G))
    (hj : minusIdeal j ≤ J) : 1 + basis J j = 0 := by
  have h : 1 + grElem j ∈ J := hj (Ideal.mem_span_singleton_self _)
  have he : Ideal.Quotient.mk J (1 + grElem j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_add, map_one] at he
  exact he

private theorem fixed_on_basis (J : Ideal (IntGroupRing G))
    (f : (IntGroupRing G ⧸ J) →+* (IntGroupRing G ⧸ J))
    (h : ∀ g : G, f (basis J g) = basis J g) :
    ∀ q, f q = q := by
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
  | single g n =>
    have hg :
        f (Ideal.Quotient.mk J (grElem g)) = Ideal.Quotient.mk J (grElem g) :=
      h g
    rw [single_as_mul, map_mul, map_mul, map_intCast, map_intCast, hg]

set_option maxHeartbeats 800000 in
-- Group-ring quotient isomorphism requires lifting and two-sided inverse check
private theorem difference_equiv (j : G) (s : I → G) (p : I → ℕ) :
    Nonempty
      ((IntGroupRing G ⧸ (minusIdeal j ⊔ equalNormDiffIdeal s p)) ≃+*
        (IntGroupRing (G ⧸ equalNormSubgroup s p) ⧸
          minusIdeal (QuotientGroup.mk' (equalNormSubgroup s p) j))) := by
  let H := equalNormSubgroup s p
  let π := QuotientGroup.mk' H
  let P := minusIdeal j ⊔ equalNormDiffIdeal s p
  let Q := minusIdeal (π j)
  let f := (basis Q).comp π
  have hf : P ≤ RingHom.ker (extendZG f) := by
    apply sup_le
    · rw [minusIdeal, Ideal.span_singleton_le_iff_mem]
      change extendZG f (1 + grElem j) = 0
      rw [map_add, map_one, extendZG_gr]
      exact minus_zero (π j) Q le_rfl
    · rw [difference_presentation]
      apply Ideal.span_le.mpr
      rintro _ ⟨d, hd, rfl⟩
      change extendZG f (grElem d - 1) = 0
      rw [map_sub, extendZG_gr, map_one, sub_eq_zero]
      have hπ : π d = 1 := (QuotientGroup.eq_one_iff d).mpr hd
      change basis Q (π d) = 1
      rw [hπ, map_one]
  let F := Ideal.Quotient.lift P (extendZG f) (fun _ hx => hf hx)
  have hF (g : G) : F (basis P g) = basis Q (π g) :=
    extendZG_gr f g
  have hH : H ≤ (basis P).ker :=
    (difference_le s p P).mp le_sup_right
  let k := QuotientGroup.lift H (basis P) hH
  have hk : Q ≤ RingHom.ker (extendZG k) := by
    unfold Q minusIdeal
    rw [Ideal.span_singleton_le_iff_mem]
    change extendZG k (1 + grElem (π j)) = 0
    rw [map_add, map_one, extendZG_gr]
    exact minus_zero j P le_sup_left
  let D := Ideal.Quotient.lift Q (extendZG k) (fun _ hx => hk hx)
  have hD (g : G) : D (basis Q (π g)) = basis P g :=
    extendZG_gr k (π g)
  have hDF : Function.LeftInverse D F := by
    refine fixed_on_basis P (D.comp F) ?_
    intro g
    change D (F (basis P g)) = basis P g
    rw [hF, hD]
  have hFD : Function.RightInverse D F := by
    refine fixed_on_basis Q (F.comp D) ?_
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    change F (D (basis Q (π g))) = basis Q (π g)
    rw [hD, hF]
  exact ⟨RingEquiv.ofBijective F ⟨hDF.injective, hFD.surjective⟩⟩

theorem proof_II2_EqualNormDifferenceQuotient :
    Hilbert12.Spec.Spec_II2_EqualNormDifferenceQuotient := by
  constructor
  · intro G I _ j s p
    exact ⟨difference_presentation s p, difference_equiv j s p⟩
  · refine ⟨sample, fun _ => 59, rfl, sample_distinct, ?_⟩
    apply top_unique
    intro g _hg
    obtain ⟨i, rfl⟩ := sample_onto g
    unfold equalNormSubgroup
    apply Subgroup.subset_closure
    refine ⟨i, 0, rfl, ?_⟩
    change sample i = sample i * (1 : SampleGroup)⁻¹
    rw [inv_one, mul_one]

private def shifts (G A : Type) [CommGroup G] [CommGroup A] :
    G →* Module.End ℤ (G → Additive A) where
  toFun h :=
    { toFun := fun v g => v (g * h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext g
    change v (g * 1) = v g
    rw [mul_one]
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    funext g
    change v (g * (a * b)) = v (g * a * b)
    rw [mul_assoc]

private def annihilator {V : Type} [AddCommGroup V]
    (T : IntGroupRing G →+* Module.End ℤ V) (v : V) :
    Ideal (IntGroupRing G) where
  carrier := {r | T r v = 0}
  zero_mem' := by
    change T 0 v = 0
    simp
  add_mem' := by
    intro a b ha hb
    change T a v = 0 at ha
    change T b v = 0 at hb
    change T (a + b) v = 0
    rw [map_add]
    change T a v + T b v = 0
    rw [ha, hb, add_zero]
  smul_mem' := by
    intro a b hb
    change T b v = 0 at hb
    change T (a * b) v = 0
    rw [map_mul]
    change T a (T b v) = 0
    rw [hb, map_zero]

set_option maxHeartbeats 800000 in
-- Annihilator ideal span inclusion and Artin transport over MonoidAlgebra
theorem proof_II3_OddTupleRootOfUnityRigidity :
    Hilbert12.Spec.Spec_II3_OddTupleRootOfUnityRigidity := by
  intro G I A _ _ j p s w φ h X hodd hpow
  obtain ⟨_hw, _hj, _hp, hs, hw⟩ := h
  let v : G → Additive A := fun g => Additive.ofMul (X g)
  have hle :
      smoothingRelations j p s ≤ annihilator (extendZG (shifts G A)) v := by
    unfold smoothingRelations
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i, rfl⟩)
    · change extendZG (shifts G A) (1 + grElem j) v = 0
      rw [map_add, map_one, extendZG_gr]
      funext g
      change Additive.ofMul (X g * X (g * j)) = Additive.ofMul (1 : A)
      rw [mul_comm g j, hodd, mul_inv_cancel]
    · change extendZG (shifts G A)
        ((p i : IntGroupRing G) - grElem (s i)) v = 0
      rw [map_sub, map_natCast, extendZG_gr]
      change p i • v - shifts G A (s i) v = 0
      apply sub_eq_zero.mpr
      funext g
      exact congrArg Additive.ofMul (hpow i g)
  have hv : extendZG (shifts G A) (w : IntGroupRing G) v = 0 := hle hw
  rw [map_natCast] at hv
  have hroot (g : G) : X g ^ w = 1 := by
    exact congrArg Additive.toMul (congrFun hv g)
  refine ⟨hroot, ?_⟩
  intro ρ hρ g
  obtain ⟨i, rfl⟩ := hs g
  rw [hρ i (X 1) (hroot 1), hpow i 1, one_mul]

theorem proof_II4_SameRationalPrimeExchange :
    Hilbert12.Spec.Spec_II4_SameRationalPrimeExchange := by
  constructor
  · intro R M I _ _ _ D p X fresh exchange i k
    obtain ⟨J, b, hJ, eJ⟩ := fresh i {p k}
    obtain ⟨L, c, hL, eL⟩ := fresh k (insert (p i) (J.image p))
    let y := ∑ j ∈ J, b j • X j
    have hfirst : D i • X k = D k • y := by
      dsimp only [y]
      rw [← eJ, Finset.sum_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have he : p j ≠ p k := fun h => hJ j hj (Finset.mem_singleton.mpr h)
      rw [mul_smul, exchange j k he, smul_comm (b j) (D k)]
    rw [hfirst, ← eL, Finset.sum_smul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro t ht
    have hti : p t ≠ p i := by
      intro he
      exact hL t ht (Finset.mem_insert.mpr (Or.inl he))
    have hsecond : D t • y = D t • X i := by
      rw [exchange t i hti]
      dsimp only [y]
      rw [← eJ, Finset.smul_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j hj
      have htj : p t ≠ p j := by
        intro he
        apply hL t ht
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨j, hj, he.symm⟩
      rw [smul_comm (D t) (b j), exchange t j htj, mul_smul]
    rw [mul_smul, mul_smul, hsecond]
  · intro _i S
    refine ⟨{S.sup id}, fun _ => 1, ?_, ?_⟩
    · intro k hk
      obtain rfl := Finset.mem_singleton.mp hk
      intro h
      have hle : S.sup id + 5 ≤ S.sup id := Finset.le_sup (f := id) h
      omega
    · simp

private theorem cocycle_coordinates (f : Fin 6 → ZMod 6)
    (h : IsC6Cocycle f) :
    f = fun i => if i.val % 2 = 0 then 0 else f 1 := by
  have h2 : f 2 = 0 := by
    have he : f 2 = f 1 + -f 1 := h 1 1
    rw [he, add_neg_cancel]
  have h3 : f 3 = f 1 := by
    have he : f 3 = f 2 + f 1 := h 2 1
    rw [he, h2, zero_add]
  have h4 : f 4 = 0 := by
    have he : f 4 = f 2 + f 2 := h 2 2
    rw [he, h2, add_zero]
  have h5 : f 5 = f 1 := by
    have he : f 5 = f 4 + f 1 := h 4 1
    rw [he, h4, zero_add]
  have h0 : f 0 = 0 := by
    have he : f 0 = f 4 + f 2 := h 4 2
    rw [he, h4, h2, add_zero]
  funext i
  fin_cases i
  · exact h0
  · rfl
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private theorem parity_cocycle (a : ZMod 6) :
    IsC6Cocycle (fun i => if i.val % 2 = 0 then 0 else a) := by
  have hp : ∀ i k : Fin 6,
      (i + k).val % 2 = 0 ↔ (i.val % 2 = 0 ↔ k.val % 2 = 0) := by
    decide
  intro i k
  simp only [c6ParityAct, hp i k]
  by_cases hi : i.val % 2 = 0 <;>
    by_cases hk : k.val % 2 = 0 <;> simp [hi, hk]

set_option maxHeartbeats 800000 in
-- Finite ZMod 6 cocycle and ZMod 61 Frobenius power injectivity checks
theorem proof_II5_C6PhaseCohomologyAndMod61 :
    Hilbert12.Spec.Spec_II5_C6PhaseCohomologyAndMod61 := by
  simp only [Spec_II5_C6PhaseCohomologyAndMod61]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · unfold IsC6Cocycle
    decide
  · intro f
    constructor
    · intro h
      exact ⟨f 1, cocycle_coordinates f h⟩
    · rintro ⟨a, rfl⟩
      exact parity_cocycle a
  · intro a
    constructor
    · rintro ⟨b, hb⟩
      have he : a = b - -b := hb 1
      exact ⟨b, by rw [he, sub_neg_eq_add, two_mul]⟩
    · rintro ⟨b, rfl⟩
      refine ⟨b, ?_⟩
      intro i
      by_cases hi : i.val % 2 = 0 <;> simp [c6ParityAct, hi, two_mul]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

end

end Hilbert12.Smoothing

end
