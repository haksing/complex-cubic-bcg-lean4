module

public import Hilbert12.CoreSpec
public import Hilbert12.CoreConvSupport
public import Mathlib

@[expose] public section

namespace Hilbert12

theorem conv_at_min_of_scaledTrace {K G : Type} [Field K] {V : ValuationSubring K}
    [AddCommGroup G] [Fintype G] {q h : ℕ} (D : ScaledTraceData K V G q)
    (g₀ x₀ : G) (P : ZMod q → Prop) (hh : 1 ≤ h) (hg : HasCyclicQPrimary G q h)
    (hx : q • x₀ = 0) (hP : ∀ t, P t ↔
      (⟨D.ω * D.G_circ (cosetMap g₀ x₀ t, 0),
        D.G_circ_bound (cosetMap g₀ x₀ t, 0)⟩ : V) ∉ IsLocalRing.maximalIdeal V) :
    MinConvWitness q P := by
  have hd : D.Conclusion := D.scaled_trace_convolution
  exact ⟨h, IsLocalRing.ResidueField V, inferInstance, D.char_res,
    G, inferInstance, inferInstance, D.f, g₀, x₀, hh, hg, hd.2.1, hx,
    fun t ↦ (hd.2.2 _).trans (hP t).symm⟩

private theorem min_count {q : ℕ} [Fact q.Prime] (_hq : q ≠ 2)
    (P : ZMod q → Prop) [DecidablePred P] (hp : P 0) (hw : MinConvWitness q P) :
    (q + 1) / 2 ≤ (Finset.univ.filter P).card := by
  classical
  obtain ⟨h, κ, _, _, G, _, _, f, g, x, hh, hg, hf, hx, hm⟩ := hw
  have h0 := (hm 0).mpr hp
  by_cases he : x = 0
  · have hall (t : ZMod q) : P t := by
      apply (hm t).mp
      simpa only [cosetMap, he, smul_zero, add_zero] using h0
    have heq : Finset.univ.filter P = Finset.univ :=
      Finset.filter_true_of_mem (fun t _ ↦ hall t)
    rw [heq, Finset.card_univ, ZMod.card]
    omega
  have hs : CosetSupport q f g x := by
    apply primary_support (h := h) <;> assumption
  refine (hs.2 ⟨0, h0⟩).trans (Finset.card_le_card ?_)
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, (hm t).mp (Finset.mem_filter.mp ht).2⟩

section Ordered

variable {Γ Idx : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

omit [IsOrderedAddMonoid Γ] in
private theorem abs_maximizer (B : Idx → Γ) (hf : (Set.range B).Finite) (i : Idx) :
    ∃ j, ∀ c, |B c| ≤ |B j| := by
  have hm (c : Idx) : B c ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨c, rfl⟩
  obtain ⟨b, hb, hmax⟩ :=
    Finset.exists_max_image hf.toFinset (fun y : Γ ↦ |y|) ⟨B i, hm i⟩
  obtain ⟨j, rfl⟩ := hf.mem_toFinset.mp hb
  exact ⟨j, fun c ↦ hmax _ (hm c)⟩

theorem extremal_descent_eq_zero {q : ℕ} (E : ExtremalDescentData Γ Idx q) :
    ∀ c, E.B c = 0 := by
  let : Fact q.Prime := E.q_prime
  intro i
  obtain ⟨j, hb⟩ := abs_maximizer E.B E.B_finite i
  by_contra hi
  let D := |E.B j|
  have hd : 0 < D := (abs_pos.mpr hi).trans_le (hb i)
  obtain ⟨c, hc⟩ : ∃ c, E.B c = -D := by
    rcases (abs_eq hd.le).mp (show |E.B j| = D from rfl) with hj | hj
    · exact ⟨E.rev j, (E.B_rev j).trans (congrArg Neg.neg hj)⟩
    · exact ⟨j, hj⟩
  obtain ⟨k, hk⟩ := E.q_prime.out.odd_of_ne_two E.q_ne_two
  have htwo := E.q_prime.out.two_le
  have count (b : Idx) (h : E.B b = -D) :
      k + 1 ≤ (Finset.univ.filter fun t ↦ E.B (E.shift b t) = -D).card := by
    rw [show k + 1 = (q + 1) / 2 by omega]
    exact min_count E.q_ne_two _ (by rw [E.shift_zero, h]) (E.conv_at_min D hd hb b h)
  -- Select exactly k + 1 minima. Their complement has cardinality k.
  obtain ⟨S, hs, hcard⟩ := Finset.exists_subset_card_eq (count c hc)
  have hrest : (Sᶜ).card = k := by
    rw [Finset.card_compl, ZMod.card, hcard]
    omega
  let F := fun t ↦ E.B (E.shift c t)
  have hlo (t) (ht : t ∈ S) : F t = -D := (Finset.mem_filter.mp (hs ht)).2
  have hsum : (∑ t ∈ S, F t) + (∑ _t ∈ Sᶜ, D) = -D := by
    rw [Finset.sum_congr rfl hlo, Finset.sum_const, Finset.sum_const, hcard, hrest,
      add_nsmul, one_nsmul, smul_neg]
    abel
  have hup (t) : F t ≤ D := (abs_le.mp (hb (E.shift c t))).2
  -- Refinement forces every summand in the complement to attain D.
  have hhi (t) (ht : t ∈ Sᶜ) : F t = D := by
    by_contra hn
    have hlt : (∑ u ∈ Sᶜ, F u) < ∑ _u ∈ Sᶜ, D :=
      Finset.sum_lt_sum (fun u _ ↦ hup u) ⟨t, ht, (hup t).lt_of_ne hn⟩
    apply (abs_le.mp (hb (E.ref c))).1.not_gt
    calc
      E.B (E.ref c) = ∑ u, F u := (E.B_ref c).symm
      _ = (∑ u ∈ S, F u) + ∑ u ∈ Sᶜ, F u := (Finset.sum_add_sum_compl S F).symm
      _ < (∑ u ∈ S, F u) + ∑ _u ∈ Sᶜ, D := add_lt_add_of_le_of_lt le_rfl hlt
      _ = -D := hsum
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Sᶜ).card by omega)
  have hc' : E.B (E.rev (E.shift c x)) = -D := by
    rw [E.B_rev, show E.B (E.shift c x) = D from hhi x hx]
  -- Translation embeds the new minimum support into the old complement.
  have hbad : k + 1 ≤ (Sᶜ).card := by
    refine (count _ hc').trans (Finset.card_le_card_of_injOn (fun t ↦ x + t) ?_ ?_)
    · intro t ht
      have he := (Finset.mem_filter.mp ht).2
      rw [E.shift_rev, E.B_rev, E.shift_add, neg_inj] at he
      apply Finset.mem_compl.mpr
      intro hm
      exact ((neg_lt_zero.mpr hd).trans hd).ne ((hlo _ hm).symm.trans he)
    · intro a _ b _ hab
      exact add_left_cancel hab
  omega

theorem dyadic_invariance_eightfold {TIdx D8 : Type*} [Fintype D8]
    (h8 : Fintype.card D8 = 8) (W : TIdx → Γ) (step : TIdx → TIdx)
    (trans : TIdx → D8 → TIdx) (B : TIdx → D8 → Γ) (hz : ∀ t η, B t η = 0)
    (hd : ∀ t η, W (trans t η) - W t = B t η)
    (hs : ∀ t, ∑ η : D8, W (trans t η) = W (step t))
    (hf : (Set.range W).Finite) : ∀ t, W t = 0 := by
  intro i
  obtain ⟨j, hj⟩ := abs_maximizer W hf i
  have he (η) : W (trans j η) = W j := sub_eq_zero.mp ((hd j η).trans (hz j η))
  have hm := hs j
  rw [Finset.sum_congr rfl (fun η _ ↦ he η), Finset.sum_const, Finset.card_univ, h8] at hm
  have hb := hj (step j)
  rw [← hm, abs_nsmul] at hb
  by_contra hi
  have hp := (abs_pos.mpr hi).trans_le (hj i)
  have hlt := nsmul_lt_nsmul_left hp (show 1 < 8 by decide)
  rw [one_nsmul] at hlt
  exact hlt.not_ge hb

theorem remove_k2_and_two (k₂ : ℕ) (hk : 1 ≤ k₂) (W_orig W_dyadic v_one : Γ)
    (he : k₂ • W_orig = W_dyadic) (hz : W_dyadic = 0)
    (hv : (2 : ℕ) • v_one = W_orig) : W_orig = 0 ∧ v_one = 0 := by
  have cancel (n : ℕ) (hn : n ≠ 0) (x : Γ) (hx : n • x = 0) : x = 0 := by
    have hmono : StrictMono (fun y : Γ ↦ n • y) := nsmul_right_strictMono hn
    exact hmono.injective (hx.trans (smul_zero n).symm)
  have hw := cancel k₂ (by omega) W_orig (he.trans hz)
  exact ⟨hw, cancel 2 (by decide) v_one (hv.trans hw)⟩

end Ordered

theorem spec_VIII_B1 : Spec_VIII_B1_ExtremalDescent := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ Idx _ _ _ q E
    exact extremal_descent_eq_zero E
  · intro K _ V G _ _ q h D g x P hh hg hx hP
    exact conv_at_min_of_scaledTrace D g x P hh hg hx hP
  · let E : ExtremalDescentData ℤ (ZMod 3) 3 :=
      { q_prime := inferInstance
        q_ne_two := by decide
        B := fun _ ↦ 0
        B_finite := Set.finite_range _
        rev := id
        B_rev := by simp
        shift := fun c t ↦ c + t
        shift_zero := add_zero
        shift_add := add_assoc
        shift_rev := fun _ _ ↦ rfl
        ref := id
        B_ref := by simp
        conv_at_min := by
          intro D hd _ c hc
          exact ((neg_lt_zero.mpr hd).ne hc.symm).elim }
    exact ⟨E, fun _ _ ↦ rfl, extremal_descent_eq_zero E⟩

theorem splitting12_unit_ne_one {q : ℕ} [Fact q.Prime] {F₂ : Type*} [Field F₂]
    [Algebra (ZMod q) F₂] (hr : Module.finrank (ZMod q) F₂ = 2)
    (u₁ : (ZMod q)ˣ) (u₂ : F₂ˣ) (k₂ d : ℕ) (hd : d ∣ q - 1)
    (hg : Algebra.adjoin (ZMod q)
      {((u₁ : ZMod q) ^ (2 * k₂), (u₂ : F₂) ^ (2 * k₂))} = ⊤) :
    u₂ ^ (d * k₂) ≠ 1 ∧ u₂ ^ d ≠ 1 := by
  let : Module.Finite (ZMod q) F₂ := Module.finite_of_finrank_pos (by omega)
  let : Finite F₂ := Module.finite_of_finite (ZMod q) (M := F₂)
  let φ := FiniteField.frobeniusAlgHom (ZMod q) F₂
  let π₂ := AlgHom.snd (ZMod q) (ZMod q) F₂
  have hn : u₂ ^ (d * k₂) ≠ 1 := by
    intro hu
    have hv : (u₂ : F₂) ^ (d * k₂) = 1 :=
      congrArg (fun u : F₂ˣ ↦ (u : F₂)) hu
    have hp : ((u₂ : F₂) ^ k₂) ^ (q - 1) = 1 := by
      obtain ⟨m, hm⟩ := hd
      rw [hm, pow_mul _ d m, ← pow_mul (u₂ : F₂) k₂ d, Nat.mul_comm k₂ d, hv, one_pow]
    have hq : Fintype.card (ZMod q) = q - 1 + 1 := by
      rw [ZMod.card, Nat.sub_add_cancel (Fact.out : q.Prime).one_le]
    have hfix : φ ((u₂ : F₂) ^ k₂) = (u₂ : F₂) ^ k₂ := by
      change ((u₂ : F₂) ^ k₂) ^ Fintype.card (ZMod q) = _
      rw [hq, pow_succ, hp, one_mul]
    -- The generating element determines every algebra homomorphism.
    have hcomp : φ.comp π₂ = π₂ := by
      apply AlgHom.ext_of_adjoin_eq_top hg
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change φ ((u₂ : F₂) ^ (2 * k₂)) = (u₂ : F₂) ^ (2 * k₂)
      rw [Nat.mul_comm 2 k₂, pow_mul, map_pow, hfix]
    have he : φ = 1 := by
      apply DFunLike.ext
      intro y
      exact DFunLike.congr_fun hcomp (0, y)
    have ho : orderOf φ = 2 :=
      (FiniteField.orderOf_frobeniusAlgHom (ZMod q) F₂).trans hr
    rw [he, orderOf_one] at ho
    omega
  refine ⟨hn, fun h ↦ hn ?_⟩
  rw [pow_mul, h, one_pow]

private theorem splitting_pair {F : Type*} [Field F] [Algebra (ZMod 3) F]
    (a : F) (ha : a ^ 2 = -1) (ht : Algebra.adjoin (ZMod 3) {a} = ⊤) :
    1 + a ≠ 0 ∧ Algebra.adjoin (ZMod 3) {((1 : ZMod 3), (1 + a) ^ 2)} = ⊤ := by
  have h11 : (1 : F) + 1 = -1 := by
    simpa only [map_add, map_one, map_neg] using
      congrArg (algebraMap (ZMod 3) F) (show (1 : ZMod 3) + 1 = -1 by decide)
  have hs : (1 + a) ^ 2 = -a := by
    calc
      _ = (1 + 1) * a + (a ^ 2 + 1) := by ring
      _ = -a := by rw [h11, ha, neg_add_cancel, add_zero, neg_one_mul]
  constructor
  · intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hs
    rw [neg_eq_zero.mp hs.symm, add_zero] at hz
    exact one_ne_zero hz
  rw [hs]
  let S := Algebra.adjoin (ZMod 3) {((1 : ZMod 3), -a)}
  have hg : ((1 : ZMod 3), -a) ∈ S :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  -- The square of the generator minus one isolates the second factor.
  have he : ((0 : ZMod 3), (1 : F)) ∈ S := by
    have h := sub_mem (mul_mem hg hg) S.one_mem
    change ((1 : ZMod 3) * 1 - 1, (-a) * (-a) - 1) ∈ S at h
    rw [one_mul, sub_self, neg_mul_neg, ← sq, ha, ← h11, add_sub_cancel_right] at h
    exact h
  have hp : S.map (AlgHom.snd (ZMod 3) (ZMod 3) F) = ⊤ := by
    apply top_unique
    rw [← ht]
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    exact Subalgebra.mem_map.mpr ⟨-((1 : ZMod 3), -a), neg_mem hg, neg_neg a⟩
  apply Algebra.eq_top_iff.mpr
  rintro ⟨x, y⟩
  obtain ⟨z, hz, hy⟩ := Subalgebra.mem_map.mp
    (Algebra.eq_top_iff.mp hp (y - algebraMap (ZMod 3) F x))
  change z.2 = y - algebraMap (ZMod 3) F x at hy
  have h := add_mem (S.algebraMap_mem x) (mul_mem he hz)
  change (x + 0 * z.1, algebraMap (ZMod 3) F x + 1 * z.2) ∈ S at h
  rw [zero_mul, add_zero, one_mul, hy, add_sub_cancel] at h
  exact h

theorem splitting12_example : Splitting12Example := by
  have hd : splittingPolynomial.natDegree = 2 := by
    unfold splittingPolynomial
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    simp
  have hi : Irreducible splittingPolynomial := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hd]
      decide
    · intro x
      rw [Polynomial.IsRoot, splittingPolynomial, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      fin_cases x <;> decide
  let : Fact (Irreducible splittingPolynomial) := ⟨hi⟩
  have hr : Module.finrank (ZMod 3) (AdjoinRoot splittingPolynomial) = 2 :=
    (AdjoinRoot.powerBasis hi.ne_zero).finrank.trans hd
  let a := AdjoinRoot.root splittingPolynomial
  have ha : a ^ 2 = -1 := by
    have hx : Polynomial.aeval a splittingPolynomial = 0 :=
      (AdjoinRoot.aeval_eq (f := splittingPolynomial) splittingPolynomial).trans
        AdjoinRoot.mk_self
    change Polynomial.aeval a (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) = 0 at hx
    rw [map_add, map_pow, Polynomial.aeval_X, map_one] at hx
    exact eq_neg_of_add_eq_zero_left hx
  obtain ⟨hn, hg⟩ := splitting_pair a ha AdjoinRoot.adjoinRoot_eq_top
  let u := Units.mk0 (1 + a) hn
  refine ⟨hi, hr, u, rfl, hg, ?_⟩
  apply splitting12_unit_ne_one hr (1 : (ZMod 3)ˣ) u 1 1 (one_dvd _)
  rw [Units.val_one, one_pow, Nat.mul_one]
  exact hg

theorem spec_VIII_B2 : Spec_VIII_B2_DyadicToQAndRemoveK2 := by
  refine ⟨?_, ?_, ?_, ?_, splitting12_example⟩
  · intro Γ TIdx D8 _ _ _ _ h8
    exact dyadic_invariance_eightfold h8
  · intro Γ _ _ _ k hk
    exact remove_k2_and_two k hk
  · intro q _ F₂ _ _ hr
    exact splitting12_unit_ne_one hr
  · refine ⟨fun _ ↦ 0, 2, 0, 0, Fintype.card_fin _, Set.finite_range _, ?_, ?_,
      fun _ ↦ rfl, by decide, smul_zero _, smul_zero _, rfl, rfl⟩
    · intro t η
      exact sub_self _
    · simp

private theorem cycle_ratio {q : ℕ} [Fact q.Prime] {κ : Type*} [Field κ] [CharP κ q]
    (u : ZMod q → κ) (a : κ) (hu : u 0 ≠ 0)
    (hs : ∀ i, u i = a * u (i + 1)) : a = 1 ∧ ∀ i, u i = u 0 := by
  have hn (n : ℕ) : u 0 = a ^ n * u (n : ZMod q) := by
    induction n with
    | zero => rw [Nat.cast_zero, pow_zero, one_mul]
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ, mul_assoc, ← hs]
      exact ih
  have ha : a = 1 := by
    have hh := hn q
    rw [ZMod.natCast_self] at hh
    apply (frobenius κ q).injective
    rw [map_one, frobenius_def]
    apply mul_right_cancel₀ hu
    rw [one_mul]
    exact hh.symm
  refine ⟨ha, fun i ↦ ?_⟩
  have hi := hn i.val
  rw [ha, one_pow, one_mul, ZMod.natCast_zmod_val] at hi
  exact hi.symm

theorem cyclic_second_diff_eq_one {q : ℕ} [Fact q.Prime] {κ : Type*}
    [Field κ] [CharP κ q] (z : ZMod q → κ) (C : κ)
    (hz : ∀ i, z i ≠ 0) (h0 : z 0 = 1)
    (he : ∀ i, z i ^ 2 = C * z (i + 1) * z (i - 1)) :
    C = 1 ∧ ∀ i, z i = 1 := by
  let w := fun i ↦ z i / z (i - 1)
  have hw : w 0 ≠ 0 := div_ne_zero (hz _) (hz _)
  have hs (i) : w i = C * w (i + 1) := by
    dsimp only [w]
    rw [add_sub_cancel_right, ← mul_div_assoc, div_eq_div_iff (hz _) (hz _), ← sq]
    exact he i
  obtain ⟨hc, hconst⟩ := cycle_ratio w C hw hs
  have ht (i) : z i = (w 0)⁻¹ * z (i + 1) := by
    rw [← hconst (i + 1)]
    dsimp only [w]
    rw [add_sub_cancel_right, inv_div, div_mul_cancel₀ _ (hz _)]
  have h := (cycle_ratio z (w 0)⁻¹ (hz 0) ht).2
  exact ⟨hc, fun i ↦ (h i).trans h0⟩

theorem local_translation_of_typeII {K G : Type*} [Field K] {V : ValuationSubring K}
    [AddCommGroup G] [Fintype G] {q h : ℕ} (T : TypeIITraceBundle K V G q h) :
    ∀ i : ZMod q, (⟨T.r i - 1, sub_mem (T.r_mem i) V.one_mem⟩ : V) ∈
      IsLocalRing.maximalIdeal V := by
  let : Fact q.Prime := T.q_prime
  let : CharP (IsLocalRing.ResidueField V) q := T.D_fwd.char_res
  have hcos (i : ZMod q) : T.D_fwd.f (cosetMap T.g₀ T.x₀ i) = T.D_fwd.f T.g₀ := by
    have hq := T.q_ne_two
    have hh := T.h_pos
    have hg := T.hg
    have hn := T.fwd_ne_zero
    have hf := T.D_fwd.scaled_trace_convolution.2.1
    have hi : addConv (fun x ↦ (T.D_fwd.f x)⁻¹) (fun x ↦ (T.D_fwd.f x)⁻¹) = 0 := by
      rw [← funext T.inv_eq]
      exact T.D_inv.scaled_trace_convolution.2.1
    have hx : q • (i.val • T.x₀) = 0 := by
      rw [smul_comm, T.hx₀, smul_zero]
    unfold cosetMap
    apply reciprocal_constancy (q := q) (h := h) <;> assumption
  let z := fun i ↦ IsLocalRing.residue V ⟨T.r i, T.r_mem i⟩
  have h0 : z 0 = 1 := by
    have hr : (⟨T.r 0, T.r_mem 0⟩ : V) = 1 := Subtype.ext T.r_zero
    exact (congrArg (IsLocalRing.residue V) hr).trans (map_one (IsLocalRing.residue V))
  have he (i) : T.D_fwd.f T.g₀ =
      T.c₀ * z i ^ 2 * (z (i + 1) * z (i - 1))⁻¹ :=
    (hcos i).symm.trans (T.coset_ratio i)
  have hz (i) : z i ≠ 0 := by
    intro hi
    apply T.fwd_ne_zero T.g₀
    rw [he i, hi, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
  have hs (i) : z i ^ 2 = T.D_fwd.f T.g₀ / T.c₀ * z (i + 1) * z (i - 1) := by
    have hi := he i
    rw [← div_eq_mul_inv, eq_div_iff (mul_ne_zero (hz _) (hz _))] at hi
    rw [mul_assoc, div_mul_eq_mul_div, eq_div_iff T.c₀_ne_zero, mul_comm (z i ^ 2)]
    exact hi.symm
  have hall := (cyclic_second_diff_eq_one z _ hz h0 hs).2
  intro i
  change (⟨T.r i, T.r_mem i⟩ : V) - 1 ∈ IsLocalRing.maximalIdeal V
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  exact hall i

theorem local_translation_mul_qRoot {K : Type*} [Field K] (V : ValuationSubring K)
    {q : ℕ} [Fact q.Prime] [CharP (IsLocalRing.ResidueField V) q] (ζ r : K)
    (hζ : ζ ∈ V) (hr : r ∈ V) (m : ℕ) (hroot : ζ ^ (q ^ m) = 1)
    (hlt : (⟨r - 1, sub_mem hr V.one_mem⟩ : V) ∈ IsLocalRing.maximalIdeal V) :
    (⟨ζ * r - 1, sub_mem (mul_mem hζ hr) V.one_mem⟩ : V) ∈
      IsLocalRing.maximalIdeal V := by
  let a : V := ⟨ζ, hζ⟩
  let b : V := ⟨r, hr⟩
  have hp : a ^ (q ^ m) = 1 := Subtype.ext hroot
  have ha : IsLocalRing.residue V a = 1 := by
    apply (iterateFrobenius (IsLocalRing.ResidueField V) q m).injective
    rw [map_one, iterateFrobenius_def, ← map_pow, hp, map_one]
  change b - 1 ∈ IsLocalRing.maximalIdeal V at hlt
  change a * b - 1 ∈ IsLocalRing.maximalIdeal V
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero] at hlt ⊢
  rw [map_mul, ha, hlt, one_mul]

theorem spec_VIII_B3 : Spec_VIII_B3_LocalTranslation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q _ κ _ _ z C
    exact cyclic_second_diff_eq_one z C
  · intro K _ V G _ _ q h T
    exact local_translation_of_typeII T
  · intro K _ V q _ _ ζ r hζ hr m hroot hlt
    exact local_translation_mul_qRoot V ζ r hζ hr m hroot hlt
  · obtain ⟨V, D, ha, _, _, _, hf, _⟩ := spec_VIII_A3.2
    let T : TypeIITraceBundle ℚ V (ZMod 3) 3 1 :=
      { q_prime := inferInstance
        q_ne_two := by decide
        h_pos := le_rfl
        hg := spec_VIII_A2.2.2.1
        D_fwd := D
        D_inv := D
        fwd_ne_zero := by
          intro x
          rw [hf]
          exact one_ne_zero
        inv_eq := by
          intro x
          rw [hf, inv_one]
        g₀ := 0
        x₀ := 1
        hx₀ := by decide
        r := fun _ ↦ 1
        r_zero := rfl
        r_mem := fun _ ↦ V.one_mem
        r_inv_mem := by
          intro i
          rw [inv_one]
          exact V.one_mem
        c₀ := 1
        c₀_ne_zero := one_ne_zero
        coset_ratio := by
          intro i
          change D.f (cosetMap 0 1 i) = 1 * (IsLocalRing.residue V 1) ^ 2 *
            (IsLocalRing.residue V 1 * IsLocalRing.residue V 1)⁻¹
          simp [hf] }
    exact ⟨V, D, T, ha, hf, rfl, rfl, rfl, fun _ ↦ rfl, rfl,
      local_translation_of_typeII T⟩

end Hilbert12

end
