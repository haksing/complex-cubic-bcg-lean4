module

public import Hilbert12.CoreSpec
public import Mathlib

@[expose] public section

namespace Hilbert12

open Polynomial

section Splitting

variable {G : Type*} [AddCommGroup G] [Fintype G] {q h : ℕ}

theorem cyclic_primary_decomp (hg : HasCyclicQPrimary G q h) : PrimarySplit G q h := by
  obtain ⟨m, hm, hc, g, hg⟩ := hg
  let S := AddSubgroup.zmultiples g
  let H := torsionPart G m
  have hs : Nat.card S = q ^ h := by
    unfold S
    rw [Nat.card_zmultiples, hg]
  have hp : 0 < q ^ h := by
    rw [← hs]
    exact Nat.card_pos
  have hi : S.index = m := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [← hs, S.index_mul_card, Nat.card_eq_fintype_card, hs, hm]
  have hmS (x : G) : m • x ∈ S := hi ▸ S.nsmul_index_mem x
  let j : H × S →+ G :=
    { toFun := fun p ↦ (p.1 : G) + (p.2 : G)
      map_zero' := zero_add _
      map_add' := fun p r ↦ add_add_add_comm (p.1 : G) r.1 p.2 r.2 }
  have inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro p h0
    change (p.1 : G) + (p.2 : G) = 0 at h0
    have hv : q ^ h • (p.2 : G) = 0 := by
      rw [← hs]
      exact congrArg S.subtype (card_nsmul_eq_zero' (x := p.2))
    have hu : (p.1 : G) = 0 := by
      apply (nsmul_eq_zero_iff_of_coprime (hc.pow_right h)).mp
      refine ⟨p.1.property, ?_⟩
      have he := congrArg (fun a : G ↦ q ^ h • a) h0
      simpa only [smul_add, hv, add_zero, smul_zero] using he
    rw [hu, zero_add] at h0
    exact Prod.ext (Subtype.ext hu) (Subtype.ext h0)
  have sur : Function.Surjective j := by
    intro x
    have hx : q ^ h • x ∈ H := by
      change m • (q ^ h • x) = 0
      rw [← mul_smul, ← hm, card_nsmul_eq_zero]
    refine ⟨(⟨_, H.zsmul_mem hx (m.gcdB (q ^ h))⟩,
      ⟨_, S.zsmul_mem (hmS x) (m.gcdA (q ^ h))⟩), ?_⟩
    change m.gcdB (q ^ h) • (q ^ h • x) + m.gcdA (q ^ h) • (m • x) = x
    have hb := Nat.gcd_eq_gcd_ab m (q ^ h)
    rw [(hc.pow_right h).gcd_eq_one, Nat.cast_one] at hb
    have hbx : (1 : ℤ) • x =
        ((m : ℤ) * m.gcdA (q ^ h) + ((q ^ h : ℕ) : ℤ) * m.gcdB (q ^ h)) • x :=
      congrArg (fun i : ℤ ↦ i • x) hb
    rw [one_smul, add_smul, mul_comm (m : ℤ), mul_comm ((q ^ h : ℕ) : ℤ),
      mul_smul, mul_smul] at hbx
    rw [add_comm]
    simpa only [natCast_zsmul] using hbx.symm
  let e : G ≃+ H × S := (AddEquiv.ofBijective j ⟨inj, sur⟩).symm
  have hH : Nat.card H = m := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [← hs, ← Nat.card_prod, ← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      hm, hs]
  let s : S := ⟨g, AddSubgroup.mem_zmultiples g⟩
  have gen (y : S) : y ∈ AddSubgroup.zmultiples s := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp y.property
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, Subtype.ext hk⟩
  let z : ZMod (q ^ h) ≃+ S := zmodAddEquivOfGenerator gen hs
  exact ⟨m, hc, hH, ⟨e.trans ((AddEquiv.refl H).prodCongr z.symm)⟩⟩

end Splitting

section Reduction

variable {H κ : Type*} [AddCommGroup H] [Fintype H] [Field κ]

/-- A translate of the convolution matrix has constant diagonal. -/
theorem addConv_sq_zero_of_card_ne_zero (hc : (Fintype.card H : κ) ≠ 0)
    {f : H → κ} (hf : addConv f f = 0) : f = 0 := by
  classical
  funext x
  let M : Matrix H H κ := Matrix.of fun i j ↦ f (x + i - j)
  have hn : IsNilpotent M := by
    refine ⟨2, ?_⟩
    rw [sq]
    ext i j
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ (congrFun hf (x + i + x - j))
    unfold addConv
    let e : H ≃ H := ⟨(x + i - ·), (x + i - ·), sub_sub_cancel _, sub_sub_cancel _⟩
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    change f (x + i - k) * f (x + k - j) =
      f (x + i - k) * f (x + i + x - j - (x + i - k))
    rw [show x + i + x - j - (x + i - k) = x + k - j by abel]
  have ht : M.trace = 0 :=
    isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hn)
  change (∑ i : H, f (x + i - i)) = 0 at ht
  simp only [add_sub_cancel_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left hc

theorem conv_linear_dvd (hc : (Fintype.card H : κ) ≠ 0) (P : H → κ[X])
    (hs : ∀ u, X - 1 ∣ addConv P P u) (u : H) : X - 1 ∣ P u := by
  have he : addConv (fun i ↦ (P i).eval 1) (fun i ↦ (P i).eval 1) = 0 := by
    funext v
    have hv : X - C (1 : κ) ∣ addConv P P v := by
      rw [map_one]
      exact hs v
    have hz := dvd_iff_isRoot.mp hv
    simpa only [IsRoot, addConv, eval_finsetSum, eval_mul, Pi.zero_apply] using hz
  rw [← C_1, dvd_iff_isRoot]
  exact congrFun (addConv_sq_zero_of_card_ne_zero hc he) u

theorem conv_power_dvd (hc : (Fintype.card H : κ) ≠ 0) (d : ℕ)
    (P : H → κ[X]) (hs : ∀ u, (X - 1) ^ (2 * d + 1) ∣ addConv P P u) :
    ∀ u, (X - 1) ^ (d + 1) ∣ P u := by
  induction d generalizing P with
  | zero =>
    rw [Nat.zero_add, pow_one]
    exact conv_linear_dvd hc P (by simpa using hs)
  | succ d ih =>
    have hlow (u : H) : (X - 1) ^ (2 * d + 1) ∣ addConv P P u :=
      dvd_trans (pow_dvd_pow _ (by omega : 2 * d + 1 ≤ 2 * (d + 1) + 1)) (hs u)
    have hd (u : H) : ∃ r, P u = (X - 1) ^ (d + 1) * r := ih P hlow u
    choose R hR using hd
    have hnext (u : H) : X - 1 ∣ addConv R R u := by
      have ht := hs u
      rw [show 2 * (d + 1) + 1 = (d + 1) * 2 + 1 by omega, pow_succ, pow_mul] at ht
      have he : addConv P P u = ((X - 1) ^ (d + 1)) ^ 2 * addConv R R u := by
        unfold addConv
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hR i, hR (u - i)]
        ring
      rw [he] at ht
      have hn : (X : κ[X]) - 1 ≠ 0 := by
        simpa only [C_1] using X_sub_C_ne_zero (1 : κ)
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 (pow_ne_zero (d + 1) hn))).mp ht
    intro u
    rw [hR u, pow_succ]
    exact mul_dvd_mul (dvd_refl _) (conv_linear_dvd hc R hnext u)

end Reduction

section Cyclic

variable {κ H R : Type*} [Field κ] [AddCommGroup H] [Fintype H] [CommRing R]
variable {N : ℕ} [NeZero N]

noncomputable def fiberPoly (a : ZMod N → κ) : κ[X] :=
  ∑ t : ZMod N, C (a t) * X ^ t.val

theorem fiberPoly_coeff (a : ZMod N → κ) (t : ZMod N) :
    (fiberPoly a).coeff t.val = a t := by
  rw [fiberPoly, finsetSum_coeff, Finset.sum_eq_single t]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro s _ h
    rw [coeff_C_mul_X_pow, ite_eq_right (fun he ↦ h ((ZMod.val_injective N he).symm))]
  · exact fun h ↦ (h (Finset.mem_univ t)).elim

theorem fiberPoly_zero {a : ZMod N → κ} (ha : (X - 1) ^ N ∣ fiberPoly a) :
    a = 0 := by
  have hdeg : (fiberPoly a).natDegree ≤ N - 1 := by
    unfold fiberPoly
    apply natDegree_sum_le_of_forall_le
    intro t _
    exact (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_X_pow]
      have := t.val_lt
      omega)
  have hz : fiberPoly a = 0 := by
    by_contra h
    have hb := natDegree_le_of_dvd ha h
    have hd : ((X : κ[X]) - 1).natDegree = 1 := by
      simpa only [C_1] using natDegree_X_sub_C (1 : κ)
    rw [natDegree_pow, hd, mul_one] at hb
    have := NeZero.ne N
    omega
  funext t
  rw [← fiberPoly_coeff a t, hz, coeff_zero, Pi.zero_apply]

theorem cyclic_weight_add {r : R} (hr : r ^ N = 1) (s t : ZMod N) :
    r ^ (s + t).val = r ^ s.val * r ^ t.val := by
  rw [ZMod.val_add, ← pow_add]
  generalize s.val + t.val = k
  calc
    _ = r ^ (k % N + N * (k / N)) := by rw [pow_add, pow_mul, hr, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem fiberPoly_mul (φ : κ[X] →+* R) (hr : φ X ^ N = 1) (a b : ZMod N → κ) :
    φ (fiberPoly (addConv a b)) = φ (fiberPoly a) * φ (fiberPoly b) := by
  simp only [fiberPoly, addConv, map_sum, map_mul, map_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  let e : ZMod N ≃ ZMod N :=
    ⟨(· - i), (· + i), fun t ↦ sub_add_cancel t i, fun t ↦ add_sub_cancel_right t i⟩
  refine Fintype.sum_equiv e _ _ fun t ↦ ?_
  have ht := cyclic_weight_add hr i (t - i)
  rw [add_sub_cancel] at ht
  change φ (C (a i)) * φ (C (b (t - i))) * φ X ^ t.val =
    φ (C (a i)) * φ X ^ i.val * (φ (C (b (t - i))) * φ X ^ (t - i).val)
  rw [ht]
  ring

theorem fiberPoly_conv (φ : κ[X] →+* R) (hr : φ X ^ N = 1)
    {F : H × ZMod N → κ} (hf : addConv F F = 0) (u : H) :
    φ (addConv (fun i ↦ fiberPoly (fun t ↦ F (i, t)))
      (fun i ↦ fiberPoly (fun t ↦ F (i, t))) u) = 0 := by
  let a (i : H) (t : ZMod N) := F (i, t)
  have hu (t : ZMod N) : ∑ i : H, addConv (a i) (a (u - i)) t = 0 := by
    have he := congrFun hf (u, t)
    rw [addConv, Fintype.sum_prod_type] at he
    exact he
  change φ (∑ i : H, fiberPoly (a i) * fiberPoly (a (u - i))) = 0
  simp only [map_sum, map_mul]
  simp_rw [← fiberPoly_mul φ hr]
  simp only [fiberPoly, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [← map_sum, ← Finset.sum_mul, ← map_sum, hu, map_zero, zero_mul, map_zero]

theorem fiberPoly_diff (φ : κ[X] →+* R) (hr : φ X ^ N = 1)
    (a : ZMod N → κ) (y : ZMod N) :
    φ (fiberPoly (fwdDiff y a)) = (φ X ^ (-y).val - 1) * φ (fiberPoly a) := by
  simp only [fiberPoly, fwdDiff, map_sum, map_mul, map_pow, map_sub, sub_mul, one_mul,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  let e : ZMod N ≃ ZMod N :=
    ⟨(· + y), (· - y), fun t ↦ add_sub_cancel_right t y, fun t ↦ sub_add_cancel t y⟩
  refine Fintype.sum_equiv e _ _ fun t ↦ ?_
  have ht := cyclic_weight_add hr (-y) (t + y)
  rw [show -y + (t + y) = t by abel] at ht
  change φ (C (a (t + y))) * φ X ^ t.val =
    φ X ^ (-y).val * (φ (C (a (t + y))) * φ X ^ (t + y).val)
  rw [ht]
  ring

theorem fiberPoly_iter (φ : κ[X] →+* R) (hr : φ X ^ N = 1)
    (a : ZMod N → κ) (y : ZMod N) (n : ℕ) :
    φ (fiberPoly ((fwdDiff y)^[n] a)) =
      φ ((X ^ (-y).val - 1) ^ n * fiberPoly a) := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', fiberPoly_diff φ hr, ih, pow_succ', mul_assoc,
      map_mul φ (X ^ (-y).val - 1), map_sub, map_pow, map_one]

end Cyclic

section Interpolation

theorem prime_node_injective (κ : Type*) [Field κ] (q : ℕ) [NeZero q] [CharP κ q] :
    Function.Injective (fun t : ZMod q ↦ (t.val : κ)) := by
  intro s t h
  exact ZMod.val_injective q (CharP.natCast_injOn_Iio κ q s.val_lt t.val_lt h)

variable {κ : Type*} [Field κ] {q : ℕ} [Fact q.Prime] [CharP κ q]

theorem interpolate_differences {N : ℕ} [NeZero N] (a : ZMod N → κ) (b y : ZMod N)
    (hd : ∀ n : ℕ, (q - 1) / 2 < n → (fwdDiff y)^[n] a = 0) :
    ∃ P : κ[X], P.natDegree ≤ (q - 1) / 2 ∧
      ∀ t : ZMod q, P.eval (t.val : κ) = a (b + t.val • y) := by
  let r (t : ZMod q) := a (b + t.val • y)
  let v (t : ZMod q) := (t.val : κ)
  let P := Lagrange.interpolate Finset.univ v r
  have hi : Set.InjOn v (↑(Finset.univ : Finset (ZMod q))) :=
    (prime_node_injective κ q).injOn
  have he (t : ZMod q) : P.eval (t.val : κ) = a (b + t.val • y) :=
    Lagrange.eval_interpolate_at_node r hi (Finset.mem_univ t)
  refine ⟨P, ?_, he⟩
  by_contra! h
  have hp : P ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at h
    omega
  have hlt : P.natDegree < q := by
    apply (natDegree_lt_iff_degree_lt hp).mpr
    simpa only [Finset.card_univ, ZMod.card] using Lagrange.degree_interpolate_lt r hi
  have heq : (fwdDiff (1 : κ))^[P.natDegree] P.eval 0 =
      (fwdDiff y)^[P.natDegree] a b := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < q := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hlt
    have ek := he (k : ZMod q)
    rw [ZMod.val_natCast_of_lt hk'] at ek
    rw [zero_add, nsmul_eq_mul, mul_one, ek]
  rw [P.fwdDiff_iter_degree_eq_factorial, hd _ h] at heq
  have hfac : (P.natDegree.factorial : κ) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff κ q, (Fact.out : q.Prime).dvd_factorial]
    exact hlt.not_ge
  change P.leadingCoeff * (P.natDegree.factorial : κ) = 0 at heq
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hfac heq

open Classical in
theorem support_of_interpolation {a : ZMod q → κ} {P : κ[X]}
    (hp : P.natDegree ≤ (q - 1) / 2) (he : ∀ t : ZMod q, P.eval (t.val : κ) = a t)
    (ha : ∃ t, a t ≠ 0) :
    (q + 1) / 2 ≤ (Finset.univ.filter fun t ↦ a t ≠ 0).card := by
  obtain ⟨t, ht⟩ := ha
  have hn : P ≠ 0 := by
    intro h
    rw [← he, h, eval_zero] at ht
    exact ht rfl
  let s := Finset.univ.filter fun i ↦ a i = 0
  have hb : s.card ≤ P.natDegree := by
    by_contra! h
    apply hn
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero s (prime_node_injective κ q).injOn
      ((natDegree_lt_iff_degree_lt hn).mp h)
    intro i hi
    exact (he i).trans (Finset.mem_filter.mp hi).2
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i ↦ a i = 0)
  rw [Finset.card_univ, ZMod.card] at hc
  change s.card + (Finset.univ.filter fun i ↦ a i ≠ 0).card = q at hc
  omega

theorem primary_fiber_diff {H : Type*} [AddCommGroup H] [Fintype H] {k : ℕ}
    (hc : Nat.Coprime (Fintype.card H) q) {F : H × ZMod (q ^ (k + 1)) → κ}
    (hf : addConv F F = 0) (i : H) (y : ZMod (q ^ (k + 1))) (hy : q • y = 0)
    (n : ℕ) (hn : (q - 1) / 2 < n) :
    (fwdDiff y)^[n] (fun t ↦ F (i, t)) = 0 := by
  let : CharP κ[X] q := (CharP.charP_iff_prime_eq_zero (Fact.out : q.Prime)).mpr (by
    rw [← map_natCast (C : κ →+* κ[X]), CharP.cast_eq_zero κ q, map_zero])
  let N := q ^ (k + 1)
  let T := (X : κ[X]) - 1
  let φ := AdjoinRoot.mk (T ^ N)
  have hr : φ X ^ N = 1 := by
    have he : φ (X ^ N - 1) = 0 := by
      have heq : T ^ N = X ^ N - 1 := by
        unfold T N
        rw [sub_pow_char_pow, one_pow]
      rw [← heq]
      exact AdjoinRoot.mk_self
    rwa [map_sub, map_pow, map_one, sub_eq_zero] at he
  have hc' : (Fintype.card H : κ) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff κ q]
    exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm
  let P (j : H) := fiberPoly fun t ↦ F (j, t)
  have hs (u : H) : T ^ N ∣ addConv P P u :=
    AdjoinRoot.mk_eq_zero.mp (fiberPoly_conv φ hr hf u)
  have hN : 0 < N := pow_pos (Fact.out : q.Prime).pos _
  let d := (N - 1) / 2
  have hp : T ^ (d + 1) ∣ P i := by
    refine conv_power_dvd hc' d P ?_ i
    intro u
    exact dvd_trans (pow_dvd_pow T (by unfold d; omega : 2 * d + 1 ≤ N)) (hs u)
  have hv : q ^ k ∣ (-y).val := by
    apply (mul_dvd_mul_iff_left (Fact.out : q.Prime).ne_zero).mp
    rw [← pow_succ', ← ZMod.natCast_eq_zero_iff, Nat.cast_mul,
      ZMod.natCast_zmod_val, ← nsmul_eq_mul, smul_neg, hy, neg_zero]
  have hstep : T ^ (q ^ k) ∣ X ^ (-y).val - 1 := by
    unfold T
    rw [sub_pow_char_pow, one_pow]
    obtain ⟨j, hj⟩ := hv
    rw [hj, pow_mul]
    exact sub_one_dvd_pow_sub_one _ _
  have hsum : N ≤ q ^ k * n + (d + 1) := by
    have hm := Nat.mul_le_mul_left (q ^ k) (show q ≤ 2 * n by omega)
    rw [← pow_succ, show q ^ k * (2 * n) = 2 * (q ^ k * n) by ring] at hm
    change N ≤ 2 * (q ^ k * n) at hm
    unfold d
    omega
  apply fiberPoly_zero
  apply AdjoinRoot.mk_eq_zero.mp
  rw [fiberPoly_iter φ hr]
  apply AdjoinRoot.mk_eq_zero.mpr
  apply dvd_trans (pow_dvd_pow T hsum)
  rw [pow_add, pow_mul]
  refine mul_dvd_mul ?_ hp
  obtain ⟨w, hw⟩ := hstep
  rw [hw, mul_pow]
  exact dvd_mul_right _ _

end Interpolation

section Support

variable {G κ : Type*} [AddCommGroup G] [Fintype G] [Field κ]
variable {q h : ℕ} [Fact q.Prime] [CharP κ q]

theorem primary_support (hh : 1 ≤ h) (hg : HasCyclicQPrimary G q h)
    {f : G → κ} (hf : addConv f f = 0) (g x : G) (hx : q • x = 0) :
    CosetSupport q f g x := by
  obtain _ | k := h
  · omega
  obtain ⟨m, hm, hc, ⟨e⟩⟩ := cyclic_primary_decomp hg
  let H := torsionPart G m
  let : Fintype H := Fintype.ofFinite H
  have hp : Nat.Coprime (Fintype.card H) q := by
    rw [← Nat.card_eq_fintype_card, hc]
    exact hm
  let F : H × ZMod (q ^ (k + 1)) → κ := fun p ↦ f (e.symm p)
  have hs : addConv F F = 0 := by
    funext p
    refine Eq.trans ?_ (congrFun hf (e.symm p))
    unfold addConv
    refine Fintype.sum_equiv e.symm.toEquiv _ _ fun i ↦ ?_
    exact congrArg (fun y ↦ f (e.symm i) * f y) (map_sub e.symm p i)
  have hx' : q • e x = 0 := by rw [← map_nsmul, hx, map_zero]
  have h0 : (e x).1 = 0 :=
    (nsmul_eq_zero_iff_of_coprime hp).mp ⟨card_nsmul_eq_zero, congrArg Prod.fst hx'⟩
  have hy : q • (e x).2 = 0 := congrArg Prod.snd hx'
  obtain ⟨P, hd, he⟩ := interpolate_differences (q := q)
    (fun t ↦ F ((e g).1, t)) (e g).2 (e x).2
    (primary_fiber_diff hp hs (e g).1 (e x).2 hy)
  have hv (t : ZMod q) : P.eval (t.val : κ) = f (cosetMap g x t) := by
    rw [he]
    unfold F
    apply congrArg f
    rw [AddEquiv.symm_apply_eq, cosetMap, map_add, map_nsmul]
    exact Prod.ext (by simp [h0]) rfl
  refine ⟨⟨P, hd, hv⟩, ?_⟩
  exact support_of_interpolation (q := q) (a := fun t ↦ f (cosetMap g x t)) hd hv

theorem reciprocal_poly_const (P Q : κ[X])
    (hd : P.natDegree + Q.natDegree ≤ q - 1)
    (he : ∀ t : ZMod q, P.eval (t.val : κ) * Q.eval (t.val : κ) = 1) :
    P * Q = 1 ∧ P.natDegree = 0 ∧ Q.natDegree = 0 := by
  have he' (t : ZMod q) : (P * Q).eval (t.val : κ) = 1 := by
    rw [eval_mul, he]
  have hne : P * Q ≠ 0 := by
    intro h
    have hh := he' 0
    rw [h, eval_zero] at hh
    exact zero_ne_one hh
  have hq := (Fact.out : q.Prime).pos
  have h1 : P * Q = 1 := by
    apply eq_of_degrees_lt_of_eval_index_eq Finset.univ (prime_node_injective κ q).injOn
    · rw [Finset.card_univ, ZMod.card, ← natDegree_lt_iff_degree_lt hne]
      exact lt_of_le_of_lt natDegree_mul_le (by omega)
    · rw [Finset.card_univ, ZMod.card, ← natDegree_lt_iff_degree_lt one_ne_zero,
        natDegree_one]
      exact hq
    · intro t _
      rw [eval_one]
      exact he' t
  obtain ⟨hp, hQ⟩ := mul_ne_zero_iff.mp hne
  have hsum := natDegree_mul hp hQ
  rw [h1, natDegree_one] at hsum
  exact ⟨h1, by omega, by omega⟩

theorem reciprocal_constancy (hh : 1 ≤ h) (hg : HasCyclicQPrimary G q h)
    {f : G → κ} (hn : ∀ x, f x ≠ 0) (hf : addConv f f = 0)
    (hi : addConv (fun x ↦ (f x)⁻¹) (fun x ↦ (f x)⁻¹) = 0)
    (g x : G) (hx : q • x = 0) : f (g + x) = f g := by
  obtain ⟨P, hp, ep⟩ := (primary_support hh hg hf g x hx).1
  obtain ⟨Q, hQ, eQ⟩ := (primary_support hh hg hi g x hx).1
  have he (t : ZMod q) : P.eval (t.val : κ) * Q.eval (t.val : κ) = 1 := by
    rw [ep, eQ, mul_inv_cancel₀ (hn _)]
  have hd := (reciprocal_poly_const (q := q) P Q (by omega) he).2.1
  have h1 := ep 1
  have h0 := ep 0
  have hq := (Fact.out : q.Prime).ne_one
  rw [eq_C_of_natDegree_eq_zero hd, eval_C, cosetMap, ZMod.val_one'' hq, one_smul] at h1
  rw [eq_C_of_natDegree_eq_zero hd, eval_C, cosetMap, ZMod.val_zero, zero_smul,
    add_zero] at h0
  exact h1.symm.trans h0

end Support

theorem primary_zmod_pow (q h : ℕ) [NeZero q] : HasCyclicQPrimary (ZMod (q ^ h)) q h :=
  ⟨1, by rw [ZMod.card, one_mul], Nat.coprime_one_left _, 1, ZMod.addOrderOf_one _⟩

theorem conv_one_zero {G κ : Type*} [AddCommGroup G] [Fintype G] [Field κ]
    (hc : (Fintype.card G : κ) = 0) :
    addConv (fun _ : G ↦ (1 : κ)) (fun _ ↦ 1) = 0 := by
  funext u
  change (∑ _ : G, (1 : κ) * 1) = 0
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, zero_mul]

theorem spec_VIII_A1 : Spec_VIII_A1_PrimarySupport := by
  refine ⟨?_, ?_, primary_zmod_pow 3 2, ?_⟩
  · intro q h G hG hF hg
    exact cyclic_primary_decomp hg
  · intro q h hq _ hh κ hκ hc G hG hF hg f hf g x _ hx
    exact primary_support hh hg hf g x hx
  · refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · exact conv_one_zero (by rw [ZMod.card]; decide)

theorem spec_VIII_A2 : Spec_VIII_A2_ReciprocalConstancy := by
  refine ⟨?_, ?_, primary_zmod_pow 3 1, ?_⟩
  · intro q hq κ hκ hc P Q hd he
    exact reciprocal_poly_const P Q hd he
  · intro q h hq _ hh κ hκ hc G hG hF hg f hn hf hi
    exact reciprocal_constancy hh hg hn hf hi
  · have h : addConv (fun _ : ZMod 3 ↦ (1 : ZMod 3)) (fun _ ↦ 1) = 0 := by
      exact conv_one_zero (by rw [ZMod.card]; decide)
    exact ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, h, by simpa only [inv_one] using h⟩

open IsLocalRing

theorem winding_sum {G : Type*} {I : G × ℤ → ℤ} {N : ℕ}
    (hb : WindingBounds I N) (x : G) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), windingJump I x n = 1 := by
  let l := -(N : ℤ)
  have aux (k : ℕ) :
      ∑ n ∈ Finset.Icc l (l + k), windingJump I x n = I (x, l + k) - I (x, l - 1) := by
    induction k with
    | zero => simp [windingJump]
    | succ k ih =>
      have he : Finset.Icc l (l + (↑(k + 1) : ℤ)) =
          insert (l + (↑(k + 1) : ℤ)) (Finset.Icc l (l + k)) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn : l + (↑(k + 1) : ℤ) ∉ Finset.Icc l (l + k) := by
        rw [Finset.mem_Icc]
        omega
      rw [he, Finset.sum_insert hn, ih, windingJump,
        show l + (↑(k + 1) : ℤ) - 1 = l + k by omega]
      abel
  have h := aux (2 * N)
  rw [show l + (↑(2 * N) : ℤ) = N by unfold l; omega, (hb x _).2 le_rfl,
    (hb x (l - 1)).1 (by unfold l; omega), sub_zero] at h
  exact h

theorem clear_scaled_trace {K : Type*} [Field K] {a b c r s : K} (t : K)
    (hm : 1 - a ≠ 0) (hp : 1 + a ≠ 0)
    (he : (1 - a)⁻¹ * b + (1 + a)⁻¹ * c = 0)
    (hr : r = t * b) (hs : s = t * c) : (1 + a) * r + (1 - a) * s = 0 := by
  rw [hr, hs]
  calc
    _ = (1 + a) * (t * b) * ((1 - a) * (1 - a)⁻¹) +
        (1 - a) * (t * c) * ((1 + a) * (1 + a)⁻¹) := by
      rw [mul_inv_cancel₀ hm, mul_inv_cancel₀ hp, mul_one, mul_one]
    _ = t * (1 - a) * (1 + a) * ((1 - a)⁻¹ * b + (1 + a)⁻¹ * c) := by ring
    _ = 0 := by rw [he, mul_zero]

namespace ScaledTraceData

variable {K G : Type*} [Field K] {V : ValuationSubring K} [AddCommGroup G]
  [Fintype G] {q : ℕ} (D : ScaledTraceData K V G q)

theorem residue_a : residue V (⟨D.a, D.a_mem⟩ : V) = 1 := by
  have he : residue V (1 - (⟨D.a, D.a_mem⟩ : V)) = 0 :=
    (residue_eq_zero_iff _).mpr D.one_sub_a_mem_max
  rw [map_sub, map_one, sub_eq_zero] at he
  exact he.symm

theorem lift_power (i : ℤ) :
    ∃ z : V, V.subtype z = D.a ^ i ∧ residue V z = 1 := by
  let A : V := ⟨D.a, D.a_mem⟩
  have ha : residue V A = 1 := D.residue_a
  cases i with
  | ofNat n =>
    refine ⟨A ^ n, ?_, by rw [map_pow, ha, one_pow]⟩
    change V.subtype (A ^ n) = D.a ^ (n : ℤ)
    exact (map_pow V.subtype A n).trans (zpow_natCast D.a n).symm
  | negSucc n =>
    have hu : IsUnit (A ^ (n + 1)) := by
      rw [← residue_ne_zero_iff_isUnit, map_pow, ha, one_pow]
      exact one_ne_zero
    obtain ⟨u, hu⟩ := hu
    have he : (↑(u⁻¹) : V) * A ^ (n + 1) = 1 := by rw [← hu, Units.inv_mul]
    refine ⟨↑(u⁻¹), ?_, ?_⟩
    · have hm := congrArg V.subtype he
      rw [map_mul, map_pow, map_one] at hm
      change V.subtype (↑(u⁻¹)) * D.a ^ (n + 1) = 1 at hm
      rw [zpow_negSucc]
      refine (mul_eq_one_iff_eq_inv₀ ?_).mp hm
      intro h
      rw [h, mul_zero] at hm
      exact zero_ne_one hm
    · have hm := congrArg (residue V) he
      rwa [map_mul, map_pow, ha, one_pow, mul_one, map_one] at hm

theorem scaled_mul_chi (Z : G × ℤ) :
    V.subtype (D.scaledVal Z) * D.χ Z = D.ω * D.G_circ Z := by
  change D.ω * D.G_circ Z * (D.χ Z)⁻¹ * D.χ Z = _
  rw [mul_assoc, inv_mul_cancel₀ (D.χ_ne_zero Z), mul_one]

theorem lift_step (x : G) (n : ℤ) :
    residue V (D.scaledVal (x, n + 1)) = residue V (D.scaledVal (x, n)) := by
  obtain ⟨z, hz, hr⟩ := D.lift_power (D.nu (x, n))
  have he : D.scaledVal (x, n + 1) = z * D.scaledVal (x, n) := by
    apply V.subtype_injective
    apply mul_right_cancel₀ (D.χ_ne_zero (x, n + 1))
    rw [D.scaled_mul_chi, map_mul, hz, D.G_circ_shift, D.χ_shift]
    calc
      _ = D.β * D.a ^ D.nu (x, n) * (D.ω * D.G_circ (x, n)) := by ring
      _ = _ := by rw [← D.scaled_mul_chi (x, n)]; ring
  rw [he, map_mul, hr, one_mul]

theorem lift_independent (x : G) (n : ℤ) :
    residue V (D.scaledVal (x, n)) = D.f x := by
  refine Int.inductionOn' (motive := fun i ↦ residue V (D.scaledVal (x, i)) = D.f x)
    n 0 rfl ?_ ?_
  · exact fun k _ ih ↦ (D.lift_step x k).trans ih
  · intro k _ ih
    have h := D.lift_step x (k - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

theorem support_iff (x : G) :
    D.f x ≠ 0 ↔
      (⟨D.ω * D.G_circ (x, 0), D.G_circ_bound (x, 0)⟩ : V) ∉ maximalIdeal V := by
  let c : V := ⟨D.χ (x, 0), D.χ_mem (x, 0)⟩
  let b : V := ⟨(D.χ (x, 0))⁻¹, D.χ_inv_mem (x, 0)⟩
  let r : V := ⟨D.ω * D.G_circ (x, 0), D.G_circ_bound (x, 0)⟩
  have hc : c * b = 1 := Subtype.ext (mul_inv_cancel₀ (D.χ_ne_zero (x, 0)))
  have hb : residue V b ≠ 0 := by
    intro h
    have he := congrArg (residue V) hc
    rw [map_mul, h, mul_zero, map_one] at he
    exact zero_ne_one he
  change residue V (r * b) ≠ 0 ↔ r ∉ maximalIdeal V
  rw [map_mul, mul_ne_zero_iff, and_iff_left hb, ← residue_eq_zero_iff]

theorem residue_scaled (Z : G × ℤ) : residue V (D.scaledVal Z) = D.f Z.1 :=
  D.lift_independent Z.1 Z.2

theorem scaled_product (u : G) (Z : G × ℤ) :
    V.subtype (D.scaledVal Z) * V.subtype (D.scaledVal (D.comp u Z)) =
      D.ω ^ 2 * (D.χ (u, D.U_n u))⁻¹ * (D.G_circ Z * D.G_circ (D.comp u Z)) := by
  change D.ω * D.G_circ Z * (D.χ Z)⁻¹ *
    (D.ω * D.G_circ (D.comp u Z) * (D.χ (D.comp u Z))⁻¹) = _
  rw [← D.χ_comp u Z, mul_inv_rev]
  ring

set_option maxHeartbeats 800000 in
-- Allow extra heartbeats for elaborating nested finite sums and residue field coercions.
theorem scaled_convolution : addConv D.f D.f = 0 := by
  let : CharP (ResidueField V) q := D.char_res
  have htwo : (2 : ResidueField V) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (CharP.cast_ne_zero_of_ne_of_prime (ResidueField V) Nat.prime_two D.q_ne_two)
  funext u
  obtain ⟨N, hb⟩ := D.I_u_bound u
  choose p hp hr using D.lift_power
  let := D.Vert_fin u
  let A : V := ⟨D.a, D.a_mem⟩
  let c : V := ⟨(D.χ (u, D.U_n u))⁻¹, D.χ_inv_mem (u, D.U_n u)⟩
  let t := D.ω ^ 2 * (D.χ (u, D.U_n u))⁻¹
  let B (w : D.Vert u) : V := ⟨_, D.B_u_bound u w⟩
  let H : V := ∑ x : G, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (windingJump (D.I_u u) x n : V) *
      (p (D.ord_u u (x, n)) * (D.scaledVal (x, n) * D.scaledVal (D.comp u (x, n))))
  let J : V := ∑ w : D.Vert u, (D.w_V u w : V) * B w * c
  have he : (1 + A) * H + (1 - A) * J = 0 := by
    apply V.subtype_injective
    rw [map_add, map_mul, map_mul, map_add, map_sub, map_one, map_zero]
    change (1 + D.a) * V.subtype H + (1 - D.a) * V.subtype J = 0
    refine clear_scaled_trace t D.one_sub_a_ne_zero D.one_add_a_ne_zero
      (D.trace_eq u N hb) ?_ ?_
    · simp only [H, map_sum, map_mul, map_intCast, hp, D.scaled_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      unfold t
      ring
    · simp only [J, map_sum, map_mul, map_intCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change (D.w_V u w : K) * (D.ω ^ 2 * D.B_u u w) * (D.χ (u, D.U_n u))⁻¹ = _
      unfold t
      ring
  have hh : residue V H = 0 := by
    have h := congrArg (residue V) he
    have ha : residue V A = 1 := D.residue_a
    rw [map_add, map_mul, map_mul, map_add, map_sub, map_one, ha, one_add_one_eq_two,
      sub_self, zero_mul, add_zero, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left htwo
  refine Eq.trans ?_ hh
  simp only [addConv, H, map_sum, map_mul, map_intCast, hr, one_mul, D.residue_scaled,
    D.comp_proj]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, ← Int.cast_sum, winding_sum hb x, Int.cast_one, one_mul]

theorem scaled_trace_convolution : D.Conclusion :=
  ⟨D.lift_independent, D.scaled_convolution, D.support_iff⟩

end ScaledTraceData

theorem rational_three_place :
    ∃ V : ValuationSubring ℚ, CharP (ResidueField V) 3 := by
  let r := Int.castRingHom (ZMod 3)
  have h3 : (3 : ℤ) ∈ RingHom.ker r := by
    rw [RingHom.mem_ker, map_ofNat]
    decide
  have hn : RingHom.ker r ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at h3
    norm_num at h3
  let p : IsDedekindDomain.HeightOneSpectrum ℤ :=
    ⟨RingHom.ker r, RingHom.ker_isPrime r, hn⟩
  let v := p.valuation ℚ
  let V := v.valuationSubring
  have hv : v 3 < 1 := by
    have he := (p.valuation_lt_one_iff_mem (K := ℚ) (3 : ℤ)).mpr h3
    exact he
  refine ⟨V, (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr ?_⟩
  rw [← map_natCast (residue V), residue_eq_zero_iff]
  apply (Valuation.mem_maximalIdeal_iff ℚ v).mpr
  change v (V.subtype ((3 : ℕ) : V)) < 1
  rw [map_natCast, Nat.cast_ofNat]
  exact hv

set_option maxHeartbeats 800000 in
-- Allow extra heartbeats for elaborating valuation subring and residue field calculations.
theorem spec_VIII_A3 : Spec_VIII_A3_ScaledTraceConvolution := by
  constructor
  · intro K hK V G hG hF q D
    exact D.scaled_trace_convolution
  obtain ⟨V, hV⟩ := rational_three_place
  let : CharP (ResidueField V) 3 := hV
  have h4 : (4 : ℚ) ∈ V := by
    rw [← map_ofNat V.subtype]
    exact (4 : V).property
  have h5 : (5 : ℚ) ∈ V := by
    rw [← map_ofNat V.subtype]
    exact (5 : V).property
  have hm : (⟨1 - 4, V.sub_mem V.one_mem h4⟩ : V) ∈ maximalIdeal V := by
    have he : (⟨1 - 4, V.sub_mem V.one_mem h4⟩ : V) = -(3 : V) := by
      apply V.subtype_injective
      rw [map_neg, map_ofNat]
      change (1 - 4 : ℚ) = -3
      norm_num
    rw [he, ← residue_eq_zero_iff, map_neg, map_ofNat]
    have h := CharP.cast_eq_zero (ResidueField V) 3
    rw [Nat.cast_ofNat] at h
    rw [h, neg_zero]
  let I (z : ZMod 3 × ℤ) : ℤ := if 0 ≤ z.2 then 1 else 0
  let D : ScaledTraceData ℚ V (ZMod 3) 3 :=
    { q_prime := by decide
      q_ne_two := by decide
      char_res := hV
      a := 4
      a_mem := h4
      one_sub_a_ne_zero := by norm_num
      one_add_a_ne_zero := by norm_num
      one_sub_a_mem_max := hm
      ω := 1
      ω_ne_zero := one_ne_zero
      β := 1
      β_mem := V.one_mem
      β_inv_mem := by rw [inv_one]; exact V.one_mem
      G_circ := fun _ ↦ 1
      χ := fun _ ↦ 1
      nu := fun _ ↦ 0
      χ_ne_zero := fun _ ↦ one_ne_zero
      χ_mem := fun _ ↦ V.one_mem
      χ_inv_mem := fun _ ↦ by rw [inv_one]; exact V.one_mem
      χ_shift := fun _ _ ↦ (one_mul _).symm
      G_circ_shift := by intros; simp
      G_circ_bound := fun _ ↦ by rw [one_mul]; exact V.one_mem
      U_n := fun _ ↦ 0
      comp := fun u z ↦ (u - z.1, -z.2)
      comp_proj := fun _ _ ↦ rfl
      χ_comp := fun _ _ ↦ one_mul _
      ord_u := fun _ _ ↦ 0
      I_u := fun _ ↦ I
      I_u_bound := by
        intro u
        refine ⟨1, ?_⟩
        intro x n
        change (n ≤ (-1 : ℤ) → I (x, n) = 0) ∧ ((1 : ℤ) ≤ n → I (x, n) = 1)
        simp only [I]
        split <;> omega
      Vert := fun _ ↦ Unit
      Vert_fin := fun _ ↦ inferInstanceAs (Fintype Unit)
      w_V := fun _ _ ↦ 1
      B_u := fun _ _ ↦ 5
      B_u_bound := fun _ _ ↦ by rw [one_pow, one_mul]; exact h5
      trace_eq := by
        intro u N hb
        have hs (x : ZMod 3) :
            (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (windingJump I x n : ℚ)) = 1 := by
          rw [← Int.cast_sum, winding_sum hb x, Int.cast_one]
        change (1 - 4 : ℚ)⁻¹ *
          (∑ x : ZMod 3, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (windingJump I x n : ℚ) * ((4 : ℚ) ^ (0 : ℤ) * 1 * 1)) +
          (1 + 4 : ℚ)⁻¹ * (∑ _ : Unit, ((1 : ℤ) : ℚ) * 5) = 0
        simp only [zpow_zero, mul_one, hs, Finset.sum_const, Finset.card_univ,
          ZMod.card, Fintype.card_unit, nsmul_eq_mul]
        norm_num }
  refine ⟨V, D, rfl, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, ?_, D.scaled_trace_convolution⟩
  intro x
  have he : D.scaledVal (x, 0) = 1 := by
    apply V.subtype_injective
    change (1 : ℚ) * 1 * 1⁻¹ = 1
    norm_num
  rw [ScaledTraceData.f, he, map_one]

end Hilbert12

end
