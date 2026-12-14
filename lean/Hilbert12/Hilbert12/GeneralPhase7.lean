module

public import Hilbert12.Spec
public import Mathlib

@[expose] public section

open Hilbert12.Spec

namespace Hilbert12.Phase7

private theorem window {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (P : Submodule K V) (f : ℤ → V) (rec4 : Rec7 K f)
    (h : ∀ n, 0 ≤ n → n < 4 → f n ∈ P) (n : ℤ) : f n ∈ P := by
  let W (i : ℤ) := f i ∈ P ∧ f (i + 1) ∈ P ∧ f (i + 2) ∈ P ∧ f (i + 3) ∈ P
  have step (i : ℤ) : W i ↔ W (i + 1) := by
    obtain ⟨a, b, c, d, ha, e⟩ := rec4 i
    dsimp only [W]
    rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega,
      show i + 1 + 3 = i + 4 by omega]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h1, h2, h3, ?_⟩
      rw [e]
      exact P.add_mem (P.smul_mem a h0)
        (P.add_mem (P.smul_mem b h1) (P.add_mem (P.smul_mem c h2) (P.smul_mem d h3)))
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨?_, h1, h2, h3⟩
      rw [e] at h4
      have hm := P.sub_mem h4
        (P.add_mem (P.smul_mem b h1) (P.add_mem (P.smul_mem c h2) (P.smul_mem d h3)))
      rw [add_sub_cancel_right] at hm
      have hv := P.smul_mem a⁻¹ hm
      rwa [← mul_smul, inv_mul_cancel₀ ha, one_smul] at hv
  have base : W 0 := by
    exact ⟨h 0 (by decide) (by decide), h (0 + 1) (by decide) (by decide),
      h (0 + 2) (by decide) (by decide), h (0 + 3) (by decide) (by decide)⟩
  have both (k : ℕ) : W k ∧ W (-(k : ℤ)) := by
    induction k with
    | zero => exact ⟨base, base⟩
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ⟨(step _).mp ih.1, (step _).mpr ?_⟩
      rw [show -((k : ℤ) + 1) + 1 = -(k : ℤ) by omega]
      exact ih.2
  rcases le_total 0 n with hn | hn
  · have hw := (both n.toNat).1
    rw [Int.toNat_of_nonneg hn] at hw
    exact hw.1
  · have hw := (both (-n).toNat).2
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -n), neg_neg] at hw
    exact hw.1

theorem dyadic : Spec_VII1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K I _ N x a b e M h1 hm ht hp
    obtain ⟨⟨k, hk⟩, he, h⟩ := hp
    have hM : M ≤ 1 := by
      by_contra! hh
      obtain ⟨_, _, _, eqn, ha, hn, hb⟩ := h k
      have h4 : N (x k ^ 4) = M ^ 4 := by
        rw [show x k ^ 4 = (x k * x k) * (x k * x k) by ring, hm, hm, hk]
        ring
      have lt : 1 < M ^ 4 := by
        have hs : 1 < M ^ 2 := by nlinarith [sq_nonneg (M - 1)]
        nlinarith [sq_nonneg (M ^ 2 - 1)]
      have hlt : N (e * b k) < M ^ 4 := by
        calc
          _ = N e * N (b k) := hm _ _
          _ ≤ N e * M ^ 4 := mul_le_mul_of_nonneg_left hb hn
          _ < 1 * M ^ 4 := mul_lt_mul_of_pos_right he (zero_lt_one.trans lt)
          _ = _ := one_mul _
      rw [eqn] at h4
      exact (ne_of_lt ((ht (a k) (e * b k)).trans_lt (max_lt (ha.trans_lt lt) hlt))) h4
    intro i
    obtain ⟨hi, bi, ⟨j, hj⟩, _⟩ := h i
    have hji := (h j).2.1.trans hM
    have hpr := mul_le_mul_of_nonneg_left hji hi
    rw [← hm, hj, h1, mul_one] at hpr
    exact le_antisymm (bi.trans hM) hpr
  · intro K V _ _ _ d v span red
    let g (r : Fin d → Fin 4) := v (fun i => (r i).val)
    let P := Submodule.span K (Set.range g)
    have aux (S : Finset (Fin d)) :
        ∀ a : Fin d → ℤ, (∀ i, i ∉ S → 0 ≤ a i ∧ a i < 4) → v a ∈ P := by
      induction S using Finset.induction_on with
      | empty =>
        intro a ha
        have h (i : Fin d) := ha i (Finset.notMem_empty i)
        let r (i : Fin d) : Fin 4 := ⟨(a i).toNat, by have := h i; omega⟩
        apply Submodule.subset_span
        refine ⟨r, ?_⟩
        change v (fun i => ((r i).val : ℤ)) = v a
        exact congrArg v (funext fun i => Int.toNat_of_nonneg (h i).1)
      | @insert i S _ ih =>
        intro a ha
        have all := window P (fun n => v (Function.update a i n)) (red a i)
        have init : ∀ n : ℤ, 0 ≤ n → n < 4 → v (Function.update a i n) ∈ P := by
          intro n hn hn'
          apply ih
          intro j hj
          by_cases h : j = i
          · subst j
            rw [Function.update_self]
            exact ⟨hn, hn'⟩
          rw [Function.update_of_ne h]
          exact ha j (by simp [h, hj])
        simpa using all init (a i)
    have top : Submodule.span K (Set.range g) = ⊤ := by
      apply top_unique
      rw [← span]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact aux Finset.univ a (by simp)
    simpa only [Fintype.card_fun, Fintype.card_fin] using finrank_le_of_span_eq_top top
  · let N : ℚ → ℝ := fun x => if x = 0 then 0 else 1
    refine ⟨N, ⟨by simp [N], ?_, ?_⟩, ?_⟩
    · intro x y
      by_cases hx : x = 0
      · simp [hx, N]
      by_cases hy : y = 0
      · subst y
        simp [N]
      simp [N, hx, hy]
    · intro x y
      by_cases hx : x = 0
      · rw [hx, zero_add]
        exact le_max_right _ _
      apply le_trans _ (le_max_left _ _)
      by_cases hs : x + y = 0 <;> simp [N, hs, hx]
    · simp [Peak7, N]
  · refine ⟨fun _ => 1, ?_, fun _ _ _ => ⟨1, 0, 0, 0, one_ne_zero, by simp⟩⟩
    apply top_unique
    intro x _
    have h : (1 : ℚ) ∈ Submodule.span ℚ
        (Set.range (fun _ : Fin 1 → ℤ => (1 : ℚ))) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hx := Submodule.smul_mem _ x h
    rw [smul_eq_mul, mul_one] at hx
    exact hx

private def transfers {R M I : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (D : I → R) (v : I → M) (N : Submodule R M) : Ideal R where
  carrier := {r | ∃ y ∈ N, (∀ i, D i • y = r • v i) ∧
    ∀ x, (∀ i, D i • x = v i) → r • x = y}
  zero_mem' := ⟨0, N.zero_mem, by simp⟩
  add_mem' := by
    rintro r s ⟨y, hy, ey, uy⟩ ⟨z, hz, ez, uz⟩
    refine ⟨y + z, N.add_mem hy hz, ?_, ?_⟩
    · intro i
      rw [smul_add, ey, ez, add_smul]
    · intro x hx
      rw [add_smul, uy x hx, uz x hx]
  smul_mem' := by
    rintro r s ⟨y, hy, ey, uy⟩
    refine ⟨r • y, N.smul_mem r hy, ?_, ?_⟩
    · intro i
      change D i • (r • y) = (r * s) • v i
      rw [smul_comm, ey, mul_smul]
    · intro x hx
      change (r * s) • x = r • y
      rw [mul_smul, uy x hx]

theorem potential : Spec_VII2 := by
  constructor
  · intro R M I _ _ _ D v w hw bij ex
    have sub : Ideal.span (Set.range D) ≤ transfers D v ⊤ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, Submodule.mem_top, fun j => ex j i, fun _ h => h i⟩
    obtain ⟨y, _, eqn, uniq⟩ := sub hw
    obtain ⟨x, hx⟩ := bij.2 y
    change w • x = y at hx
    refine ⟨x, ?_, fun z hz => bij.1 ((uniq z hz).trans hx.symm)⟩
    intro i
    apply bij.1
    change w • (D i • x) = w • v i
    rw [smul_comm, hx, eqn]
  · refine ⟨3, ?_, ?_⟩
    · change (2 : ℚ) * 3 = 6
      norm_num
    · change (3 : ℚ) * 3 = 9
      norm_num

theorem optimal : Spec_VII3 := by
  refine ⟨?_, ?_, by decide⟩
  · intro R M I _ _ _ D v S N hs ex ker good i
    have sub : Ideal.span (D '' S) ≤ transfers D v N := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨v j, good j hj, fun k => ex k j, fun _ h => h j⟩
    rw [hs] at sub
    have di : D i ∈ Ideal.span (Set.range D) := Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨y, hy, ey, _⟩ := sub di
    have h : v i - y ∈ N := ker _ (fun j => by rw [smul_sub, ex j i, ey, sub_self])
    simpa using N.add_mem h hy
  · intro R _ J I le
    constructor
    · rintro rfl T _ f h
      exact h
    · intro h
      apply le_antisymm le
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        (h _ (Ideal.Quotient.mk J) (fun _ hy => Ideal.Quotient.eq_zero_iff_mem.mpr hy)
          x hx)

theorem frobenius : Spec_VII4 := by
  constructor
  · intro G H _ _ p U hex cover
    obtain ⟨a, ha⟩ := hex
    apply top_unique
    intro x _
    by_cases hx : p x = 1
    · have hax : p (a * x) ≠ 1 := by
        rw [map_mul, hx, mul_one]
        exact ha
      simpa using U.mul_mem (U.inv_mem (cover a ha)) (cover (a * x) hax)
    exact cover x hx
  · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), by decide⟩

theorem intersection : Spec_VII5 := by
  constructor
  · intro G X _ _ W J L h x fixJ
    obtain ⟨fac, nj, nl, com, conj⟩ := h
    let K := J ⊔ L
    have jk : J ≤ K := le_sup_left
    have lk : L ≤ K := le_sup_right
    have normal : ∀ w ∈ W, ∀ k ∈ K, w * k * w⁻¹ ∈ K := by
      intro w hw
      have hK : K ≤ K.comap (MulAut.conj w).toMonoidHom :=
        sup_le (fun j hj => jk (nj w hw j hj)) (fun l hl => lk (nl w hw l hl))
      exact fun _ hk => hK hk
    constructor
    · intro fixL a b
      have fixK : K ≤ MulAction.stabilizer G x :=
        sup_le (fun j hj => fixJ j hj) (fun l hl => fixL l hl)
      obtain ⟨k, hk, w, hw, rfl⟩ := fac a
      obtain ⟨l, hl, z, hz, rfl⟩ := fac b
      have fixed : ∀ g ∈ K, g • x = x := fun _ hg => fixK hg
      apply fixed
      rw [show comm7 (k * w) (l * z) =
          k * (w * l * w⁻¹) * comm7 w z * (z * k * z⁻¹)⁻¹ * l⁻¹ by
            unfold comm7
            group]
      exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hk (normal w hw l hl))
        (jk (com w hw z hz))) (K.inv_mem (normal z hz k hk))) (K.inv_mem hl)
    · intro kill l hl
      obtain ⟨j, hj, c, rfl⟩ := conj l hl
      rw [show c * j * c⁻¹ = comm7 c j * j by unfold comm7; group]
      rw [mul_smul, fixJ j hj, kill]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g
      exact ⟨1, Subgroup.one_mem _, g, Subgroup.mem_top _, (one_mul g).symm⟩
    · intro w _ j hj
      rw [Subgroup.mem_bot] at hj
      simp [hj]
    · intro w _ l hl
      rw [Subgroup.mem_bot] at hl
      simp [hl]
    · intro w _ z _
      rw [Subgroup.mem_bot]
      unfold comm7
      rw [mul_right_comm w z w⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
    · intro l hl
      exact ⟨l, hl, 1, by simp⟩

section Extension

variable {B : Type} [AddCommGroup B] {w : ℕ}

private def Single (P : AddSubgroup (B × ZMod w)) : Prop :=
  ∀ z, ((0 : B), z) ∈ P → z = 0

private theorem same {P : AddSubgroup (B × ZMod w)} (h : Single P)
    {b : B} {s t : ZMod w} (hs : (b, s) ∈ P) (ht : (b, t) ∈ P) : s = t := by
  have hst : (b - b, s - t) ∈ P := P.sub_mem hs ht
  rw [sub_self] at hst
  exact sub_eq_zero.mp (h _ hst)

private def periods (P : AddSubgroup (B × ZMod w)) (x : B) : Ideal ℤ where
  carrier := {n | ∃ y, (n • x, y) ∈ P}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact P.zero_mem
  add_mem' := by
    rintro n m ⟨y, hy⟩ ⟨z, hz⟩
    refine ⟨y + z, ?_⟩
    rw [add_smul]
    exact P.add_mem hy hz
  smul_mem' := by
    rintro n m ⟨y, hy⟩
    refine ⟨n • y, ?_⟩
    change ((n * m) • x, n • y) ∈ P
    rw [mul_smul]
    exact P.zsmul_mem hy n

private theorem divideZMod (hw : 0 < w) (d m : ℤ) (y : ZMod w)
    (eqn : (w : ℤ) = d * m) (hy : m • y = 0) :
    ∃ z : ZMod w, d • z = y := by
  have hm : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at eqn
    omega
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  rw [zsmul_eq_mul, ← Int.cast_mul] at hy
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  have ha : d * b = a := by
    apply mul_left_cancel₀ hm
    rw [hb, eqn]
    ring
  refine ⟨(b : ZMod w), ?_⟩
  rw [zsmul_eq_mul, ← Int.cast_mul, ha]

private theorem grow (hw : 0 < w) (P : AddSubgroup (B × ZMod w)) (h : Single P)
    (x : B) (hx : ((w : ℤ) • x, 0) ∈ P) :
    ∃ Q : AddSubgroup (B × ZMod w), P ≤ Q ∧ Single Q ∧ ∃ z, (x, z) ∈ Q := by
  let D := periods P x
  let d := Submodule.IsPrincipal.generator D
  have dvd : ∀ n : ℤ, n ∈ D → d ∣ n :=
    fun _ hn => (Submodule.IsPrincipal.mem_iff_generator_dvd D).mp hn
  have hd : d ∈ D := Submodule.IsPrincipal.generator_mem D
  obtain ⟨y, hy⟩ := hd
  obtain ⟨m, hm⟩ := dvd w ⟨0, hx⟩
  have hmy : m • y = 0 := by
    have hz : (m • (d • x), m • y) ∈ P := P.zsmul_mem hy m
    rw [← mul_smul, mul_comm m d, ← hm] at hz
    exact same h hz hx
  obtain ⟨z, hz⟩ := divideZMod hw d m y hm hmy
  let Q : AddSubgroup (B × ZMod w) :=
    { carrier := {v | ∃ n : ℤ, v - n • (x, z) ∈ P}
      zero_mem' := ⟨0, by rw [zero_smul, sub_zero]; exact P.zero_mem⟩
      add_mem' := by
        rintro a b ⟨i, hi⟩ ⟨j, hj⟩
        refine ⟨i + j, ?_⟩
        rw [add_smul, add_sub_add_comm]
        exact P.add_mem hi hj
      neg_mem' := by
        rintro a ⟨i, hi⟩
        refine ⟨-i, ?_⟩
        rw [neg_smul, show -a - -(i • (x, z)) = -(a - i • (x, z)) by abel]
        exact P.neg_mem hi }
  refine ⟨Q, ?_, ?_, z, 1, ?_⟩
  · intro v hv
    exact ⟨0, by rw [zero_smul, sub_zero]; exact hv⟩
  · rintro u ⟨n, hn⟩
    change (0 - n • x, u - n • z) ∈ P at hn
    rw [zero_sub] at hn
    have hnD : n ∈ D := by
      refine ⟨-(u - n • z), ?_⟩
      have hh : (-(-(n • x)), -(u - n • z)) ∈ P := P.neg_mem hn
      rwa [neg_neg] at hh
    obtain ⟨r, hr⟩ := dvd n hnD
    have hrz : (n • x, n • z) ∈ P := by
      rw [hr, mul_comm d r, mul_smul, mul_smul, hz]
      exact P.zsmul_mem hy r
    have hu : (-(n • x) + n • x, u - n • z + n • z) ∈ P := P.add_mem hn hrz
    rw [neg_add_cancel, sub_add_cancel] at hu
    exact h _ hu
  · rw [one_smul, sub_self]
    exact P.zero_mem

private theorem extendGraph [Finite B] (hw : 0 < w) (P : AddSubgroup (B × ZMod w))
    (h : Single P) (hp : ∀ x : B, ((w : ℤ) • x, 0) ∈ P) :
    ∃ f : B →+ ZMod w, ∀ x y, (x, y) ∈ P → f x = y := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have aux (S : Finset B) :
      ∃ Q : AddSubgroup (B × ZMod w), P ≤ Q ∧ Single Q ∧
        ∀ x ∈ S, ∃ z, (x, z) ∈ Q := by
    induction S using Finset.induction_on with
    | empty => exact ⟨P, le_rfl, h, by simp⟩
    | @insert x S _ ih =>
      obtain ⟨Q, le, hq, total⟩ := ih
      obtain ⟨R, qr, hr, z, hz⟩ := grow hw Q hq x (le (hp x))
      refine ⟨R, le.trans qr, hr, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact ⟨z, hz⟩
      obtain ⟨u, hu⟩ := total y hys
      exact ⟨u, qr hu⟩
  obtain ⟨Q, le, hq, total⟩ := aux Finset.univ
  choose f hf using fun x => total x (Finset.mem_univ x)
  let F : B →+ ZMod w :=
    { toFun := f
      map_zero' := hq _ (hf 0)
      map_add' := fun x y => same hq (hf (x + y)) (Q.add_mem (hf x) (hf y)) }
  exact ⟨F, fun x _ hxy => same hq (hf x) (le hxy)⟩

end Extension

theorem phase : Spec_VII6 := by
  constructor
  · intro B Q _ _ _ w p t c hw hp
    obtain ⟨surj, t0, law⟩ := hp
    have cn (a : Q) : c 0 a = 0 := by
      obtain ⟨x, rfl⟩ := surj a
      have h := law 0 x
      rw [zero_add, t0, zero_add, map_zero] at h
      linear_combination -h
    have sym (a b : Q) : c a b = c b a := by
      obtain ⟨x, rfl⟩ := surj a
      obtain ⟨y, rfl⟩ := surj b
      have h := law x y
      rw [add_comm x y, law y x] at h
      linear_combination -h
    have cyc (a b d : Q) : c a b + c (a + b) d = c b d + c a (b + d) := by
      obtain ⟨x, rfl⟩ := surj a
      obtain ⟨y, rfl⟩ := surj b
      obtain ⟨z, rfl⟩ := surj d
      have h := congrArg t (add_assoc x y z)
      rw [law (x + y) z, law x (y + z), law x y, law y z, map_add, map_add] at h
      linear_combination h
    refine ⟨cn, sym, cyc, ?_, ?_⟩
    · rintro ⟨a, i⟩ ⟨b, j⟩ ⟨d, k⟩
      apply Prod.ext
      · exact add_assoc a b d
      · change i + j + c a b + k + c (a + b) d = i + (j + k + c b d) + c a (b + d)
        linear_combination cyc a b d
    constructor
    · rintro ⟨u, hu⟩ x hx
      have h0 := hu 0 0
      rw [cn, zero_add] at h0
      have u0 : u 0 = 0 := by linear_combination -h0
      let f : B →+ ZMod w :=
        { toFun := fun y => t y + u (p y)
          map_zero' := by rw [map_zero, t0, u0, add_zero]
          map_add' := by
            intro a b
            rw [law, hu, map_add]
            abel }
      have he : f ((w : ℤ) • x) = 0 := by
        rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      change t ((w : ℤ) • x) + u (p ((w : ℤ) • x)) = 0 at he
      rwa [hx, u0, add_zero] at he
    intro kill
    let P : AddSubgroup (B × ZMod w) :=
      { carrier := {v | ∃ x k : B, p k = 0 ∧ v = (k + (w : ℤ) • x, t k)}
        zero_mem' := ⟨0, 0, map_zero p, by rw [smul_zero, add_zero, t0]; rfl⟩
        add_mem' := by
          rintro _ _ ⟨x, k, hk, rfl⟩ ⟨y, l, hl, rfl⟩
          refine ⟨x + y, k + l, by rw [map_add, hk, hl, add_zero], ?_⟩
          apply Prod.ext
          · change k + (w : ℤ) • x + (l + (w : ℤ) • y) = k + l + (w : ℤ) • (x + y)
            rw [smul_add, add_add_add_comm]
          · change t k + t l = t (k + l)
            rw [law, hk, cn, add_zero]
        neg_mem' := by
          rintro _ ⟨x, k, hk, rfl⟩
          refine ⟨-x, -k, by rw [map_neg, hk, neg_zero], ?_⟩
          apply Prod.ext
          · change -(k + (w : ℤ) • x) = -k + (w : ℤ) • (-x)
            rw [smul_neg]
            abel
          · change -t k = t (-k)
            have ha := law k (-k)
            rw [add_neg_cancel, t0, hk, cn, add_zero] at ha
            linear_combination ha }
    have single : Single P := by
      rintro z ⟨x, k, hk, he⟩
      have first : (0 : B) = k + (w : ℤ) • x := congrArg Prod.fst he
      have eqk : k = (w : ℤ) • (-x) := by
        rw [smul_neg]
        calc
          k = k + (w : ℤ) • x - (w : ℤ) • x := by abel
          _ = _ := by rw [← first, zero_sub]
      have second : z = t k := congrArg Prod.snd he
      rw [second, eqk]
      exact kill _ (eqk ▸ hk)
    have base (x : B) : ((w : ℤ) • x, (0 : ZMod w)) ∈ P :=
      ⟨x, 0, map_zero p, by rw [zero_add, t0]⟩
    obtain ⟨f, hf⟩ := extendGraph hw P single base
    have diff (x y : B) (h : p x = p y) : f x - t x = f y - t y := by
      have hk : p (x - y) = 0 := by rw [map_sub, h, sub_self]
      have he := hf (x - y) (t (x - y)) ⟨0, x - y, hk, by rw [smul_zero, add_zero]⟩
      rw [map_sub] at he
      have ht := law (x - y) y
      rw [sub_add_cancel, hk, cn, add_zero] at ht
      linear_combination he - ht
    choose s hs using surj
    let u := fun a => f (s a) - t (s a)
    have hu (x : B) : u (p x) = f x - t x := diff _ _ (hs (p x))
    refine ⟨u, ?_⟩
    intro a b
    obtain ⟨x, rfl⟩ : ∃ x, p x = a := ⟨s a, hs a⟩
    obtain ⟨y, rfl⟩ : ∃ y, p y = b := ⟨s b, hs b⟩
    rw [← map_add, hu, hu, hu, map_add, law]
    abel
  · refine ⟨AddMonoidHom.id _, id, ⟨fun x => ⟨x, rfl⟩, rfl, ?_⟩, by decide⟩
    intro x y
    exact (add_zero (x + y)).symm

theorem inverseTwist : Spec_VII7 := by
  refine ⟨?_, by decide⟩
  intro R _ n m r s x y z hn hm
  calc
    _ = r * x * (m * s) + s * y * (n * r) + z * (n * r) * (m * s) := by ring
    _ = _ := by simp only [hm, hn, mul_one]

end Hilbert12.Phase7

end
