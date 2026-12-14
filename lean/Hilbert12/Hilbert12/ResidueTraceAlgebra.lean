module

public import Hilbert12.TraceSpec
public import Hilbert12.CoreConvSupport
public import Mathlib

@[expose] public section

namespace Hilbert12

open Filter
open scoped Topology

theorem eeT_zero : eeT 0 = 1 := by
  simp [eeT]

theorem eeT_add (x y : ℂ) : eeT (x + y) = eeT x * eeT y := by
  unfold eeT
  rw [← Complex.exp_add, mul_add]

theorem eeT_neg (x : ℂ) : eeT (-x) = (eeT x)⁻¹ := by
  unfold eeT
  rw [mul_neg, Complex.exp_neg]

theorem eeT_ne_zero (x : ℂ) : eeT x ≠ 0 :=
  Complex.exp_ne_zero _

theorem eeT_pow_nat (x : ℂ) (n : ℕ) : eeT x ^ n = eeT ((n : ℂ) * x) := by
  unfold eeT
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem eeT_int (m : ℤ) : eeT (m : ℂ) = 1 := by
  have h : 2 * ↑Real.pi * Complex.I * (m : ℂ) =
      (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    ring
  rw [eeT, h, Complex.exp_int_mul_two_pi_mul_I]

theorem eeT_one_third_ne_one : eeT (1 / 3 : ℂ) ≠ 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (1 / 3 : ℂ) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hpi : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  intro h
  have hr := congrArg Complex.re h
  rw [eeT, harg, Complex.exp_ofReal_mul_I_re, hpi, Real.cos_pi_sub,
    Real.cos_pi_div_three, Complex.one_re] at hr
  norm_num at hr

namespace IsRootOfUnityC

theorem one : IsRootOfUnityC 1 :=
  ⟨1, by decide, one_pow 1⟩

theorem neg_one : IsRootOfUnityC (-1) :=
  ⟨2, by decide, by norm_num⟩

theorem ne_zero {z : ℂ} (hz : IsRootOfUnityC z) : z ≠ 0 := by
  obtain ⟨n, hn, h⟩ := hz
  intro he
  rw [he, zero_pow hn.ne'] at h
  exact zero_ne_one h

theorem mul {x y : ℂ} (hx : IsRootOfUnityC x) (hy : IsRootOfUnityC y) :
    IsRootOfUnityC (x * y) := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, hx, one_pow, one_mul, Nat.mul_comm, pow_mul, hy, one_pow]

theorem inv {x : ℂ} (hx : IsRootOfUnityC x) : IsRootOfUnityC x⁻¹ := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [inv_pow, h, inv_one]⟩

theorem div {x y : ℂ} (hx : IsRootOfUnityC x) (hy : IsRootOfUnityC y) :
    IsRootOfUnityC (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i, IsRootOfUnityC (f i)) :
    IsRootOfUnityC (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a).mul ih

theorem root {w : ℂ} (hw : IsRootOfUnityC w) {K : ℕ} (hK : 0 < K) :
    ∃ c : ℂ, IsRootOfUnityC c ∧ c ^ K = w := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq w hK
  obtain ⟨n, hn, h⟩ := hw
  exact ⟨c, ⟨K * n, Nat.mul_pos hK hn, by rw [pow_mul, hc, h]⟩, hc⟩

end IsRootOfUnityC

namespace SheetCycle

def point {K : ℕ} (lam : (ZMod K)ˣ) (n : ℕ) : ZMod K :=
  -(n : ZMod K) * (lam : ZMod K)

def idx {K : ℕ} (lam : (ZMod K)ˣ) (j : ZMod K) : ℕ :=
  (-j * (↑(lam⁻¹) : ZMod K)).val

theorem point_zero {K : ℕ} (lam : (ZMod K)ˣ) :
    point lam 0 = 0 := by
  simp [point]

theorem point_succ {K : ℕ} (lam : (ZMod K)ˣ) (n : ℕ) :
    point lam (n + 1) = point lam n - (lam : ZMod K) := by
  unfold point
  rw [Nat.cast_add_one]
  ring

theorem point_end {K : ℕ} (lam : (ZMod K)ˣ) :
    point lam K = 0 := by
  rw [point, ZMod.natCast_self, neg_zero, zero_mul]

theorem idx_zero {K : ℕ} (lam : (ZMod K)ˣ) :
    idx lam 0 = 0 := by
  simp [idx]

theorem idx_lt {K : ℕ} [NeZero K] (lam : (ZMod K)ˣ) (j : ZMod K) :
    idx lam j < K :=
  ZMod.val_lt _

theorem point_idx {K : ℕ} [NeZero K] (lam : (ZMod K)ˣ) (j : ZMod K) :
    point lam (idx lam j) = j := by
  unfold point idx
  rw [ZMod.natCast_zmod_val, neg_mul, mul_assoc, Units.inv_mul, mul_one, neg_neg]

theorem idx_point {K : ℕ} (lam : (ZMod K)ˣ) {n : ℕ} (hn : n < K) :
    idx lam (point lam n) = n := by
  unfold idx point
  rw [neg_mul, mul_assoc, Units.mul_inv, mul_one, neg_neg]
  exact ZMod.val_natCast_of_lt hn

theorem prod_points {K : ℕ} [NeZero K] (lam : (ZMod K)ˣ)
    (α : ZMod K → ℂ) :
    (∏ i ∈ Finset.range K, α (point lam i)) = ∏ j : ZMod K, α j := by
  refine Finset.prod_bij (fun i _ ↦ point lam i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro i hi j hj hij
    have h := congrArg (idx lam) hij
    rw [idx_point lam (Finset.mem_range.mp hi),
      idx_point lam (Finset.mem_range.mp hj)] at h
    exact h
  · intro j _
    exact ⟨idx lam j, Finset.mem_range.mpr (idx_lt lam j), point_idx lam j⟩
  · intro i _
    rfl

theorem constant {K : ℕ} [NeZero K] (lam : (ZMod K)ˣ)
    {α : Type*} (b : ZMod K → α)
    (hb : ∀ j, b (j - (lam : ZMod K)) = b j) :
    ∀ j, b j = b 0 := by
  have h (n : ℕ) : b (point lam n) = b 0 := by
    induction n with
    | zero => rw [point_zero]
    | succ n ih => rw [point_succ, hb, ih]
  intro j
  simpa only [point_idx] using h (idx lam j)

theorem unique {K : ℕ} [NeZero K] (lam : (ZMod K)ˣ)
    (α : ZMod K → ℂ) (c : ℂ) (ξ ξ' : ZMod K → ℂ)
    (h0 : ξ 0 = 1) (h0' : ξ' 0 = 1)
    (h : ∀ j, ξ (j - (lam : ZMod K)) = c * ξ j / α j)
    (h' : ∀ j, ξ' (j - (lam : ZMod K)) = c * ξ' j / α j) :
    ξ' = ξ := by
  have he (n : ℕ) : ξ' (point lam n) = ξ (point lam n) := by
    induction n with
    | zero => rw [point_zero, h0, h0']
    | succ n ih => rw [point_succ, h', h, ih]
  funext j
  simpa only [point_idx] using he (idx lam j)

end SheetCycle

theorem sheet_weight_cycle : SheetWeightCycle := by
  intro K _ hK lam α hα
  have hr := IsRootOfUnityC.prod Finset.univ α hα
  obtain ⟨c, hc, hcp⟩ := hr.root hK
  let w : ℕ → ℂ := fun n ↦
    ∏ i ∈ Finset.range n, c / α (SheetCycle.point lam i)
  let ξ : ZMod K → ℂ := fun j ↦ w (SheetCycle.idx lam j)
  have hw0 : w 0 = 1 := by simp [w]
  have hwK : w K = 1 := by
    unfold w
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      SheetCycle.prod_points, hcp, div_self hr.ne_zero]
  have hξ0 : ξ 0 = 1 := by
    change w (SheetCycle.idx lam 0) = 1
    rw [SheetCycle.idx_zero, hw0]
  have hw (n : ℕ) (hn : n ≤ K) : ξ (SheetCycle.point lam n) = w n := by
    rcases hn.eq_or_lt with he | hl
    · rw [he, SheetCycle.point_end, hξ0, hwK]
    · change w (SheetCycle.idx lam (SheetCycle.point lam n)) = w n
      rw [SheetCycle.idx_point lam hl]
  have hs (n : ℕ) :
      w (n + 1) = c * w n / α (SheetCycle.point lam n) := by
    unfold w
    rw [Finset.prod_range_succ]
    ring
  have hξ (j : ZMod K) : IsRootOfUnityC (ξ j) := by
    exact IsRootOfUnityC.prod (Finset.range (SheetCycle.idx lam j))
      (fun i ↦ c / α (SheetCycle.point lam i))
      (fun i ↦ hc.div (hα (SheetCycle.point lam i)))
  have hstep (j : ZMod K) :
      ξ (j - (lam : ZMod K)) = c * ξ j / α j := by
    calc
      ξ (j - (lam : ZMod K)) =
          ξ (SheetCycle.point lam (SheetCycle.idx lam j + 1)) := by
            rw [SheetCycle.point_succ, SheetCycle.point_idx]
      _ = w (SheetCycle.idx lam j + 1) :=
        hw _ (SheetCycle.idx_lt lam j)
      _ = c * ξ j / α j := by
        rw [hs, SheetCycle.point_idx]
  refine ⟨c, ξ, hc, hcp, hξ0, hξ, hstep, ?_⟩
  intro ξ' h0' hs'
  exact SheetCycle.unique lam α c ξ ξ' hξ0 h0' hstep hs'

set_option maxHeartbeats 800000 in
-- The two commuting translations involve several dependent function expressions.
theorem balanced_sheet_shifts : BalancedSheetShifts := by
  intro K _ hK lam 𝒳 E _ Reg σ τ sh X Y G₀ p α γ
    hτsh hσsh hX hY hα hγ hτ hσ hnonzero
  obtain ⟨c, ξ, hc, _, hξ0, hξ, hstep, _⟩ :=
    sheet_weight_cycle K hK lam α hα
  let p₀ : E → ℂ := fun u ↦ c * p u
  let G : 𝒳 → ℂ := fun Z ↦ ξ (sh Z) * G₀ Z
  let b : ZMod K → ℂ := fun j ↦ ξ (j + 1) * γ j / (c * ξ j)
  have hb (j : ZMod K) : IsRootOfUnityC (b j) :=
    ((hξ (j + 1)).mul (hγ j)).div (hc.mul (hξ j))
  have hbc (j : ZMod K) : b j * (c * ξ j) = ξ (j + 1) * γ j :=
    div_mul_cancel₀ _ (mul_ne_zero hc.ne_zero (hξ j).ne_zero)
  have ht (Z : 𝒳) (hZ : Z ∈ Reg) : G (Z + τ) = p₀ (X Z) * G Z := by
    change ξ (sh (Z + τ)) * G₀ (Z + τ) =
      c * p (X Z) * (ξ (sh Z) * G₀ Z)
    rw [hτsh, hstep, hτ Z hZ]
    calc
      _ = (c * ξ (sh Z) / α (sh Z) * α (sh Z)) *
          (p (X Z) * G₀ Z) := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ (hα (sh Z)).ne_zero]
        ring
  have hs (Z : 𝒳) (hZ : Z ∈ Reg) :
      G (Z + σ) = b (sh Z) * p₀ (Y Z) * G Z := by
    calc
      G (Z + σ) = b (sh Z) * (c * ξ (sh Z)) * (p (Y Z) * G₀ Z) := by
        change ξ (sh (Z + σ)) * G₀ (Z + σ) = _
        rw [hbc, hσsh, hσ Z hZ]
        ring
      _ = _ := by
        change _ = b (sh Z) * (c * p (Y Z)) * (ξ (sh Z) * G₀ Z)
        ring
  have hconst (j : ZMod K) : b (j - (lam : ZMod K)) = b j := by
    obtain ⟨Z, hZ, hZτ, hZσ, hj, hx, hy, hg⟩ := hnonzero j
    have hn : p₀ (Y Z) * (p₀ (X Z) * G Z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc.ne_zero hy)
        (mul_ne_zero (mul_ne_zero hc.ne_zero hx)
          (mul_ne_zero (hξ (sh Z)).ne_zero hg))
    apply mul_right_cancel₀ hn
    calc
      _ = G (Z + τ + σ) := by
        rw [hs (Z + τ) hZτ, hτsh, hY, ht Z hZ, hj]
        ring
      _ = G (Z + σ + τ) := by rw [add_right_comm]
      _ = _ := by
        rw [ht (Z + σ) hZσ, hX, hs Z hZ, hj]
        ring
  have he := SheetCycle.constant lam b hconst
  have hs' (Z : 𝒳) (hZ : Z ∈ Reg) :
      G (Z + σ) = b 0 * p₀ (Y Z) * G Z := by
    rw [hs Z hZ, he]
  refine ⟨c, b 0, ξ, hc, hb 0, hξ0, hξ, ht, hs', ?_, ?_⟩
  · intro Z hZ
    change (G (Z + τ))⁻¹ = (p₀ (X Z))⁻¹ * (G Z)⁻¹
    rw [ht Z hZ, mul_inv]
  · intro Z hZ
    change (G (Z + σ))⁻¹ = (b 0)⁻¹ * (p₀ (Y Z))⁻¹ * (G Z)⁻¹
    rw [hs' Z hZ, mul_inv, mul_inv]

theorem kappaH_reciprocal (c d₀ : ℤ) (h : ℚ) (n : ℤ) :
    (kappaH c d₀ h n * kappaH c d₀ (-h) (-n))⁻¹ =
      eeT ((c : ℂ) * ((2 - d₀ : ℤ) : ℂ) * (h : ℂ) ^ 2) := by
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (-n) = 1 := by
    rw [← zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), add_neg_cancel, zpow_zero]
  unfold kappaH
  rw [mul_mul_mul_comm, hsign, one_mul, ← eeT_add, ← eeT_neg]
  congr 1
  push_cast
  ring

theorem type_two_sheet_data : TypeTwoSheetData := by
  intro c d₀ l n m q hq h hc _
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hl : (q : ℚ) * h = (l : ℚ) :=
    mul_div_cancel₀ _ hq'
  have hc' : (c : ℂ) * (h : ℂ) = (n : ℂ) := by
    have he := congrArg (fun r : ℚ ↦ (r : ℂ)) hc
    push_cast at he
    exact he
  have hl' : (q : ℂ) * (h : ℂ) = (l : ℂ) := by
    have he := congrArg (fun r : ℚ ↦ (r : ℂ)) hl
    push_cast at he
    exact he
  have hp :
      eeT ((c : ℂ) * ((2 - d₀ : ℤ) : ℂ) * (h : ℂ) ^ 2) ^ q = 1 := by
    rw [eeT_pow_nat]
    calc
      _ = eeT (((c : ℂ) * (h : ℂ)) * ((2 - d₀ : ℤ) : ℂ) *
          ((q : ℂ) * (h : ℂ))) := by
            congr 1
            ring
      _ = eeT ((n * (2 - d₀) * l : ℤ) : ℂ) := by
        rw [hc', hl', Int.cast_mul, Int.cast_mul]
      _ = 1 := eeT_int _
  exact ⟨kappaH_reciprocal c d₀ h n, hp, ⟨q, Nat.pos_of_ne_zero hq, hp⟩⟩

theorem tendsto_velocity {v : ℂ} (hv : v ≠ 0) :
    Tendsto (fun ε : ℂ ↦ v * ε) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hc : ContinuousAt (fun ε : ℂ ↦ v * ε) 0 :=
    continuousAt_const.mul continuousAt_id
  have hm : Set.MapsTo (fun ε : ℂ ↦ v * ε) {0}ᶜ {0}ᶜ := by
    intro ε hε
    exact mul_ne_zero hv hε
  simpa only [mul_zero] using hc.continuousWithinAt.tendsto_nhdsWithin hm

theorem local_order_velocity_ratio {f : ℂ → ℂ} {x₀ v₁ v₂ : ℂ} {ν : ℤ}
    (hf : HasLocalOrder f x₀ ν) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Tendsto (fun ε : ℂ ↦ f (x₀ + v₁ * ε) / f (x₀ + v₂ * ε))
      (𝓝[≠] 0) (𝓝 ((v₁ / v₂) ^ ν)) := by
  obtain ⟨g, hg, hg0, hfg⟩ := hf
  have ht₁ := tendsto_velocity hv₁
  have ht₂ := tendsto_velocity hv₂
  have hg₁ : Tendsto (fun ε : ℂ ↦ g (v₁ * ε)) (𝓝[≠] 0) (𝓝 (g 0)) :=
    hg.tendsto.comp (ht₁.mono_right nhdsWithin_le_nhds)
  have hg₂ : Tendsto (fun ε : ℂ ↦ g (v₂ * ε)) (𝓝[≠] 0) (𝓝 (g 0)) :=
    hg.tendsto.comp (ht₂.mono_right nhdsWithin_le_nhds)
  have hlim :
      Tendsto (fun ε : ℂ ↦ (v₁ / v₂) ^ ν * (g (v₁ * ε) / g (v₂ * ε)))
        (𝓝[≠] 0) (𝓝 ((v₁ / v₂) ^ ν * (g 0 / g 0))) :=
    (hg₁.div hg₂ hg0).const_mul _
  rw [div_self hg0, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [ht₁.eventually hfg, ht₂.eventually hfg,
    self_mem_nhdsWithin] with ε h₁ h₂ hε
  have he : ε ≠ 0 := hε
  change f (x₀ + v₁ * ε) = (v₁ * ε) ^ ν * g (v₁ * ε) at h₁
  change f (x₀ + v₂ * ε) = (v₂ * ε) ^ ν * g (v₂ * ε) at h₂
  rw [h₁, h₂, mul_div_mul_comm, ← div_zpow, mul_div_mul_right _ _ he]

theorem horizontal_multiplier : HorizontalMultiplier := by
  constructor
  · intro f x₀ v₁ v₂ ν hf hv₁ hv₂
    exact local_order_velocity_ratio hf hv₁ hv₂
  · intro p₀ x₀ a β ν G G_shift hp ha he hG hshift
    have hr := local_order_velocity_ratio hp ha (show (1 : ℂ) ≠ 0 from one_ne_zero)
    simp only [one_mul, div_one] at hr
    have hg : Tendsto G (𝓝[≠] 0) (𝓝 (G 0)) :=
      hG.tendsto.mono_left nhdsWithin_le_nhds
    have hs : Tendsto G_shift (𝓝[≠] 0) (𝓝 (G_shift 0)) :=
      hshift.tendsto.mono_left nhdsWithin_le_nhds
    have hl : Tendsto G_shift (𝓝[≠] 0) (𝓝 (β * a ^ ν * G 0)) :=
      ((hr.const_mul β).mul hg).congr' (he.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique hs hl

set_option maxHeartbeats 800000 in
-- The three witnesses share the same nonconstant three-sheet weights.
theorem sheet_correction_witnesses : SheetCorrectionWitnesses := by
  let lam : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  let ξ : ZMod 3 → ℂ := fun j ↦ if j = 2 then -1 else 1
  let α : ZMod 3 → ℂ := fun j ↦ ξ j / ξ (j - (lam : ZMod 3))
  have hξ (j : ZMod 3) : IsRootOfUnityC (ξ j) := by
    unfold ξ
    split
    · exact IsRootOfUnityC.neg_one
    · exact IsRootOfUnityC.one
  have hα (j : ZMod 3) : IsRootOfUnityC (α j) :=
    (hξ j).div (hξ (j - (lam : ZMod 3)))
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ξ 0 = 1 := by
      simp [ξ, show (0 : ZMod 3) ≠ 2 by decide]
    have h2 : ξ 2 = -1 := by simp [ξ]
    let e : ZMod 3 ≃ ZMod 3 :=
      ⟨fun j ↦ j - (lam : ZMod 3), fun j ↦ j + (lam : ZMod 3),
        fun j ↦ sub_add_cancel j _, fun j ↦ add_sub_cancel_right j _⟩
    have he : (∏ j : ZMod 3, ξ (j - (lam : ZMod 3))) =
        ∏ j : ZMod 3, ξ j :=
      Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
    have hn := (IsRootOfUnityC.prod Finset.univ ξ hξ).ne_zero
    refine ⟨lam, α, ξ, 1, rfl, hα, IsRootOfUnityC.one, ?_, h0, hξ, ?_, ?_⟩
    · unfold α
      rw [one_pow, Finset.prod_div_distrib, he, div_self hn]
    · intro j
      change ξ (j - (lam : ZMod 3)) =
        1 * ξ j / (ξ j / ξ (j - (lam : ZMod 3)))
      rw [one_mul, div_div_cancel₀ (hξ j).ne_zero]
    · rw [h0, h2]
      norm_num
  · let h : ℚ := 1 / 3
    have hp := type_two_sheet_data 3 1 1 1 0 3 (by decide)
      (by norm_num) (by norm_num)
    change (3 : ℚ) * h = ((1 : ℤ) : ℚ) ∧
      ((1 - 1 : ℤ) : ℚ) * h = ((0 : ℤ) : ℚ) ∧
      (kappaH 3 1 h 1 * kappaH 3 1 (-h) (-1))⁻¹ =
        eeT ((3 : ℂ) * ((2 - 1 : ℤ) : ℂ) * (h : ℂ) ^ 2) ∧
      (eeT ((3 : ℂ) * ((2 - 1 : ℤ) : ℂ) * (h : ℂ) ^ 2)) ^ 3 = 1 ∧
      eeT ((3 : ℂ) * ((2 - 1 : ℤ) : ℂ) * (h : ℂ) ^ 2) ≠ 1
    refine ⟨by norm_num [h], by norm_num [h], ?_, ?_, ?_⟩
    · simpa [h] using hp.1
    · simpa [h] using hp.2.1
    · have he : (3 : ℂ) * ((2 - 1 : ℤ) : ℂ) * (h : ℂ) ^ 2 = 1 / 3 := by
        norm_num [h]
      rw [he]
      exact eeT_one_third_ne_one
  · let Reg : Set (ℤ × ℤ × ZMod 3) := {Z | Z.1 ≠ 0 ∧ Z.2.1 ≠ 0}
    let σ : ℤ × ℤ × ZMod 3 := (0, 1, 1)
    let τ : ℤ × ℤ × ZMod 3 := (1, 0, -(lam : ZMod 3))
    let Z₀ : ℤ × ℤ × ZMod 3 := (0, 0, 0)
    let sh : ℤ × ℤ × ZMod 3 → ZMod 3 := fun Z ↦ Z.2.2
    let X : ℤ × ℤ × ZMod 3 → ℤ := fun Z ↦ Z.1
    let Y : ℤ × ℤ × ZMod 3 → ℤ := fun Z ↦ Z.2.1
    let p : ℤ → ℂ := fun x ↦ if x = 0 then 0 else 1
    let γ : ZMod 3 → ℂ := fun j ↦ ξ j / ξ (j + 1)
    let G₀ : ℤ × ℤ × ZMod 3 → ℂ := fun Z ↦
      if X Z = 0 ∧ Y Z = 0 then 0 else (ξ (sh Z))⁻¹
    have hτsh (Z : ℤ × ℤ × ZMod 3) :
        sh (Z + τ) = sh Z - (lam : ZMod 3) :=
      (sub_eq_add_neg (sh Z) (lam : ZMod 3)).symm
    have hσsh (Z : ℤ × ℤ × ZMod 3) : sh (Z + σ) = sh Z + 1 := rfl
    have hX (Z : ℤ × ℤ × ZMod 3) : X (Z + σ) = X Z := add_zero (X Z)
    have hY (Z : ℤ × ℤ × ZMod 3) : Y (Z + τ) = Y Z := add_zero (Y Z)
    have hγ (j : ZMod 3) : IsRootOfUnityC (γ j) :=
      (hξ j).div (hξ (j + 1))
    have hmul (j k : ZMod 3) : (ξ k)⁻¹ = ξ j / ξ k * (ξ j)⁻¹ := by
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (hξ j).ne_zero,
        one_mul]
    have hne (Z : ℤ × ℤ × ZMod 3) (hx : X Z ≠ 0) : G₀ Z ≠ 0 := by
      simp [G₀, hx, (hξ (sh Z)).ne_zero]
    have hτ (Z : ℤ × ℤ × ZMod 3) (hZ : Z ∈ Reg) :
        G₀ (Z + τ) = α (sh Z) * p (X Z) * G₀ Z := by
      have hx : X Z ≠ 0 := hZ.1
      have hy : Y Z ≠ 0 := hZ.2
      simpa [G₀, p, α, hτsh, hY, hx, hy] using
        hmul (sh Z) (sh Z - (lam : ZMod 3))
    have hσ (Z : ℤ × ℤ × ZMod 3) (hZ : Z ∈ Reg) :
        G₀ (Z + σ) = γ (sh Z) * p (Y Z) * G₀ Z := by
      have hx : X Z ≠ 0 := hZ.1
      have hy : Y Z ≠ 0 := hZ.2
      simpa [G₀, p, γ, hσsh, hX, hx, hy] using hmul (sh Z) (sh Z + 1)
    have hn (j : ZMod 3) :
        ∃ Z : ℤ × ℤ × ZMod 3, Z ∈ Reg ∧ Z + τ ∈ Reg ∧ Z + σ ∈ Reg ∧
          sh Z = j ∧ p (X Z) ≠ 0 ∧ p (Y Z) ≠ 0 ∧ G₀ Z ≠ 0 := by
      refine ⟨(1, 1, j), ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
      · norm_num [Reg]
      · norm_num [Reg, τ]
      · norm_num [Reg, σ]
      · simp [p, X]
      · simp [p, Y]
      · exact hne _ (by simp [X])
    obtain ⟨c, β, η, hc, hβ, hη0, hη, hG⟩ :=
      balanced_sheet_shifts 3 (by decide) lam (ℤ × ℤ × ZMod 3) ℤ Reg σ τ
        sh X Y G₀ p α γ hτsh hσsh hX hY hα hγ hτ hσ hn
    refine ⟨lam, ℤ × ℤ × ZMod 3, ℤ, inferInstance, Reg, σ, τ, Z₀, sh, X, Y,
      G₀, p, α, γ, c, β, η, ?_, ?_, ?_, hτsh, hσsh, hX, hY, hα, hγ,
      hτ, hσ, hn, hc, hβ, hη0, hη, hG.1, hG.2.1⟩
    · simp [Reg, Z₀]
    · simp [p, X, Z₀]
    · exact hne _ (by simp [X, Z₀, τ])

theorem spec_IX_3_SheetCorrection : Spec_IX_3_SheetCorrection :=
  ⟨sheet_weight_cycle, balanced_sheet_shifts, type_two_sheet_data,
    horizontal_multiplier, sheet_correction_witnesses⟩

set_option maxHeartbeats 1000000 in
-- The amplitude identities expand seven products and their translated arguments.
theorem amplitude_shift_laws : AmplitudeShiftLaws := by
  intro F _ 𝒳 _ Reg E _ σ τ U u X Y G p β hβ hX hY hUX hUY hReg hτ hσ
  let M := fun Z ↦ G Z * G (U - Z)
  let x := fun Z ↦ p (X Z)
  let x' := fun Z ↦ p (u - X Z)
  let y := fun Z ↦ p (Y Z)
  let y' := fun Z ↦ p (u - Y Z)
  let A := fun Z ↦ M Z * x Z * y' Z
  let A' := fun Z ↦ M Z * x' Z * y Z
  let B := fun Z ↦ M Z * x Z * y Z
  let B' := fun Z ↦ M Z * x' Z * y' Z
  have hs (W : 𝒳) (hW : W ∈ Reg) :
      M (W + σ) * y' (W + σ) = M W * y W := by
    have hc := hσ (U - (W + σ)) (hReg _ (hReg W hW).1).2.2.2.2
    rw [show U - (W + σ) + σ = U - W by abel, hUY] at hc
    apply mul_left_cancel₀ hβ
    change β * (G (W + σ) * G (U - (W + σ)) * p (u - Y (W + σ))) =
      β * (G W * G (U - W) * p (Y W))
    rw [hσ W hW, hc]
    ring
  have ht (W : 𝒳) (hW : W ∈ Reg) :
      M (W + τ) * x' (W + τ) = M W * x W := by
    have hc := hτ (U - (W + τ)) (hReg _ (hReg W hW).2.2.1).2.2.2.2
    rw [show U - (W + τ) + τ = U - W by abel, hUX] at hc
    change G (W + τ) * G (U - (W + τ)) * p (u - X (W + τ)) =
      G W * G (U - W) * p (X W)
    rw [hτ W hW, hc]
    ring
  have hx (Z : 𝒳) : x Z = x (Z - σ) := by
    have h := hX (Z - σ)
    rw [sub_add_cancel] at h
    exact congrArg p h
  have hy (Z : 𝒳) : y Z = y (Z - τ) := by
    have h := hY (Z - τ)
    rw [sub_add_cancel] at h
    exact congrArg p h
  have hy' (Z : 𝒳) : y' Z = y' (Z - τ) := by
    have h := hY (Z - τ)
    rw [sub_add_cancel] at h
    exact congrArg (fun v ↦ p (u - v)) h
  have ha (W : 𝒳) (hW : W ∈ Reg) : A W = B (W - σ) := by
    have h := hs (W - σ) (hReg W hW).2.1
    rw [sub_add_cancel] at h
    change M W * x W * y' W = M (W - σ) * x (W - σ) * y (W - σ)
    rw [hx W]
    linear_combination x (W - σ) * h
  have ha' (W : 𝒳) (hW : W ∈ Reg) : A' W = B (W - τ) := by
    have h := ht (W - τ) (hReg W hW).2.2.2.1
    rw [sub_add_cancel] at h
    change M W * x' W * y W = M (W - τ) * x (W - τ) * y (W - τ)
    rw [hy W, h]
  have hb' (W : 𝒳) (hW : W ∈ Reg) : B' W = A (W - τ) := by
    have h := ht (W - τ) (hReg W hW).2.2.2.1
    rw [sub_add_cancel] at h
    change M W * x' W * y' W = M (W - τ) * x (W - τ) * y' (W - τ)
    rw [hy' W, h]
  have hg (W : 𝒳) (hW : W ∈ Reg) :
      G (W + τ) * G (U - W + τ) = M W * x W * x' W := by
    change G (W + τ) * G (U - W + τ) =
      G W * G (U - W) * p (X W) * p (u - X W)
    rw [hτ W hW, hτ (U - W) (hReg W hW).2.2.2.2, hUX]
    ring
  have hδ (Z : 𝒳) (hZ : Z ∈ Reg) : A' Z = A (Z + (σ - τ)) := by
    have hZδ : Z + (σ - τ) ∈ Reg := by
      rw [show Z + (σ - τ) = Z + σ - τ by abel]
      exact (hReg _ (hReg Z hZ).1).2.2.2.1
    rw [ha' Z hZ, ha (Z + (σ - τ)) hZδ,
      show Z + (σ - τ) - σ = Z - τ by abel]
  have hδ' (Z : 𝒳) (hZ : Z ∈ Reg) : B' Z = B (Z - (σ + τ)) := by
    rw [hb' Z hZ, ha (Z - τ) (hReg Z hZ).2.2.2.1,
      show Z - τ - σ = Z - (σ + τ) by abel]
  exact fun Z hZ ↦
    ⟨ha Z hZ, ha' Z hZ, hδ Z hZ, hδ' Z hZ, hg Z hZ, hs Z hZ, ht Z hZ⟩

theorem determinant_identities : DeterminantIdentities := by
  intro R _ x x' y y' D_m D_p J_1 J_2 L_X L_Y M
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
  rintro ⟨rfl, rfl⟩
  ring

theorem odd_div_eight (n : ℤ) (h : n % 4 = 1 ∨ n % 4 = 3) :
    8 ∣ n ^ 2 - 1 := by
  rcases h with h | h
  · have he : n = 4 * (n / 4) + 1 := by omega
    refine ⟨2 * (n / 4) ^ 2 + n / 4, ?_⟩
    linear_combination (n + 4 * (n / 4) + 1) * he
  · have he : n = 4 * (n / 4) + 3 := by omega
    refine ⟨2 * (n / 4) ^ 2 + 3 * (n / 4) + 1, ?_⟩
    linear_combination (n + 4 * (n / 4) + 3) * he

theorem odd_fourier_exponent_step (n : ℤ) :
    ((n + 4) ^ 2 - 1) / 8 = n + 2 + (n ^ 2 - 1) / 8 := by
  have h : (n + 4) ^ 2 - 1 = n ^ 2 - 1 + 8 * (n + 2) := by ring
  omega

theorem odd_fourier_basis_mem (S : ℂ) :
    oddFourierBasis S ∈ oddFourierSpace S := by
  constructor
  · intro n
    have hm : (n + 4) % 4 = n % 4 := by omega
    have he :
        eeT (((((n + 4) ^ 2 - 1) / 8 : ℤ) : ℂ) * S) =
          eeT (((n + 2 : ℤ) : ℂ) * S) *
            eeT ((((n ^ 2 - 1) / 8 : ℤ) : ℂ) * S) := by
      rw [odd_fourier_exponent_step, Int.cast_add, add_mul, eeT_add]
    unfold oddFourierBasis
    rw [hm, he]
    split_ifs <;> ring
  · intro n
    unfold oddFourierBasis
    rw [show (-n) ^ 2 = n ^ 2 by ring]
    split_ifs <;> first | omega | ring

theorem odd_fourier_basis_one (S : ℂ) : oddFourierBasis S 1 = 1 := by
  norm_num [oddFourierBasis, eeT_zero]

theorem odd_fourier_basis_three (S : ℂ) : oddFourierBasis S 3 = -eeT S := by
  norm_num [oddFourierBasis]

theorem odd_fourier_basis_even (S : ℂ) (k : ℤ) :
    oddFourierBasis S (4 * k) = 0 ∧ oddFourierBasis S (4 * k + 2) = 0 := by
  constructor <;> unfold oddFourierBasis <;> split_ifs <;> first | omega | rfl

theorem odd_fourier_vanish {S : ℂ} {c : ℤ → ℂ}
    (hc : c ∈ oddFourierSpace S) (h1 : c 1 = 0) :
    c = 0 := by
  have hneg (z : ℂ) (hz : z = -z) : z = 0 := by
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    linear_combination hz
  have h0 : c 0 = 0 := by
    apply hneg
    simpa only [neg_zero] using hc.2 0
  have h2 : c 2 = 0 := by
    apply hneg
    have h := hc.1 (-2)
    rw [show (-2 : ℤ) + 4 = 2 by norm_num,
      show (-2 : ℤ) + 2 = 0 by norm_num, Int.cast_zero, zero_mul,
      eeT_zero, one_mul, hc.2 2] at h
    exact h
  have h3 : c 3 = 0 := by
    have h := hc.1 (-1)
    rw [show (-1 : ℤ) + 4 = 3 by norm_num, hc.2 1, h1, neg_zero, mul_zero] at h
    exact h
  have hp (n : ℕ) : c (n : ℤ) = 0 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      · have he : (n : ℤ) = ((n - 4 : ℕ) : ℤ) + 4 := by omega
        rw [he, hc.1, ih (n - 4) (by omega), mul_zero]
  funext n
  change c n = 0
  cases n with
  | ofNat n => exact hp n
  | negSucc n =>
    change c (-((n + 1 : ℕ) : ℤ)) = 0
    rw [hc.2, hp, neg_zero]

theorem odd_fourier_formula {S : ℂ} {c : ℤ → ℂ}
    (hc : c ∈ oddFourierSpace S) (n : ℤ) :
    c n = c 1 * oddFourierBasis S n := by
  have hm : c - c 1 • oddFourierBasis S ∈ oddFourierSpace S :=
    (oddFourierSpace S).sub_mem hc
      ((oddFourierSpace S).smul_mem _ (odd_fourier_basis_mem S))
  have h1 : (c - c 1 • oddFourierBasis S) 1 = 0 := by
    change c 1 - c 1 * oddFourierBasis S 1 = 0
    rw [odd_fourier_basis_one, mul_one, sub_self]
  have he := congrFun (odd_fourier_vanish hm h1) n
  change c n - c 1 * oddFourierBasis S n = 0 at he
  exact sub_eq_zero.mp he

noncomputable def oddFourierEquiv (S : ℂ) : oddFourierSpace S ≃ₗ[ℂ] ℂ where
  toFun c := c.val 1
  invFun z := ⟨z • oddFourierBasis S,
    (oddFourierSpace S).smul_mem z (odd_fourier_basis_mem S)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := by
    intro c
    apply Subtype.ext
    funext n
    exact (odd_fourier_formula c.property n).symm
  right_inv := by
    intro z
    change z * oddFourierBasis S 1 = z
    rw [odd_fourier_basis_one, mul_one]

theorem odd_fourier_finrank (S : ℂ) :
    Module.finrank ℂ (oddFourierSpace S) = 1 :=
  (oddFourierEquiv S).finrank_eq.trans (Module.finrank_self ℂ)

theorem section_scalar_multiple {α : Type*} {V : Submodule ℂ (α → ℂ)}
    (ψ : V →ₗ[ℂ] ℂ) (hψ : Function.Injective ψ)
    {d : α → ℂ} (hd : d ∈ V) (hd0 : d ≠ 0)
    (f : α → ℂ) (hf : f ∈ V) :
    ∃ r : ℂ, ∀ x, f x = r * d x := by
  let v : V := ⟨d, hd⟩
  let w : V := ⟨f, hf⟩
  have hv : ψ v ≠ 0 := by
    intro h
    have hv0 := hψ (h.trans (map_zero ψ).symm)
    exact hd0 (congrArg Subtype.val hv0)
  let r := ψ w / ψ v
  have he : w = r • v := by
    apply hψ
    rw [map_smul]
    change ψ w = (ψ w / ψ v) * ψ v
    rw [div_mul_cancel₀ _ hv]
  refine ⟨r, fun x ↦ ?_⟩
  exact congrArg (fun u : V ↦ u.val x) he

theorem odd_section_factor {α : Type*} {S : ℂ}
    {V : Submodule ℂ (α → ℂ)} (φ : V →ₗ[ℂ] oddFourierSpace S)
    (hφ : Function.Injective φ) (R : α → α → ℂ) (d : α → ℂ)
    (hX : ∀ Y, (fun X ↦ R X Y) ∈ V)
    (hY : ∀ X, (fun Y ↦ R X Y) ∈ V)
    (hd : d ∈ V) (hd0 : d ≠ 0) :
    ∃ c_star : ℂ, ∀ X Y, R X Y = c_star * d X * d Y := by
  let ψ := (oddFourierEquiv S).toLinearMap.comp φ
  have hψ : Function.Injective ψ := (oddFourierEquiv S).injective.comp hφ
  obtain ⟨x₀, hx₀⟩ : ∃ x, d x ≠ 0 := by
    by_contra! h
    exact hd0 (funext h)
  obtain ⟨s, hs⟩ :=
    section_scalar_multiple ψ hψ hd hd0 (fun Y ↦ R x₀ Y) (hY x₀)
  refine ⟨s / d x₀, fun X Y ↦ ?_⟩
  obtain ⟨r, hr⟩ :=
    section_scalar_multiple ψ hψ hd hd0 (fun X ↦ R X Y) (hX Y)
  have he : r = s * d Y / d x₀ :=
    (eq_div_iff hx₀).mpr ((hr x₀).symm.trans (hs Y))
  rw [hr X, he]
  ring

theorem odd_section_factorization : OddSectionFactorization := by
  intro S
  refine ⟨odd_fourier_basis_mem S, odd_fourier_basis_one S,
    ?_, odd_fourier_finrank S, ?_⟩
  · intro c hc
    refine ⟨?_, odd_fourier_formula hc⟩
    intro k
    obtain ⟨h0, h2⟩ := odd_fourier_basis_even S k
    constructor
    · rw [odd_fourier_formula hc, h0, mul_zero]
    · rw [odd_fourier_formula hc, h2, mul_zero]
  · intro α V φ hφ R d hX hY hd hd0
    exact odd_section_factor φ hφ R d hX hY hd hd0

theorem contour_cancellation {K : Type*} [Field K] (k t dm dp : K)
    (hs : dm + dp = -2 * (1 + t)) :
    ContourCancellation k t dm dp := by
  intro I A A' B B' JX JY H V c hA hA' hB hB' hJX hJY h
  rw [hA, hA', hB, hB', hJX, hJY, hs] at h
  linear_combination h

namespace PeriodMatrixData

variable {K : Type*} [Field K] (P : PeriodMatrixData K)

theorem cast_det :
    (P.d₀ : K) * (P.g₁ : K) - (P.b : K) * (P.c : K) = 1 := by
  have h := congrArg (fun n : ℤ ↦ (n : K)) P.det_one
  push_cast at h
  exact h

theorem cast_nu :
    (1 : K) - (P.ν : K) * (P.lam : K) = (P.K_sh : K) * (P.k_ν : K) := by
  have h := congrArg (fun n : ℤ ↦ (n : K)) P.div_nu_lam
  push_cast at h
  exact h

theorem cast_f :
    (P.f₀ : K) + (P.ν : K) * (P.b : K) = (P.K_sh : K) * (P.m_S : K) := by
  have h := congrArg (fun n : ℤ ↦ (n : K)) P.div_f0_b
  push_cast at h
  exact h

theorem cast_E :
    (P.E : K) + (P.lam : K) + (P.ν : K) * (P.g₁ : K) =
      (P.K_sh : K) * (P.n_S : K) := by
  have h := congrArg (fun n : ℤ ↦ (n : K)) P.div_E_lam
  push_cast at h
  exact h

theorem denominator :
    (P.K_sh : K) * (P.K_sh : K)⁻¹ = 1 :=
  mul_inv_cancel₀ P.K_sh_ne_zero

theorem inverse_multiplier :
    P.a * ((P.g₁ : K) - (P.c : K) * P.T) = 1 := by
  linear_combination
    (P.g₁ : K) * P.eq_a - (P.c : K) * P.eq_aT + P.cast_det

theorem sigma_relation :
    P.a * (P.S + (P.ν : K) * P.T) + P.T + (P.lam : K) * P.S =
      (P.K_sh : K) * ((P.m_S : K) + (P.n_S : K) * P.S) := by
  linear_combination
    P.eq_aS + (P.ν : K) * P.eq_aT + P.cast_f + P.S * P.cast_E

theorem tau_relation :
    P.a * (1 - (P.ν : K) * (P.lam : K)) * P.T =
      (P.K_sh : K) * (P.k_ν : K) * ((P.b : K) + (P.g₁ : K) * P.S) := by
  linear_combination
    P.a * P.T * P.cast_nu + (P.K_sh : K) * (P.k_ν : K) * P.eq_aT

theorem increment_sum :
    P.deltaCm + P.deltaCp = -2 * (1 + (P.g₁ : K) - (P.c : K) * P.T) := by
  unfold deltaCm deltaCp
  push_cast
  ring

theorem contour_cancel :
    ContourCancellation (P.K_sh : K)
      ((P.g₁ : K) - (P.c : K) * P.T) P.deltaCm P.deltaCp := by
  apply contour_cancellation
  rw [P.increment_sum]
  ring

theorem same_values_of_lifts (D J e : K → K) (u z : K) (j : ℤ)
    (z' : K) (j' m n r s : ℤ)
    (hD : P.DLaw D) (hJ : P.JLaw J e) (he : P.ELaw e)
    (hx : P.X z' j' = P.X z j + (m : K) + (n : K) * P.S)
    (hy : P.Y z' j' = P.Y z j + (r : K) + (s : K) * P.S)
    (hlx : P.LX j' = P.LX j + (n : K))
    (hly : P.LY z' j' = P.LY z j + (s : K)) :
    P.SameValues D J e u z j z' j' := by
  have hm : P.X z' j' - P.Y z' j' =
      P.X z j - P.Y z j + ((m - r : ℤ) : K) + ((n - s : ℤ) : K) * P.S := by
    rw [hx, hy]
    push_cast
    ring
  have hp : P.X z' j' + P.Y z' j' - u =
      P.X z j + P.Y z j - u + ((m + r : ℤ) : K) +
        ((n + s : ℤ) : K) * P.S := by
    rw [hx, hy]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold C_minus
    rw [hm, hD, hlx, hly, Int.cast_sub]
    ring
  · unfold C_plus
    rw [hp, hD, hlx, hly, Int.cast_add]
    ring
  · unfold JX
    rw [hx, hJ, he, hlx]
    ring
  · unfold JY
    rw [hy, hJ, he, hly]
    ring

theorem same_values_one (D J e : K → K) (u z : K) (j : ℤ)
    (hD : P.DLaw D) (hJ : P.JLaw J e) (he : P.ELaw e) :
    P.SameValues D J e u z j (z + 1) j := by
  apply P.same_values_of_lifts D J e u z j (z + 1) j 1 0 P.d₀ P.c hD hJ he
  · unfold X
    push_cast
    ring
  · unfold Y
    linear_combination P.eq_a
  · rw [Int.cast_zero, add_zero]
  · unfold LY
    ring

theorem same_values_sheet (D J e : K → K) (u z : K) (j : ℤ)
    (hD : P.DLaw D) (hJ : P.JLaw J e) (he : P.ELaw e) :
    P.SameValues D J e u z j z (j + P.K_sh) := by
  apply P.same_values_of_lifts D J e u z j z (j + P.K_sh)
    0 (-1) (P.ν * P.b) (P.ν * P.g₁) hD hJ he
  · unfold X S₀
    push_cast
    linear_combination -P.S * P.denominator
  · unfold Y T₀
    push_cast
    linear_combination
      (P.ν : K) * P.eq_aT + P.a * (P.ν : K) * P.T * P.denominator
  · unfold LX
    push_cast
    linear_combination -P.denominator
  · unfold LY
    push_cast
    linear_combination (P.ν : K) * (P.g₁ : K) * P.denominator

theorem X_sigma (z : K) (j : ℤ) :
    P.X (z + P.S₀) (j + 1) = P.X z j := by
  unfold X
  push_cast
  ring

theorem Y_tau (z : K) (j : ℤ) :
    P.Y (z + P.T₀) (j - P.lam) =
      P.Y z j + ((P.k_ν * P.b : ℤ) : K) +
        ((P.k_ν * P.g₁ : ℤ) : K) * P.S := by
  unfold Y T₀
  push_cast
  linear_combination
    (P.K_sh : K)⁻¹ * P.tau_relation +
      (P.k_ν : K) * ((P.b : K) + (P.g₁ : K) * P.S) * P.denominator

theorem JX_increment (J e : K → K) (z : K) (j : ℤ) :
    P.JX J e (z + P.S₀) (j + 1) - P.JX J e z j =
      e (P.X z j) / (P.K_sh : K) := by
  unfold JX
  rw [P.X_sigma]
  unfold LX
  push_cast
  ring

theorem JY_increment (J e : K → K) (z : K) (j : ℤ)
    (hJ : P.JLaw J e) (he : P.ELaw e) :
    P.JY J e (z + P.T₀) (j - P.lam) - P.JY J e z j =
      ((P.g₁ : K) - (P.c : K) * P.T) * e (P.Y z j) / (P.K_sh : K) := by
  unfold JY
  rw [P.Y_tau, hJ, he]
  unfold LY T₀
  push_cast
  linear_combination
    -(P.g₁ : K) * (P.K_sh : K)⁻¹ * e (P.Y z j) * P.cast_nu -
      (P.k_ν : K) * (P.g₁ : K) * e (P.Y z j) * P.denominator

set_option maxHeartbeats 800000 in
-- Normalization combines both period relations with the sheet denominator.
theorem minus_argument (z : K) (j : ℤ) :
    P.X (z + (P.S₀ - P.T₀)) (j + (1 + P.lam)) -
      P.Y (z + (P.S₀ - P.T₀)) (j + (1 + P.lam)) =
    P.X z j - P.Y z j + ((P.k_ν * P.b - P.m_S : ℤ) : K) +
      ((P.k_ν * P.g₁ - P.n_S : ℤ) : K) * P.S := by
  unfold X Y S₀ T₀
  push_cast
  linear_combination
    (P.K_sh : K)⁻¹ * P.tau_relation -
      (P.K_sh : K)⁻¹ * P.sigma_relation +
      ((P.k_ν : K) * ((P.b : K) + (P.g₁ : K) * P.S) -
        ((P.m_S : K) + (P.n_S : K) * P.S)) * P.denominator

set_option maxHeartbeats 800000 in
-- Normalization combines both period relations with the sheet denominator.
theorem plus_argument (u z : K) (j : ℤ) :
    P.X (z + (P.S₀ + P.T₀)) (j + (1 - P.lam)) +
      P.Y (z + (P.S₀ + P.T₀)) (j + (1 - P.lam)) - u =
    P.X z j + P.Y z j - u + ((P.m_S + P.k_ν * P.b : ℤ) : K) +
      ((P.n_S + P.k_ν * P.g₁ : ℤ) : K) * P.S := by
  unfold X Y S₀ T₀
  push_cast
  linear_combination
    (P.K_sh : K)⁻¹ * P.sigma_relation +
      (P.K_sh : K)⁻¹ * P.tau_relation +
      ((P.m_S : K) + (P.n_S : K) * P.S +
        (P.k_ν : K) * ((P.b : K) + (P.g₁ : K) * P.S)) * P.denominator

set_option maxHeartbeats 800000 in
-- The corrected difference uses both integer divisibility relations.
theorem C_minus_increment (D : K → K) (z : K) (j : ℤ) (hD : P.DLaw D) :
    (P.K_sh : K) *
      (P.C_minus D (z + (P.S₀ - P.T₀)) (j + (1 + P.lam)) -
        P.C_minus D z j) = P.deltaCm := by
  unfold C_minus
  rw [P.minus_argument, hD]
  unfold LX LY S₀ T₀ deltaCm
  push_cast
  linear_combination
    (P.g₁ : K) * P.cast_nu - P.cast_E -
      (1 + (P.lam : K) + (P.c : K) * (P.S - P.T) +
        (P.ν : K) * (P.g₁ : K) * (1 + (P.lam : K))) * P.denominator

set_option maxHeartbeats 800000 in
-- The corrected sum uses both integer divisibility relations.
theorem C_plus_increment (D : K → K) (u z : K) (j : ℤ) (hD : P.DLaw D) :
    (P.K_sh : K) *
      (P.C_plus D u (z + (P.S₀ + P.T₀)) (j + (1 - P.lam)) -
        P.C_plus D u z j) = P.deltaCp := by
  unfold C_plus
  rw [P.plus_argument, hD]
  unfold LX LY S₀ T₀ deltaCp
  push_cast
  linear_combination
    P.cast_E + (P.g₁ : K) * P.cast_nu +
      (-(1 - (P.lam : K)) + (P.c : K) * (P.S + P.T) +
        (P.ν : K) * (P.g₁ : K) * (1 - (P.lam : K))) * P.denominator

theorem increments (D J e : K → K) (u : K)
    (hD : P.DLaw D) (hJ : P.JLaw J e) (he : P.ELaw e)
    (z : K) (j : ℤ) : P.IncrementLaws D J e u z j :=
  ⟨P.same_values_one D J e u z j hD hJ he,
    P.same_values_sheet D J e u z j hD hJ he,
    P.JX_increment J e z j,
    P.JY_increment J e z j hJ he,
    P.C_minus_increment D z j hD,
    P.C_plus_increment D u z j hD,
    P.increment_sum⟩

end PeriodMatrixData

theorem period_and_contour_laws : PeriodAndContourLaws := by
  intro K _ P
  exact ⟨P.inverse_multiplier, P.increments, P.contour_cancel⟩

noncomputable def gaussianPeriodMatrix : PeriodMatrixData ℂ where
  K_sh := 2
  K_sh_pos := by decide
  K_sh_ne_zero := by norm_num
  lam := 1
  ν := 1
  d₀ := 0
  c := 1
  b := -1
  g₁ := 0
  f₀ := -1
  E := 1
  k_ν := 0
  m_S := -1
  n_S := 1
  det_one := by norm_num
  div_nu_lam := by norm_num
  div_f0_b := by norm_num
  div_E_lam := by norm_num
  a := Complex.I
  S := Complex.I
  T := Complex.I
  eq_a := by norm_num
  eq_aT := by norm_num [Complex.I_mul_I]
  eq_aS := by norm_num [Complex.I_mul_I]

theorem period_matrix_witness : PeriodMatrixWitness := by
  refine ⟨gaussianPeriodMatrix, rfl, rfl, rfl, rfl, ?_, ?_,
    odd_fourier_basis_one _, odd_fourier_basis_three _⟩
  · change (1 : ℂ) - Complex.I ≠ 0
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  · change (1 : ℂ) + Complex.I ≠ 0
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr

theorem spec_IX_4_OddSectionAndIncrements : Spec_IX_4_OddSectionAndIncrements :=
  ⟨amplitude_shift_laws, determinant_identities, odd_section_factorization,
    period_and_contour_laws, period_matrix_witness⟩

theorem val_unit_zpow_mem {K : Type*} [Field K] {V : ValuationSubring K}
    {a : K} (ha : a ∈ V) (hu : IsUnit (⟨a, ha⟩ : V)) (n : ℤ) :
    a ^ n ∈ V := by
  obtain ⟨u, hu⟩ := hu
  let b : V := ↑(u⁻¹)
  have hab : a * (b : K) = 1 := by
    have h : (⟨a, ha⟩ : V) * b = 1 := by
      rw [← hu]
      exact u.mul_inv
    exact congrArg (fun x : V ↦ (x : K)) h
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hab
    exact zero_ne_one hab
  have hi : a⁻¹ = (b : K) := by
    apply mul_left_cancel₀ ha0
    rw [mul_inv_cancel₀ ha0, hab]
  have hinv : a⁻¹ ∈ V := hi.symm ▸ b.property
  cases n with
  | ofNat n =>
    change a ^ (n : ℤ) ∈ V
    rw [zpow_natCast]
    exact pow_mem ha n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hinv _

theorem cancel_residue_factor {K : Type*} [Field K] (t : K) (ht : t ≠ 0)
    (w d z : K) :
    t * (w * (t⁻¹ * d * z)) = d * (w * z) := by
  calc
    _ = (t * t⁻¹) * (d * (w * z)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul]

namespace CylinderContourInput

variable {K G : Type*} [Field K] {V : ValuationSubring K}
  [AddCommGroup G] [Fintype G] {q : ℕ} (C : CylinderContourInput K V G q)

theorem a_residue :
    IsLocalRing.residue V (⟨C.a, C.a_mem⟩ : V) = 1 := by
  have h : IsLocalRing.residue V (1 - (⟨C.a, C.a_mem⟩ : V)) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr C.one_sub_a_mem_max
  rw [map_sub, map_one] at h
  exact (sub_eq_zero.mp h).symm

theorem neg_a_zpow_mem (n : ℤ) : (-C.a) ^ n ∈ V := by
  let x : V := ⟨C.a, C.a_mem⟩
  have hx : IsLocalRing.residue V x = 1 := C.a_residue
  have hu : IsUnit (-x) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_neg, hx]
    exact neg_ne_zero.mpr one_ne_zero
  exact val_unit_zpow_mem (neg_mem C.a_mem) hu n

theorem B_u_bound (u : G) (W : C.Vert u) : C.ω ^ 2 * C.B_u u W ∈ V := by
  rw [C.vert_sample]
  have he : C.ω ^ 2 * ((-C.a) ^ C.ord_V u W * C.jointGerm u W) =
      (-C.a) ^ C.ord_V u W * (C.ω ^ 2 * C.jointGerm u W) := by
    ring
  rw [he]
  exact mul_mem (C.neg_a_zpow_mem _) (C.jointGerm_bound u W)

theorem final_contour (u : G) : C.Int_H_diff u + C.Int_V_diff u = 0 := by
  let t : K := (C.g₁_mat : K) - (C.c_mat : K) * C.T_val
  let dm : K := ((C.E_mat - 1 - C.g₁_mat : ℤ) : K) -
    (C.c_mat : K) * (C.S_val - C.T_val)
  let dp : K := ((-1 - C.E_mat - C.g₁_mat : ℤ) : K) +
    (C.c_mat : K) * (C.S_val + C.T_val)
  have hs : dm + dp = -2 * (1 + t) := by
    unfold dm dp t
    push_cast
    ring
  exact contour_cancellation (C.K_sh : K) t dm dp hs
    (C.I_0 u) (C.Int_A u) (C.Int_A' u) (C.Int_B u) (C.Int_B' u)
    (C.Int_JX u) (C.Int_JY u) (C.Int_H_diff u) (C.Int_V_diff u)
    (C.c_star u) (C.eq_int_A u) (C.eq_int_A' u)
    (C.eq_int_B u) (C.eq_int_B' u) (C.eq_int_JX u) (C.eq_int_JY u)
    (C.eq_integrated_two_var u)

theorem horizontal_residues (u : G) (N : ℕ)
    (hb : WindingBounds (C.I_u u) N) :
    C.Int_H_diff u =
      (1 - C.a)⁻¹ *
        (∑ x : G, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (windingJump (C.I_u u) x n : K) *
            (C.a ^ C.ord_u u (x, n) * C.G_circ (x, n) *
              C.G_circ (C.comp u (x, n)))) := by
  rw [C.cauchy_res_H u N hb]
  simp only [Finset.mul_sum, cancel_residue_factor C.twopiI C.twopiI_ne_zero,
    C.horiz_sample]

theorem vertical_residues (u : G) :
    let _ : Fintype (C.Vert u) := C.Vert_fin u
    C.Int_V_diff u =
      (1 + C.a)⁻¹ * (∑ W : C.Vert u, (C.w_V u W : K) * C.B_u u W) := by
  let _ : Fintype (C.Vert u) := C.Vert_fin u
  have hv :
      C.Int_V_diff u = C.twopiI *
        (∑ W : C.Vert u, (C.w_V u W : K) *
          (C.twopiI⁻¹ * (1 + C.a)⁻¹ * C.B_u u W)) :=
    C.cauchy_res_V u
  simp only [Finset.mul_sum, cancel_residue_factor C.twopiI C.twopiI_ne_zero] at hv
  simpa only [Finset.mul_sum] using hv

theorem indexed_trace : C.IndexedTrace := by
  intro u N hb
  let _ : Fintype (C.Vert u) := C.Vert_fin u
  have hv :
      C.Int_V_diff u =
        (1 + C.a)⁻¹ * (∑ W : C.Vert u, (C.w_V u W : K) * C.B_u u W) :=
    C.vertical_residues u
  have h := C.final_contour u
  rw [C.horizontal_residues u N hb, hv] at h
  exact h

theorem residue_conclusion : C.ResidueConclusion :=
  ⟨C.final_contour, C.indexed_trace, C.B_u_bound⟩

def toScaledTraceData : ScaledTraceData K V G q where
  q_prime := C.q_prime
  q_ne_two := C.q_ne_two
  char_res := C.char_res
  a := C.a
  a_mem := C.a_mem
  one_sub_a_ne_zero := C.one_sub_a_ne_zero
  one_add_a_ne_zero := C.one_add_a_ne_zero
  one_sub_a_mem_max := C.one_sub_a_mem_max
  ω := C.ω
  ω_ne_zero := C.ω_ne_zero
  β := C.β
  β_mem := C.β_mem
  β_inv_mem := C.β_inv_mem
  G_circ := C.G_circ
  χ := C.χ
  nu := C.nu
  χ_ne_zero := C.χ_ne_zero
  χ_mem := C.χ_mem
  χ_inv_mem := C.χ_inv_mem
  χ_shift := C.χ_shift
  G_circ_shift := C.G_circ_shift
  G_circ_bound := C.G_circ_bound
  U_n := C.U_n
  comp := C.comp
  comp_proj := C.comp_proj
  χ_comp := C.χ_comp
  ord_u := C.ord_u
  I_u := C.I_u
  I_u_bound := C.I_u_bound
  Vert := C.Vert
  Vert_fin := C.Vert_fin
  w_V := C.w_V
  B_u := C.B_u
  B_u_bound := C.B_u_bound
  trace_eq := C.indexed_trace

theorem scaled_trace_conclusion : C.toScaledTraceData.Conclusion :=
  C.toScaledTraceData.scaled_trace_convolution

theorem module_a_support {h : ℕ} (hh : 1 ≤ h)
    (hg : HasCyclicQPrimary G q h) (g x : G) (hx : q • x = 0) :
    let _ : NeZero q := ⟨C.q_prime.ne_zero⟩
    CosetSupport q C.toScaledTraceData.f g x := by
  let _ : Fact q.Prime := ⟨C.q_prime⟩
  let _ : CharP (IsLocalRing.ResidueField V) q := C.char_res
  exact primary_support hh hg C.scaled_trace_conclusion.2.1 g x hx

theorem scaled_conclusion : C.ScaledConclusion := by
  refine ⟨C.toScaledTraceData, rfl, rfl, rfl, rfl, rfl,
    C.scaled_trace_conclusion, ?_⟩
  intro h hh hg g x hx
  exact C.module_a_support hh hg g x hx

end CylinderContourInput

namespace ThreeSheetTrace

def winding : ZMod 3 × ℤ → ℤ :=
  fun Z ↦ if 0 ≤ Z.2 then 1 else 0

theorem winding_bounds : WindingBounds winding 1 := by
  intro x n
  constructor
  · intro hn
    have h : ¬0 ≤ n := by omega
    simp [winding, h]
  · intro hn
    have h : 0 ≤ n := by omega
    simp [winding, h]

theorem horizontal_sum {N : ℕ} (hb : WindingBounds winding N) :
    (-4 : ℚ) = 1 *
      (∑ x : ZMod 3, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (windingJump winding x n : ℚ) *
          ((1 : ℚ)⁻¹ * (1 - 4)⁻¹ * 4)) := by
  have hw (x : ZMod 3) :
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (windingJump winding x n : ℚ) = 1 := by
    exact_mod_cast winding_sum hb x
  have hs (x : ZMod 3) :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (windingJump winding x n : ℚ) * ((1 : ℚ)⁻¹ * (1 - 4)⁻¹ * 4)) =
        (1 : ℚ)⁻¹ * (1 - 4)⁻¹ * 4 := by
    rw [← Finset.sum_mul, hw, one_mul]
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  norm_num

theorem vertical_sum :
    (4 : ℚ) = 1 * (∑ _W : Unit, ((1 : ℤ) : ℚ) *
      ((1 : ℚ)⁻¹ * (1 + 4)⁻¹ * 20)) := by
  rw [Fintype.sum_unique]
  norm_num

theorem four_mem (V : ValuationSubring ℚ) : (4 : ℚ) ∈ V := by
  rw [← map_ofNat V.subtype]
  exact (4 : V).property

theorem negative_five_mem (V : ValuationSubring ℚ) : (-5 : ℚ) ∈ V := by
  apply V.neg_mem
  rw [← map_ofNat V.subtype]
  exact (5 : V).property

theorem four_congruent_one (V : ValuationSubring ℚ)
    [CharP (IsLocalRing.ResidueField V) 3] :
    (⟨1 - (4 : ℚ), V.sub_mem V.one_mem (four_mem V)⟩ : V) ∈
      IsLocalRing.maximalIdeal V := by
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  have he : (⟨1 - (4 : ℚ), V.sub_mem V.one_mem (four_mem V)⟩ : V) =
      -((3 : ℕ) : V) := by
    apply V.subtype_injective
    rw [map_neg, map_natCast]
    change (1 : ℚ) - 4 = -((3 : ℕ) : ℚ)
    norm_num
  rw [he, map_neg, map_natCast, CharP.cast_eq_zero (IsLocalRing.ResidueField V) 3,
    neg_zero]

set_option maxHeartbeats 1000000 in
-- The concrete input checks every valuation, sample and contour field.
noncomputable def input (V : ValuationSubring ℚ)
    [CharP (IsLocalRing.ResidueField V) 3] :
    CylinderContourInput ℚ V (ZMod 3) 3 where
  q_prime := by decide
  q_ne_two := by decide
  char_res := inferInstance
  a := 4
  a_mem := four_mem V
  one_sub_a_ne_zero := by norm_num
  one_add_a_ne_zero := by norm_num
  one_sub_a_mem_max := four_congruent_one V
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
  χ_inv_mem := by
    intro Z
    change (1 : ℚ)⁻¹ ∈ V
    rw [inv_one]
    exact V.one_mem
  χ_shift := by
    intro x n
    exact (one_mul (1 : ℚ)).symm
  G_circ_shift := by
    intro x n
    norm_num
  G_circ_bound := by
    intro Z
    exact mul_mem V.one_mem V.one_mem
  U_n := fun _ ↦ 0
  comp := fun u Z ↦ (u - Z.1, -Z.2)
  comp_proj := fun _ _ ↦ rfl
  χ_comp := by
    intro u Z
    exact one_mul (1 : ℚ)
  ord_u := fun _ _ ↦ 1
  I_u := fun _ ↦ winding
  I_u_bound := fun _ ↦ ⟨1, winding_bounds⟩
  Vert := fun _ ↦ Unit
  Vert_fin := fun _ ↦ inferInstance
  w_V := fun _ _ ↦ 1
  ord_V := fun _ _ ↦ 1
  jointGerm := fun _ _ ↦ -5
  jointGerm_bound := by
    intro u W
    exact mul_mem (pow_mem V.one_mem 2) (negative_five_mem V)
  A_u := fun _ _ ↦ 4
  B_u := fun _ _ ↦ 20
  horiz_sample := by
    intro u Z
    norm_num
  vert_sample := by
    intro u W
    norm_num
  K_sh := 1
  K_sh_ne_zero := by norm_num
  c_mat := 1
  g₁_mat := 1
  E_mat := 2
  S_val := 2
  T_val := 3
  twopiI := 1
  twopiI_ne_zero := one_ne_zero
  I_0 := fun _ ↦ 1
  Int_A := fun _ ↦ 1
  Int_A' := fun _ ↦ 1
  Int_B := fun _ ↦ 1
  Int_B' := fun _ ↦ 1
  Int_JX := fun _ ↦ -2
  Int_JY := fun _ ↦ 4
  Int_H_diff := fun _ ↦ -4
  Int_V_diff := fun _ ↦ 4
  c_star := fun _ ↦ 7
  eq_int_A := fun _ ↦ rfl
  eq_int_A' := fun _ ↦ rfl
  eq_int_B := fun _ ↦ rfl
  eq_int_B' := fun _ ↦ rfl
  eq_int_JX := by
    intro u
    norm_num
  eq_int_JY := by
    intro u
    norm_num
  eq_integrated_two_var := by
    intro u
    norm_num
  cauchy_res_H := fun _ _ hb ↦ horizontal_sum hb
  cauchy_res_V := fun _ ↦ vertical_sum

theorem scaled_value_one (V : ValuationSubring ℚ)
    [CharP (IsLocalRing.ResidueField V) 3] (x : ZMod 3) :
    (input V).toScaledTraceData.scaledVal (x, 0) = 1 := by
  apply Subtype.ext
  change (1 : ℚ) * 1 * (1 : ℚ)⁻¹ = 1
  norm_num

theorem residue_value_one (V : ValuationSubring ℚ)
    [CharP (IsLocalRing.ResidueField V) 3] (x : ZMod 3) :
    (input V).toScaledTraceData.f x = 1 := by
  rw [ScaledTraceData.f, scaled_value_one, map_one]

theorem primary : HasCyclicQPrimary (ZMod 3) 3 1 := by
  exact primary_zmod_pow 3 1

end ThreeSheetTrace

theorem residue_trace_witness : ResidueTraceWitness := by
  obtain ⟨V, hV⟩ := rational_three_place
  let _ : CharP (IsLocalRing.ResidueField V) 3 := hV
  let C := ThreeSheetTrace.input V
  let D := C.toScaledTraceData
  have hf (x : ZMod 3) : D.f x = 1 :=
    ThreeSheetTrace.residue_value_one V x
  have hne : D.f ≠ 0 := by
    intro h
    have he := congrFun h 0
    rw [hf] at he
    exact one_ne_zero he
  have hx : (3 : ℕ) • (1 : ZMod 3) = 0 := by decide
  refine ⟨V, C, D, ThreeSheetTrace.primary, rfl, ?_, ?_, ?_,
    rfl, rfl, hf, hne, C.scaled_trace_conclusion, ?_⟩
  · intro u
    rfl
  · intro u Z
    rfl
  · intro u W
    rfl
  · exact C.module_a_support (h := 1) le_rfl ThreeSheetTrace.primary 0 1 hx

theorem spec_IX_5_ResidueTraceBridge : Spec_IX_5_ResidueTraceBridge := by
  refine ⟨?_, ?_, residue_trace_witness⟩
  · intro K _ V G _ _ q C
    exact C.residue_conclusion
  · intro K _ V G _ _ q C
    exact C.scaled_conclusion

end Hilbert12

end
