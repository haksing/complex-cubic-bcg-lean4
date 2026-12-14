module

public import Hilbert12.Spec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Hilbert12.Bernoulli

open Hilbert12.Spec
open scoped BigOperators

noncomputable section

private theorem scale_b33 {K : Type} [Field K] [CharZero K]
    (x a b c t : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (ht : t ≠ 0) :
    b33 (t * x) (t * a) (t * b) (t * c) = b33 x a b c := by
  simp only [b33]
  field_simp

private theorem rotate_b33 {K : Type} [Field K] (x a b c : K) :
    b33 x a b c = b33 x c a b := by
  simp only [b33]
  rw [show a + b + c = c + a + b by ring]
  rw [show a ^ 2 + b ^ 2 + c ^ 2 = c ^ 2 + a ^ 2 + b ^ 2 by ring]
  rw [show a * b * c = c * a * b by ring]

set_option maxHeartbeats 800000 in
-- Cubic three-axis forward difference expansion
private theorem third_difference {K : Type} [Field K] [CharZero K]
    (x a b c : K) :
    fwdDiff (fwdDiff (fwdDiff (fun y => b33 y a b c) a) b) c x =
      6 * (a * b * c) / (a * b * c) := by
  simp only [fwdDiff, b33]
  ring

set_option maxHeartbeats 1200000 in
-- Four-axis forward difference and rational Bernoulli polynomial identities
theorem proof_III1_B33CoreIdentities :
    Hilbert12.Spec.Spec_III1_B33CoreIdentities := by
  constructor
  · intro K _ _ x a b c t d
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [b33]
      ring
    · intro ha hb hc ht
      exact scale_b33 x a b c t ha hb hc ht
    · intro ha hb hc
      simp only [b33, b22]
      field_simp
      ring
    · intro ha hb hc
      simp only [b33]
      field_simp
      ring
    · intro ha hb hc
      rw [third_difference]
      exact (div_eq_iff (mul_ne_zero (mul_ne_zero ha hb) hc)).mpr rfl
    · exact sub_eq_zero.mpr
        ((third_difference (x + d) a b c).trans (third_difference x a b c).symm)
  · norm_num [b33]

private def quartic {K : Type} [Field K] (x a d b c : K) : K :=
  let y := x - (a + d + b + c) / 2
  (y ^ 4 / 4 - (a ^ 2 + d ^ 2 + b ^ 2 + c ^ 2) * y ^ 2 / 8) /
    (a * d * b * c)

private theorem quartic_swap {K : Type} [Field K] (x a d b c : K) :
    quartic x a d b c = quartic x d a b c := by
  simp only [quartic]
  rw [add_comm a d, add_comm (a ^ 2) (d ^ 2), mul_comm a d]

set_option maxHeartbeats 1200000 in
-- Quartic Bernoulli primitive difference expansion
private theorem quartic_step {K : Type} [Field K] [CharZero K]
    (x a d b c : K) (ha : a ≠ 0) (hd : d ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    quartic (x + a) a d b c - quartic x a d b c = b33 x d b c := by
  simp only [quartic, b33]
  field_simp
  ring

private theorem axis_distribution {K : Type} [Field K] [CharZero K]
    (x a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ Finset.range m, b33 (x + (i : K) * a) ((m : K) * a) b c) =
      b33 x a b c := by
  let d := (m : K) * a
  have ht : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hd : d ≠ 0 := mul_ne_zero ht ha
  let F (i : ℕ) := quartic (x + (i : K) * a) a d b c
  calc
    _ = ∑ i ∈ Finset.range m, (F (i + 1) - F i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      dsimp only [F]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      exact (quartic_step (x + (i : K) * a) a d b c ha hd hb hc).symm
    _ = F m - F 0 := Finset.sum_range_sub F m
    _ = b33 x a b c := by
      dsimp only [F]
      rw [Nat.cast_zero, zero_mul, add_zero]
      change quartic (x + d) a d b c - quartic x a d b c = b33 x a b c
      rw [quartic_swap (x + d) a d, quartic_swap x a d]
      exact quartic_step x d a b c hd ha hb hc

private theorem last_distribution {K : Type} [Field K] [CharZero K]
    (x a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ Finset.range m, b33 (x + (i : K) * c) a b ((m : K) * c)) =
      b33 x a b c := by
  calc
    _ = ∑ i ∈ Finset.range m, b33 (x + (i : K) * c) ((m : K) * c) a b := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact rotate_b33 _ _ _ _
    _ = b33 x c a b := axis_distribution x c a b hc ha hb m hm
    _ = b33 x a b c := (rotate_b33 x a b c).symm

private theorem middle_distribution {K : Type} [Field K] [CharZero K]
    (x a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ Finset.range m, b33 (x + (i : K) * b) a ((m : K) * b) c) =
      b33 x a b c := by
  calc
    _ = ∑ i ∈ Finset.range m, b33 (x + (i : K) * b) c a ((m : K) * b) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact rotate_b33 _ _ _ _
    _ = b33 x c a b := last_distribution x c a b hc ha hb m hm
    _ = b33 x a b c := (rotate_b33 x a b c).symm

set_option maxHeartbeats 800000 in
-- Triple-axis nested Finset Raabe sum reduction
theorem proof_III2_B33GeneralDistribution :
    Hilbert12.Spec.Spec_III2_B33GeneralDistribution := by
  intro K _ _ x a b c ha hb hc m hm
  refine ⟨axis_distribution x a b c ha hb hc m hm, ?_⟩
  let t : K := m
  have ht : t ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hta := mul_ne_zero ht ha
  have htb := mul_ne_zero ht hb
  let u (i : ℕ) := t * x + (i : K) * a
  let v (i j : ℕ) := u i + (j : K) * b
  have hs (i j k : ℕ) :
      b33 (x + ((i : K) * a + (j : K) * b + (k : K) * c) / t) a b c =
        b33 (v i j + (k : K) * c) (t * a) (t * b) (t * c) := by
    have he :
        t * (x + ((i : K) * a + (j : K) * b + (k : K) * c) / t) =
          v i j + (k : K) * c := by
      dsimp only [v, u]
      field_simp
      ring
    rw [← scale_b33 _ a b c t ha hb hc ht, he]
  calc
    _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        b33 (v i j) (t * a) (t * b) c := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      calc
        _ = ∑ k ∈ Finset.range m,
            b33 (v i j + (k : K) * c) (t * a) (t * b) (t * c) := by
          apply Finset.sum_congr rfl
          intro k _hk
          exact hs i j k
        _ = b33 (v i j) (t * a) (t * b) c :=
          last_distribution (v i j) (t * a) (t * b) c hta htb hc m hm
    _ = ∑ i ∈ Finset.range m, b33 (u i) (t * a) b c := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact middle_distribution (u i) (t * a) b c hta hb hc m hm
    _ = b33 ((m : K) * x) a b c :=
      axis_distribution (t * x) a b c ha hb hc m hm

private theorem b33_eq_q {K : Type} [Field K] [CharZero K]
    (z t s : K) (ht : t ≠ 0) (hs : s ≠ 0) :
    b33 z t s (-1) = -3 * felderVarchenkoQ z t s := by
  simp only [b33, felderVarchenkoQ]
  field_simp
  ring

private theorem q_distribution {K : Type} [Field K] [CharZero K]
    (z t s : K) (ht : t ≠ 0) (hs : s ≠ 0) (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ Finset.range m,
      felderVarchenkoQ (z + (i : K) * t) ((m : K) * t) s) =
      felderVarchenkoQ z t s := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmt := mul_ne_zero hmK ht
  apply mul_left_cancel₀ (show (-3 : K) ≠ 0 by norm_num)
  rw [Finset.mul_sum, ← b33_eq_q z t s ht hs]
  calc
    _ = ∑ i ∈ Finset.range m,
        b33 (z + (i : K) * t) ((m : K) * t) s (-1) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact (b33_eq_q _ _ _ hmt hs).symm
    _ = b33 z t s (-1) :=
      axis_distribution z t s (-1) ht hs (neg_ne_zero.mpr one_ne_zero) m hm

set_option maxHeartbeats 1200000 in
-- Felder-Varchenko rational phase polynomial normalization
theorem proof_III3_FelderVarchenkoModularity :
    Hilbert12.Spec.Spec_III3_FelderVarchenkoModularity := by
  constructor
  · intro K _ _ z t s ht hs
    refine ⟨b33_eq_q z t s ht hs, ?_, ?_, ?_⟩
    · unfold felderVarchenkoQ
      field_simp
      ring
    · simp only [felderVarchenkoQ, b22]
      field_simp
      ring
    · intro m hm
      exact q_distribution z t s ht hs m hm
  · norm_num [felderVarchenkoQ]

theorem q_forward_difference {K : Type} [Field K] [CharZero K]
    (z t s : K) (ht : t ≠ 0) (hs : s ≠ 0) :
    felderVarchenkoQ (z + 1) t s - felderVarchenkoQ z t s =
      b22 (z + 1) t s := by
  simp only [felderVarchenkoQ, b22]
  field_simp
  ring

private theorem primitive_sequence {M : Type} [AddCommGroup M] (d : ℤ → M) :
    ∃ b : ℤ → M, b 0 = 0 ∧ ∀ n, b (n + 1) + d n = b n := by
  let pos : ℕ → M :=
    Nat.rec (motive := fun _ => M) 0 (fun k v => v - d (k : ℤ))
  let neg : ℕ → M :=
    Nat.rec (motive := fun _ => M) 0 (fun k v => v + d (Int.negSucc k))
  let b : ℤ → M := fun n =>
    match n with
    | Int.ofNat k => pos k
    | Int.negSucc k => neg (k + 1)
  refine ⟨b, rfl, ?_⟩
  intro n
  cases n with
  | ofNat k =>
    change pos k - d (Int.ofNat k) + d (Int.ofNat k) = pos k
    rw [sub_add_cancel]
  | negSucc k =>
    cases k with
    | zero => rfl
    | succ k =>
      have he : Int.negSucc k.succ + 1 = Int.negSucc k := by omega
      exact congrArg (fun z => b z + d (Int.negSucc k.succ)) he

private theorem constant_of_step {M : Type} (f : ℤ → M)
    (hs : ∀ n : ℤ, f (n + 1) = f n) (n : ℤ) :
    f n = f 0 := by
  cases n with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (hs (Int.ofNat k)).trans ih
  | negSucc k =>
    induction k with
    | zero =>
      exact (hs (-1)).symm
    | succ k ih =>
      have he : Int.negSucc k.succ + 1 = Int.negSucc k := by omega
      exact (hs (Int.negSucc k.succ)).symm.trans
        ((congrArg f he).trans ih)

private theorem cyclic_coboundary (M : Type) [AddCommGroup M]
    [DistribMulAction (Multiplicative ℤ) M]
    (f : Multiplicative ℤ → Multiplicative ℤ → M)
    (hc : ∀ g h k, cochainD2 (Multiplicative ℤ) M f g h k = 0)
    (hn : ∀ g, f g 1 = 0 ∧ f 1 g = 0) :
    ∃ b : Multiplicative ℤ → M,
      ∀ g h, cochainD1 (Multiplicative ℤ) M b g h = f g h := by
  let a := Multiplicative.ofAdd (1 : ℤ)
  obtain ⟨u, hu, hstep⟩ :=
    primitive_sequence (fun n : ℤ => f (Multiplicative.ofAdd n) a)
  let b : Multiplicative ℤ → M := fun g => u g.toAdd
  have hb0 : b 1 = 0 := hu
  have hb (g : Multiplicative ℤ) : b (g * a) = b g - f g a := by
    apply eq_sub_iff_add_eq.mpr
    exact hstep g.toAdd
  refine ⟨b, ?_⟩
  intro g h
  let E (r : Multiplicative ℤ) :=
    cochainD1 (Multiplicative ℤ) M b g r - f g r
  have hE (r : Multiplicative ℤ) : E (r * a) = E r := by
    calc
      E (r * a) = E r - cochainD2 (Multiplicative ℤ) M f g r a := by
        dsimp only [E, cochainD1, cochainD2]
        rw [← mul_assoc g r a, hb (g * r), hb r, smul_sub]
        abel
      _ = E r := by rw [hc, sub_zero]
  have hzero : E 1 = 0 := by
    change g • b 1 - b (g * 1) + b g - f g 1 = 0
    rw [hb0, smul_zero, mul_one, zero_sub, neg_add_cancel, (hn g).1, sub_zero]
  apply sub_eq_zero.mp
  have he := constant_of_step
    (fun n : ℤ => E (Multiplicative.ofAdd n))
    (fun n => hE (Multiplicative.ofAdd n)) h.toAdd
  exact he.trans hzero

private def phase (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

private theorem phase_add (x y : ℂ) :
    phase (x + y) = phase x * phase y := by
  unfold phase
  rw [mul_add, Complex.exp_add]

private theorem phase_pow (z : ℂ) (n : ℕ) :
    phase z ^ n = phase ((n : ℂ) * z) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private theorem phase_odd (k : ℤ) :
    phase ((2 * (k : ℂ) + 1) / 2) = -1 := by
  unfold phase
  have he :
      2 * (Real.pi : ℂ) * Complex.I * ((2 * (k : ℂ) + 1) / 2) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (Real.pi : ℂ) * Complex.I := by
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
  rw [Complex.exp_pi_mul_I, one_zpow, one_mul]

private theorem sign23 (t x : ℂ) :
    let p := -1079 / 13718 - 15223 * t / 137180 - 1859 * t ^ 2 / 34295
    let q := 12715 / 288078 - 15223 * t / 144039 - 7436 * t ^ 2 / 144039
    (x ^ 8 * phase (-7 * q)) ^ 3 = -((x ^ 6 * phase (-5 * p)) ^ 4) := by
  let p := -1079 / 13718 - 15223 * t / 137180 - 1859 * t ^ 2 / 34295
  let q := 12715 / 288078 - 15223 * t / 144039 - 7436 * t ^ 2 / 144039
  change (x ^ 8 * phase (-7 * q)) ^ 3 = -((x ^ 6 * phase (-5 * p)) ^ 4)
  have he :
      ((3 : ℕ) : ℂ) * (-7 * q) =
        ((4 : ℕ) : ℂ) * (-5 * p) + (2 * ((-3 : ℤ) : ℂ) + 1) / 2 := by
    dsimp only [p, q]
    push_cast
    ring
  rw [mul_pow, mul_pow, phase_pow, phase_pow, he, phase_add, phase_odd]
  ring

private theorem sign931 (t B L : ℂ) (hB : B ≠ 0) (hL : L ≠ 0) :
    let p := (11613 - 731 * t + 4115 * t ^ 2) / 41344
    let q := (-22557 + 731 * t - 4115 * t ^ 2) / 41344
    let A := B * phase (p + q)
    A ^ 17 / L = -(B ^ 17 / L) ∧ A ^ 17 / L ≠ B ^ 17 / L := by
  let p := (11613 - 731 * t + 4115 * t ^ 2) / 41344
  let q := (-22557 + 731 * t - 4115 * t ^ 2) / 41344
  let A := B * phase (p + q)
  change A ^ 17 / L = -(B ^ 17 / L) ∧ A ^ 17 / L ≠ B ^ 17 / L
  have he :
      ((17 : ℕ) : ℂ) * (p + q) = (2 * ((-5 : ℤ) : ℂ) + 1) / 2 := by
    dsimp only [p, q]
    push_cast
    ring
  have hs : A ^ 17 / L = -(B ^ 17 / L) := by
    dsimp only [A]
    rw [mul_pow, phase_pow, he, phase_odd, mul_neg_one, neg_div]
  refine ⟨hs, ?_⟩
  rw [hs]
  intro h
  have hz : B ^ 17 / L + B ^ 17 / L = 0 :=
    (congrArg (fun z => z + B ^ 17 / L) h.symm).trans (neg_add_cancel _)
  rw [← two_mul] at hz
  exact mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num)
    (div_ne_zero (pow_ne_zero 17 hB) hL) hz

set_option maxHeartbeats 800000 in
-- Five-part cochain smoothing, H^2(Z, M)=0, orbit product, and Bernoulli signs
theorem proof_III4_CochainSmoothingAndRationalSigns :
    Hilbert12.Spec.Spec_III4_CochainSmoothingAndRationalSigns := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G M _ _ _ n T hT
    let S : M →+ M := n • AddMonoidHom.id M - T
    have hs (g : G) (x : M) : S (g • x) = g • S x := by
      change n • (g • x) - T (g • x) = g • (n • x - T x)
      rw [smul_sub, hT, smul_comm n g]
    constructor
    · intro f g h
      change g • S (f h) - S (f (g * h)) + S (f g) =
        S (g • f h - f (g * h) + f g)
      rw [map_add, map_sub, hs]
    · intro f g h k
      change g • S (f h k) - S (f (g * h) k) +
          S (f g (h * k)) - S (f g h) =
        S (g • f h k - f (g * h) k + f g (h * k) - f g h)
      rw [map_sub, map_add, map_sub, hs]
  · intro M _ _ f hc hn
    exact cyclic_coboundary M f hc hn
  · intro X C H _ _ _ e δ b f w hw
    rw [← Equiv.prod_comp b.symm f, Fintype.prod_sum_type]
    rw [Fintype.prod_prod_type]
    simp [hw]
  · intro t x
    exact sign23 t x
  · intro t B L hB hL
    exact sign931 t B L hB hL

end

end Hilbert12.Bernoulli

end
