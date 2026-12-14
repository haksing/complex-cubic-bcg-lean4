module

public import Hilbert12.Spec
public import Mathlib

@[expose] public section

namespace Hilbert12.EliminationCerts

open Hilbert12.Spec Polynomial
open scoped Matrix

noncomputable section

/-! ### Ascending coefficient lists -/

section Lists

variable {T K : Type} [CommRing K]

private def pick (z : T) : List T → ℕ → T
  | [], _ => z
  | a :: _, 0 => a
  | _ :: l, n + 1 => pick z l n

private theorem coeffList (f : T → K) (z : T) (hz : f z = 0)
    (l : List T) (n : ℕ) :
    (viPoly f l).coeff n = f (pick z l n) := by
  induction l generalizing n with
  | nil => simp [viPoly, pick, hz]
  | cons a l ih =>
    cases n with
    | zero => simp [viPoly, pick]
    | succ n => simp [viPoly, pick, ih]

private theorem coeffBound (f : T → K) (l : List T) (n : ℕ)
    (h : l.length ≤ n) : (viPoly f l).coeff n = 0 := by
  induction l generalizing n with
  | nil => simp [viPoly]
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have ht : l.length ≤ n := Nat.le_of_succ_le_succ h
      simp [viPoly, ih n ht]

private def plusL (p : T → T → T) : List T → List T → List T
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: r => p a b :: plusL p l r

private def timesL (z : T) (p m : T → T → T) (r : List T) : List T → List T
  | [] => []
  | a :: l => plusL p (r.map (m a)) (z :: timesL z p m r l)

private theorem plusP (f : T → K) (p : T → T → T)
    (hp : ∀ a b, f (p a b) = f a + f b) (l r : List T) :
    viPoly f (plusL p l r) = viPoly f l + viPoly f r := by
  induction l generalizing r with
  | nil => simp [plusL, viPoly]
  | cons a l ih =>
    cases r with
    | nil => simp [plusL, viPoly]
    | cons b r =>
      rw [plusL, viPoly, viPoly, viPoly, hp, map_add, ih]
      ring

private theorem scaleP (f : T → K) (m : T → T → T)
    (hm : ∀ a b, f (m a b) = f a * f b) (a : T) (l : List T) :
    viPoly f (l.map (m a)) = C (f a) * viPoly f l := by
  induction l with
  | nil => simp [viPoly]
  | cons b l ih =>
    rw [List.map_cons, viPoly, viPoly, hm, map_mul, ih]
    ring

private theorem timesP (f : T → K) (z : T) (p m : T → T → T) (hz : f z = 0)
    (hp : ∀ a b, f (p a b) = f a + f b)
    (hm : ∀ a b, f (m a b) = f a * f b) (l r : List T) :
    viPoly f (timesL z p m r l) = viPoly f l * viPoly f r := by
  induction l with
  | nil => simp [timesL, viPoly]
  | cons a l ih =>
    rw [timesL, plusP f p hp, scaleP f m hm, viPoly, viPoly, hz, map_zero, ih]
    ring

private def dList (n : ℕ) (l : List K) : List K :=
  match l with
  | [] => []
  | a :: r => a * (n : K) :: dList (n + 1) r

private theorem pickD (n : ℕ) (l : List K) (i : ℕ) :
    pick 0 (dList n l) i = pick 0 l i * ((i + n : ℕ) : K) := by
  induction l generalizing n i with
  | nil => simp [dList, pick]
  | cons a l ih =>
    cases i with
    | zero => simp [dList, pick]
    | succ i =>
      have h : i + (n + 1) = i.succ + n := by omega
      rw [dList, pick, pick, ih, h]

private theorem derivP (a : K) (l : List K) :
    derivative (viPoly id (a :: l)) = viPoly id (dList 1 l) := by
  ext i
  have he := coeffList (id : K → K) 0 rfl
  rw [coeff_derivative, he, he, pick]
  simp [pickD]

private def sumV (l r : List K) := plusL (· + ·) l r
private def prodV (l r : List K) := timesL 0 (· + ·) (· * ·) r l

private theorem sumPV (l r : List K) :
    viPoly id (sumV l r) = viPoly id l + viPoly id r :=
  plusP id (· + ·) (fun _ _ => rfl) l r

private theorem prodPV (l r : List K) :
    viPoly id (prodV l r) = viPoly id l * viPoly id r :=
  timesP id 0 (· + ·) (· * ·) rfl (fun _ _ => rfl) (fun _ _ => rfl) l r

private theorem padP (n : ℕ) : viPoly id (List.replicate n (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, viPoly, ih]

private theorem bezP (a b u v : List K) (n : ℕ)
    (he : sumV (prodV u a) (prodV v b) = 1 :: List.replicate n 0) :
    IsCoprime (viPoly id a) (viPoly id b) := by
  refine ⟨viPoly id u, viPoly id v, ?_⟩
  rw [← prodPV, ← prodPV, ← sumPV, he, viPoly, padP]
  simp

/-! ### Four cubic rows and three quartic rows -/

private def tailForm {R : Type} [CommRing R] (a b d l m n i : R) : R :=
  let t := l - b
  let k := m - a * d
  let j := n + a * a
  let p := i + a * t
  let q := b * i + a * k
  let r := d * i + a * j
  let s := j - d * t
  let v := a * p + b * j - d * k
  let w := k - b * t
  w * (q * q - r * v) + a * (p * p * v - (p + p) * q * s + r * s * s)

set_option maxHeartbeats 3000000 in
-- Eliminate four columns by multiplying the last three rows by an upper Toeplitz block.
private theorem sylReduction {R : Type} [CommRing R] [IsDomain R]
    (a b d l m n i : R) (ha : a ≠ 0) :
    (syl931 a b d l m n i).det = a ^ 2 * tailForm a b d l m n i := by
  let A : Matrix (Fin 4) (Fin 4) R :=
    !![a, b, d, -a; 0, a, b, d; 0, 0, a, b; 0, 0, 0, a]
  let B : Matrix (Fin 4) (Fin 3) R :=
    !![0, 0, 0; -a, 0, 0; d, -a, 0; b, d, -a]
  let G : Matrix (Fin 3) (Fin 4) R :=
    !![a ^ 2, a * l, m, n; 0, a ^ 2, a * l, m; 0, 0, a ^ 2, a * l]
  let H : Matrix (Fin 3) (Fin 3) R := !![i, 0, 0; n, i, 0; m, n, i]
  let L : Matrix (Fin 3) (Fin 4) R :=
    !![-(a ^ 2), -(a * l), -m, -(n + a ^ 2);
       0, -(a ^ 2), -(a * l), -(m - a * d);
       0, 0, -(a ^ 2), -(a * (l - b))]
  let T : Matrix (Fin 3) (Fin 3) R := !![a, b, d; 0, a, b; 0, 0, a]
  have ht : T.det = a ^ 3 := by
    simp [T, Matrix.det_fin_three]
    ring
  have hu : A.IsUpperTriangular := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)
  have hA : A.det = a ^ 4 := by
    rw [Matrix.det_of_isUpperTriangular hu, Fin.prod_univ_four]
    change a * a * a * a = _
    ring
  have hz : L * A + T * G = 0 := by
    apply Matrix.ext
    intro x y
    fin_cases x <;> fin_cases y <;> simp [L, A, T, G] <;> ring
  have hd : (L * B + T * H).det = a * tailForm a b d l m n i := by
    simp [Matrix.det_fin_three, L, B, T, H, tailForm]
    ring
  let E := Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) R) 0 L T
  have hE : E.det = a ^ 3 := by
    rw [show E = Matrix.fromBlocks 1 0 L T from rfl, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, ht]
  change (Matrix.fromBlocks A B G H).det = _
  apply mul_left_cancel₀ (pow_ne_zero 3 ha)
  rw [← hE, ← Matrix.det_mul]
  unfold E
  rw [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul,
    Matrix.zero_mul, add_zero, add_zero, hz, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, ht, hd, hA]
  ring

/-! ### Arithmetic modulo c³ + 2c² + 6c − 1 -/

private def z9 : Coord931 := (0, 0, 0)
private def one9 : Coord931 := (1, 0, 0)

private def plus9 (x y : Coord931) : Coord931 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

private def neg9 (x : Coord931) : Coord931 := (-x.1, -x.2.1, -x.2.2)

private def mul9 (x y : Coord931) : Coord931 :=
  let u := x.2.1 * y.2.2 + x.2.2 * y.2.1
  let v := x.2.2 * y.2.2
  (x.1 * y.1 + u - 2 * v,
   x.1 * y.2.1 + x.2.1 * y.1 - 6 * u + 13 * v,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1 - 2 * u - 2 * v)

private def add9 := plusL plus9
private def opp9 (l : List Coord931) := l.map neg9
private def sub9 (l r : List Coord931) := add9 l (opp9 r)
private def prod9 (l r : List Coord931) := timesL z9 plus9 mul9 r l

local infixl:65 " +₉ " => add9
local infixl:65 " -₉ " => sub9
local infixl:70 " *₉ " => prod9

private theorem readZ (c : K) : read931 c z9 = 0 := by simp [read931, z9]
private theorem readOne (c : K) : read931 c one9 = 1 := by simp [read931, one9]

private theorem addPack (c : K) (l r : List Coord931) :
    pack931 c (l +₉ r) = pack931 c l + pack931 c r := by
  apply plusP (read931 c) plus9
  intro x y
  simp only [read931, plus9, Int.cast_add]
  ring

private theorem oppPack (c : K) (l : List Coord931) :
    pack931 c (opp9 l) = -pack931 c l := by
  have hn (x : Coord931) : read931 c (neg9 x) = -read931 c x := by
    simp only [read931, neg9, Int.cast_neg]
    ring
  unfold pack931 opp9
  induction l with
  | nil => simp [viPoly]
  | cons x l ih =>
    rw [List.map_cons, viPoly, viPoly, hn, map_neg, ih]
    ring

private theorem subPack (c : K) (l r : List Coord931) :
    pack931 c (l -₉ r) = pack931 c l - pack931 c r := by
  rw [sub9, addPack, oppPack, sub_eq_add_neg]

private theorem mulPack (c : K) (hc : c ^ 3 + 2 * c ^ 2 + 6 * c - 1 = 0)
    (l r : List Coord931) :
    pack931 c (l *₉ r) = pack931 c l * pack931 c r := by
  refine timesP (read931 c) z9 plus9 mul9 (readZ c) ?_ ?_ l r
  · intro x y
    simp only [read931, plus9, Int.cast_add]
    ring
  · intro x y
    dsimp only [read931, mul9]
    push_cast
    linear_combination
      -((x.2.1 : K) * (y.2.2 : K) + (x.2.2 : K) * (y.2.1 : K) +
        (c - 2) * (x.2.2 : K) * (y.2.2 : K)) * hc

private def tail9 : List Coord931 :=
  let a := opp9 aData931
  let B : List Coord931 := [z9, z9, (1, 2, 1)]
  let D : List Coord931 := [z9, z9, (-1, 0, 1)]
  let U : List Coord931 := [z9, (1, -5, 0), z9, (-1, -2, -1)]
  let V : List Coord931 := [z9, (1, 2, 1), z9, (-1, 5, 0)]
  let e : List Coord931 := [(-1, 1, 0)]
  let b := U -₉ B
  let d := V +₉ B
  let l := U +₉ U
  let m := U *₉ U +₉ (a +₉ a) *₉ B
  let n := l *₉ B -₉ D *₉ (e *₉ a +₉ (D +₉ D))
  let i := B *₉ B
  let t := l -₉ b
  let k := m -₉ a *₉ d
  let j := n +₉ a *₉ a
  let p := i +₉ a *₉ t
  let q := b *₉ i +₉ a *₉ k
  let r := d *₉ i +₉ a *₉ j
  let s := j -₉ d *₉ t
  let v := a *₉ p +₉ b *₉ j -₉ d *₉ k
  let w := k -₉ b *₉ t
  w *₉ (q *₉ q -₉ r *₉ v) +₉ a *₉ (p *₉ p *₉ v -₉ (p +₉ p) *₉ q *₉ s +₉ r *₉ s *₉ s)

set_option maxHeartbeats 8000000 in
-- Compare all 33 triples in the reduced determinant.
private theorem tailCheck : tail9 = qData931 := by decide +kernel

private def full9 := aData931 *₉ aData931 *₉ qData931

private def mirror9 (l : List Coord931) (n : ℕ) : Prop :=
  l.length = n + 1 ∧ pick z9 l 0 = one9 ∧ pick z9 l n = one9 ∧
  ∀ i : Fin (n + 1), pick z9 l i.val = pick z9 l (n - i.val)

private theorem shape9 [Nontrivial K] (c : K) (l : List Coord931) (n : ℕ)
    (h : mirror9 l n) : reciprocalVI (pack931 c l) n := by
  obtain ⟨hl, h0, hn, hs⟩ := h
  have he := coeffList (read931 c) z9 (readZ c) l
  unfold pack931
  have ht : (viPoly (read931 c) l).coeff n = 1 := by rw [he, hn, readOne]
  have hd : (viPoly (read931 c) l).natDegree = n := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      exact coeffBound _ _ _ (hl.le.trans hk)
    · apply le_natDegree_of_ne_zero
      rw [ht]
      exact one_ne_zero
  have hm : (viPoly (read931 c) l).Monic := by
    change (viPoly (read931 c) l).coeff (viPoly (read931 c) l).natDegree = 1
    rw [hd, ht]
  refine ⟨hm, hd, ?_, hm.ne_zero, ?_⟩
  · rw [he, h0, readOne]
  · intro i
    rw [he, he, hs i]

set_option maxHeartbeats 2500000 in
-- Check the full product including the central coefficient.
private theorem fullCheck :
    mirror9 full9 40 ∧ pick z9 full9 20 = (-3012718466, 12744691895, 40305186823) := by
  unfold mirror9
  decide +kernel

set_option maxHeartbeats 1500000 in
-- Transport the coefficient computation into the polynomial ring.
private theorem factor9 (F : Type) [Field F] (c : F)
    (hc : c ^ 3 + 2 * c ^ 2 + 6 * c - 1 = 0) :
    result931 c = pack931 c aData931 ^ 2 * pack931 c qData931 ∧
    reciprocalVI (pack931 c aData931) 4 ∧ reciprocalVI (pack931 c qData931) 32 ∧
    reciprocalVI (result931 c) 40 := by
  have ha := shape9 c aData931 4 (by unfold mirror9; decide +kernel)
  have hq := shape9 c qData931 32 (by unfold mirror9; decide +kernel)
  have hf : result931 c = pack931 c aData931 ^ 2 * pack931 c qData931 := by
    simp only [result931]
    rw [sylReduction _ _ _ _ _ _ _ (neg_ne_zero.mpr ha.2.2.2.1), neg_sq, ← tailCheck]
    simp only [tail9, mulPack c hc, addPack, subPack, oppPack, tailForm, z9]
  refine ⟨hf, ha, hq, ?_⟩
  have hr := shape9 c full9 40 fullCheck.1
  rw [full9, mulPack c hc, mulPack c hc, ← pow_two, ← hf] at hr
  exact hr

/-! ### Modular certificates for the residual and repeated factors -/

private theorem mapListP (f : T → K) (l : List T) :
    viPoly f l = viPoly id (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change C (f a) + X * viPoly f l = C (f a) + X * viPoly id (l.map f)
    rw [ih]

private def a181 : List (ZMod 181) := [1, 174, 151, 174, 1]

private def q181 : List (ZMod 181) :=
  [1, 125, 137, 154, 131, 141, 174, 141, 91, 24, 179, 34, 7, 82, 120, 18,
   128, 18, 120, 82, 7, 34, 179, 24, 91, 141, 174, 141, 131, 154, 137, 125, 1]

set_option maxHeartbeats 4000000 in
-- The two products have at most 63 coefficients each.
private theorem sqFree181 :
    IsCoprime (viPoly id q181) (derivative (viPoly id q181)) := by
  unfold q181
  rw [derivP]
  refine bezP _ _
    [18, 159, 63, 57, 153, 89, 139, 86, 164, 45, 79, 36, 75, 169, 167, 40,
     66, 6, 58, 23, 114, 97, 134, 157, 73, 36, 63, 20, 76, 125, 35]
    [10, 37, 140, 161, 111, 94, 114, 167, 142, 137, 77, 66, 76, 115, 3, 130,
     30, 178, 167, 139, 75, 122, 48, 100, 64, 17, 109, 105, 133, 176, 138, 129]
    62 ?_
  decide +kernel

set_option maxHeartbeats 1200000 in
-- Specialize the same integral lists that occur in the determinant.
private theorem mod181 :
    let A := pack931 (175 : ZMod 181) aData931
    let Q := pack931 (175 : ZMod 181) qData931
    IsCoprime Q (derivative Q) ∧ IsCoprime Q A ∧ IsCoprime A (derivative A) := by
  have ha : aData931.map (read931 (175 : ZMod 181)) = a181 := by decide +kernel
  have hq : qData931.map (read931 (175 : ZMod 181)) = q181 := by decide +kernel
  simp only [pack931, mapListP (read931 (175 : ZMod 181)), ha, hq]
  refine ⟨sqFree181, ?_, ?_⟩
  · exact bezP q181 a181 [24, 53, 61, 80]
      [158, 44, 142, 143, 2, 94, 25, 139, 150, 6, 105, 155, 178, 19, 62, 58,
       62, 60, 40, 166, 125, 60, 171, 59, 146, 29, 4, 162, 113, 2, 58, 101]
      35 (by decide +kernel)
  · unfold a181
    rw [derivP]
    refine bezP _ _ [103, 68, 67] [118, 33, 1, 119] 6 ?_
    decide +kernel

private theorem copAdd (p q r : K) (h : IsCoprime p q) :
    IsCoprime p (q + p * r) := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨u - v * r, v, by linear_combination h⟩

private theorem repeated181 (A Q : Polynomial (ZMod 181))
    (hq : IsCoprime Q (derivative Q)) (hc : IsCoprime Q A)
    (ha : IsCoprime A (derivative A)) (d : Polynomial (ZMod 181)) :
    (d ∣ A ^ 2 * Q ∧ d ∣ derivative (A ^ 2 * Q)) ↔ d ∣ A := by
  have h2 : IsCoprime A 2 := by
    refine ⟨0, C 91, ?_⟩
    rw [zero_mul, zero_add, mul_two, ← map_add,
      show (91 : ZMod 181) + 91 = 1 by decide, map_one]
  let B := 2 * derivative A * Q + A * derivative Q
  have hb : IsCoprime (A * Q) B := by
    apply IsCoprime.mul_left
    · exact copAdd _ _ _ ((h2.mul_right ha).mul_right hc.symm)
    · have e : B = A * derivative Q + Q * (2 * derivative A) := by unfold B; ring
      rw [e]
      exact copAdd _ _ _ (hc.mul_right hq)
  have e : derivative (A ^ 2 * Q) = A * B := by
    unfold B
    rw [pow_two, derivative_mul, derivative_mul]
    ring
  rw [e, pow_two, mul_assoc]
  constructor
  · rintro ⟨hf, hg⟩
    obtain ⟨u, v, huv⟩ := hb
    have h : A = u * (A * (A * Q)) + v * (A * B) := by
      linear_combination -A * huv
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hf u) (dvd_mul_of_dvd_right hg v)
  · intro h
    exact ⟨dvd_mul_of_dvd_left h _, dvd_mul_of_dvd_left h _⟩

theorem proof_VI1_D931ResultantFactorizationAndMod181 :
    Hilbert12.Spec.Spec_VI1_D931ResultantFactorizationAndMod181 := by
  have hc : (175 : ZMod 181) ^ 3 + 2 * 175 ^ 2 + 6 * 175 - 1 = 0 := by decide
  obtain ⟨hq, hqa, ha⟩ := mod181
  refine ⟨factor9, hc, hq, hqa, ha, ?_⟩
  intro d
  let _ : Fact (Nat.Prime 181) := ⟨by norm_num⟩
  rw [(factor9 (ZMod 181) 175 hc).1]
  exact repeated181 _ _ hq hqa ha d

end Lists

/-! ### The two octics over the sextic algebra -/

private theorem hasComplexRoot (p : Polynomial ℂ) (hn : 0 < p.natDegree) :
    ∃ x : ℂ, p.eval x = 0 := by
  apply IsAlgClosed.exists_root
  intro h
  exact hn.ne' (natDegree_eq_zero_iff_degree_le_zero.mpr h.le)

private theorem witness243 : ∃ x : ℂ, six243 x = 0 := by
  have hd : (six243 (X : Polynomial ℂ)).natDegree = 6 := by
    unfold six243
    compute_degree!
  obtain ⟨x, hx⟩ := hasComplexRoot (six243 X) (by rw [hd]; decide)
  refine ⟨x, ?_⟩
  simpa [six243] using hx

section Octics

variable {K : Type} [Field K]

private theorem octSplit (x d : K) (l : List (List ℤ)) (hd : d ≠ 0)
    (hl : l.length = 9) (ht : horner243 x (pick [] l 8) ≠ 0)
    (hr : (viPoly (horner243 x) l).eval x = 0) :
    splits243 x (oct243 x d l) := by
  have hn : (oct243 x d l).natDegree = 8 := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n h
      rw [oct243, coeff_C_mul, coeffBound (horner243 x) l n (hl.le.trans h), mul_zero]
    · apply le_natDegree_of_ne_zero
      rw [oct243, coeff_C_mul, coeffList (horner243 x) [] rfl]
      exact mul_ne_zero (inv_ne_zero hd) ht
  have he : (oct243 x d l).eval x = 0 := by rw [oct243, eval_mul, hr, mul_zero]
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr (show IsRoot (oct243 x d l) x from he))
  refine ⟨hn, he, q, hq, ?_⟩
  have hne : q ≠ 0 := by
    intro h
    rw [hq, h, mul_zero, natDegree_zero] at hn
    exact absurd hn (by decide)
  rw [hq, natDegree_mul (X_sub_C_ne_zero x) hne, natDegree_X_sub_C] at hn
  omega

private theorem unitSextic (r y j : K) (hr : r ^ 3 = 3)
    (ht : y + j = 1 - 2 * r) (hn : y * j = 1) :
    y ^ 6 - 3 * y ^ 5 + 6 * y ^ 4 + 17 * y ^ 3 + 6 * y ^ 2 - 3 * y + 1 = 0 := by
  have he : y ^ 2 - y + 1 = -2 * r * y := by
    linear_combination y * ht - hn
  calc
    _ = (y ^ 2 - y + 1) ^ 3 + 24 * y ^ 3 := by ring
    _ = 0 := by rw [he]; linear_combination -8 * y ^ 3 * hr

variable [CharZero K]

set_option maxHeartbeats 1200000 in
-- The first cofactor rules out a vanishing leading term at any sextic root.
private theorem pSplit (x : K) (h : six243 x = 0) :
    splits243 x (oct243 x 256 pData243) := by
  unfold six243 at h
  refine octSplit x 256 pData243 (by norm_num) rfl ?_ ?_
  · intro hz
    change horner243 x [9909, -62010, 74025, 110430, -73755, 11070] = 0 at hz
    norm_num [horner243] at hz
    apply (show (18432 : K) ≠ 0 by norm_num)
    linear_combination
      (-1052 + 3195 * x + 3825 * x ^ 2 + 1440 * x ^ 3 - 1915 * x ^ 4 + 335 * x ^ 5) * hz +
      (10442700 - 34237575 * x - 29987325 * x ^ 2 + 23656275 * x ^ 3 - 3708450 * x ^ 4) * h
  · simp only [pData243, viPoly, eval_add, eval_mul, eval_X, eval_C, eval_zero, horner243]
    push_cast
    linear_combination
      (9909 + 33324 * x + 61295 * x ^ 2 + 78694 * x ^ 3 + 90867 * x ^ 4 +
        71184 * x ^ 5 + 36297 * x ^ 6 + 11070 * x ^ 7) * h

set_option maxHeartbeats 1200000 in
-- Independent leading and evaluation certificates for the conjugate reciprocal.
private theorem dSplit (x : K) (h : six243 x = 0) :
    splits243 x (oct243 x 512 dData243) := by
  unfold six243 at h
  refine octSplit x 512 dData243 (by norm_num) rfl ?_ ?_
  · intro hz
    change horner243 x [393048, 126765, -152505, -229590, 141435, -20205] = 0 at hz
    norm_num [horner243] at hz
    apply (show (147456 : K) ≠ 0 by norm_num)
    linear_combination
      (-3 + 65 * x - 355 * x ^ 2 + 685 * x ^ 3 - 315 * x ^ 4 + 45 * x ^ 5) * hz +
      (1326600 - 17208225 * x + 19625850 * x ^ 2 - 7273800 * x ^ 3 + 909225 * x ^ 4) * h
  · simp only [dData243, viPoly, eval_add, eval_mul, eval_X, eval_C, eval_zero, horner243]
    push_cast
    linear_combination
      (161859663 - 159464655 * x - 53617248 * x ^ 2 - 7645363 * x ^ 3 -
        137117 * x ^ 4 - 285378 * x ^ 5 + 366309 * x ^ 6 - 20205 * x ^ 7) * h

set_option maxHeartbeats 1800000 in
-- Coordinates relative to 1,x,x²,x³,x⁴,x⁵. The second root has trace 1-2r.
private theorem stark243 (x : K) (h : six243 x = 0) :
    let r := horner243 x rNum243 / 2
    let z := horner243 x zNum243 / 8
    let y := horner243 x yNum243 / 8
    let j := horner243 x jNum243 / 8
    r ^ 3 = 3 ∧ z ^ 2 + z + 1 = 0 ∧
    y = -z - r + (1 + 2 * z) * r ^ 2 / 3 ∧
    y + j = 1 - 2 * r ∧ y * j = 1 ∧ x * y = -z ∧
    y ^ 6 - 3 * y ^ 5 + 6 * y ^ 4 + 17 * y ^ 3 + 6 * y ^ 2 - 3 * y + 1 = 0 ∧
    splits243 x (oct243 x 256 pData243) ∧ splits243 x (oct243 x 512 dData243) := by
  have hp := pSplit x h
  have hd := dSplit x h
  unfold six243 at h
  let r := horner243 x rNum243 / 2
  let y := horner243 x yNum243 / 8
  let j := horner243 x jNum243 / 8
  have hr : r ^ 3 = 3 := by
    norm_num [r, rNum243, horner243]
    linear_combination
      (976 - 3444 * x - 8190 * x ^ 2 - 6527 * x ^ 3 + 1827 * x ^ 4 + 2703 * x ^ 5 +
        242 * x ^ 6 - 981 * x ^ 7 + 297 * x ^ 8 - 27 * x ^ 9) * h / 8
  have ht : y + j = 1 - 2 * r := by
    norm_num [y, j, r, rNum243, yNum243, jNum243, horner243]
    ring
  have hn : y * j = 1 := by
    norm_num [y, j, yNum243, jNum243, horner243]
    linear_combination (-793 - 816 * x - 261 * x ^ 2 + 432 * x ^ 3 - 81 * x ^ 4) * h / 64
  refine ⟨hr, ?_, ?_, ht, hn, ?_, unitSextic r y j hr ht hn, hp, hd⟩
  · norm_num [zNum243, horner243]
    linear_combination (1009 + 1032 * x + 189 * x ^ 2 - 432 * x ^ 3 + 81 * x ^ 4) * h / 64
  · norm_num [rNum243, yNum243, zNum243, horner243]
    linear_combination
      (-3184 + 8588 * x + 23193 * x ^ 2 + 19537 * x ^ 3 - 4800 * x ^ 4 - 8198 * x ^ 5 -
        774 * x ^ 6 + 2952 * x ^ 7 - 891 * x ^ 8 + 81 * x ^ 9) * h / 48
  · norm_num [yNum243, zNum243, horner243]
    linear_combination 27 * h / 8

end Octics

/-! ### Euclidean and Sylvester certificates over the residue field -/

private theorem linear61 (l : List (ZMod 61)) (h : viPoly id l = 0) :
    viPoly id (27 :: 1 :: l) = X - C 34 := by
  change C (27 : ZMod 61) + X * (C 1 + X * viPoly id l) = _
  rw [h, mul_zero, add_zero, map_one, mul_one,
    show (27 : ZMod 61) = -34 by decide, map_neg]
  ring

private theorem split61 (a q : List (ZMod 61)) (h : a = prodV [27, 1] q) :
    viPoly id a = (X - C 34) * viPoly id q := by
  rw [← linear61 [] rfl, ← prodPV, ← h]

private theorem combine61 (u v : List (ZMod 61))
    (h : sumV (prodV u f61) (prodV v g61) = 27 :: 1 :: List.replicate 13 0) :
    viPoly id u * viPoly id f61 + viPoly id v * viPoly id g61 = X - C 34 := by
  rw [← prodPV, ← prodPV, ← sumPV, h]
  exact linear61 _ (padP 13)

private theorem factors61 :
    let f := viPoly id f61
    let g := viPoly id g61
    let u := viPoly id ([13, 59, 48, 18, 6, 29, 42] : List (ZMod 61))
    let v := viPoly id ([37, 18, 14, 35, 40, 9, 57] : List (ZMod 61))
    f = (X - C 34) * viPoly id [58, 37, 49, 37, 59, 50, 60, 41] ∧
    g = (X - C 34) * viPoly id [39, 47, 17, 17, 0, 40, 43, 34] ∧
    u * f + v * g = X - C 34 := by
  refine ⟨split61 _ _ ?_, split61 _ _ ?_, combine61 _ _ ?_⟩
  all_goals decide +kernel

private def left61 : Matrix (Fin 15) (Fin 15) (ZMod 61) :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     20, 53, 28, 1, 11, 22, 46, 33, 1, 0, 0, 0, 0, 0, 0;
     19, 49, 43, 32, 45, 38, 23, 56, 4, 1, 0, 0, 0, 0, 0;
     20, 56, 59, 46, 30, 46, 42, 7, 1, 52, 1, 0, 0, 0, 0;
     16, 6, 1, 34, 5, 20, 23, 31, 13, 36, 42, 1, 0, 0, 0;
     41, 55, 16, 24, 31, 4, 25, 27, 60, 42, 19, 8, 1, 0, 0;
     35, 11, 8, 42, 40, 59, 24, 32, 17, 47, 32, 55, 59, 1, 0;
     53, 3, 31, 7, 17, 52, 50, 3, 24, 25, 42, 45, 31, 47, 1]

set_option maxHeartbeats 4000000 in
-- The multiplier has no entries above its diagonal.
private theorem leftLower61 (i j : Fin 15) (hij : i < j) : left61 i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

set_option maxHeartbeats 8000000 in
-- Check the strictly lower entries of the product one at a time.
private theorem productUpper61 (i j : Fin 15) (hij : j < i) :
    (left61 * minor61) i j = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide +kernel

set_option maxHeartbeats 5000000 in
-- The two diagonal products determine the minor.
private theorem minorValue : minor61.det = 45 := by
  have hL : left61.IsLowerTriangular := by
    intro i j hij
    exact leftLower61 i j hij
  have hU : (left61 * minor61).IsUpperTriangular := by
    intro i j hij
    exact productUpper61 i j hij
  have hd : left61.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular left61 hL]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    decide +kernel
  rw [← one_mul minor61.det, ← hd, ← Matrix.det_mul, Matrix.det_of_isUpperTriangular hU]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.mul_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide +kernel

set_option maxHeartbeats 1500000 in
-- Orthogonality of all sixteen shifted rows to the descending power vector.
private theorem kernelZero : syl61 * ker61 = 0 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.zero_apply]
  decide +kernel

set_option maxHeartbeats 1500000 in
-- Check both specialization tables and bound the rank in both directions.
theorem proof_VI2_D243EliminantMod61GcdAndSylvester :
    Hilbert12.Spec.Spec_VI2_D243EliminantMod61GcdAndSylvester := by
  let _ : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have hm : minor61.det ≠ 0 := by rw [minorValue]; decide
  have hl := syl61.rank_submatrix_le (Fin.castSucc : Fin 15 → Fin 16)
    (Fin.castSucc : Fin 15 → Fin 16)
  change minor61.rank ≤ syl61.rank at hl
  rw [Matrix.rank_of_det_ne_zero hm, Fintype.card_fin] at hl
  let row : Fin 1 → Fin 16 := fun _ => 15
  have hk : (ker61.submatrix row id).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    change (1 : ZMod 61) ≠ 0
    decide
  have hb := ker61.rank_submatrix_le row id
  rw [Matrix.rank_of_det_ne_zero hk, Fintype.card_fin] at hb
  have hu := Matrix.rank_mul_ge syl61 ker61
  rw [kernelZero, Matrix.rank_zero, Fintype.card_fin] at hu
  have hr : syl61.rank = 15 := by omega
  have hz : syl61.det = 0 := by
    by_contra h
    have he := Matrix.rank_of_det_ne_zero h
    rw [Fintype.card_fin, hr] at he
    exact absurd he (by decide)
  have hn : ker61 ≠ 0 := by
    intro h
    rw [h, Matrix.rank_zero] at hb
    exact absurd hb (by decide)
  refine ⟨witness243, @stark243, ?_, factors61, kernelZero, hn, hz, minorValue, hm, hr⟩
  decide +kernel

/-! ### The two rank-two traces -/

private theorem witness23 : ∃ r : ℂ, r ^ 3 - r - 1 = 0 := by
  let p : Polynomial ℂ := X ^ 3 - X - 1
  have hd : p.natDegree = 3 := by unfold p; compute_degree!
  obtain ⟨r, hr⟩ := hasComplexRoot p (by rw [hd]; decide)
  exact ⟨r, by simpa [p] using hr⟩

set_option maxHeartbeats 1200000 in
-- Cofactors of the two sixth-power trace identities have degrees 9 and 15.
private theorem rows23 {R : Type} [CommRing R] (r : R) (h : r ^ 3 - r - 1 = 0) :
    row23 (r - 1) (r ^ 2 - r) (1 + r) (1 - r ^ 2)
      (3 + r - 5 * r ^ 2) (3 + 7 * r - 6 * r ^ 2) ∧
    row23 (r ^ 2 - 1) (r ^ 2 - r) (1 + r) (1 + 3 * r - 3 * r ^ 2)
      (-5 + 3 * r - 3 * r ^ 2) (3 - 37 * r + 14 * r ^ 2) := by
  simp only [row23]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ring
  · linear_combination (3 + r - 3 * r ^ 2 - 2 * r ^ 3) * h
  · linear_combination
      (3 + 10 * r - r ^ 2 - 12 * r ^ 3 - 17 * r ^ 4 + 10 * r ^ 5 +
        18 * r ^ 6 + r ^ 7 - 6 * r ^ 8 - 2 * r ^ 9) * h
  · linear_combination r * h
  · linear_combination
      (-5 + 11 * r - 2 * r ^ 2 - 11 * r ^ 3 - 2 * r ^ 4 + 3 * r ^ 5 + r ^ 6) * h
  · linear_combination
      (3 - 34 * r + 99 * r ^ 2 - 4 * r ^ 3 - 180 * r ^ 4 - 141 * r ^ 5 + 157 * r ^ 6 +
        299 * r ^ 7 - 20 * r ^ 8 - 231 * r ^ 9 - 67 * r ^ 10 + 71 * r ^ 11 + 39 * r ^ 12 -
        4 * r ^ 13 - 6 * r ^ 14 - r ^ 15) * h

private theorem doubleRoot23 {K : Type} [Field K] [CharZero K]
    (r : K) (h : r ^ 3 - r - 1 = 0) (A B : K)
    (hs : 3 * (A + B) = 3 + r - 5 * r ^ 2 - (r ^ 2 - r) ^ 3)
    (hp : 3 * (A * B - 3) = -5 + 3 * r - 3 * r ^ 2 - 1) :
    A = 1 - r ^ 2 ∧ B = 1 - r ^ 2 := by
  have hs' : A + B = 2 * (1 - r ^ 2) := by
    linear_combination (hs + (3 - 4 * r + 3 * r ^ 2 - r ^ 3) * h) / 3
  have hp' : A * B = (1 - r ^ 2) ^ 2 := by
    linear_combination hp / 3 - r * h
  have hz : (A - (1 - r ^ 2)) ^ 2 = 0 := by
    linear_combination A * hs' - hp'
  rw [pow_two, mul_eq_zero, or_self] at hz
  have ha := sub_eq_zero.mp hz
  exact ⟨ha, by linear_combination hs' - ha⟩

set_option maxHeartbeats 1000000 in
-- The multiplier of the linear coefficient gives 10, so cancellation is valid.
theorem proof_VI3_D23TraceFourthPowerReduction :
    Hilbert12.Spec.Spec_VI3_D23TraceFourthPowerReduction := by
  refine ⟨witness23, ?_⟩
  intro K _ _ r h
  let t := 1 - r ^ 2
  let L := 2 * t * (t ^ 2 + t - 1)
  let D := 6 + 2 * t - 8 * t ^ 2 - 2 * t ^ 3
  let U := 4 - r - 2 * r ^ 2
  have hl : L = 4 * r - 2 * r ^ 2 := by
    dsimp only [L, t]
    linear_combination (-2 + 6 * r - 2 * r ^ 3) * h
  have hn : L ≠ 0 := by
    have he : L * (-1 + r + 3 * r ^ 2) = 10 := by
      rw [hl]
      linear_combination (10 - 6 * r) * h
    intro hz
    rw [hz, zero_mul] at he
    exact (show (0 : K) ≠ 10 by norm_num) he
  have hv : L * U + D = -6 + 4 * r := by
    rw [hl]
    dsimp only [U, D, t]
    linear_combination (-4 - 8 * r + 2 * r ^ 3) * h
  have he (T : K) : L * T + D = -6 + 4 * r ↔ T = U := by
    constructor
    · intro ht
      exact mul_left_cancel₀ hn (add_right_cancel (ht.trans hv.symm))
    · rintro rfl
      exact hv
  have hu : U = r ^ 8 - 4 * r ^ 4 + 2 := by
    dsimp only [U]
    linear_combination -(2 - 3 * r + r ^ 2 + r ^ 3 + r ^ 5) * h
  obtain ⟨ha, hb⟩ := rows23 r h
  refine ⟨?_, ?_, ?_, ha, hb, doubleRoot23 r h, ?_, hl, hn, he, hu, ?_, ?_, ?_⟩
  · linear_combination h
  · ring
  · linear_combination h
  · linear_combination
      (-17 + 22 * r - 16 * r ^ 2 + r ^ 3 + 15 * r ^ 4 - 25 * r ^ 5 +
        25 * r ^ 6 - 16 * r ^ 7 + 6 * r ^ 8 - r ^ 9) * h
  · intro S
    rw [show 4 - r - 2 * r ^ 2 = _ from hu]
    ring
  · intro W
    rw [show 4 - r - 2 * r ^ 2 = _ from hu]
    ring
  · intro W hw ht
    have hw4 := (he _).mp ht
    refine ⟨hw4, ?_⟩
    change W ^ 8 - U * W ^ 4 + 1 = 0
    have hi : (W⁻¹) ^ 4 * W ^ 4 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hw, one_pow]
    linear_combination W ^ 4 * hw4 - hi

end

end Hilbert12.EliminationCerts

end
