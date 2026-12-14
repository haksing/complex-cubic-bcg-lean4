module

public import Mathlib

@[expose] public section

namespace Hilbert12

def addConv {G κ : Type*} [AddCommGroup G] [Fintype G] [CommRing κ]
    (f g : G → κ) : G → κ :=
  fun u ↦ ∑ x : G, f x * g (u - x)

def cosetMap {G : Type*} [AddCommGroup G] {q : ℕ} (g x : G) (t : ZMod q) : G :=
  g + t.val • x

def HasCyclicQPrimary (G : Type*) [AddCommGroup G] [Fintype G] (q h : ℕ) : Prop :=
  ∃ m : ℕ, Fintype.card G = m * q ^ h ∧ Nat.Coprime m q ∧
    ∃ x : G, addOrderOf x = q ^ h

def torsionPart (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {x | m • x = 0}
  zero_mem' := smul_zero m
  add_mem' := by
    intro x y hx hy
    exact (smul_add m x y).trans (by
      rw [show m • x = 0 from hx, show m • y = 0 from hy, zero_add])
  neg_mem' := by
    intro x hx
    exact (smul_neg m x).trans (by rw [show m • x = 0 from hx, neg_zero])

def PrimarySplit (G : Type*) [AddCommGroup G] (q h : ℕ) : Prop :=
  ∃ m : ℕ, Nat.Coprime m q ∧ Nat.card (torsionPart G m) = m ∧
    Nonempty (G ≃+ torsionPart G m × ZMod (q ^ h))

open Classical in
def CosetSupport {G κ : Type*} [AddCommGroup G] [Field κ] (q : ℕ) [NeZero q]
    (f : G → κ) (g x : G) : Prop :=
  (∃ P : Polynomial κ, P.natDegree ≤ (q - 1) / 2 ∧
    ∀ t : ZMod q, P.eval (t.val : κ) = f (cosetMap g x t)) ∧
  ((∃ t : ZMod q, f (cosetMap g x t) ≠ 0) →
    (q + 1) / 2 ≤ (Finset.univ.filter fun t : ZMod q ↦ f (cosetMap g x t) ≠ 0).card)

def Spec_VIII_A1_PrimarySupport : Prop :=
  (∀ (q h : ℕ) (G : Type) [AddCommGroup G] [Fintype G],
    HasCyclicQPrimary G q h → PrimarySplit G q h) ∧
  (∀ (q h : ℕ) [Fact q.Prime], q ≠ 2 → 1 ≤ h →
    ∀ (κ : Type) [Field κ] [CharP κ q] (G : Type) [AddCommGroup G] [Fintype G],
      HasCyclicQPrimary G q h → ∀ f : G → κ, addConv f f = 0 →
      ∀ g x : G, x ≠ 0 → q • x = 0 → CosetSupport q f g x) ∧
  (HasCyclicQPrimary (ZMod 9) 3 2 ∧
    ∃ f : ZMod 9 → ZMod 3, f ≠ 0 ∧ addConv f f = 0)

def Spec_VIII_A2_ReciprocalConstancy : Prop :=
  (∀ (q : ℕ) [Fact q.Prime] (κ : Type) [Field κ] [CharP κ q] (P Q : Polynomial κ),
    P.natDegree + Q.natDegree ≤ q - 1 →
    (∀ t : ZMod q, P.eval (t.val : κ) * Q.eval (t.val : κ) = 1) →
    P * Q = 1 ∧ P.natDegree = 0 ∧ Q.natDegree = 0) ∧
  (∀ (q h : ℕ) [Fact q.Prime], q ≠ 2 → 1 ≤ h →
    ∀ (κ : Type) [Field κ] [CharP κ q] (G : Type) [AddCommGroup G] [Fintype G],
      HasCyclicQPrimary G q h → ∀ f : G → κ, (∀ x, f x ≠ 0) → addConv f f = 0 →
      addConv (fun x ↦ (f x)⁻¹) (fun x ↦ (f x)⁻¹) = 0 →
      ∀ g x : G, q • x = 0 → f (g + x) = f g) ∧
  (HasCyclicQPrimary (ZMod 3) 3 1 ∧
    ∃ f : ZMod 3 → ZMod 3, (∀ x, f x ≠ 0) ∧ addConv f f = 0 ∧
      addConv (fun x ↦ (f x)⁻¹) (fun x ↦ (f x)⁻¹) = 0)

def WindingBounds {G : Type*} (I : G × ℤ → ℤ) (N : ℕ) : Prop :=
  ∀ x : G, ∀ n : ℤ, (n ≤ -(N : ℤ) → I (x, n) = 0) ∧
    ((N : ℤ) ≤ n → I (x, n) = 1)

def windingJump {G : Type*} (I : G × ℤ → ℤ) (x : G) (n : ℤ) : ℤ :=
  I (x, n) - I (x, n - 1)

/-- The finite residue trace of Theorem 3.2, with a chosen lift of each target. -/
structure ScaledTraceData (K : Type*) [Field K] (V : ValuationSubring K)
    (G : Type*) [AddCommGroup G] [Fintype G] (q : ℕ) where
  q_prime : q.Prime
  q_ne_two : q ≠ 2
  char_res : CharP (IsLocalRing.ResidueField V) q
  a : K
  a_mem : a ∈ V
  one_sub_a_ne_zero : 1 - a ≠ 0
  one_add_a_ne_zero : 1 + a ≠ 0
  one_sub_a_mem_max :
    (⟨1 - a, V.sub_mem V.one_mem a_mem⟩ : V) ∈ IsLocalRing.maximalIdeal V
  ω : K
  ω_ne_zero : ω ≠ 0
  β : K
  β_mem : β ∈ V
  β_inv_mem : β⁻¹ ∈ V
  G_circ : G × ℤ → K
  χ : G × ℤ → K
  nu : G × ℤ → ℤ
  χ_ne_zero : ∀ Z, χ Z ≠ 0
  χ_mem : ∀ Z, χ Z ∈ V
  χ_inv_mem : ∀ Z, (χ Z)⁻¹ ∈ V
  χ_shift : ∀ x n, χ (x, n + 1) = β * χ (x, n)
  G_circ_shift : ∀ x n, G_circ (x, n + 1) = β * a ^ nu (x, n) * G_circ (x, n)
  G_circ_bound : ∀ Z, ω * G_circ Z ∈ V
  U_n : G → ℤ
  comp : G → G × ℤ → G × ℤ
  comp_proj : ∀ u Z, (comp u Z).1 = u - Z.1
  χ_comp : ∀ u Z, χ Z * χ (comp u Z) = χ (u, U_n u)
  ord_u : G → G × ℤ → ℤ
  I_u : G → G × ℤ → ℤ
  I_u_bound : ∀ u, ∃ N : ℕ, WindingBounds (I_u u) N
  Vert : G → Type
  Vert_fin : ∀ u, Fintype (Vert u)
  w_V : ∀ u, Vert u → ℤ
  B_u : ∀ u, Vert u → K
  B_u_bound : ∀ u W, ω ^ 2 * B_u u W ∈ V
  trace_eq : ∀ (u : G) (N : ℕ), WindingBounds (I_u u) N →
    letI := Vert_fin u
    (1 - a)⁻¹ *
      (∑ x : G, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (windingJump (I_u u) x n : K) *
          (a ^ ord_u u (x, n) * G_circ (x, n) * G_circ (comp u (x, n)))) +
      (1 + a)⁻¹ * (∑ W : Vert u, (w_V u W : K) * B_u u W) = 0

namespace ScaledTraceData

variable {K G : Type*} [Field K] {V : ValuationSubring K} [AddCommGroup G]
  [Fintype G] {q : ℕ} (D : ScaledTraceData K V G q)

def scaledVal (Z : G × ℤ) : V :=
  ⟨D.ω * D.G_circ Z * (D.χ Z)⁻¹, mul_mem (D.G_circ_bound Z) (D.χ_inv_mem Z)⟩

noncomputable def f (x : G) : IsLocalRing.ResidueField V :=
  IsLocalRing.residue V (D.scaledVal (x, 0))

def Conclusion : Prop :=
  (∀ x n, IsLocalRing.residue V (D.scaledVal (x, n)) = D.f x) ∧
  addConv D.f D.f = 0 ∧
  ∀ x, D.f x ≠ 0 ↔
    (⟨D.ω * D.G_circ (x, 0), D.G_circ_bound (x, 0)⟩ : V) ∉ IsLocalRing.maximalIdeal V

end ScaledTraceData

def Spec_VIII_A3_ScaledTraceConvolution : Prop :=
  (∀ (K : Type) [Field K] (V : ValuationSubring K) (G : Type) [AddCommGroup G]
    [Fintype G] (q : ℕ) (D : ScaledTraceData K V G q), D.Conclusion) ∧
  ∃ (V : ValuationSubring ℚ) (D : ScaledTraceData ℚ V (ZMod 3) 3),
    D.a = 4 ∧ D.ω = 1 ∧ D.β = 1 ∧ (∀ Z, D.G_circ Z = 1 ∧ D.χ Z = 1) ∧
    (∀ x, D.f x = 1) ∧ D.Conclusion

def MinConvWitness (q : ℕ) (P : ZMod q → Prop) : Prop :=
  ∃ (h : ℕ) (κ : Type) (_ : Field κ) (_ : CharP κ q)
    (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (f : G → κ) (g₀ x₀ : G),
    1 ≤ h ∧ HasCyclicQPrimary G q h ∧ addConv f f = 0 ∧ q • x₀ = 0 ∧
    ∀ t : ZMod q, f (cosetMap g₀ x₀ t) ≠ 0 ↔ P t

structure ExtremalDescentData (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (Idx : Type*) (q : ℕ) where
  q_prime : Fact q.Prime
  q_ne_two : q ≠ 2
  B : Idx → Γ
  B_finite : (Set.range B).Finite
  rev : Idx → Idx
  B_rev : ∀ c, B (rev c) = -B c
  shift : Idx → ZMod q → Idx
  shift_zero : ∀ c, shift c 0 = c
  shift_add : ∀ c x y, shift (shift c x) y = shift c (x + y)
  shift_rev : ∀ c x, shift (rev c) x = rev (shift c x)
  ref : Idx → Idx
  B_ref : ∀ c, ∑ x : ZMod q, B (shift c x) = B (ref c)
  conv_at_min : ∀ D : Γ, 0 < D → (∀ c, |B c| ≤ D) → ∀ c, B c = -D →
    MinConvWitness q (fun t ↦ B (shift c t) = -D)

def Spec_VIII_B1_ExtremalDescent : Prop :=
  (∀ (Γ Idx : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (q : ℕ) (E : ExtremalDescentData Γ Idx q), ∀ c, E.B c = 0) ∧
  (∀ (K : Type) [Field K] (V : ValuationSubring K) (G : Type) [AddCommGroup G]
    [Fintype G] (q h : ℕ) (D : ScaledTraceData K V G q) (g₀ x₀ : G)
    (P : ZMod q → Prop), 1 ≤ h → HasCyclicQPrimary G q h → q • x₀ = 0 →
    (∀ t, P t ↔
      (⟨D.ω * D.G_circ (cosetMap g₀ x₀ t, 0),
        D.G_circ_bound (cosetMap g₀ x₀ t, 0)⟩ : V) ∉ IsLocalRing.maximalIdeal V) →
    MinConvWitness q P) ∧
  ∃ E : ExtremalDescentData ℤ (ZMod 3) 3,
    (∀ c t, E.shift c t = c + t) ∧ ∀ c, E.B c = 0

noncomputable def splittingPolynomial : Polynomial (ZMod 3) :=
  Polynomial.X ^ 2 + 1

def Splitting12Example : Prop :=
  Irreducible splittingPolynomial ∧
  Module.finrank (ZMod 3) (AdjoinRoot splittingPolynomial) = 2 ∧
  ∃ u : (AdjoinRoot splittingPolynomial)ˣ,
    (u : AdjoinRoot splittingPolynomial) = 1 + AdjoinRoot.root splittingPolynomial ∧
    Algebra.adjoin (ZMod 3)
      {((1 : ZMod 3), (u : AdjoinRoot splittingPolynomial) ^ 2)} = ⊤ ∧
    u ^ (1 * 1 : ℕ) ≠ 1 ∧ u ^ (1 : ℕ) ≠ 1

def Spec_VIII_B2_DyadicToQAndRemoveK2 : Prop :=
  (∀ (Γ TIdx D8 : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Fintype D8], Fintype.card D8 = 8 →
    ∀ (W : TIdx → Γ) (step : TIdx → TIdx) (trans : TIdx → D8 → TIdx)
      (B : TIdx → D8 → Γ), (∀ t η, B t η = 0) →
      (∀ t η, W (trans t η) - W t = B t η) →
      (∀ t, ∑ η : D8, W (trans t η) = W (step t)) →
      (Set.range W).Finite → ∀ t, W t = 0) ∧
  (∀ (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (k₂ : ℕ), 1 ≤ k₂ → ∀ W_orig W_dyadic v_one : Γ,
    k₂ • W_orig = W_dyadic → W_dyadic = 0 → (2 : ℕ) • v_one = W_orig →
    W_orig = 0 ∧ v_one = 0) ∧
  (∀ (q : ℕ) [Fact q.Prime] (F₂ : Type) [Field F₂] [Algebra (ZMod q) F₂],
    Module.finrank (ZMod q) F₂ = 2 → ∀ (u₁ : (ZMod q)ˣ) (u₂ : F₂ˣ) (k₂ d : ℕ),
    d ∣ q - 1 →
    Algebra.adjoin (ZMod q)
      {((u₁ : ZMod q) ^ (2 * k₂), (u₂ : F₂) ^ (2 * k₂))} = ⊤ →
    u₂ ^ (d * k₂) ≠ 1 ∧ u₂ ^ d ≠ 1) ∧
  (∃ (W : ZMod 3 → ℤ) (k₂ : ℕ) (w v : ℤ),
    Fintype.card (Fin 8) = 8 ∧ (Set.range W).Finite ∧
    (∀ (t : ZMod 3) (η : Fin 8), W (t + (η.val : ZMod 3)) - W t = 0) ∧
    (∀ t : ZMod 3, ∑ η : Fin 8, W (t + (η.val : ZMod 3)) = W (t + 1)) ∧
    (∀ t, W t = 0) ∧ 1 ≤ k₂ ∧ k₂ • w = W 0 ∧ (2 : ℕ) • v = w ∧
    w = 0 ∧ v = 0) ∧
  Splitting12Example

structure TypeIITraceBundle (K : Type*) [Field K] (V : ValuationSubring K)
    (G : Type*) [AddCommGroup G] [Fintype G] (q h : ℕ) where
  q_prime : Fact q.Prime
  q_ne_two : q ≠ 2
  h_pos : 1 ≤ h
  hg : HasCyclicQPrimary G q h
  D_fwd : ScaledTraceData K V G q
  D_inv : ScaledTraceData K V G q
  fwd_ne_zero : ∀ x, D_fwd.f x ≠ 0
  inv_eq : ∀ x, D_inv.f x = (D_fwd.f x)⁻¹
  g₀ : G
  x₀ : G
  hx₀ : q • x₀ = 0
  r : ZMod q → K
  r_zero : r 0 = 1
  r_mem : ∀ i, r i ∈ V
  r_inv_mem : ∀ i, (r i)⁻¹ ∈ V
  c₀ : IsLocalRing.ResidueField V
  c₀_ne_zero : c₀ ≠ 0
  coset_ratio : ∀ i : ZMod q, D_fwd.f (cosetMap g₀ x₀ i) =
    c₀ * (IsLocalRing.residue V ⟨r i, r_mem i⟩) ^ 2 *
      ((IsLocalRing.residue V ⟨r (i + 1), r_mem (i + 1)⟩) *
        (IsLocalRing.residue V ⟨r (i - 1), r_mem (i - 1)⟩))⁻¹

def Spec_VIII_B3_LocalTranslation : Prop :=
  (∀ (q : ℕ) [Fact q.Prime] (κ : Type) [Field κ] [CharP κ q]
    (z : ZMod q → κ) (C : κ), (∀ i, z i ≠ 0) → z 0 = 1 →
    (∀ i, z i ^ 2 = C * z (i + 1) * z (i - 1)) →
    C = 1 ∧ ∀ i, z i = 1) ∧
  (∀ (K : Type) [Field K] (V : ValuationSubring K) (G : Type) [AddCommGroup G]
    [Fintype G] (q h : ℕ) (T : TypeIITraceBundle K V G q h), ∀ i : ZMod q,
    (⟨T.r i - 1, sub_mem (T.r_mem i) V.one_mem⟩ : V) ∈ IsLocalRing.maximalIdeal V) ∧
  (∀ (K : Type) [Field K] (V : ValuationSubring K) (q : ℕ) [Fact q.Prime]
    [CharP (IsLocalRing.ResidueField V) q] (ζ r : K) (hζ : ζ ∈ V) (hr : r ∈ V)
    (m : ℕ), ζ ^ (q ^ m) = 1 →
    (⟨r - 1, sub_mem hr V.one_mem⟩ : V) ∈ IsLocalRing.maximalIdeal V →
    (⟨ζ * r - 1, sub_mem (mul_mem hζ hr) V.one_mem⟩ : V) ∈
      IsLocalRing.maximalIdeal V) ∧
  ∃ (V : ValuationSubring ℚ) (D : ScaledTraceData ℚ V (ZMod 3) 3)
    (T : TypeIITraceBundle ℚ V (ZMod 3) 3 1),
    D.a = 4 ∧ (∀ x, D.f x = 1) ∧ T.D_fwd = D ∧ T.D_inv = D ∧
    T.x₀ = 1 ∧ (∀ i, T.r i = 1) ∧ T.c₀ = 1 ∧
    ∀ i, (⟨T.r i - 1, sub_mem (T.r_mem i) V.one_mem⟩ : V) ∈
      IsLocalRing.maximalIdeal V

def InOneAddMax {L : Type*} [Field L] (V : ValuationSubring L) (x : L) : Prop :=
  ∃ hx : x ∈ V, (⟨x - 1, sub_mem hx V.one_mem⟩ : V) ∈ IsLocalRing.maximalIdeal V

def IsValUnit {L : Type*} [Field L] (V : ValuationSubring L) (x : L) : Prop :=
  x ∈ V ∧ x⁻¹ ∈ V

def ExtendsVal {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V₀ : ValuationSubring K) (V : ValuationSubring L) : Prop :=
  ∀ x : K, algebraMap K L x ∈ V ↔ x ∈ V₀

def Spec_VIII_C1_GaussAlgebraicity : Prop :=
  (∀ (K L : Type) [Field K] [Field L] [Algebra K L] (V₀ : ValuationSubring K),
    ∃ V : ValuationSubring L, ExtendsVal V₀ V) ∧
  (∀ (K L : Type) [Field K] [Field L] [Algebra K L] (V₀ : ValuationSubring K)
    (π : K) (hπ : π ∈ V₀) (x : L), π ≠ 0 →
    (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ → Transcendental K x →
    ∃ V : ValuationSubring L, ExtendsVal V₀ V ∧ IsValUnit V (x / algebraMap K L π) ∧
      ∃ h : x ∈ V, (⟨x, h⟩ : V) ∈ IsLocalRing.maximalIdeal V) ∧
  (∀ (K L : Type) [Field K] [Field L] [Algebra K L] (V₀ : ValuationSubring K)
    (π : K) (hπ : π ∈ V₀) (x : L), π ≠ 0 →
    (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ →
    (∀ V : ValuationSubring L, ExtendsVal V₀ V → IsValUnit V x) → IsAlgebraic K x) ∧
  (∀ (k : Type) [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
    (V₀ : ValuationSubring k) (π : k) (hπ : π ∈ V₀) (x : ℂ), π ≠ 0 →
    (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ →
    (∀ V : ValuationSubring ℂ, ExtendsVal V₀ V → IsValUnit V x) →
    IsAlgebraic k x ∧ IsAlgebraic ℚ x) ∧
  ∃ (V₀ : ValuationSubring ℚ) (V : ValuationSubring ℂ),
    CharP (IsLocalRing.ResidueField V₀) 3 ∧ (3 : ℚ) ∈ V₀.nonunits ∧
    ExtendsVal V₀ V ∧ (3 : ℂ) ∈ V.nonunits

def Spec_VIII_C2_Theorem5_4 : Prop :=
  (∀ (L : Type) [Field L] (V : ValuationSubring L) (G : Type) [Group G] [Fintype G]
    (b : G) (q : ℕ) (F : G → L), 2 ≤ q → (∀ g, F g ≠ 0) →
    (∀ g, InOneAddMax V (F (g * b) / F g ^ q)) →
    ∀ g, IsValUnit V (F g) ∧ ∃ h : F g ^ q - F (g * b) ∈ V,
      (⟨F g ^ q - F (g * b), h⟩ : V) ∈ IsLocalRing.maximalIdeal V) ∧
  (∀ (L : Type) [Field L] (V : ValuationSubring L) (m : ℕ) (Z : Fin m → L),
    (∀ i, InOneAddMax V (Z i)) → InOneAddMax V (∏ i, Z i)) ∧
  (∀ (k : Type) [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
    (V₀ : ValuationSubring k) (π : k) (hπ : π ∈ V₀)
    (G : Type) [Group G] [Fintype G] (b : G) (q m : ℕ) (F : G → ℂ), π ≠ 0 →
    (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ → 2 ≤ q → (∀ g, F g ≠ 0) →
    (∀ V : ValuationSubring ℂ, ExtendsVal V₀ V → ∀ g,
      ∃ Z : Fin m → ℂ, (∀ i, InOneAddMax V (Z i)) ∧ (∏ i, Z i) = F (g * b) / F g ^ q) →
    (∀ g, IsAlgebraic k (F g) ∧ IsAlgebraic ℚ (F g)) ∧
    ∀ (E : Type) [Field E] [Algebra k E] [Algebra E ℂ] [IsScalarTower k E ℂ]
      (F_E : G → E), (∀ g, algebraMap E ℂ (F_E g) = F g) →
      ∀ V_B : ValuationSubring E, ExtendsVal V₀ V_B → ∀ g,
        IsValUnit V_B (F_E g) ∧ ∃ h : F_E g ^ q - F_E (g * b) ∈ V_B,
          (⟨F_E g ^ q - F_E (g * b), h⟩ : V_B) ∈ IsLocalRing.maximalIdeal V_B) ∧
  (∀ (k : Type) [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
    (V₀ : ValuationSubring k) (π : k) (hπ : π ∈ V₀) (G : Type) (F : G → ℂ)
    (m : ℕ), π ≠ 0 → (⟨π, hπ⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ →
    (∀ V : ValuationSubring ℂ, ExtendsVal V₀ V → ∀ g,
      ∃ O : Fin m → ℂ, (∀ i, InOneAddMax V (O i)) ∧ (∏ i, O i) = F g) →
    (∀ g, IsAlgebraic k (F g) ∧ IsAlgebraic ℚ (F g)) ∧
    ∀ (E : Type) [Field E] [Algebra k E] [Algebra E ℂ] [IsScalarTower k E ℂ]
      (F_E : G → E), (∀ g, algebraMap E ℂ (F_E g) = F g) →
      ∀ V_B : ValuationSubring E, ExtendsVal V₀ V_B → ∀ g, InOneAddMax V_B (F_E g)) ∧
  (∀ (K : Type) [Field K] (V : ValuationSubring K) (G : Type) [AddCommGroup G]
    [Fintype G] (q h : ℕ) (T : TypeIITraceBundle K V G q h), ∀ i : ZMod q,
    InOneAddMax V (T.r i)) ∧
  ∃ (V₀ : ValuationSubring ℚ) (V : ValuationSubring ℂ) (F : ZMod 3 → ℂ),
    CharP (IsLocalRing.ResidueField V₀) 3 ∧ (3 : ℚ) ∈ V₀.nonunits ∧ ExtendsVal V₀ V ∧
    (∀ g, F g = 1) ∧
    (∀ W : ValuationSubring ℂ, ExtendsVal V₀ W → ∀ g,
      ∃ Z : Fin 3 → ℂ, (∀ i, InOneAddMax W (Z i)) ∧
        (∏ i, Z i) = F (g + 1) / F g ^ 3 ∧ (∏ i, Z i) = F g) ∧
    ∀ g, IsAlgebraic ℚ (F g) ∧ IsValUnit V (F g) ∧ InOneAddMax V (F g) ∧
      F g ^ 3 - F (g + 1) ∈ V.nonunits

def equivSubgroup {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommGroup G]
    (ρ : (Ω ≃ₐ[k] Ω) →* G) (F : G → Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {τ | ∀ g, τ (F g) = F (g * ρ τ)}
  one_mem' := by
    intro g
    rw [AlgEquiv.one_apply, map_one, mul_one]
  mul_mem' := by
    intro a b ha hb g
    rw [AlgEquiv.mul_apply, hb g, ha (g * ρ b), map_mul, mul_assoc, mul_comm (ρ b)]
  inv_mem' := by
    intro a ha g
    change a.symm (F g) = F (g * ρ a⁻¹)
    apply a.symm_apply_eq.mpr
    rw [ha (g * ρ a⁻¹), map_inv, mul_assoc, inv_mul_cancel, mul_one]

def ArtinReciprocity {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommGroup G]
    (H : IntermediateField k Ω) (σ : G ≃* (H ≃ₐ[k] H)) (F : G → Ω) : Prop :=
  ∃ h1 : F 1 ∈ H, ∀ g : G, F g = ((σ g ⟨F 1, h1⟩ : H) : Ω)

def RestrictsAs {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommGroup G]
    (H : IntermediateField k Ω) (σ : G ≃* (H ≃ₐ[k] H))
    (ρ : (Ω ≃ₐ[k] Ω) →* G) : Prop :=
  ∀ (τ : Ω ≃ₐ[k] Ω) (x : H), τ (x : Ω) = ((σ (ρ τ) x : H) : Ω)

open Classical in
noncomputable def dCoset {Γ : Type*} [Group Γ] [Fintype Γ] (A : Subgroup Γ) :
    Finset Γ :=
  Finset.univ.filter fun t : Γ => t ∉ A

open Classical in
noncomputable def dCore {Γ : Type*} [Group Γ] [Fintype Γ] (A S : Subgroup Γ) :
    Finset Γ :=
  (dCoset A).filter fun t => t ∈ S.normalCore

def CoreDensityGtHalf {Γ : Type*} [Group Γ] [Fintype Γ] (A S : Subgroup Γ) : Prop :=
  ∃ δ : ℝ, 1 / 2 < δ ∧ δ ≤ ((dCore A S).card : ℝ) / ((dCoset A).card : ℝ)

def CosetCongruences {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommGroup G]
    (𝒪 : Type*) [CommRing 𝒪] [IsDedekindDomain 𝒪] [Algebra 𝒪 Ω] [IsFractionRing 𝒪 Ω]
    (ρ : (Ω ≃ₐ[k] Ω) →* G) (A : Subgroup (Ω ≃ₐ[k] Ω)) (F : G → Ω) : Prop :=
  ∀ τ, τ ∉ A → ∀ g, {P : IsDedekindDomain.HeightOneSpectrum 𝒪 |
    P.valuation Ω (τ (F g) - F (g * ρ τ)) < 1}.Infinite

def QuadraticArtinExample : Prop :=
  let L := GaloisField 2 2
  let G := L ≃ₐ[ZMod 2] L
  let _ : CommGroup G := IsCyclic.commGroup
  let H : IntermediateField (ZMod 2) L := ⊤
  let ρ := MonoidHom.id G
  let A : Subgroup G := ⊥
  A.index = 2 ∧ ∃ σ : G ≃* (H ≃ₐ[ZMod 2] H),
    Function.Surjective ρ ∧ RestrictsAs H σ ρ ∧
    ∀ x : L, CoreDensityGtHalf A (equivSubgroup ρ (fun g : G => g x)) ∧
      ArtinReciprocity H σ (fun g : G => g x)

def Spec_VIII_D1_ArtinReciprocity : Prop :=
  (∀ (Γ : Type) [Group Γ] (A S : Subgroup Γ), A.index = 2 →
    (∀ t, t ∉ A → t ∈ S) → S = ⊤) ∧
  (∀ (Γ : Type) [Group Γ] [Fintype Γ] (A S : Subgroup Γ), A.index = 2 →
    2 * (dCoset A).card = Fintype.card Γ ∧
    ((∃ t ∈ dCoset A, t ∈ S.normalCore) → 2 * (dCore A S).card = Nat.card S.normalCore) ∧
    ((dCoset A).card < 2 * (dCore A S).card → S.normalCore = ⊤ ∧ S = ⊤)) ∧
  (∃ A S : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
    A.index = 2 ∧ S ≠ ⊤ ∧ 2 * (dCore A S).card = (dCoset A).card) ∧
  (∀ (𝒪 Ω : Type) [CommRing 𝒪] [IsDedekindDomain 𝒪] [Field Ω]
    [Algebra 𝒪 Ω] [IsFractionRing 𝒪 Ω] (x : Ω),
    {P : IsDedekindDomain.HeightOneSpectrum 𝒪 | P.valuation Ω x < 1}.Infinite → x = 0) ∧
  (∀ (k Ω G : Type) [Field k] [Field Ω] [Algebra k Ω] [FiniteDimensional k Ω]
    [IsGalois k Ω] [CommGroup G] [Fintype G] (H : IntermediateField k Ω)
    (σ : G ≃* (H ≃ₐ[k] H)) (ρ : (Ω ≃ₐ[k] Ω) →* G) (A : Subgroup (Ω ≃ₐ[k] Ω))
    (F : G → Ω), Function.Surjective ρ → RestrictsAs H σ ρ → A.index = 2 →
    (∀ (𝒪 : Type) [CommRing 𝒪] [IsDedekindDomain 𝒪] [Algebra 𝒪 Ω] [IsFractionRing 𝒪 Ω],
      CosetCongruences 𝒪 ρ A F → ArtinReciprocity H σ F) ∧
    (CoreDensityGtHalf A (equivSubgroup ρ F) → ArtinReciprocity H σ F)) ∧
  QuadraticArtinExample

def ResidueDegreeData (r f : ℕ) : Prop :=
  ∃ (k A B E : Type) (_ : Field k) (_ : Field A) (_ : Field B) (_ : Field E)
    (_ : Algebra k A) (_ : Algebra A E) (_ : Algebra k E) (_ : IsScalarTower k A E)
    (_ : Algebra k B) (_ : Algebra B E) (_ : IsScalarTower k B E)
    (_ : FiniteDimensional k A) (_ : FiniteDimensional A E)
    (_ : FiniteDimensional k B) (_ : FiniteDimensional B E) (d : ℕ),
    ¬r ∣ d ∧ Module.finrank k A ∣ d ∧ r ∣ Module.finrank k B ∧ Module.finrank A E = f

open Classical in
def FreshDistribution {H E G T : Type*} [Field H] [Field E] [Algebra H E]
    [CommGroup G] [CommGroup T] [Fintype T] (π : T →* G) (j : G)
    (F : G → Hˣ) (U : T → Eˣ) : Prop :=
  ∀ t, (∏ u : π.ker, (U (t * (u : T)) : E)) =
    algebraMap H E ((F (π t) / F (π t * j⁻¹) : Hˣ) : H)

universe uD vD

structure AuxiliaryUnitLevelData {H : Type uD} {G : Type vD} [Field H] [CommGroup G]
    (j : G) (F : G → Hˣ) (v : Additive (Hˣ) →+ ℤ) : Prop where
  j_sq : j * j = 1
  real_inertia : ∀ g, F (j * g) = (F g)⁻¹
  levels : j ≠ 1 → ∀ (N : ℕ) (g : G),
    ∃ (E : Type uD) (_ : Field E) (_ : Algebra H E) (_ : FiniteDimensional H E)
      (_ : IsGalois H E) (T : Type vD) (_ : CommGroup T) (_ : Fintype T)
      (π : T →* G) (φ : (E ≃ₐ[H] E) ≃* π.ker) (U : T → Eˣ) (t : T)
      (r : ℕ) (I : Type) (_ : Fintype I) (f : I → ℕ) (w : I → ℤ),
      π t = g ∧
      (∀ (τ : E ≃ₐ[H] E) (a : T), τ (U a : E) = (U (a * (φ τ : T)) : E)) ∧
      FreshDistribution π j F U ∧ r.Prime ∧ N < r ∧
      (∀ i, ResidueDegreeData r (f i)) ∧
      v (Additive.ofMul (Units.map (Algebra.norm H) (U t))) = ∑ i, (f i : ℤ) * w i

def PrimeDescent (z : ℤ) : Prop :=
  ∀ N : ℕ, ∃ (r : ℕ) (I : Type) (_ : Fintype I) (f : I → ℕ) (w : I → ℤ),
    r.Prime ∧ N < r ∧ (∀ i, r ∣ f i) ∧ 2 * z = ∑ i, (f i : ℤ) * w i

def AuxiliaryUnitExample : Prop :=
  let G := Multiplicative (ZMod 2)
  let j := Multiplicative.ofAdd (1 : ZMod 2)
  let F : G → (ZMod 2)ˣ := fun _ => 1
  j ≠ 1 ∧ ∀ v : Additive ((ZMod 2)ˣ) →+ ℤ,
    AuxiliaryUnitLevelData j F v ∧ ∀ g, v (Additive.ofMul (F g)) = 0

def Spec_VIII_D2_GlobalUnitness : Prop :=
  (∀ (R : Type) [CommGroup R] (r b h : ℕ) (n : ℤ) (α ε δ : R), r.Prime →
    α ^ b = ε ^ n * δ ^ h → δ = 1 → (∃ e : R, e ^ r = ε) →
    (¬∃ a : R, a ^ r = α) → r ∣ b) ∧
  (∀ (k A B E : Type) [Field k] [Field A] [Field B] [Field E]
    [Algebra k A] [Algebra A E] [Algebra k E] [IsScalarTower k A E]
    [Algebra k B] [Algebra B E] [IsScalarTower k B E]
    [FiniteDimensional k A] [FiniteDimensional A E]
    [FiniteDimensional k B] [FiniteDimensional B E] (r d : ℕ),
    r.Prime → ¬r ∣ d → Module.finrank k A ∣ d → r ∣ Module.finrank k B →
    r ∣ Module.finrank A E) ∧
  (∀ (H E G T : Type) [Field H] [Field E] [Algebra H E] [FiniteDimensional H E]
    [IsGalois H E] [CommGroup G] [Fintype G] [CommGroup T] [Fintype T]
    (π : T →* G) (φ : (E ≃ₐ[H] E) ≃* π.ker) (j : G) (F : G → Hˣ) (U : T → Eˣ),
    j * j = 1 → (∀ g, F (j * g) = (F g)⁻¹) →
    (∀ (τ : E ≃ₐ[H] E) (a : T), τ (U a : E) = (U (a * (φ τ : T)) : E)) →
    FreshDistribution π j F U →
    ∀ t, Algebra.norm H (U t : E) = ((F (π t) ^ 2 : Hˣ) : H)) ∧
  (∀ (H G : Type) [Field H] [CommGroup G] (j : G) (F : G → Hˣ)
    (v : Additive (Hˣ) →+ ℤ), j = 1 → (∀ g, F (j * g) = (F g)⁻¹) →
    ∀ g, v (Additive.ofMul (F g)) = 0) ∧
  (∀ z : ℤ, PrimeDescent z → z = 0) ∧
  (∀ (H G : Type) [Field H] [CommGroup G] [Fintype G] (j : G) (F : G → Hˣ)
    (v : Additive (Hˣ) →+ ℤ), AuxiliaryUnitLevelData j F v →
    ∀ g, v (Additive.ofMul (F g)) = 0) ∧
  AuxiliaryUnitExample

/-! ## Module E1. Abelian tower generation -/

def SmoothedLog {G : Type*} [CommGroup G] (s : G) (p : ℕ)
    (z : G → ℝ) (F : G → ℂ) : Prop :=
  ∀ g, Real.log (‖F g‖ ^ 2) = z (g * s) - (p : ℝ) * z g

noncomputable def logComponent {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (z : G → ℝ) : ℂ :=
  ∑ g, (χ g : ℂ) * (z g : ℂ)

def OddTwistExample : Prop :=
  IsGalois ℝ ℂ ∧ Complex.conjAe * Complex.conjAe = 1 ∧
    (∀ a b : ℂ ≃ₐ[ℝ] ℂ, a * b = b * a) ∧
    ∃ η : (ℂ ≃ₐ[ℝ] ℂ) →* ℂˣ, η Complex.conjAe = -1 ∧
      (∀ g, η g ^ 2 = 1) ∧ IntermediateField.fixedField η.ker = ⊤

def Spec_VIII_E1_AbelianTowerGeneration : Prop :=
  (∀ (G : Type) [CommGroup G] [Fintype G] (χ : G →* ℂˣ) (s : G) (p : ℕ),
    2 ≤ p → (χ s : ℂ)⁻¹ - (p : ℂ) ≠ 0) ∧
  (∀ (G : Type) [CommGroup G] [Fintype G] (χ : G →* ℂˣ) (s : G) (p : ℕ)
    (z : G → ℝ) (F : G → ℂ), 2 ≤ p → SmoothedLog s p z F →
    logComponent χ z ≠ 0 →
    logComponent χ (fun g ↦ Real.log (‖F g‖ ^ 2)) =
      ((χ s : ℂ)⁻¹ - (p : ℂ)) * logComponent χ z ∧
    logComponent χ (fun g ↦ Real.log (‖F g‖ ^ 2)) ≠ 0 ∧
    ∀ x, (∀ g, F (g * x) = F g) → χ x = 1) ∧
  (∀ (k H : Type) [Field k] [Field H] [Algebra k H] [FiniteDimensional k H]
    [IsGalois k H] [Algebra H ℂ] (G : Type) [CommGroup G] [Fintype G]
    (σ : G ≃* (H ≃ₐ[k] H)) (χ : G →* ℂˣ) (s : G) (p : ℕ) (z : G → ℝ)
    (F : G → H), 2 ≤ p → (∀ g, F g = σ g (F 1)) →
    SmoothedLog s p z (fun g ↦ algebraMap H ℂ (F g)) → logComponent χ z ≠ 0 →
    IntermediateField.fixedField (χ.ker.map σ.toMonoidHom) ≤
      IntermediateField.adjoin k {F 1}) ∧
  (∀ (k L : Type) [Field k] [Field L] [Algebra k L] (_ : k →+* ℝ) (i : L),
    i ^ 2 = -1 → i ∉ Set.range (algebraMap k L)) ∧
  (∀ (A : Type) [CommGroup A] [Fintype A] (a : A),
    (∀ ψ : A →* ℂˣ, ψ a = 1) → a = 1) ∧
  (∀ (k L : Type) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [IsGalois k L] (c : L ≃ₐ[k] L) (η : (L ≃ₐ[k] L) →* ℂˣ)
    (K : IntermediateField k L), (∀ a b : L ≃ₐ[k] L, a * b = b * a) →
    c * c = 1 → η c = -1 → (∀ g, η g ^ 2 = 1) →
    (∀ χ : (L ≃ₐ[k] L) →* ℂˣ, χ c = -1 → IntermediateField.fixedField χ.ker ≤ K) →
    K = ⊤) ∧ OddTwistExample

/-! ## Module E2. Inputs for the conditional master theorem -/

/-- An integer valuation whose nonnegative elements form a proper valuation ring. -/
def IsFinitePrimeMap {H : Type} [Field H] (v : Additive Hˣ →+ ℤ) : Prop :=
  ∃ V : ValuationSubring H, V ≠ ⊤ ∧ ∀ u : Hˣ, 0 ≤ v (Additive.ofMul u) ↔ (u : H) ∈ V

/-- Analytic families together with their residue and distribution data. -/
structure ResidueTraceSystem (k Level : Type) [Field k] [Algebra ℚ k]
    [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ] where
  G : Level → Type
  [group : ∀ t, CommGroup (G t)]
  [finite : ∀ t, Fintype (G t)]
  j : ∀ t, G t
  j_sq : ∀ t, j t * j t = 1
  F : ∀ t, G t → ℂ
  F_ne_zero : ∀ t g, F t g ≠ 0
  inertia : ∀ t g, F t (j t * g) = (F t g)⁻¹
  q : Level → ℕ
  q_ge : ∀ t, 2 ≤ q t
  q_prime : ∀ t, (q t).Prime
  b : ∀ t, G t
  V₀ : Level → ValuationSubring k
  π : Level → k
  π_mem : ∀ t, π t ∈ V₀ t
  π_ne : ∀ t, π t ≠ 0
  π_max : ∀ t, (⟨π t, π_mem t⟩ : V₀ t) ∈ IsLocalRing.maximalIdeal (V₀ t)
  m : Level → ℕ
  m_diag : Level → ℕ
  F_diag : ∀ t, G t → ℂ
  F_diag_ne : ∀ t g, F_diag t g ≠ 0
  Γ : Level → Type
  [addGroup : ∀ t, AddCommGroup (Γ t)]
  [orderΓ : ∀ t, LinearOrder (Γ t)]
  [orderedΓ : ∀ t, IsOrderedAddMonoid (Γ t)]
  Idx : Level → Type
  [finiteIdx : ∀ t, Fintype (Idx t)]
  E_dyadic : ∀ t (V : ValuationSubring ℂ), ExtendsVal (V₀ t) V →
    ExtremalDescentData (Γ t) (Idx t) (q t)
  D : Level → Type
  [traceGroup : ∀ t, AddCommGroup (D t)]
  [finiteD : ∀ t, Fintype (D t)]
  h : Level → ℕ
  T_orb : ∀ t (V : ValuationSubring ℂ), ExtendsVal (V₀ t) V → G t → Fin (m t) →
    TypeIITraceBundle ℂ V (D t) (q t) (h t)
  T_diag : ∀ t (V : ValuationSubring ℂ), ExtendsVal (V₀ t) V → G t → Fin (m_diag t) →
    TypeIITraceBundle ℂ V (D t) (q t) (h t)
  ratio : ∀ t V e g, (∏ i, (T_orb t V e g i).r 1) = F t (g * b t) / F t g ^ q t
  diagonal : ∀ t V e g, (∏ i, (T_diag t V e g i).r 1) = F_diag t g

attribute [instance] ResidueTraceSystem.group ResidueTraceSystem.finite
  ResidueTraceSystem.addGroup ResidueTraceSystem.orderΓ ResidueTraceSystem.orderedΓ
  ResidueTraceSystem.finiteIdx
  ResidueTraceSystem.traceGroup ResidueTraceSystem.finiteD

section Master

variable {k Level : Type} [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
variable (R : ResidueTraceSystem k Level)

/-- Local translation for both families and vanishing for the dyadic descent. -/
def TraceTranslation : Prop :=
  ∀ t (V : ValuationSubring ℂ) (e : ExtendsVal (R.V₀ t) V),
    (∀ c, (R.E_dyadic t V e).B c = 0) ∧
    (∀ g i, InOneAddMax V ((R.T_orb t V e g i).r 1)) ∧
    (∀ g i, InOneAddMax V ((R.T_diag t V e g i).r 1))

/-- Frobenius congruence after contraction to a field containing the values. -/
def ContractedF (t : Level) {E : Type} [Field E] [Algebra k E] (f : R.G t → E) : Prop :=
  ∀ W : ValuationSubring E, ExtendsVal (R.V₀ t) W →
    ∀ g, IsValUnit W (f g) ∧ ∃ h : f g ^ R.q t - f (g * R.b t) ∈ W,
      (⟨f g ^ R.q t - f (g * R.b t), h⟩ : W) ∈ IsLocalRing.maximalIdeal W

/-- Algebraicity, contracted Frobenius congruences, and diagonal congruences. -/
def ArithmeticAtLevel (t : Level) : Prop :=
  (∀ g, IsAlgebraic k (R.F t g) ∧ IsAlgebraic ℚ (R.F t g)) ∧
  (∀ (E : Type) [Field E] [Algebra k E] [Algebra E ℂ] [IsScalarTower k E ℂ]
    [FiniteDimensional k E] (f : R.G t → E),
    (∀ g, algebraMap E ℂ (f g) = R.F t g) → ContractedF R t f) ∧
  (∀ g, IsAlgebraic k (R.F_diag t g) ∧ IsAlgebraic ℚ (R.F_diag t g)) ∧
  (∀ (E : Type) [Field E] [Algebra k E] [Algebra E ℂ] [IsScalarTower k E ℂ]
    [FiniteDimensional k E] (f : R.G t → E),
    (∀ g, algebraMap E ℂ (f g) = R.F_diag t g) →
    ∀ W : ValuationSubring E, ExtendsVal (R.V₀ t) W → ∀ g, InOneAddMax W (f g))

variable (L : Type) [Field L] [Algebra k L] [Algebra L ℂ]

/-- The subfield generated by all distinguished values lying in the target. -/
noncomputable def K_gen : IntermediateField k L :=
  IntermediateField.adjoin k {y : L | ∃ t, algebraMap L ℂ y = R.F t 1}

end Master

/-- Class field data, auxiliary levels, and the odd-character analytic input. -/
structure ClassicalArithmeticSystem (k Level : Type) [Field k] [Algebra ℚ k]
    [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ] (R : ResidueTraceSystem k Level)
    (L : Type) [Field L] [Algebra k L] [Algebra L ℂ] [IsScalarTower k L ℂ]
    [FiniteDimensional k L] [IsGalois k L] where
  Ω : Level → Type
  [fieldΩ : ∀ t, Field (Ω t)]
  [baseΩ : ∀ t, Algebra k (Ω t)]
  [complexΩ : ∀ t, Algebra (Ω t) ℂ]
  [towerΩ : ∀ t, IsScalarTower k (Ω t) ℂ]
  [finiteΩ : ∀ t, FiniteDimensional k (Ω t)]
  [galoisΩ : ∀ t, IsGalois k (Ω t)]
  O : Level → Type
  [ringO : ∀ t, CommRing (O t)]
  [dedekind : ∀ t, IsDedekindDomain (O t)]
  [integers : ∀ t, Algebra (O t) (Ω t)]
  [fractions : ∀ t, IsFractionRing (O t) (Ω t)]
  H : ∀ t, IntermediateField k (Ω t)
  [galoisH : ∀ t, IsGalois k (H t)]
  σ : ∀ t, R.G t ≃* (H t ≃ₐ[k] H t)
  ρ : ∀ t, (Ω t ≃ₐ[k] Ω t) →* R.G t
  ρ_surj : ∀ t, Function.Surjective (ρ t)
  restricts : ∀ t, RestrictsAs (H t) (σ t) (ρ t)
  A : ∀ t, Subgroup (Ω t ≃ₐ[k] Ω t)
  index_two : ∀ t, (A t).index = 2
  F_Ω : ∀ t, R.G t → Ω t
  lift_eq : ∀ t g, algebraMap (Ω t) ℂ (F_Ω t g) = R.F t g
  chebotarev_F_to_coset : ∀ t, ContractedF R t (F_Ω t) →
    CosetCongruences (O t) (ρ t) (A t) (F_Ω t)
  auxiliary : ∀ t, ArtinReciprocity (H t) (σ t) (F_Ω t) →
    ∀ U : R.G t → (H t)ˣ, (∀ g, ((U g : H t) : Ω t) = F_Ω t g) →
    ∀ v : Additive ((H t)ˣ) →+ ℤ, IsFinitePrimeMap v →
      AuxiliaryUnitLevelData (R.j t) U v
  comm : ∀ a b : L ≃ₐ[k] L, a * b = b * a
  c : L ≃ₐ[k] L
  c_sq : c * c = 1
  η : (L ≃ₐ[k] L) →* ℂˣ
  odd : η c = -1
  quadratic : ∀ g, η g ^ 2 = 1
  bcg : ∀ χ : (L ≃ₐ[k] L) →* ℂˣ, χ c = -1 →
    ∃ (t : Level) (ι : H t →ₐ[k] L) (res : (L ≃ₐ[k] L) →* R.G t)
      (ψ : R.G t →* ℂˣ) (s : R.G t) (p : ℕ) (z : R.G t → ℝ),
      (∀ u, algebraMap L ℂ (ι u) = algebraMap (Ω t) ℂ (u : Ω t)) ∧
      (∀ τ u, τ (ι u) = ι (σ t (res τ) u)) ∧ χ = ψ.comp res ∧ 2 ≤ p ∧
      SmoothedLog s p z (R.F t) ∧ logComponent ψ z ≠ 0

attribute [instance] ClassicalArithmeticSystem.fieldΩ ClassicalArithmeticSystem.baseΩ
  ClassicalArithmeticSystem.complexΩ ClassicalArithmeticSystem.towerΩ
  ClassicalArithmeticSystem.finiteΩ ClassicalArithmeticSystem.galoisΩ
  ClassicalArithmeticSystem.ringO ClassicalArithmeticSystem.dedekind
  ClassicalArithmeticSystem.integers ClassicalArithmeticSystem.fractions
  ClassicalArithmeticSystem.galoisH

section Master

variable {k Level : Type} [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
variable {L : Type} [Field L] [Algebra k L] [Algebra L ℂ] [IsScalarTower k L ℂ]
variable [FiniteDimensional k L] [IsGalois k L]
variable (R : ResidueTraceSystem k Level) (C : ClassicalArithmeticSystem k Level R L)

/-- A single Artin orbit with vanishing at every finite prime. -/
def UnitOrbit (t : Level) : Prop :=
  ∃ U : R.G t → (C.H t)ˣ,
    (∀ g, ((U g : C.H t) : C.Ω t) = C.F_Ω t g) ∧
    (∀ g, (U g : C.H t) = C.σ t g (U 1 : C.H t)) ∧
    ∀ v : Additive ((C.H t)ˣ) →+ ℤ, IsFinitePrimeMap v →
      ∀ g, v (Additive.ofMul (U g)) = 0

/-- The five conclusions of the conditional master theorem. -/
def MasterTheoremConclusion : Prop :=
  TraceTranslation R ∧ (∀ t, ArithmeticAtLevel R t) ∧
  (∀ t, ArtinReciprocity (C.H t) (C.σ t) (C.F_Ω t)) ∧
  (∀ t, UnitOrbit R C t) ∧ K_gen R L = ⊤ ∧ ∀ M : IntermediateField k L, M ≤ K_gen R L

end Master

/-- A nonconstant quadratic-unit model at the prime three. -/
def MasterTheoremNonVacuous : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : Algebra L ℂ)
    (_ : IsScalarTower ℚ L ℂ) (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
    (R : ResidueTraceSystem ℚ Unit) (_ : ClassicalArithmeticSystem ℚ Unit R L),
    R.q () = 3 ∧ R.m () = 1 ∧ R.F () 1 = 3 + 2 * (Real.sqrt 2 : ℂ)

def Spec_VIII_E2_MasterTheorem1_1 : Prop :=
  (∀ (k Level L : Type) [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    [Algebra k ℂ] [Field L] [Algebra k L] [Algebra L ℂ] [IsScalarTower k L ℂ]
    [FiniteDimensional k L] [IsGalois k L] (R : ResidueTraceSystem k Level)
    (C : ClassicalArithmeticSystem k Level R L), MasterTheoremConclusion R C) ∧
  MasterTheoremNonVacuous

end Hilbert12

end
