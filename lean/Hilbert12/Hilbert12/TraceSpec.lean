module

public import Hilbert12.CoreSpec
public import Mathlib

@[expose] public section

namespace Hilbert12

open Filter
open scoped Topology

noncomputable def eeT (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z)

def IsRootOfUnityC (z : ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ z ^ n = 1

noncomputable def kappaH (c d₀ : ℤ) (h : ℚ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n *
    eeT ((((1 - d₀ : ℤ) : ℂ) * (h : ℂ) +
      (c : ℂ) * ((d₀ - 2 : ℤ) : ℂ) * (h : ℂ) ^ 2) / 2)

def HasLocalOrder (f : ℂ → ℂ) (x₀ : ℂ) (ν : ℤ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ g 0 ≠ 0 ∧
    ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ, f (x₀ + ε) = ε ^ ν * g ε

def SheetWeightCycle : Prop :=
  ∀ (K : ℕ) [NeZero K], 1 ≤ K →
    ∀ (lam : (ZMod K)ˣ) (α : ZMod K → ℂ),
      (∀ j, IsRootOfUnityC (α j)) →
      ∃ (c₁ : ℂ) (ξ : ZMod K → ℂ),
        IsRootOfUnityC c₁ ∧
        c₁ ^ K = ∏ j : ZMod K, α j ∧
        ξ 0 = 1 ∧
        (∀ j, IsRootOfUnityC (ξ j)) ∧
        (∀ j, ξ (j - (lam : ZMod K)) = c₁ * ξ j / α j) ∧
        ∀ ξ' : ZMod K → ℂ, ξ' 0 = 1 →
          (∀ j, ξ' (j - (lam : ZMod K)) = c₁ * ξ' j / α j) →
          ξ' = ξ

def BalancedSheetShifts : Prop :=
  ∀ (K : ℕ) [NeZero K], 1 ≤ K →
    ∀ (lam : (ZMod K)ˣ) (𝒳 E : Type) [AddCommGroup 𝒳]
      (Reg : Set 𝒳) (σ τ : 𝒳) (sh : 𝒳 → ZMod K) (X Y : 𝒳 → E)
      (G₀ : 𝒳 → ℂ) (p : E → ℂ) (α γ : ZMod K → ℂ),
      (∀ Z, sh (Z + τ) = sh Z - (lam : ZMod K)) →
      (∀ Z, sh (Z + σ) = sh Z + 1) →
      (∀ Z, X (Z + σ) = X Z) →
      (∀ Z, Y (Z + τ) = Y Z) →
      (∀ j, IsRootOfUnityC (α j)) →
      (∀ j, IsRootOfUnityC (γ j)) →
      (∀ Z ∈ Reg, G₀ (Z + τ) = α (sh Z) * p (X Z) * G₀ Z) →
      (∀ Z ∈ Reg, G₀ (Z + σ) = γ (sh Z) * p (Y Z) * G₀ Z) →
      (∀ j : ZMod K, ∃ Z : 𝒳, Z ∈ Reg ∧ Z + τ ∈ Reg ∧ Z + σ ∈ Reg ∧
        sh Z = j ∧ p (X Z) ≠ 0 ∧ p (Y Z) ≠ 0 ∧ G₀ Z ≠ 0) →
      ∃ (c₁ β : ℂ) (ξ : ZMod K → ℂ),
        IsRootOfUnityC c₁ ∧ IsRootOfUnityC β ∧
        ξ 0 = 1 ∧ (∀ j, IsRootOfUnityC (ξ j)) ∧
        let p₀ := fun u ↦ c₁ * p u
        let G := fun Z ↦ ξ (sh Z) * G₀ Z
        let G_inv := fun Z ↦ (G Z)⁻¹
        (∀ Z ∈ Reg, G (Z + τ) = p₀ (X Z) * G Z) ∧
        (∀ Z ∈ Reg, G (Z + σ) = β * p₀ (Y Z) * G Z) ∧
        (∀ Z ∈ Reg, G_inv (Z + τ) = (p₀ (X Z))⁻¹ * G_inv Z) ∧
        ∀ Z ∈ Reg, G_inv (Z + σ) = β⁻¹ * (p₀ (Y Z))⁻¹ * G_inv Z

def TypeTwoSheetData : Prop :=
  ∀ (c d₀ l n m : ℤ) (q : ℕ), q ≠ 0 →
    let h : ℚ := (l : ℚ) / (q : ℚ)
    (c : ℚ) * h = (n : ℚ) →
    ((d₀ - 1 : ℤ) : ℚ) * h = (m : ℚ) →
    (kappaH c d₀ h n * kappaH c d₀ (-h) (-n))⁻¹ =
      eeT ((c : ℂ) * ((2 - d₀ : ℤ) : ℂ) * (h : ℂ) ^ 2) ∧
    (eeT ((c : ℂ) * ((2 - d₀ : ℤ) : ℂ) * (h : ℂ) ^ 2)) ^ q = 1 ∧
    IsRootOfUnityC (eeT ((c : ℂ) * ((2 - d₀ : ℤ) : ℂ) * (h : ℂ) ^ 2))

def HorizontalMultiplier : Prop :=
  (∀ (f : ℂ → ℂ) (x₀ v₁ v₂ : ℂ) (ν : ℤ),
    HasLocalOrder f x₀ ν → v₁ ≠ 0 → v₂ ≠ 0 →
    Tendsto (fun ε : ℂ ↦ f (x₀ + v₁ * ε) / f (x₀ + v₂ * ε))
      (𝓝[≠] 0) (𝓝 ((v₁ / v₂) ^ ν))) ∧
  ∀ (p₀ : ℂ → ℂ) (x₀ a β : ℂ) (ν : ℤ) (G G_shift : ℂ → ℂ),
    HasLocalOrder p₀ x₀ ν → a ≠ 0 →
    (∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      G_shift ε = β * (p₀ (x₀ + a * ε) / p₀ (x₀ + ε)) * G ε) →
    ContinuousAt G 0 → ContinuousAt G_shift 0 →
    G_shift 0 = β * a ^ ν * G 0

def SheetCorrectionWitnesses : Prop :=
  (∃ (lam : (ZMod 3)ˣ) (α ξ : ZMod 3 → ℂ) (c₁ : ℂ),
    (lam : ZMod 3) = 2 ∧
    (∀ j, IsRootOfUnityC (α j)) ∧ IsRootOfUnityC c₁ ∧
    c₁ ^ 3 = ∏ j : ZMod 3, α j ∧
    ξ 0 = 1 ∧ (∀ j, IsRootOfUnityC (ξ j)) ∧
    (∀ j, ξ (j - (lam : ZMod 3)) = c₁ * ξ j / α j) ∧
    ξ 0 ≠ ξ 2) ∧
  (let h : ℚ := 1 / 3
   (3 : ℚ) * h = ((1 : ℤ) : ℚ) ∧
   ((1 - 1 : ℤ) : ℚ) * h = ((0 : ℤ) : ℚ) ∧
   (kappaH 3 1 h 1 * kappaH 3 1 (-h) (-1))⁻¹ =
     eeT ((3 : ℂ) * ((2 - 1 : ℤ) : ℂ) * (h : ℂ) ^ 2) ∧
   (eeT ((3 : ℂ) * ((2 - 1 : ℤ) : ℂ) * (h : ℂ) ^ 2)) ^ 3 = 1 ∧
   eeT ((3 : ℂ) * ((2 - 1 : ℤ) : ℂ) * (h : ℂ) ^ 2) ≠ 1) ∧
  (∃ (lam : (ZMod 3)ˣ) (𝒳 E : Type) (_ : AddCommGroup 𝒳)
    (Reg : Set 𝒳) (σ τ Z₀ : 𝒳) (sh : 𝒳 → ZMod 3) (X Y : 𝒳 → E)
    (G₀ : 𝒳 → ℂ) (p : E → ℂ) (α γ : ZMod 3 → ℂ)
    (c₁ β : ℂ) (ξ : ZMod 3 → ℂ),
    Z₀ ∉ Reg ∧ p (X Z₀) = 0 ∧ G₀ (Z₀ + τ) ≠ 0 ∧
    (∀ Z, sh (Z + τ) = sh Z - (lam : ZMod 3)) ∧
    (∀ Z, sh (Z + σ) = sh Z + 1) ∧
    (∀ Z, X (Z + σ) = X Z) ∧
    (∀ Z, Y (Z + τ) = Y Z) ∧
    (∀ j, IsRootOfUnityC (α j)) ∧
    (∀ j, IsRootOfUnityC (γ j)) ∧
    (∀ Z ∈ Reg, G₀ (Z + τ) = α (sh Z) * p (X Z) * G₀ Z) ∧
    (∀ Z ∈ Reg, G₀ (Z + σ) = γ (sh Z) * p (Y Z) * G₀ Z) ∧
    (∀ j : ZMod 3, ∃ Z : 𝒳, Z ∈ Reg ∧ Z + τ ∈ Reg ∧ Z + σ ∈ Reg ∧
      sh Z = j ∧ p (X Z) ≠ 0 ∧ p (Y Z) ≠ 0 ∧ G₀ Z ≠ 0) ∧
    IsRootOfUnityC c₁ ∧ IsRootOfUnityC β ∧
    ξ 0 = 1 ∧ (∀ j, IsRootOfUnityC (ξ j)) ∧
    let p₀ := fun u ↦ c₁ * p u
    let G := fun Z ↦ ξ (sh Z) * G₀ Z
    (∀ Z ∈ Reg, G (Z + τ) = p₀ (X Z) * G Z) ∧
    ∀ Z ∈ Reg, G (Z + σ) = β * p₀ (Y Z) * G Z)

def Spec_IX_3_SheetCorrection : Prop :=
  SheetWeightCycle ∧
  BalancedSheetShifts ∧
  TypeTwoSheetData ∧
  HorizontalMultiplier ∧
  SheetCorrectionWitnesses

noncomputable def oddFourierBasis (S : ℂ) (n : ℤ) : ℂ :=
  if n % 4 = 1 then eeT ((((n ^ 2 - 1) / 8 : ℤ) : ℂ) * S)
  else if n % 4 = 3 then -eeT ((((n ^ 2 - 1) / 8 : ℤ) : ℂ) * S)
  else 0

noncomputable def oddFourierSpace (S : ℂ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {c | (∀ n : ℤ, c (n + 4) = eeT (((n + 2 : ℤ) : ℂ) * S) * c n) ∧
    ∀ n : ℤ, c (-n) = -c n}
  zero_mem' := by
    constructor
    · intro n
      change (0 : ℂ) = _ * 0
      exact (mul_zero _).symm
    · intro n
      change (0 : ℂ) = -0
      exact neg_zero.symm
  add_mem' := by
    intro f g hf hg
    constructor
    · intro n
      change f (n + 4) + g (n + 4) =
        eeT (((n + 2 : ℤ) : ℂ) * S) * (f n + g n)
      rw [hf.1 n, hg.1 n, mul_add]
    · intro n
      change f (-n) + g (-n) = -(f n + g n)
      rw [hf.2 n, hg.2 n, neg_add]
  smul_mem' := by
    intro r f hf
    constructor
    · intro n
      change r * f (n + 4) =
        eeT (((n + 2 : ℤ) : ℂ) * S) * (r * f n)
      rw [hf.1 n]
      ring
    · intro n
      change r * f (-n) = -(r * f n)
      rw [hf.2 n, mul_neg]

structure PeriodMatrixData (K : Type*) [Field K] where
  K_sh : ℕ
  K_sh_pos : 0 < K_sh
  K_sh_ne_zero : (K_sh : K) ≠ 0
  lam : ℤ
  ν : ℤ
  d₀ : ℤ
  c : ℤ
  b : ℤ
  g₁ : ℤ
  f₀ : ℤ
  E : ℤ
  k_ν : ℤ
  m_S : ℤ
  n_S : ℤ
  det_one : d₀ * g₁ - b * c = 1
  div_nu_lam : 1 - ν * lam = (K_sh : ℤ) * k_ν
  div_f0_b : f₀ + ν * b = (K_sh : ℤ) * m_S
  div_E_lam : E + lam + ν * g₁ = (K_sh : ℤ) * n_S
  a : K
  S : K
  T : K
  eq_a : a = (d₀ : K) + (c : K) * S
  eq_aT : a * T = (b : K) + (g₁ : K) * S
  eq_aS : a * S = (f₀ : K) + (E : K) * S - T

namespace PeriodMatrixData

variable {K : Type*} [Field K] (P : PeriodMatrixData K)

def S₀ : K := P.S / (P.K_sh : K)

def T₀ : K := P.T / (P.K_sh : K)

def X (z : K) (j : ℤ) : K :=
  z - (j : K) * P.S₀

def Y (z : K) (j : ℤ) : K :=
  P.a * (z + (P.ν : K) * (j : K) * P.T₀)

def LX (j : ℤ) : K :=
  -(j : K) / (P.K_sh : K)

def LY (z : K) (j : ℤ) : K :=
  (P.c : K) * z + (P.ν : K) * (P.g₁ : K) * (j : K) / (P.K_sh : K)

def C_minus (D : K → K) (z : K) (j : ℤ) : K :=
  D (P.X z j - P.Y z j) + P.LX j - P.LY z j

def C_plus (D : K → K) (u_star z : K) (j : ℤ) : K :=
  D (P.X z j + P.Y z j - u_star) + P.LX j + P.LY z j

def JX (J e : K → K) (z : K) (j : ℤ) : K :=
  J (P.X z j) - P.LX j * e (P.X z j)

def JY (J e : K → K) (z : K) (j : ℤ) : K :=
  J (P.Y z j) - P.LY z j * e (P.Y z j)

def deltaCm : K :=
  ((P.E - 1 - P.g₁ : ℤ) : K) - (P.c : K) * (P.S - P.T)

def deltaCp : K :=
  ((-1 - P.E - P.g₁ : ℤ) : K) + (P.c : K) * (P.S + P.T)

def DLaw (D : K → K) : Prop :=
  ∀ (v : K) (m n : ℤ),
    D (v + (m : K) + (n : K) * P.S) = D v - (n : K)

def JLaw (J e : K → K) : Prop :=
  ∀ (v : K) (m n : ℤ),
    J (v + (m : K) + (n : K) * P.S) = J v + (n : K) * e v

def ELaw (e : K → K) : Prop :=
  ∀ (v : K) (m n : ℤ),
    e (v + (m : K) + (n : K) * P.S) = e v

def SameValues (D J e : K → K) (u_star z : K) (j : ℤ)
    (z' : K) (j' : ℤ) : Prop :=
  P.C_minus D z' j' = P.C_minus D z j ∧
  P.C_plus D u_star z' j' = P.C_plus D u_star z j ∧
  P.JX J e z' j' = P.JX J e z j ∧
  P.JY J e z' j' = P.JY J e z j

def IncrementLaws (D J e : K → K) (u_star z : K) (j : ℤ) : Prop :=
  P.SameValues D J e u_star z j (z + 1) j ∧
  P.SameValues D J e u_star z j z (j + P.K_sh) ∧
  P.JX J e (z + P.S₀) (j + 1) - P.JX J e z j =
    e (P.X z j) / (P.K_sh : K) ∧
  P.JY J e (z + P.T₀) (j - P.lam) - P.JY J e z j =
    ((P.g₁ : K) - (P.c : K) * P.T) * e (P.Y z j) / (P.K_sh : K) ∧
  (P.K_sh : K) *
    (P.C_minus D (z + (P.S₀ - P.T₀)) (j + (1 + P.lam)) -
      P.C_minus D z j) = P.deltaCm ∧
  (P.K_sh : K) *
    (P.C_plus D u_star (z + (P.S₀ + P.T₀)) (j + (1 - P.lam)) -
      P.C_plus D u_star z j) = P.deltaCp ∧
  P.deltaCm + P.deltaCp = -2 * (1 + (P.g₁ : K) - (P.c : K) * P.T)

end PeriodMatrixData

def AmplitudeShiftLaws : Prop :=
  ∀ (F : Type) [Field F] (𝒳 : Type) [AddCommGroup 𝒳]
    (Reg : Set 𝒳) (E : Type) [AddCommGroup E] (σ τ U : 𝒳) (u_star : E)
    (X Y : 𝒳 → E) (G : 𝒳 → F) (p₀ : E → F) (β : F),
    β ≠ 0 →
    (∀ Z, X (Z + σ) = X Z) →
    (∀ Z, Y (Z + τ) = Y Z) →
    (∀ Z, X (U - Z) = u_star - X Z) →
    (∀ Z, Y (U - Z) = u_star - Y Z) →
    (∀ Z ∈ Reg, Z + σ ∈ Reg ∧ Z - σ ∈ Reg ∧
      Z + τ ∈ Reg ∧ Z - τ ∈ Reg ∧ U - Z ∈ Reg) →
    (∀ Z ∈ Reg, G (Z + τ) = p₀ (X Z) * G Z) →
    (∀ Z ∈ Reg, G (Z + σ) = β * p₀ (Y Z) * G Z) →
    let δ := σ - τ
    let δ' := σ + τ
    let M := fun Z ↦ G Z * G (U - Z)
    let x := fun Z ↦ p₀ (X Z)
    let x' := fun Z ↦ p₀ (u_star - X Z)
    let y := fun Z ↦ p₀ (Y Z)
    let y' := fun Z ↦ p₀ (u_star - Y Z)
    let A := fun Z ↦ M Z * x Z * y' Z
    let A' := fun Z ↦ M Z * x' Z * y Z
    let B := fun Z ↦ M Z * x Z * y Z
    let B' := fun Z ↦ M Z * x' Z * y' Z
    ∀ Z ∈ Reg,
      A Z = B (Z - σ) ∧
      A' Z = B (Z - τ) ∧
      A' Z = A (Z + δ) ∧
      B' Z = B (Z - δ') ∧
      G (Z + τ) * G (U - Z + τ) = M Z * x Z * x' Z ∧
      M (Z + σ) * y' (Z + σ) = M Z * y Z ∧
      M (Z + τ) * x' (Z + τ) = M Z * x Z

def DeterminantIdentities : Prop :=
  ∀ (R : Type) [CommRing R] (x x' y y' D_m D_p J_1 J_2 L_X L_Y M : R),
    let d_X := x - x'
    let e_X := x + x'
    let d_Y := y - y'
    let e_Y := y + y'
    let A := M * x * y'
    let A' := M * x' * y
    let B := M * x * y
    let B' := M * x' * y'
    (x * y - x' * y') - (x * y' - x' * y) = e_X * d_Y ∧
    (x * y - x' * y') + (x * y' - x' * y) = d_X * e_Y ∧
    (x * y' - x' * y) * (D_m + L_X - L_Y) -
      (x * y - x' * y') * (D_p + L_X + L_Y) -
      (J_1 - L_X * e_X) * d_Y - d_X * (J_2 - L_Y * e_Y) =
      (x * y' - x' * y) * D_m - (x * y - x' * y') * D_p -
      J_1 * d_Y - d_X * J_2 ∧
    M * d_X * d_Y = B - A - A' + B' ∧
    M * y * e_X = B + A' ∧
    M * x * e_Y = B + A ∧
    (x = x' ∧ y = y' →
      (x * y' - x' * y) * D_m - (x * y - x' * y') * D_p -
      J_1 * d_Y - d_X * J_2 = 0)

def OddSectionFactorization : Prop :=
  ∀ S : ℂ,
    oddFourierBasis S ∈ oddFourierSpace S ∧
    oddFourierBasis S 1 = 1 ∧
    (∀ c ∈ oddFourierSpace S,
      (∀ k : ℤ, c (4 * k) = 0 ∧ c (4 * k + 2) = 0) ∧
      ∀ n : ℤ, c n = c 1 * oddFourierBasis S n) ∧
    Module.finrank ℂ (oddFourierSpace S) = 1 ∧
    ∀ (α : Type) (V : Submodule ℂ (α → ℂ))
      (φ : V →ₗ[ℂ] oddFourierSpace S),
      Function.Injective φ →
      ∀ (R : α → α → ℂ) (d : α → ℂ),
        (∀ Y, (fun X ↦ R X Y) ∈ V) →
        (∀ X, (fun Y ↦ R X Y) ∈ V) →
        d ∈ V → d ≠ 0 →
        ∃ c_star : ℂ, ∀ X Y, R X Y = c_star * d X * d Y

def ContourCancellation {K : Type*} [Field K] (k t dm dp : K) : Prop :=
  ∀ (I_0 Int_A Int_A' Int_B Int_B' Int_JX Int_JY : K)
    (Int_H_diff Int_V_diff c_star : K),
    Int_A = I_0 → Int_A' = I_0 →
    Int_B = I_0 → Int_B' = I_0 →
    Int_JX = -2 * I_0 / k →
    Int_JY = -2 * t * I_0 / k →
    Int_H_diff + Int_V_diff + ((dm + dp) / k) * I_0 =
      Int_JX + Int_JY + c_star * (Int_B - Int_A - Int_A' + Int_B') →
    Int_H_diff + Int_V_diff = 0

def PeriodAndContourLaws : Prop :=
  ∀ (K : Type) [Field K] (P : PeriodMatrixData K),
    P.a * ((P.g₁ : K) - (P.c : K) * P.T) = 1 ∧
    (∀ (D J e : K → K) (u_star : K),
      P.DLaw D → P.JLaw J e → P.ELaw e →
      ∀ (z : K) (j : ℤ), P.IncrementLaws D J e u_star z j) ∧
    ContourCancellation (P.K_sh : K)
      ((P.g₁ : K) - (P.c : K) * P.T) P.deltaCm P.deltaCp

def PeriodMatrixWitness : Prop :=
  ∃ P : PeriodMatrixData ℂ,
    P.K_sh = 2 ∧ P.a = Complex.I ∧ P.S = Complex.I ∧ P.T = Complex.I ∧
    1 - P.a ≠ 0 ∧ 1 + P.a ≠ 0 ∧
    oddFourierBasis P.S 1 = 1 ∧ oddFourierBasis P.S 3 = -eeT P.S

def Spec_IX_4_OddSectionAndIncrements : Prop :=
  AmplitudeShiftLaws ∧
  DeterminantIdentities ∧
  OddSectionFactorization ∧
  PeriodAndContourLaws ∧
  PeriodMatrixWitness

structure CylinderContourInput (K : Type*) [Field K] (V : ValuationSubring K)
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
  ord_V : ∀ u, Vert u → ℤ
  jointGerm : ∀ u, Vert u → K
  jointGerm_bound : ∀ u W, ω ^ 2 * jointGerm u W ∈ V
  A_u : G → G × ℤ → K
  B_u : ∀ u, Vert u → K
  horiz_sample : ∀ u Z, A_u u Z = a ^ ord_u u Z * G_circ Z * G_circ (comp u Z)
  vert_sample : ∀ u W, B_u u W = (-a) ^ ord_V u W * jointGerm u W
  K_sh : ℕ
  K_sh_ne_zero : (K_sh : K) ≠ 0
  c_mat : ℤ
  g₁_mat : ℤ
  E_mat : ℤ
  S_val : K
  T_val : K
  twopiI : K
  twopiI_ne_zero : twopiI ≠ 0
  I_0 : G → K
  Int_A : G → K
  Int_A' : G → K
  Int_B : G → K
  Int_B' : G → K
  Int_JX : G → K
  Int_JY : G → K
  Int_H_diff : G → K
  Int_V_diff : G → K
  c_star : G → K
  eq_int_A : ∀ u, Int_A u = I_0 u
  eq_int_A' : ∀ u, Int_A' u = I_0 u
  eq_int_B : ∀ u, Int_B u = I_0 u
  eq_int_B' : ∀ u, Int_B' u = I_0 u
  eq_int_JX : ∀ u, Int_JX u = -2 * I_0 u / (K_sh : K)
  eq_int_JY : ∀ u,
    Int_JY u = -2 * ((g₁_mat : K) - (c_mat : K) * T_val) * I_0 u / (K_sh : K)
  eq_integrated_two_var : ∀ u,
    Int_H_diff u + Int_V_diff u +
      ((((E_mat - 1 - g₁_mat : ℤ) : K) - (c_mat : K) * (S_val - T_val) +
        (((-1 - E_mat - g₁_mat : ℤ) : K) + (c_mat : K) * (S_val + T_val))) /
        (K_sh : K)) * I_0 u =
      Int_JX u + Int_JY u +
        c_star u * (Int_B u - Int_A u - Int_A' u + Int_B' u)
  cauchy_res_H : ∀ (u : G) (N : ℕ), WindingBounds (I_u u) N →
    Int_H_diff u = twopiI *
      (∑ x : G, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (windingJump (I_u u) x n : K) *
          (twopiI⁻¹ * (1 - a)⁻¹ * A_u u (x, n)))
  cauchy_res_V : ∀ u : G,
    let _ : Fintype (Vert u) := Vert_fin u
    Int_V_diff u = twopiI *
      (∑ W : Vert u, (w_V u W : K) * (twopiI⁻¹ * (1 + a)⁻¹ * B_u u W))

namespace CylinderContourInput

variable {K G : Type*} [Field K] {V : ValuationSubring K}
  [AddCommGroup G] [Fintype G] {q : ℕ} (C : CylinderContourInput K V G q)

def IndexedTrace : Prop :=
  ∀ (u : G) (N : ℕ), WindingBounds (C.I_u u) N →
    let _ : Fintype (C.Vert u) := C.Vert_fin u
    (1 - C.a)⁻¹ *
      (∑ x : G, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (windingJump (C.I_u u) x n : K) *
          (C.a ^ C.ord_u u (x, n) * C.G_circ (x, n) *
            C.G_circ (C.comp u (x, n)))) +
      (1 + C.a)⁻¹ * (∑ W : C.Vert u, (C.w_V u W : K) * C.B_u u W) = 0

def ResidueConclusion : Prop :=
  (∀ u, C.Int_H_diff u + C.Int_V_diff u = 0) ∧
  C.IndexedTrace ∧
  ∀ u W, C.ω ^ 2 * C.B_u u W ∈ V

def ScaledConclusion : Prop :=
  ∃ D : ScaledTraceData K V G q,
    D.a = C.a ∧ D.ω = C.ω ∧ D.β = C.β ∧
    D.G_circ = C.G_circ ∧ D.χ = C.χ ∧ D.Conclusion ∧
    ∀ h : ℕ, 1 ≤ h → HasCyclicQPrimary G q h →
      ∀ g x : G, q • x = 0 →
        let _ : NeZero q := ⟨C.q_prime.ne_zero⟩
        CosetSupport q D.f g x

end CylinderContourInput

def ResidueTraceWitness : Prop :=
  ∃ (V : ValuationSubring ℚ) (C : CylinderContourInput ℚ V (ZMod 3) 3)
    (D : ScaledTraceData ℚ V (ZMod 3) 3),
    HasCyclicQPrimary (ZMod 3) 3 1 ∧
    C.a = 4 ∧
    (∀ u, C.I_0 u = 1) ∧
    (∀ u Z, C.ord_u u Z = 1) ∧
    (∀ u W, C.ord_V u W = 1) ∧
    D.G_circ = C.G_circ ∧ D.χ = C.χ ∧
    (∀ x, D.f x = 1) ∧
    D.f ≠ 0 ∧ D.Conclusion ∧ CosetSupport 3 D.f 0 1

def Spec_IX_5_ResidueTraceBridge : Prop :=
  (∀ (K : Type) [Field K] (V : ValuationSubring K)
    (G : Type) [AddCommGroup G] [Fintype G] (q : ℕ)
    (C : CylinderContourInput K V G q), C.ResidueConclusion) ∧
  (∀ (K : Type) [Field K] (V : ValuationSubring K)
    (G : Type) [AddCommGroup G] [Fintype G] (q : ℕ)
    (C : CylinderContourInput K V G q), C.ScaledConclusion) ∧
  ResidueTraceWitness

end Hilbert12

end
