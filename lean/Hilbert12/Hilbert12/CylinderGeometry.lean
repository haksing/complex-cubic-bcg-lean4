module

public import Hilbert12.CylinderSpec

@[expose] public section

namespace Hilbert12

noncomputable section

open Filter Topology

theorem cylinder_axis_generator (M : AddSubgroup (ℤ × ℤ))
    (hm : ∃ m : ℤ, m ≠ 0 ∧ (m, 0) ∈ M) :
    ∃ K : ℕ, 0 < K ∧ ∀ x : ℤ, (x, 0) ∈ M ↔ (K : ℤ) ∣ x := by
  classical
  obtain ⟨m, hm, hmem⟩ := hm
  have hex : ∃ n : ℕ, 0 < n ∧ ((n : ℤ), 0) ∈ M := by
    by_cases h : 0 ≤ m
    · exact ⟨m.toNat, by omega, by simpa [Int.toNat_of_nonneg h] using hmem⟩
    · have hn : 0 ≤ -m := by omega
      have hnmem : (-m, 0) ∈ M := by simpa using M.neg_mem hmem
      exact ⟨(-m).toNat, by omega, by simpa [Int.toNat_of_nonneg hn] using hnmem⟩
  let K := Nat.find hex
  have hK : 0 < K ∧ ((K : ℤ), 0) ∈ M := Nat.find_spec hex
  have hmul : ∀ q : ℤ, ((K : ℤ) * q, 0) ∈ M := by
    intro q
    simpa [Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, mul_comm] using
      M.zsmul_mem hK.2 q
  refine ⟨K, hK.1, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hk : 0 < (K : ℤ) := by exact_mod_cast hK.1
    have hr : (x % (K : ℤ), 0) ∈ M := by
      have he := Int.emod_add_mul_ediv x (K : ℤ)
      have hs := M.sub_mem hx (hmul (x / (K : ℤ)))
      have he' :
          (x, (0 : ℤ)) - ((K : ℤ) * (x / (K : ℤ)), 0) =
            (x % (K : ℤ), 0) := by
        apply Prod.ext
        · change x - (K : ℤ) * (x / (K : ℤ)) = _
          omega
        · simp
      exact he' ▸ hs
    have hnon := Int.emod_nonneg x hk.ne'
    have hlt := Int.emod_lt_of_pos x hk
    have hz : x % (K : ℤ) = 0 := by
      by_contra hne
      have hpos : 0 < (x % (K : ℤ)).toNat := by omega
      have hmin : K ≤ (x % (K : ℤ)).toNat :=
        Nat.find_min' hex ⟨hpos, by simpa [Int.toNat_of_nonneg hnon] using hr⟩
      omega
    exact ⟨x / (K : ℤ), by
      have he := Int.emod_add_mul_ediv x (K : ℤ)
      rw [hz, zero_add] at he
      exact he.symm⟩
  · rintro ⟨q, rfl⟩
    exact hmul q

theorem cylinder_goursat : CylinderGoursat := by
  intro M hfst hsnd hm _
  obtain ⟨K, hK, haxis⟩ := cylinder_axis_generator M hm
  obtain ⟨lam, hlam⟩ := hsnd 1
  have hline : ∀ y : ℤ, (lam * y, y) ∈ M := by
    intro y
    simpa [zsmul_eq_mul, mul_comm] using M.zsmul_mem hlam y
  have hgraph : ∀ x y : ℤ, (x, y) ∈ M ↔ (K : ℤ) ∣ x - lam * y := by
    intro x y
    rw [← haxis]
    constructor
    · intro h
      simpa using M.sub_mem h (hline y)
    · intro h
      have hsum := M.add_mem h (hline y)
      simpa using hsum
  obtain ⟨u, hu⟩ := hfst 1
  obtain ⟨v, hv⟩ := (hgraph 1 u).mp hu
  have hcop : IsCoprime lam (K : ℤ) := by
    exact ⟨u, v, by linear_combination -hv⟩
  refine ⟨K, hK, lam, hcop, haxis, ?_, hgraph⟩
  intro n
  rw [hgraph]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨v * n - u * q, by
      linear_combination (n : ℤ) * hv - u * hq⟩
  · rintro ⟨q, rfl⟩
    exact ⟨-lam * q, by ring⟩

namespace PrimitiveCylinderData

variable (C : PrimitiveCylinderData)

theorem quadratic_indep (r s t : ℚ)
    (h : (r : ℂ) + s * C.a + t * C.a ^ 2 = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 := by
  have he :
      C.form (r + s * C.d₀ + t * (C.d₀ ^ 2 + C.c * C.f₀ : ℤ))
        (s * C.c + t * (C.d₀ * C.c + C.c * C.E : ℤ)) (-t * C.c) = 0 := by
    unfold form
    push_cast
    linear_combination h -
      ((s : ℂ) + t * (C.a + C.d₀)) * C.a_eq - (t : ℂ) * C.c * C.aS_eq
  obtain ⟨hr, hs, ht⟩ := C.form_zero _ _ _ he
  have hc : (C.c : ℚ) ≠ 0 := by exact_mod_cast C.c_ne
  have ht' : t = 0 := neg_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hc)
  subst t
  simp only [zero_mul, add_zero] at hs hr
  have hs' := (mul_eq_zero.mp hs).resolve_right hc
  subst s
  exact ⟨by simpa using hr, rfl, rfl⟩

theorem matrix_coefficients :
    C.E = -C.A - C.d₀ ∧
    C.B = C.g₁ + C.d₀ * C.E - C.c * C.f₀ ∧
    C.d₀ * C.g₁ - C.b * C.c = 1 := by
  have hchar :
      C.a ^ 3 - (C.d₀ + C.E : ℂ) * C.a ^ 2 +
        ((C.g₁ : ℂ) + C.d₀ * C.E - C.c * C.f₀) * C.a -
        ((C.d₀ : ℂ) * C.g₁ - C.b * C.c) = 0 := by
    linear_combination
      (C.a ^ 2 - C.E * C.a + C.g₁) * C.a_eq +
      (C.c : ℂ) * C.a * C.aS_eq - (C.c : ℂ) * C.aT_eq
  have hrel :
      (((C.d₀ * C.g₁ - C.b * C.c - 1 : ℤ) : ℚ) : ℂ) +
        (((C.B - C.g₁ - C.d₀ * C.E + C.c * C.f₀ : ℤ) : ℚ) : ℂ) * C.a +
        (((C.A + C.d₀ + C.E : ℤ) : ℚ) : ℂ) * C.a ^ 2 = 0 := by
    push_cast
    linear_combination C.cubic - hchar
  obtain ⟨hd, hb, he⟩ := C.quadratic_indep _ _ _ hrel
  have hd' : C.d₀ * C.g₁ - C.b * C.c - 1 = 0 := by exact_mod_cast hd
  have hb' : C.B - C.g₁ - C.d₀ * C.E + C.c * C.f₀ = 0 := by exact_mod_cast hb
  have he' : C.A + C.d₀ + C.E = 0 := by exact_mod_cast he
  exact ⟨by omega, by omega, by omega⟩

theorem norm_relation : C.a_R * Complex.normSq C.a = 1 := by
  have h := C.cubicAt 0
  have h' :
      (C.a_R : ℂ) * (C.a * starRingEnd ℂ C.a) = 1 := by
    simp only [zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at h
    linear_combination -h
  rw [Complex.mul_conj] at h'
  exact_mod_cast h'

theorem im_relation : C.T.im = C.a_R * C.S.im := by
  have hre : C.a.re * C.T.re - C.a.im * C.T.im =
      (C.b : ℝ) + C.g₁ * C.S.re := by
    simpa [Complex.mul_re] using congrArg Complex.re C.aT_eq
  have him : C.a.re * C.T.im + C.a.im * C.T.re =
      (C.g₁ : ℝ) * C.S.im := by
    simpa [Complex.mul_im] using congrArg Complex.im C.aT_eq
  have har : C.a.re = (C.d₀ : ℝ) + C.c * C.S.re := by
    simpa [Complex.mul_re] using congrArg Complex.re C.a_eq
  have hai : C.a.im = (C.c : ℝ) * C.S.im := by
    simpa [Complex.mul_im] using congrArg Complex.im C.a_eq
  have hd : (C.d₀ : ℝ) * C.g₁ - C.b * C.c = 1 := by
    exact_mod_cast C.matrix_coefficients.2.2
  have hn : Complex.normSq C.a * C.T.im = C.S.im := by
    rw [Complex.normSq_apply]
    linear_combination
      C.a.re * him - C.a.im * hre +
      (C.g₁ : ℝ) * C.S.im * har -
      ((C.b : ℝ) + C.g₁ * C.S.re) * hai + C.S.im * hd
  linear_combination C.a_R * hn - C.T.im * C.norm_relation

theorem period_statement : CylinderPeriodStatement C := by
  obtain ⟨he, hb, hd⟩ := C.matrix_coefficients
  have ht :
      C.T = ((C.b : ℂ) + C.g₁ * C.S) / ((C.d₀ : ℂ) + C.c * C.S) := by
    rw [← C.a_eq]
    apply (eq_div_iff C.a_ne).mpr
    rw [mul_comm]
    exact C.aT_eq
  have hp : 0 < C.T.im := by
    rw [C.im_relation]
    exact mul_pos C.a_R_pos C.S_im_pos
  have hl : C.T.im < C.S.im := by
    rw [C.im_relation]
    exact mul_lt_of_lt_one_left C.S_im_pos C.a_R_lt_one
  exact ⟨he, hb, hd, C.norm_relation, ht, hp, C.im_relation, hl⟩

theorem X_kernel (Z : Cylinder C.K) (hZ : C.projX Z = 0) :
    ∃ m : ℤ, Z = m • C.sigma := by
  obtain ⟨z, j, rfl⟩ := C.exists_pt Z
  rw [C.X_pt, C.ell_zero, pureSLattice_mem] at hZ
  obtain ⟨r, s, hs⟩ := hZ
  refine ⟨j + s * (C.K : ℤ), ?_⟩
  rw [C.sigma_pt, C.pt_zsmul]
  apply Prod.ext
  · change zClass z = zClass (((j + s * (C.K : ℤ) : ℤ) : ℂ) * C.S₀)
    rw [← sub_eq_zero, ← map_sub, zClass_zero_iff]
    refine ⟨r, ?_⟩
    push_cast
    linear_combination -hs + (s : ℂ) * C.scaleS
  · change (j : ZMod C.K) = (((j + s * (C.K : ℤ)) * 1 : ℤ) : ZMod C.K)
    simp

theorem pi_kernel_iff (Z : Cylinder C.K) :
    C.pi Z = 0 ↔ ∃ m n : ℤ, Z = m • C.sigma + n • C.tau := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (C.down_zero_iff (C.projX Z)).mp h
    have hx : C.projX (Z - n • C.tau) = 0 := by
      rw [map_sub, map_zsmul, C.X_tau, hn, sub_self]
    obtain ⟨m, hm⟩ := C.X_kernel _ hx
    exact ⟨m, n, sub_eq_iff_eq_add.mp hm⟩
  · rintro ⟨m, n, rfl⟩
    rw [map_add, map_zsmul, map_zsmul, C.pi_sigma, C.pi_tau]
    simp

theorem pi_kernel :
    C.pi.ker = AddSubgroup.zmultiples C.sigma ⊔ AddSubgroup.zmultiples C.tau := by
  ext Z
  rw [AddMonoidHom.mem_ker, C.pi_kernel_iff, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨_, AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩,
      _, AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨m, n, rfl⟩

theorem projection_statement : CylinderProjectionStatement C :=
  ⟨C.X_sigma, C.Y_tau, C.X_tau, C.Y_sigma, C.w_nontorsion, C.piY_eq, C.pi_kernel⟩

theorem pi_surjective : Function.Surjective C.pi := by
  intro s
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective C.L s
  refine ⟨C.pt (z / C.γ) 0, ?_⟩
  rw [C.pi_pt]
  simp only [Int.cast_zero, zero_mul, sub_zero]
  change ((C.γ * (z / C.γ) : ℂ) : ℂ ⧸ C.L) = _
  rw [mul_div_cancel₀ _ C.γ_ne_zero]
  rfl

theorem horiz_kernel (Z : C.horizSubgroup) (hz : C.pi Z.1 = 0) :
    Z ∈ C.deltaSubgroup := by
  obtain ⟨m, n, h⟩ := (C.pi_kernel_iff _).mp hz
  have hh := (C.horiz_iff _).mp Z.2
  rw [h, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    C.X_sigma, C.X_tau, C.Y_sigma, C.Y_tau, smul_zero, zero_add, smul_zero,
    add_zero, smul_neg] at hh
  have hn : n + m = 0 := C.w_nontorsion _ (by rw [add_zsmul, hh, neg_add_cancel])
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨m, Subtype.ext ?_⟩
  change m • C.delta = Z.1
  rw [h, delta, smul_sub, show n = -m by omega, neg_smul]
  abel

theorem horiz_bijective : Function.Bijective C.piHorizQuot := by
  constructor
  · intro x y h
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective C.deltaSubgroup x
    obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk'_surjective C.deltaSubgroup y
    change C.piHoriz P = C.piHoriz Q at h
    rw [← sub_eq_zero, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply C.horiz_kernel
    change C.pi (P.1 - Q.1) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  · intro s
    obtain ⟨Z, hz⟩ := C.pi_surjective s.1
    have hd : C.down (C.projX Z - C.projY Z) = 0 := by
      rw [map_sub]
      change C.pi Z - C.piY Z = 0
      rw [C.piY_eq, hz, (C.GaL_iff _).mp s.2, sub_self]
    obtain ⟨n, hn⟩ := (C.down_zero_iff _).mp hd
    have hh : Z - n • C.tau ∈ C.horizSubgroup := by
      rw [C.horiz_iff, map_sub, map_sub, map_zsmul, map_zsmul, C.X_tau,
        C.Y_tau, smul_zero, sub_zero]
      exact sub_eq_iff_eq_add.mpr (by
        rw [add_comm]
        exact sub_eq_iff_eq_add.mp hn)
    let P : C.horizSubgroup := ⟨Z - n • C.tau, hh⟩
    refine ⟨QuotientAddGroup.mk' C.deltaSubgroup P, Subtype.ext ?_⟩
    change C.pi (Z - n • C.tau) = s.1
    rw [map_sub, map_zsmul, C.pi_tau, smul_zero, sub_zero, hz]

theorem vert_kernel (Z : Cylinder C.K) (hz : C.pi Z = 0)
    (hv : C.projX Z + C.projY Z = 0) :
    Z ∈ AddSubgroup.zmultiples C.deltaPrime := by
  obtain ⟨m, n, rfl⟩ := (C.pi_kernel_iff _).mp hz
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    C.X_sigma, C.X_tau, C.Y_sigma, C.Y_tau, smul_zero, zero_add, smul_zero,
    add_zero, smul_neg, ← sub_zsmul] at hv
  have hn : n = m := sub_eq_zero.mp (C.w_nontorsion _ hv)
  subst n
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by rw [deltaPrime, smul_add]⟩

theorem vert_bijective (U : C.horizSubgroup) :
    Function.Bijective (C.piVertQuot U) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ P =>
      induction y using Quotient.inductionOn with
      | _ Q =>
        intro h
        apply Quotient.sound
        change (C.vertSetoid U.1).r P Q
        rw [C.vertSetoid_iff]
        apply C.vert_kernel
        · rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val h
        · have hp : C.projX P.1 + C.projY P.1 = C.projX U.1 := P.2
          have hq : C.projX Q.1 + C.projY Q.1 = C.projX U.1 := Q.2
          rw [map_sub, map_sub]
          calc
            _ = (C.projX P.1 + C.projY P.1) -
                (C.projX Q.1 + C.projY Q.1) := by abel
            _ = 0 := by rw [hp, hq, sub_self]
  · intro s
    obtain ⟨Z, hz⟩ := C.pi_surjective s.1
    have hd : C.down (C.projX Z + C.projY Z - C.projX U.1) = 0 := by
      rw [map_sub, map_add]
      change C.pi Z + C.piY Z - C.pi U.1 = 0
      rw [C.piY_eq, hz]
      exact sub_eq_zero.mpr s.2.2
    obtain ⟨n, hn⟩ := (C.down_zero_iff _).mp hd
    have hv : Z - n • C.tau ∈ C.vertSet U.1 := by
      change C.projX (Z - n • C.tau) + C.projY (Z - n • C.tau) = _
      rw [map_sub, map_sub, map_zsmul, map_zsmul, C.X_tau, C.Y_tau, smul_zero,
        sub_zero, ← hn]
      abel
    let P : C.vertSet U.1 := ⟨Z - n • C.tau, hv⟩
    refine ⟨Quotient.mk _ P, Subtype.ext ?_⟩
    change C.pi (Z - n • C.tau) = s.1
    rw [map_sub, map_zsmul, C.pi_tau, smul_zero, sub_zero, hz]

theorem fiber_statement : CylinderFiberStatement C :=
  ⟨⟨C.horiz_rat, C.horiz_bijective⟩, fun U => ⟨C.vert_rat U, C.vert_bijective U⟩⟩

theorem coord_repr (Z : C.RatCylinder) :
    ∃ r : ℚ, zClass ((r : ℂ) + (C.coordRho Z : ℂ) * C.S₀ +
      (C.coordTauC Z : ℂ) * C.T₀) = Z.1.1 := by
  obtain ⟨r, hr⟩ := C.rawCoords_spec Z
  refine ⟨r, ?_⟩
  rw [C.coordRho_eq, C.coordTauC_eq, ← hr]
  congr 1
  unfold form
  push_cast
  linear_combination ((C.rawCoords Z).1 : ℂ) * C.scaleS +
    ((C.rawCoords Z).2 : ℂ) * C.scaleT

theorem coord_unique (Z : C.RatCylinder) (r s t : ℚ)
    (h : zClass ((r : ℂ) + (s : ℂ) * C.S₀ + (t : ℂ) * C.T₀) = Z.1.1) :
    C.coordRho Z = s ∧ C.coordTauC Z = t := by
  have he : C.rawCoords Z = (s / C.K, t / C.K) := by
    apply C.rawCoords_unique Z r
    rw [← h]
    congr 1
    unfold form S₀ T₀
    push_cast
    ring
  rw [C.coordRho_eq, C.coordTauC_eq, he]
  exact ⟨mul_div_cancel₀ _ C.K_rat_ne, mul_div_cancel₀ _ C.K_rat_ne⟩

theorem coord_sigma :
    C.coordRho C.sigmaRat = 1 ∧ C.coordTauC C.sigmaRat = 0 :=
  C.coord_unique C.sigmaRat 0 1 0 (by simp [sigmaRat, sigma])

theorem coord_tau :
    C.coordRho C.tauRat = 0 ∧ C.coordTauC C.tauRat = 1 :=
  C.coord_unique C.tauRat 0 0 1 (by simp [tauRat, tau])

theorem coord_axis (h : ℚ) :
    C.coordRho (C.ratAxisPt h) = 0 ∧ C.coordTauC (C.ratAxisPt h) = 0 :=
  C.coord_unique (C.ratAxisPt h) h 0 0 (by simp [ratAxisPt])

theorem ordered_coords (Z : C.RatCylinder) :
    C.coordRho (C.ordered Z) = C.coordRho Z - ⌊C.coordRho Z⌋ ∧
    C.coordTauC (C.ordered Z) = C.coordTauC Z + ⌊-C.coordTauC Z⌋ := by
  simp [ordered, map_sub, map_add, map_zsmul, C.coord_sigma.1, C.coord_sigma.2,
    C.coord_tau.1, C.coord_tau.2, zsmul_eq_mul]

theorem ordered_spec (Z : C.RatCylinder) : C.IsOrderedRep (C.ordered Z) := by
  unfold IsOrderedRep
  rw [(C.ordered_coords Z).1, (C.ordered_coords Z).2]
  have h₁ := Int.floor_le (C.coordRho Z)
  have h₂ := Int.lt_floor_add_one (C.coordRho Z)
  have h₃ := Int.floor_le (-C.coordTauC Z)
  have h₄ := Int.lt_floor_add_one (-C.coordTauC Z)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem ordered_pi (Z : C.RatCylinder) : C.pi (C.ordered Z).1 = C.pi Z.1 := by
  change C.pi (Z.1 - ⌊C.coordRho Z⌋ • C.sigma +
    ⌊-C.coordTauC Z⌋ • C.tau) = _
  rw [map_add, map_sub, map_zsmul, map_zsmul, C.pi_sigma, C.pi_tau]
  simp

theorem ordered_unique (P Q : C.RatCylinder) (hp : C.IsOrderedRep P)
    (hq : C.IsOrderedRep Q) (he : C.pi P.1 = C.pi Q.1) : P = Q := by
  rw [← sub_eq_zero, ← map_sub] at he
  obtain ⟨m, n, h⟩ := (C.pi_kernel_iff _).mp he
  have h' : P - Q = m • C.sigmaRat + n • C.tauRat := Subtype.ext h
  have hr := congrArg C.coordRho h'
  have ht := congrArg C.coordTauC h'
  simp [map_sub, map_add, map_zsmul, C.coord_sigma.1, C.coord_sigma.2,
    C.coord_tau.1, C.coord_tau.2, zsmul_eq_mul] at hr ht
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hp
  obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hq
  have hm1 : (-1 : ℚ) < m := by linarith
  have hm2 : (m : ℚ) < 1 := by linarith
  have hn1 : (-1 : ℚ) < n := by linarith
  have hn2 : (n : ℚ) < 1 := by linarith
  have hm1' : -1 < m := by exact_mod_cast hm1
  have hm2' : m < 1 := by exact_mod_cast hm2
  have hn1' : -1 < n := by exact_mod_cast hn1
  have hn2' : n < 1 := by exact_mod_cast hn2
  have hm : m = 0 := by omega
  have hn : n = 0 := by omega
  rw [hm, hn, zero_smul, zero_smul, add_zero] at h'
  exact sub_eq_zero.mp h'

theorem ordered_eq_of_pi (P Q : C.RatCylinder) (h : C.pi P.1 = C.pi Q.1) :
    C.ordered P = C.ordered Q := by
  apply C.ordered_unique _ _ (C.ordered_spec _) (C.ordered_spec _)
  rw [C.ordered_pi, C.ordered_pi, h]

theorem ordered_id (P : C.RatCylinder) (h : C.IsOrderedRep P) :
    C.ordered P = P :=
  C.ordered_unique _ _ (C.ordered_spec _) h (C.ordered_pi P)

theorem ordered_axis (P : C.RatCylinder) (h : ℚ) :
    C.ordered (P + C.ratAxisPt h) = C.ordered P + C.ratAxisPt h := by
  simp only [ordered, map_add, (C.coord_axis h).1, (C.coord_axis h).2, add_zero]
  abel

theorem ordered_axis_spec (P : C.RatCylinder) (h : ℚ) (hp : C.IsOrderedRep P) :
    C.IsOrderedRep (P + C.ratAxisPt h) := by
  unfold IsOrderedRep
  rw [map_add, map_add, (C.coord_axis h).1, (C.coord_axis h).2, add_zero, add_zero]
  exact hp

theorem coordinate_statement : CylinderCoordinateStatement C := by
  refine ⟨C.coord_repr, C.coord_unique, fun P Q => ⟨map_add _ P Q, map_add _ P Q⟩,
    C.coord_sigma.1, C.coord_sigma.2, C.coord_tau.1, C.coord_tau.2, ?_,
    C.coord_axis, ?_⟩
  · rw [deltaRat, map_sub, C.coord_sigma.1, C.coord_tau.1, sub_zero]
  · intro Z
    refine ⟨C.ordered Z, ⟨C.ordered_pi Z, C.ordered_spec Z⟩, ?_⟩
    rintro R ⟨hr, ho⟩
    exact C.ordered_unique _ _ ho (C.ordered_spec _) (hr.trans (C.ordered_pi Z).symm)

theorem repr_pt (P : C.RatCylinder) :
    ∃ r : ℚ, ∃ j : ℤ,
      P.1 = C.pt (C.form r (C.rawCoords P).1 (C.rawCoords P).2) j := by
  obtain ⟨r, hr⟩ := C.rawCoords_spec P
  exact ⟨r, P.1.2.val, Prod.ext hr.symm (C.cast_val _).symm⟩

theorem matched_coord (P Q : C.RatCylinder)
    (h : C.projY P.1 = C.projX Q.1) : C.coordRho P = -C.coordTauC Q := by
  obtain ⟨r, i, hp⟩ := C.repr_pt P
  obtain ⟨u, j, hq⟩ := C.repr_pt Q
  rw [hp, hq, C.Y_pt, C.X_pt, C.ell_eq] at h
  obtain ⟨m, n, hn⟩ := h
  let s := (C.rawCoords P).1
  let t := (C.rawCoords P).2 + (C.nu : ℚ) * i / C.K
  let v := (C.rawCoords Q).1 - (j : ℚ) / C.K
  let w := (C.rawCoords Q).2
  have hp' :
      C.form r (C.rawCoords P).1 (C.rawCoords P).2 + C.nu * i * C.T₀ =
        C.form r s t := by
    unfold form s t T₀
    push_cast
    ring
  have hq' :
      C.form u (C.rawCoords Q).1 (C.rawCoords Q).2 - j * C.S₀ =
        C.form u v w := by
    unfold form v w S₀
    push_cast
    ring
  rw [hp', hq'] at hn
  have he :
      C.form (r * C.d₀ + s * C.f₀ + t * C.b - u - m)
        (r * C.c + s * C.E + t * C.g₁ - v - n) (-s - w) = 0 := by
    unfold form at hn ⊢
    push_cast
    linear_combination hn - (r : ℂ) * C.a_eq -
      (s : ℂ) * C.aS_eq - (t : ℂ) * C.aT_eq
  have hsw : -s - w = 0 := (C.form_zero _ _ _ he).2.2
  rw [C.coordRho_eq, C.coordTauC_eq]
  change (C.K : ℚ) * s = -(C.K * w)
  linear_combination -(C.K : ℚ) * hsw

theorem match_swap {P Q : C.RatCylinder} (h : C.IsMatched P Q) :
    C.IsMatched Q P := ⟨h.2.symm, h.1.symm⟩

theorem move_match {P Q : C.RatCylinder} (h : C.IsMatched P Q) (i : ℤ) :
    C.IsMatched (C.moveP P i) (C.moveQ Q i) := by
  change C.projX (P.1 + i • C.sigma) = C.projY (Q.1 - i • C.tau) ∧
    C.projY (P.1 + i • C.sigma) = C.projX (Q.1 - i • C.tau)
  rw [map_add, map_sub, map_add, map_sub, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, C.X_sigma, C.Y_tau, C.Y_sigma, C.X_tau, smul_zero, add_zero,
    sub_zero, smul_neg, ← sub_eq_add_neg]
  exact ⟨h.1, by rw [h.2]⟩

theorem move_match' {P Q : C.RatCylinder} (h : C.IsMatched P Q) (i : ℤ) :
    C.IsMatched (C.moveQ P i) (C.moveP Q i) :=
  C.match_swap (C.move_match (C.match_swap h) i)

theorem moveP_pi (P : C.RatCylinder) (i : ℤ) :
    C.pi (C.moveP P i).1 = C.pi P.1 := by
  change C.pi (P.1 + i • C.sigma) = _
  rw [map_add, map_zsmul, C.pi_sigma, smul_zero, add_zero]

theorem moveQ_pi (Q : C.RatCylinder) (i : ℤ) :
    C.pi (C.moveQ Q i).1 = C.pi Q.1 := by
  change C.pi (Q.1 - i • C.tau) = _
  rw [map_sub, map_zsmul, C.pi_tau, smul_zero, sub_zero]

theorem matched_statement : CylinderMatchedStatement C := by
  intro P Q h
  have hp := C.matched_coord P Q h.2
  have hq := C.matched_coord Q P h.1.symm
  refine ⟨hp, hq, C.move_match h, C.move_match' h, C.ordered_spec _,
    C.ordered_spec _, ?_, ?_⟩
  · have hm := C.move_match'
      (C.move_match h (-⌊C.coordRho P⌋)) (-⌊C.coordRho Q⌋)
    have he₁ :
        C.moveQ (C.moveP P (-⌊C.coordRho P⌋)) (-⌊C.coordRho Q⌋) = C.ordered P := by
      unfold moveP moveQ ordered
      rw [← hq, neg_smul, neg_smul]
      abel
    have he₂ :
        C.moveP (C.moveQ Q (-⌊C.coordRho P⌋)) (-⌊C.coordRho Q⌋) = C.ordered Q := by
      unfold moveP moveQ ordered
      rw [← hp, neg_smul, neg_smul]
      abel
    rw [he₁, he₂] at hm
    exact hm
  · dsimp only
    unfold moveP moveQ ordered
    rw [← hp, ← hq]
    constructor <;> abel

theorem axis_X (h : ℚ) : C.projX (C.ratAxisPt h).1 = C.ell h := by
  have he : (C.ratAxisPt h).1 = C.pt h 0 := by simp [ratAxisPt, pt]
  rw [he, C.X_pt]
  simp

theorem axis_Y (h : ℚ) : C.projY (C.ratAxisPt h).1 = C.ell (C.a * h) := by
  have he : (C.ratAxisPt h).1 = C.pt h 0 := by simp [ratAxisPt, pt]
  rw [he, C.Y_pt]
  simp

theorem compatible_eq (h : ℚ) (hh : C.IsCompatibleDisp h) :
    ∃ m : ℤ, C.a * h = (h : ℂ) + m + (⌊(C.c : ℚ) * h⌋ : ℂ) * C.S := by
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := hh
  have hn' : (C.c : ℂ) * h = n := by exact_mod_cast hn
  have hm' : ((C.d₀ : ℂ) - 1) * h = m := by exact_mod_cast hm
  refine ⟨m, ?_⟩
  rw [hn, Int.floor_intCast, C.a_eq]
  linear_combination hm' + C.S * hn'

theorem compatible_axis (h : ℚ) (hh : C.IsCompatibleDisp h) :
    C.projX (C.ratAxisPt h).1 = C.projY (C.ratAxisPt h).1 := by
  obtain ⟨m, hm⟩ := C.compatible_eq h hh
  rw [C.axis_X, C.axis_Y]
  symm
  rw [C.ell_eq]
  exact ⟨m, ⌊(C.c : ℚ) * h⌋, by linear_combination hm⟩

theorem compatible_match {P Q : C.RatCylinder} (hm : C.IsMatched P Q)
    {h : ℚ} (hh : C.IsCompatibleDisp h) :
    C.IsMatched (P + C.ratAxisPt h) (Q + C.ratAxisPt h) := by
  have he := C.compatible_axis h hh
  change C.projX (P.1 + (C.ratAxisPt h).1) = C.projY (Q.1 + (C.ratAxisPt h).1) ∧
    C.projY (P.1 + (C.ratAxisPt h).1) = C.projX (Q.1 + (C.ratAxisPt h).1)
  rw [map_add, map_add, map_add, map_add, he, hm.1, hm.2]
  exact ⟨rfl, rfl⟩

theorem ell_xArg (z : ℂ) (j : ZMod C.K) :
    C.ell (C.xArg z j) = C.projX (zClass z, j) := by
  let i : ℤ := (-j).val
  have hi : (i : ZMod C.K) = -j := C.cast_val _
  have hp : (zClass z, j) = C.pt z (-i) := by
    simp [pt, hi]
  rw [hp, C.X_pt]
  congr 1
  unfold xArg i
  push_cast
  ring

theorem ell_yArg (z : ℂ) (j : ZMod C.K) :
    C.ell (C.a * C.yArg z j) = C.projY (zClass z, j) := by
  let i : ℤ := j.val
  let n : ℤ := ((C.nu : ZMod C.K) * (j - C.lam)).val
  have hi : (i : ZMod C.K) = j := C.cast_val _
  have hn : (n : ZMod C.K) = (C.nu : ZMod C.K) * (j - C.lam) := C.cast_val _
  have hnu : (1 : ZMod C.K) - C.nu * C.lam = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr C.nu_lam
    push_cast at h
    exact h
  have hd : (C.K : ℤ) ∣ 1 + n - C.nu * i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hi, hn]
    linear_combination hnu
  obtain ⟨q, hq⟩ := hd
  have hqc : (1 : ℂ) + n - C.nu * i = C.K * (q : ℂ) := by
    exact_mod_cast hq
  have hp : (zClass z, j) = C.pt z i := by simp [pt, hi]
  rw [hp, C.Y_pt, C.ell_eq]
  refine ⟨q * C.b, q * C.g₁, ?_⟩
  change C.a * (z + (1 + (n : ℂ)) * C.T₀) -
    C.a * (z + C.nu * i * C.T₀) = _
  push_cast
  linear_combination C.a * C.T₀ * hqc + C.a * (q : ℂ) * C.scaleT +
    (q : ℂ) * C.aT_eq

theorem stepX_mem (Q : C.RatCylinder) : C.stepX Q ∈ C.kSubspace := by
  unfold stepX xArg
  exact add_mem (C.ratLift_spec Q).1
    (by simpa using C.k_int_mul ((-Q.1.2).val : ℤ) C.k_S₀)

theorem stepY_mem (P : C.RatCylinder) : C.stepY P ∈ C.kSubspace := by
  unfold stepY yArg
  apply add_mem (C.ratLift_spec P).1
  rw [add_mul, one_mul]
  apply add_mem C.k_T₀
  simpa using C.k_int_mul
    (((C.nu : ZMod C.K) * (P.1.2 - C.lam)).val : ℤ) C.k_T₀

theorem step_period {P Q : C.RatCylinder} (h : C.IsMatched P Q) :
    ∃ m : ℤ, C.a * C.stepY P =
      C.stepX Q + m + (C.periodIndex (C.stepY P) (C.stepX Q) : ℂ) * C.S := by
  have he : C.ell (C.a * C.stepY P) = C.ell (C.stepX Q) := by
    unfold stepY stepX
    rw [C.ell_yArg, C.ell_xArg, (C.ratLift_spec P).2, (C.ratLift_spec Q).2]
    exact h.2
  obtain ⟨m, n, hn⟩ := (C.ell_eq _ _).mp he
  have hi : C.periodIndex (C.stepY P) (C.stepX Q) = n := by
    unfold periodIndex
    rw [hn]
    have hs := C.S_im_pos.ne'
    simp [Complex.mul_im, hs]
  exact ⟨m, by rw [hi]; linear_combination hn⟩

end PrimitiveCylinderData

theorem ee_zero : ee 0 = 1 := by simp [ee]

theorem ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  rw [ee, mul_add, Complex.exp_add]
  rfl

theorem ee_neg (x : ℂ) : ee (-x) = (ee x)⁻¹ := by
  simp [ee, Complex.exp_neg]

theorem ee_ne_zero (x : ℂ) : ee x ≠ 0 := Complex.exp_ne_zero _

theorem ee_one : ee 1 = 1 := by
  simp [ee]

theorem ee_half : ee (1 / 2) = -1 := by
  unfold ee
  rw [show (2 : ℂ) * Real.pi * Complex.I * (1 / 2) =
    Real.pi * Complex.I by ring]
  exact Complex.exp_pi_mul_I

theorem ee_int_mul (n : ℤ) (x : ℂ) : ee (n * x) = ee x ^ n := by
  unfold ee
  rw [show (2 : ℂ) * Real.pi * Complex.I * (n * x) =
    n * (2 * Real.pi * Complex.I * x) by ring]
  exact Complex.exp_int_mul _ _

theorem ee_int (n : ℤ) : ee n = 1 := by
  simpa [ee_one] using ee_int_mul n 1

theorem ee_nat_mul (n : ℕ) (x : ℂ) : ee (n * x) = ee x ^ n := by
  simpa using ee_int_mul (n : ℤ) x

theorem ee_rat_root (q : ℚ) : IsRootOfUnity (ee q) := by
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [← ee_nat_mul]
  have he : (q.den : ℂ) * (q : ℂ) = q.num := by
    have hq : (q.den : ℚ) * q = q.num := by
      have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      rw [mul_comm, ← eq_div_iff hd]
      exact (Rat.num_div_den q).symm
    exact_mod_cast hq
  rw [he, ee_int]

theorem ee_continuous : Continuous ee := by
  unfold ee
  fun_prop

namespace IsRootOfUnity

theorem one : IsRootOfUnity 1 := ⟨1, by omega, one_pow _⟩

theorem neg_one : IsRootOfUnity (-1) := ⟨2, by omega, by norm_num⟩

theorem ne_zero {x : ℂ} (h : IsRootOfUnity x) : x ≠ 0 := by
  obtain ⟨n, hn, he⟩ := h
  intro hx
  rw [hx, zero_pow hn.ne'] at he
  exact zero_ne_one he

theorem mul {x y : ℂ} (hx : IsRootOfUnity x) (hy : IsRootOfUnity y) :
    IsRootOfUnity (x * y) := by
  obtain ⟨m, hm, h₁⟩ := hx
  obtain ⟨n, hn, h₂⟩ := hy
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, h₁, one_pow, Nat.mul_comm, pow_mul, h₂, one_pow, one_mul]

theorem inv {x : ℂ} (hx : IsRootOfUnity x) : IsRootOfUnity x⁻¹ := by
  obtain ⟨n, hn, he⟩ := hx
  exact ⟨n, hn, by rw [inv_pow, he, inv_one]⟩

theorem zpow {x : ℂ} (hx : IsRootOfUnity x) (k : ℤ) :
    IsRootOfUnity (x ^ k) := by
  obtain ⟨n, hn, he⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]

end IsRootOfUnity

namespace InMuPowGroup

variable {a x y : ℂ}

theorem root (a : ℂ) (h : IsRootOfUnity x) : InMuPowGroup a x :=
  ⟨x, 0, h, by simp⟩

theorem one (a : ℂ) : InMuPowGroup a 1 := root a IsRootOfUnity.one

theorem generator (a : ℂ) : InMuPowGroup a a :=
  ⟨1, 1, IsRootOfUnity.one, by simp⟩

theorem ne_zero (ha : a ≠ 0) (h : InMuPowGroup a x) : x ≠ 0 := by
  obtain ⟨ζ, k, hζ, rfl⟩ := h
  exact mul_ne_zero hζ.ne_zero (zpow_ne_zero _ ha)

theorem mul (ha : a ≠ 0) (hx : InMuPowGroup a x) (hy : InMuPowGroup a y) :
    InMuPowGroup a (x * y) := by
  obtain ⟨ζ, k, hζ, rfl⟩ := hx
  obtain ⟨ξ, l, hξ, rfl⟩ := hy
  exact ⟨ζ * ξ, k + l, hζ.mul hξ, by rw [zpow_add₀ ha]; ring⟩

theorem inv (hx : InMuPowGroup a x) : InMuPowGroup a x⁻¹ := by
  obtain ⟨ζ, k, hζ, rfl⟩ := hx
  exact ⟨ζ⁻¹, -k, hζ.inv, by rw [zpow_neg, mul_inv]⟩

theorem div (ha : a ≠ 0) (hx : InMuPowGroup a x) (hy : InMuPowGroup a y) :
    InMuPowGroup a (x / y) := by
  rw [div_eq_mul_inv]
  exact mul ha hx hy.inv

end InMuPowGroup

theorem IsCylinderSign.ne_zero {s : ℂ} (h : IsCylinderSign s) : s ≠ 0 := by
  rcases h with rfl | rfl <;> norm_num

theorem IsCylinderSign.root {s : ℂ} (h : IsCylinderSign s) : IsRootOfUnity s := by
  rcases h with rfl | rfl
  · exact IsRootOfUnity.one
  · exact IsRootOfUnity.neg_one

namespace PrimitiveCylinderData

variable (C : PrimitiveCylinderData)

theorem kappa_root (h : ℚ) : IsRootOfUnity (C.kappaH h) :=
  (IsRootOfUnity.neg_one.zpow _).mul (ee_rat_root _)

theorem eeGroup_one : C.InEePowGroup 1 :=
  ⟨0, zero_mem _, 0, by simp [ee_zero]⟩

theorem eeGroup_ee {x : ℂ} (hx : x ∈ C.kSubspace) : C.InEePowGroup (ee x) :=
  ⟨x, hx, 0, by simp⟩

theorem eeGroup_ne {x : ℂ} (hx : C.InEePowGroup x) : x ≠ 0 := by
  obtain ⟨z, _, k, rfl⟩ := hx
  exact mul_ne_zero (ee_ne_zero _) (zpow_ne_zero _ C.a_ne)

theorem eeGroup_mul {x y : ℂ} (hx : C.InEePowGroup x) (hy : C.InEePowGroup y) :
    C.InEePowGroup (x * y) := by
  obtain ⟨z, hz, k, rfl⟩ := hx
  obtain ⟨w, hw, l, rfl⟩ := hy
  exact ⟨z + w, add_mem hz hw, k + l, by
    rw [ee_add, zpow_add₀ C.a_ne]
    ring⟩

theorem eeGroup_inv {x : ℂ} (hx : C.InEePowGroup x) :
    C.InEePowGroup x⁻¹ := by
  obtain ⟨z, hz, k, rfl⟩ := hx
  exact ⟨-z, neg_mem hz, -k, by rw [ee_neg, zpow_neg, mul_inv]⟩

theorem eeGroup_div {x y : ℂ} (hx : C.InEePowGroup x) (hy : C.InEePowGroup y) :
    C.InEePowGroup (x / y) := by
  rw [div_eq_mul_inv]
  exact C.eeGroup_mul hx (C.eeGroup_inv hy)

theorem eeGroup_sign {s : ℂ} (hs : IsCylinderSign s) : C.InEePowGroup s := by
  rcases hs with rfl | rfl
  · exact C.eeGroup_one
  · rw [← ee_half]
    exact C.eeGroup_ee (by simpa using C.k_rat (1 / 2))

theorem eeGroup_neg_pow (n : ℤ) : C.InEePowGroup ((-1 : ℂ) ^ n) := by
  rw [← ee_half, ← ee_int_mul]
  exact C.eeGroup_ee (C.k_int_mul _ (by simpa using C.k_rat (1 / 2)))

theorem eeGroup_a : C.InEePowGroup C.a :=
  ⟨0, zero_mem _, 1, by simp [ee_zero]⟩

theorem eeGroup_kappa (h : ℚ) : C.InEePowGroup (C.kappaH h) :=
  C.eeGroup_mul (C.eeGroup_neg_pow _) (C.eeGroup_ee (C.k_rat _))

theorem zeroFactor_mu {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    (x : ℂ) : InMuPowGroup C.a (C.zeroFactor α β x) := by
  classical
  unfold zeroFactor
  split
  · exact InMuPowGroup.div C.a_ne
      (InMuPowGroup.mul C.a_ne (InMuPowGroup.generator _)
        (InMuPowGroup.root _ ha.root)) (InMuPowGroup.root _ hb.root)
  · exact InMuPowGroup.one _

theorem zeroFactor_ee {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    (x : ℂ) : C.InEePowGroup (C.zeroFactor α β x) := by
  classical
  unfold zeroFactor
  split
  · exact C.eeGroup_div (C.eeGroup_mul C.eeGroup_a (C.eeGroup_sign ha))
      (C.eeGroup_sign hb)
  · exact C.eeGroup_one

theorem stepConversion_mu {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    (P Q : C.RatCylinder) (h : ℚ) : InMuPowGroup C.a (C.stepConversion α β P Q h) := by
  unfold stepConversion
  dsimp only
  apply InMuPowGroup.mul C.a_ne
  · apply InMuPowGroup.root
    apply (C.kappa_root h).mul
    simpa using ee_rat_root
      (-(C.periodIndex (C.stepY P) (C.stepX Q) : ℚ) * h)
  · exact InMuPowGroup.div C.a_ne (C.zeroFactor_mu ha hb _) (C.zeroFactor_mu ha hb _)

theorem stepConversion_ee {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    (P Q : C.RatCylinder) (h : ℚ) : C.InEePowGroup (C.stepConversion α β P Q h) := by
  unfold stepConversion
  dsimp only
  apply C.eeGroup_mul
  · apply C.eeGroup_mul (C.eeGroup_kappa h)
    apply C.eeGroup_ee
    simpa using C.k_rat (-(C.periodIndex (C.stepY P) (C.stepX Q) : ℚ) * h)
  · exact C.eeGroup_div (C.zeroFactor_ee ha hb _) (C.zeroFactor_ee ha hb _)

theorem signedProduct_induction (f : ℤ → ℂ) (hf : ∀ i, f i ≠ 0)
    (R : ℤ → ℂ → Prop) (hzero : R 0 1)
    (hstep : ∀ i z, R i z ↔ R (i + 1) (f i * z)) (k : ℤ) :
    R k (signedProduct f k) := by
  have hpos : ∀ n : ℕ, R n (∏ i ∈ Finset.range n, f i) := by
    intro n
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm, Nat.cast_succ]
      exact (hstep _ _).mp ih
  have hneg : ∀ n : ℕ, R (-(n : ℤ))
      (∏ i ∈ Finset.range n, (f (-(i : ℤ) - 1))⁻¹) := by
    intro n
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ, neg_add, ← sub_eq_add_neg]
      apply (hstep (-(n : ℤ) - 1) _).mpr
      rw [sub_add_cancel]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ (hf _), mul_one]
      exact ih
  cases k with
  | ofNat n => exact hpos n
  | negSucc n =>
    change R (Int.negSucc n) (∏ i ∈ Finset.range (n + 1), (f (-(i : ℤ) - 1))⁻¹)
    simpa only [Int.negSucc_eq, Nat.cast_succ] using hneg (n + 1)

theorem moveProduct_mu {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    (P Q : C.RatCylinder) (h : ℚ) (k : ℤ) :
    InMuPowGroup C.a (C.moveProduct α β P Q h k) := by
  let f := fun i => C.stepConversion α β (C.moveP P i) (C.moveQ Q i) h
  have hf : ∀ i, InMuPowGroup C.a (f i) := fun _ => C.stepConversion_mu ha hb _ _ _
  apply signedProduct_induction f (fun i => InMuPowGroup.ne_zero C.a_ne (hf i))
    (fun _ z => InMuPowGroup C.a z) (InMuPowGroup.one _) _ k
  intro i z
  constructor
  · exact InMuPowGroup.mul C.a_ne (hf i)
  · intro hz
    have hn := InMuPowGroup.ne_zero C.a_ne (hf i)
    simpa [hn] using InMuPowGroup.mul C.a_ne (hf i).inv hz

theorem conversion_mu {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    (P Q : C.RatCylinder) (h : ℚ) :
    InMuPowGroup C.a (C.matchedConversionMult α β P Q h) :=
  InMuPowGroup.mul C.a_ne (C.moveProduct_mu hb ha _ _ _ _)
    (C.moveProduct_mu ha hb _ _ _ _)

end PrimitiveCylinderData

namespace ThetaGammaSystem

variable {C : PrimitiveCylinderData} (F : ThetaGammaSystem C)

def modularPhase (C : PrimitiveCylinderData) (y : ℂ) : ℂ :=
  ((1 - C.a) * y + C.c * C.a * y ^ 2) / 2

def translationPhase (C : PrimitiveCylinderData) (n : ℤ) (x : ℂ) : ℂ :=
  -(n : ℂ) * x - (n : ℂ) * (n - 1) / 2 * C.S

def baseFactor (y x : ℂ) (n : ℤ) : ℂ :=
  F.C_a * ee (modularPhase C y) * ((-1 : ℂ) ^ n * ee (translationPhase C n x))

theorem C_a_ne : F.C_a ≠ 0 := by
  obtain ⟨x, _, he⟩ := F.C_a_mem
  rw [he]
  exact ee_ne_zero _

theorem baseFactor_ne (y x : ℂ) (n : ℤ) : F.baseFactor y x n ≠ 0 := by
  unfold baseFactor
  exact mul_ne_zero (mul_ne_zero F.C_a_ne (ee_ne_zero _))
    (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (ee_ne_zero _))

theorem baseFactor_mem {y x : ℂ} (hy : y ∈ C.kSubspace) (hx : x ∈ C.kSubspace)
    (n : ℤ) : C.InEePowGroup (F.baseFactor y x n) := by
  have hc : C.InEePowGroup F.C_a := by
    obtain ⟨z, hz, he⟩ := F.C_a_mem
    rw [he]
    exact C.eeGroup_ee hz
  have hm : modularPhase C y ∈ C.kSubspace := by
    have hy2 : y ^ 2 ∈ C.kSubspace := by
      rw [pow_two]
      exact C.k_mul hy hy
    have h₁ := C.k_mul (sub_mem C.k_one C.k_a) hy
    have h₂ := C.k_mul (C.k_int_mul C.c C.k_a) hy2
    simpa [modularPhase] using C.k_div 2 (add_mem h₁ h₂)
  have ht : translationPhase C n x ∈ C.kSubspace := by
    have h₁ : -(n : ℂ) * x ∈ C.kSubspace := by
      rw [neg_mul]
      exact neg_mem (C.k_int_mul n hx)
    have h₂ : (n : ℂ) * (n - 1) / 2 ∈ C.kSubspace := by
      simpa using C.k_rat ((n : ℚ) * (n - 1) / 2)
    exact sub_mem h₁ (C.k_mul h₂ C.k_S)
  exact C.eeGroup_mul (C.eeGroup_mul hc (C.eeGroup_ee hm))
    (C.eeGroup_mul (C.eeGroup_neg_pow n) (C.eeGroup_ee ht))

theorem baseFactor_cont (n : ℤ) :
    Continuous (fun p : ℂ × ℂ => F.baseFactor p.1 p.2 n) := by
  unfold baseFactor modularPhase translationPhase ee
  fun_prop

theorem compatible_phase (h : ℚ) (hh : C.IsCompatibleDisp h) (y : ℂ) :
    modularPhase C (y + h) +
      translationPhase C ⌊(C.c : ℚ) * h⌋ (C.a * y + h) =
    modularPhase C y +
      (((((1 - C.d₀ : ℤ) : ℚ) * h +
        ((C.c * (C.d₀ - 2) : ℤ) : ℚ) * h ^ 2) / 2 : ℚ) : ℂ) := by
  obtain ⟨n, hn⟩ := hh.1
  have hn' : (n : ℂ) = C.c * h := by exact_mod_cast hn.symm
  unfold modularPhase translationPhase
  rw [hn, Int.floor_intCast]
  push_cast
  rw [hn', C.a_eq]
  ring

theorem compatible_theta_mul (h : ℚ) (hh : C.IsCompatibleDisp h) (y : ℂ) :
    F.thetaT (y + h) =
      F.C_a * ee (modularPhase C y) * C.kappaH h * F.thetaS (C.a * y + h) := by
  obtain ⟨m, hm⟩ := C.compatible_eq h hh
  let n := ⌊(C.c : ℚ) * h⌋
  have he :
      C.a * (y + h) = C.a * y + h + m + (n : ℂ) * C.S := by
    dsimp [n]
    linear_combination hm
  rw [F.thetaT_mod, he, F.thetaS_trans]
  have hp := congrArg ee (compatible_phase (C := C) h hh y)
  rw [ee_add, ee_add] at hp
  unfold PrimitiveCylinderData.kappaH
  change F.C_a * ee (modularPhase C (y + h)) *
    ((-1 : ℂ) ^ n * ee (translationPhase C n (C.a * y + h)) *
      F.thetaS (C.a * y + h)) = _
  dsimp [n] at *
  linear_combination
    F.C_a * (-1 : ℂ) ^ ⌊(C.c : ℚ) * h⌋ * F.thetaS (C.a * y + h) * hp

theorem compatible_theta (h : ℚ) (hh : C.IsCompatibleDisp h) (y : ℂ) :
    F.thetaT (y + h) / F.thetaT y =
      C.kappaH h * (F.thetaS (C.a * y + h) / F.thetaS (C.a * y)) := by
  rw [F.compatible_theta_mul h hh, F.thetaT_mod y]
  change F.C_a * ee (modularPhase C y) * C.kappaH h * _ /
    (F.C_a * ee (modularPhase C y) * _) = _
  rw [mul_assoc (F.C_a * ee (modularPhase C y))]
  rw [mul_div_mul_left _ _ (mul_ne_zero F.C_a_ne (ee_ne_zero _))]
  rw [mul_div_assoc]

theorem theta_factor (y x : ℂ) (m n : ℤ)
    (he : C.a * y = x + m + n * C.S) :
    F.thetaT y = F.baseFactor y x n * F.thetaS x := by
  rw [F.thetaT_mod, he, F.thetaS_trans]
  unfold baseFactor modularPhase translationPhase
  ring

theorem theta_factor_shift (y x : ℂ) (m n : ℤ)
    (he : C.a * y = x + m + n * C.S) (h : ℚ) (hh : C.IsCompatibleDisp h) :
    F.thetaT (y + h) =
      F.baseFactor y x n * (C.kappaH h * ee (-(n : ℂ) * h)) * F.thetaS (x + h) := by
  rw [F.compatible_theta_mul h hh]
  have he' : C.a * y + h = x + h + m + n * C.S := by linear_combination he
  rw [he', F.thetaS_trans]
  have ht : translationPhase C n (x + h) =
      translationPhase C n x + (-(n : ℂ) * h) := by
    unfold translationPhase
    ring
  change F.C_a * ee (modularPhase C y) * C.kappaH h *
    ((-1 : ℂ) ^ n * ee (translationPhase C n (x + h)) * F.thetaS (x + h)) = _
  rw [ht, ee_add]
  unfold baseFactor
  ring

end ThetaGammaSystem

theorem cylinder_filter_tendsto :
    Tendsto (fun t : ℂ => t) cylinderFilter (𝓝 0) :=
  tendsto_id.mono_right nhdsWithin_le_nhds

theorem cylinder_eventually_ne : ∀ᶠ t : ℂ in cylinderFilter, t ≠ 0 := by
  exact self_mem_nhdsWithin

theorem cylinder_scale_tendsto {s : ℂ} (hs : s ≠ 0) :
    Tendsto (fun t : ℂ => s * t) cylinderFilter cylinderFilter := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using tendsto_const_nhds.mul cylinder_filter_tendsto
  · filter_upwards [cylinder_eventually_ne] with t ht
    exact mul_ne_zero hs ht

namespace ThetaGammaSystem

variable {C : PrimitiveCylinderData} (F : ThetaGammaSystem C)

theorem theta_regular_limit {x s : ℂ} (hx : x ∉ pureSLattice C.S) :
    Tendsto (fun t : ℂ => F.thetaS (x + s * t)) cylinderFilter (𝓝 (F.thetaS x)) := by
  have ht : Tendsto (fun t : ℂ => x + s * t) cylinderFilter (𝓝 x) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul cylinder_filter_tendsto)
  exact (F.thetaS_cont_of_not_mem x hx).tendsto.comp ht

theorem theta_simple_limit {x s d : ℂ} (hs : s ≠ 0)
    (hd : Tendsto (fun t : ℂ => F.thetaS (x + t) / t) cylinderFilter (𝓝 d)) :
    Tendsto (fun t : ℂ => F.thetaS (x + s * t) / t) cylinderFilter (𝓝 (d * s)) := by
  have ht := (hd.comp (cylinder_scale_tendsto hs)).mul_const s
  apply ht.congr'
  filter_upwards [cylinder_eventually_ne] with t ht'
  change F.thetaS (x + s * t) / (s * t) * s = _
  field_simp

theorem theta_ratio_limit (x : ℂ) {α β : ℂ}
    (ha : IsCylinderSign α) (hb : IsCylinderSign β) :
    Tendsto (fun t : ℂ => F.thetaS (x + C.a * α * t) / F.thetaS (x + β * t))
      cylinderFilter (𝓝 (C.zeroFactor α β x)) ∧
    ∀ᶠ t in cylinderFilter, F.thetaS (x + β * t) ≠ 0 := by
  classical
  have hα := mul_ne_zero C.a_ne ha.ne_zero
  have hβ := hb.ne_zero
  by_cases hx : x ∈ pureSLattice C.S
  · obtain ⟨d, hd, ht⟩ := F.thetaS_simple_zero x hx
    have hu := F.theta_simple_limit hα ht
    have hv := F.theta_simple_limit hβ ht
    have hne := mul_ne_zero hd hβ
    have hlim := hu.div hv hne
    have he : d * (C.a * α) / (d * β) = C.zeroFactor α β x := by
      simp [PrimitiveCylinderData.zeroFactor, hx, mul_div_mul_left _ _ hd]
    rw [he] at hlim
    constructor
    · apply hlim.congr'
      filter_upwards [cylinder_eventually_ne] with t ht'
      rw [Pi.div_apply]
      exact div_div_div_cancel_right₀ ht' _ _
    · filter_upwards [hv.eventually_ne hne] with t h
      exact fun he' => h (by simp [he'])
  · have hu := F.theta_regular_limit (s := C.a * α) hx
    have hv := F.theta_regular_limit (s := β) hx
    have hne := mt (F.thetaS_zero_iff x).mp hx
    have he : F.thetaS x / F.thetaS x = C.zeroFactor α β x := by
      simp [PrimitiveCylinderData.zeroFactor, hx, hne]
    exact ⟨he ▸ hu.div hv hne, hv.eventually_ne hne⟩

theorem factor_limit (y x : ℂ) (n : ℤ) (α : ℂ) :
    Tendsto (fun t : ℂ => F.baseFactor (y + α * t) (x + C.a * α * t) n)
      cylinderFilter (𝓝 (F.baseFactor y x n)) := by
  have hc : Continuous
      (fun t : ℂ => F.baseFactor (y + α * t) (x + C.a * α * t) n) := by
    unfold baseFactor modularPhase translationPhase ee
    fun_prop
  have hle : cylinderFilter ≤ 𝓝 (0 : ℂ) := nhdsWithin_le_nhds
  simpa only [mul_zero, add_zero] using (hc.tendsto 0).mono_left hle

def stepRatio (α β y x : ℂ) (t : ℂ) : ℂ :=
  F.thetaT (y + α * t) / F.thetaS (x + β * t)

theorem stepRatio_limit (y x : ℂ) (m n : ℤ)
    (he : C.a * y = x + m + n * C.S) {α β : ℂ}
    (ha : IsCylinderSign α) (hb : IsCylinderSign β) :
    Tendsto (F.stepRatio α β y x) cylinderFilter
      (𝓝 (F.baseFactor y x n * C.zeroFactor α β x)) := by
  have hu := F.factor_limit y x n α
  have hv := (F.theta_ratio_limit x ha hb).1
  apply (hu.mul hv).congr'
  filter_upwards with t
  have he' : C.a * (y + α * t) = x + C.a * α * t + m + n * C.S := by
    linear_combination he
  unfold stepRatio
  rw [F.theta_factor _ _ _ _ he', mul_div_assoc]

theorem stepRatio_shift_limit (y x : ℂ) (m n : ℤ)
    (he : C.a * y = x + m + n * C.S) {α β : ℂ}
    (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    (h : ℚ) (hh : C.IsCompatibleDisp h) :
    Tendsto (F.stepRatio α β (y + h) (x + h)) cylinderFilter
      (𝓝 (F.baseFactor y x n * (C.kappaH h * ee (-(n : ℂ) * h)) *
        C.zeroFactor α β (x + h))) := by
  have hu := (F.factor_limit y x n α).mul_const (C.kappaH h * ee (-(n : ℂ) * h))
  have hv := (F.theta_ratio_limit (x + h) ha hb).1
  apply (hu.mul hv).congr'
  filter_upwards with t
  have he' : C.a * (y + α * t) = x + C.a * α * t + m + n * C.S := by
    linear_combination he
  unfold stepRatio
  rw [show y + (h : ℂ) + α * t = y + α * t + h by ring]
  rw [F.theta_factor_shift _ _ _ _ he' h hh]
  rw [show x + C.a * α * t + (h : ℂ) = x + h + C.a * α * t by ring]
  rw [mul_div_assoc]

theorem joint_step_raw (P Q : C.RatCylinder) (p q : ℂ)
    (hp : zClass p = P.1.1) (hq : zClass q = Q.1.1)
    {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β) :
    ∀ᶠ t in cylinderFilter,
      F.joint α β (P + C.sigmaRat) (Q - C.tauRat) t =
        F.stepRatio α β (C.yArg p P.1.2) (C.xArg q Q.1.2) t *
          F.joint α β P Q t := by
  have h₁ := F.phi_sigma p P.1.2 α ha.ne_zero
  have h₂ := F.phi_tau q Q.1.2 β hb.ne_zero
  rw [hp, Prod.mk.eta] at h₁
  rw [hq, Prod.mk.eta] at h₂
  have h₃ := (F.theta_ratio_limit (C.xArg q Q.1.2) ha hb).2
  filter_upwards [h₁, h₂, h₃] with t ht₁ ht₂ ht₃
  change F.phi (perturb (P.1 + C.sigma) (α * t)) *
    F.phi (perturb (Q.1 - C.tau) (β * t)) =
      F.thetaT (C.yArg p P.1.2 + α * t) / F.thetaS (C.xArg q Q.1.2 + β * t) *
        (F.phi (perturb P.1 (α * t)) * F.phi (perturb Q.1 (β * t)))
  rw [ht₁, ht₂]
  have hdiv := div_mul_cancel₀ (F.thetaT (C.yArg p P.1.2 + α * t)) ht₃
  linear_combination
    -(F.phi (perturb P.1 (α * t)) *
      F.phi (perturb (Q.1 - C.tau) (β * t))) * hdiv

theorem joint_step (P Q : C.RatCylinder) {α β : ℂ}
    (ha : IsCylinderSign α) (hb : IsCylinderSign β) :
    ∀ᶠ t in cylinderFilter,
      F.joint α β (P + C.sigmaRat) (Q - C.tauRat) t =
        F.stepRatio α β (C.stepY P) (C.stepX Q) t * F.joint α β P Q t :=
  F.joint_step_raw P Q _ _ (C.ratLift_spec P).2 (C.ratLift_spec Q).2 ha hb

theorem joint_step_shift (P Q : C.RatCylinder) (h : ℚ) {α β : ℂ}
    (ha : IsCylinderSign α) (hb : IsCylinderSign β) :
    ∀ᶠ t in cylinderFilter,
      F.joint α β (P + C.sigmaRat + C.ratAxisPt h)
        (Q - C.tauRat + C.ratAxisPt h) t =
      F.stepRatio α β (C.stepY P + h) (C.stepX Q + h) t *
        F.joint α β (P + C.ratAxisPt h) (Q + C.ratAxisPt h) t := by
  let H := C.ratAxisPt h
  have hp : zClass (C.ratLift P + h) = (P + H).1.1 := by
    rw [map_add, (C.ratLift_spec P).2]
    rfl
  have hq : zClass (C.ratLift Q + h) = (Q + H).1.1 := by
    rw [map_add, (C.ratLift_spec Q).2]
    rfl
  have ht := F.joint_step_raw (P + H) (Q + H) _ _ hp hq ha hb
  have hy : C.yArg (C.ratLift P + h) (P + H).1.2 = C.stepY P + h := by
    change C.yArg (C.ratLift P + h) (P.1.2 + 0) = _
    rw [add_zero]
    unfold PrimitiveCylinderData.stepY PrimitiveCylinderData.yArg
    ring
  have hx : C.xArg (C.ratLift Q + h) (Q + H).1.2 = C.stepX Q + h := by
    change C.xArg (C.ratLift Q + h) (Q.1.2 + 0) = _
    rw [add_zero]
    unfold PrimitiveCylinderData.stepX PrimitiveCylinderData.xArg
    ring
  rw [hy, hx, show P + H + C.sigmaRat = P + C.sigmaRat + H by abel,
    show Q + H - C.tauRat = Q - C.tauRat + H by abel] at ht
  exact ht

theorem physical_ne (P Q : C.RatCylinder) : F.physical P Q ≠ 0 :=
  mul_ne_zero (F.phi_ordered_ne_zero _ (C.ordered_spec P))
    (F.phi_ordered_ne_zero _ (C.ordered_spec Q))

theorem physical_pi {P Q R S : C.RatCylinder} (hp : C.pi P.1 = C.pi R.1)
    (hq : C.pi Q.1 = C.pi S.1) : F.physical P Q = F.physical R S := by
  unfold physical
  rw [C.ordered_eq_of_pi _ _ hp, C.ordered_eq_of_pi _ _ hq]

theorem physical_step (P Q H : C.RatCylinder) :
    F.physical (P + C.sigmaRat + H) (Q - C.tauRat + H) =
      F.physical (P + H) (Q + H) := by
  apply F.physical_pi
  · change C.pi (P.1 + C.sigma + H.1) = C.pi (P.1 + H.1)
    rw [map_add, map_add, map_add, C.pi_sigma, add_zero]
  · change C.pi (Q.1 - C.tau + H.1) = C.pi (Q.1 + H.1)
    rw [map_add, map_sub, map_add, C.pi_tau, sub_zero]

def Good (α β : ℂ) (P Q : C.RatCylinder) (h : ℚ) (M : ℂ) : Prop :=
  ∃ u v : ℂ, C.InEePowGroup u ∧ C.InEePowGroup v ∧ v = M * u ∧
    Tendsto (F.joint α β P Q) cylinderFilter (𝓝 (u * F.physical P Q)) ∧
    Tendsto (F.joint α β (P + C.ratAxisPt h) (Q + C.ratAxisPt h)) cylinderFilter
      (𝓝 (v * F.physical (P + C.ratAxisPt h) (Q + C.ratAxisPt h)))

theorem joint_ordered {P Q : C.RatCylinder} (hp : C.IsOrderedRep P)
    (hq : C.IsOrderedRep Q) {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β) :
    Tendsto (F.joint α β P Q) cylinderFilter (𝓝 (F.physical P Q)) := by
  unfold physical
  rw [C.ordered_id P hp, C.ordered_id Q hq]
  exact (F.phi_ordered_tendsto P hp α ha.ne_zero).mul
    (F.phi_ordered_tendsto Q hq β hb.ne_zero)

theorem good_ordered {P Q : C.RatCylinder} (hp : C.IsOrderedRep P)
    (hq : C.IsOrderedRep Q) {α β : ℂ} (ha : IsCylinderSign α)
    (hb : IsCylinderSign β) (h : ℚ) : F.Good α β P Q h 1 := by
  refine ⟨1, 1, C.eeGroup_one, C.eeGroup_one, by ring, ?_, ?_⟩
  · rw [one_mul]
    exact F.joint_ordered hp hq ha hb
  · rw [one_mul]
    exact F.joint_ordered (C.ordered_axis_spec P h hp)
      (C.ordered_axis_spec Q h hq) ha hb

theorem good_swap {α β : ℂ} {P Q : C.RatCylinder} {h : ℚ} {M : ℂ}
    (hg : F.Good α β P Q h M) : F.Good β α Q P h M := by
  obtain ⟨u, v, hu, hv, he, ht, ht'⟩ := hg
  refine ⟨u, v, hu, hv, he, ?_, ?_⟩
  · have hp : F.physical Q P = F.physical P Q := mul_comm _ _
    rw [hp]
    apply ht.congr'
    filter_upwards with t
    exact mul_comm _ _
  · have hp : F.physical (Q + C.ratAxisPt h) (P + C.ratAxisPt h) =
        F.physical (P + C.ratAxisPt h) (Q + C.ratAxisPt h) := mul_comm _ _
    rw [hp]
    apply ht'.congr'
    filter_upwards with t
    exact mul_comm _ _

theorem tendsto_factor_iff {f g r : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hr : Tendsto r cylinderFilter (𝓝 a))
    (he : ∀ᶠ t in cylinderFilter, g t = r t * f t) (x : ℂ) :
    Tendsto f cylinderFilter (𝓝 x) ↔ Tendsto g cylinderFilter (𝓝 (a * x)) := by
  constructor
  · intro hf
    apply (hr.mul hf).congr'
    filter_upwards [he] with t ht
    exact ht.symm
  · intro hg
    have hl := hg.div hr ha
    rw [mul_div_cancel_left₀ _ ha] at hl
    apply hl.congr'
    filter_upwards [he, hr.eventually_ne ha] with t ht hn
    change g t / r t = f t
    rw [ht, mul_div_cancel_left₀ _ hn]

theorem good_step {P Q : C.RatCylinder} (hm : C.IsMatched P Q)
    {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    {h : ℚ} (hh : C.IsCompatibleDisp h) (M : ℂ) :
    F.Good α β P Q h M ↔
      F.Good α β (P + C.sigmaRat) (Q - C.tauRat) h
        (C.stepConversion α β P Q h * M) := by
  let x := C.stepX Q
  let y := C.stepY P
  let n := C.periodIndex y x
  let D := C.stepConversion α β P Q h
  let r := F.baseFactor y x n * C.zeroFactor α β x
  let H := C.ratAxisPt h
  obtain ⟨m, he⟩ := C.step_period hm
  have hr : C.InEePowGroup r :=
    C.eeGroup_mul (F.baseFactor_mem (C.stepY_mem P) (C.stepX_mem Q) n)
      (C.zeroFactor_ee ha hb x)
  have hD : C.InEePowGroup D := C.stepConversion_ee ha hb P Q h
  have hr0 := C.eeGroup_ne hr
  have hD0 := C.eeGroup_ne hD
  have hdr := C.eeGroup_mul hD hr
  have hu := F.stepRatio_limit y x m n he ha hb
  have hv := F.stepRatio_shift_limit y x m n he ha hb h hh
  have he' :
      F.baseFactor y x n * (C.kappaH h * ee (-(n : ℂ) * h)) *
        C.zeroFactor α β (x + h) = D * r := by
    have hz := C.eeGroup_ne (C.zeroFactor_ee ha hb x)
    change _ = (C.kappaH h * ee (-(n : ℂ) * h) *
      (C.zeroFactor α β (x + h) / C.zeroFactor α β x)) *
        (F.baseFactor y x n * C.zeroFactor α β x)
    field_simp
  rw [he'] at hv
  have ht := tendsto_factor_iff hr0 hu (F.joint_step P Q ha hb)
  have ht' := tendsto_factor_iff (C.eeGroup_ne hdr) hv (F.joint_step_shift P Q h ha hb)
  have hp : F.physical (P + C.sigmaRat) (Q - C.tauRat) = F.physical P Q := by
    simpa using F.physical_step P Q 0
  have hp' := F.physical_step P Q H
  constructor
  · rintro ⟨u, v, hu', hv', hev, h₁, h₂⟩
    refine ⟨r * u, D * r * v, C.eeGroup_mul hr hu', C.eeGroup_mul hdr hv', ?_, ?_, ?_⟩
    · change D * r * v = D * M * (r * u)
      rw [hev]
      ring
    · rw [hp, mul_assoc]
      exact (ht _).mp h₁
    · rw [hp', mul_assoc (D * r)]
      exact (ht' _).mp h₂
  · rintro ⟨u, v, hu', hv', hev, h₁, h₂⟩
    refine ⟨u / r, v / (D * r), C.eeGroup_div hu' hr,
      C.eeGroup_div hv' hdr, ?_, ?_, ?_⟩
    · change v = D * M * u at hev
      rw [hev]
      field_simp
    · apply (ht _).mpr
      rw [hp] at h₁
      rw [← mul_assoc, mul_div_cancel₀ _ hr0]
      exact h₁
    · apply (ht' _).mpr
      rw [hp'] at h₂
      rw [← mul_assoc, mul_div_cancel₀ _ (C.eeGroup_ne hdr)]
      exact h₂

theorem good_moves {P Q : C.RatCylinder} (hm : C.IsMatched P Q)
    {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    {h : ℚ} (hh : C.IsCompatibleDisp h) {M : ℂ} (hg : F.Good α β P Q h M)
    (k : ℤ) :
    F.Good α β (C.moveP P k) (C.moveQ Q k) h (C.moveProduct α β P Q h k * M) := by
  let f := fun i => C.stepConversion α β (C.moveP P i) (C.moveQ Q i) h
  let R := fun (i : ℤ) (z : ℂ) =>
    F.Good α β (C.moveP P i) (C.moveQ Q i) h (z * M)
  have hf : ∀ i, f i ≠ 0 := fun _ => C.eeGroup_ne (C.stepConversion_ee ha hb _ _ _)
  have hzero : R 0 1 := by
    simpa [R, PrimitiveCylinderData.moveP, PrimitiveCylinderData.moveQ] using hg
  have hstep : ∀ i z, R i z ↔ R (i + 1) (f i * z) := by
    intro i z
    have hp : C.moveP P (i + 1) = C.moveP P i + C.sigmaRat := by
      unfold PrimitiveCylinderData.moveP
      rw [add_smul, one_smul, add_assoc]
    have hq : C.moveQ Q (i + 1) = C.moveQ Q i - C.tauRat := by
      unfold PrimitiveCylinderData.moveQ
      rw [add_smul, one_smul]
      abel
    unfold R
    rw [hp, hq, mul_assoc]
    exact F.good_step (C.move_match hm i) ha hb hh (z * M)
  exact PrimitiveCylinderData.signedProduct_induction f hf R hzero hstep k

theorem good_matched {P Q : C.RatCylinder} (hm : C.IsMatched P Q)
    {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    {h : ℚ} (hh : C.IsCompatibleDisp h) :
    F.Good α β P Q h (C.matchedConversionMult α β P Q h) := by
  let i := ⌊C.coordRho P⌋
  let j := ⌊C.coordRho Q⌋
  obtain ⟨_, _, _, _, hp, hq, hm₀, hend⟩ := C.matched_statement P Q hm
  have h₀ := F.good_ordered hp hq ha hb h
  have h₁ := F.good_moves hm₀ ha hb hh h₀ i
  rw [mul_one] at h₁
  have hm₁ := C.move_match hm₀ i
  have h₂ := F.good_moves (C.match_swap hm₁) hb ha hh (F.good_swap h₁) j
  have h₃ := F.good_swap h₂
  have he₁ : C.moveQ (C.moveP (C.ordered P) i) j = P := hend.1
  have he₂ : C.moveP (C.moveQ (C.ordered Q) i) j = Q := hend.2
  rw [he₁, he₂] at h₃
  exact h₃

theorem joint_conclusion {P Q : C.RatCylinder} (hm : C.IsMatched P Q)
    {α β : ℂ} (ha : IsCylinderSign α) (hb : IsCylinderSign β)
    {h : ℚ} (hh : C.IsCompatibleDisp h) : F.JointConclusion α β P Q h := by
  let H := C.ratAxisPt h
  let J := F.physical P Q
  let J' := F.physical (P + H) (Q + H)
  have hJ : J ≠ 0 := F.physical_ne _ _
  have hJ' : J' ≠ 0 := F.physical_ne _ _
  obtain ⟨u, v, hu, hv, he, ht, ht'⟩ := F.good_matched hm ha hb hh
  have hu0 := C.eeGroup_ne hu
  have hv0 := C.eeGroup_ne hv
  refine ⟨u * J, v * J', mul_ne_zero hu0 hJ, mul_ne_zero hv0 hJ', ht, ht',
    ?_, ?_, ?_, C.conversion_mu ha hb P Q h⟩
  · change C.InEePowGroup (u * J / J)
    rw [mul_div_cancel_right₀ _ hJ]
    exact hu
  · change C.InEePowGroup (v * J' / J')
    rw [mul_div_cancel_right₀ _ hJ']
    exact hv
  · change v * J' / (u * J) / (J' / J) = _
    rw [he]
    field_simp

end ThetaGammaSystem

theorem cylinder_compatible (C : PrimitiveCylinderData) :
    CylinderCompatibleStatement C := by
  intro h hh
  exact ⟨C.compatible_axis h hh, C.kappa_root h, fun F => F.compatible_theta h hh⟩

theorem cylinder_germ (C : PrimitiveCylinderData) : CylinderGermStatement C := by
  intro α β ha hb P Q h
  exact ⟨C.conversion_mu ha hb P Q h, fun hm hh F => F.joint_conclusion hm ha hb hh⟩

namespace IsValUnit

variable {V : ValuationSubring ℂ} {x y : ℂ}

theorem mul (hx : IsValUnit V x) (hy : IsValUnit V y) : IsValUnit V (x * y) := by
  exact ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem inv (hx : IsValUnit V x) : IsValUnit V x⁻¹ :=
  ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem pow (hx : IsValUnit V x) (n : ℕ) : IsValUnit V (x ^ n) := by
  exact ⟨pow_mem hx.1 _, by rw [← inv_pow]; exact pow_mem hx.2 _⟩

theorem zpow (hx : IsValUnit V x) (n : ℤ) : IsValUnit V (x ^ n) := by
  cases n with
  | ofNat n => simpa using hx.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    exact (hx.pow _).inv

theorem of_root (V : ValuationSubring ℂ) (hx : IsRootOfUnity x) :
    IsValUnit V x := by
  have aux : ∀ y : ℂ, IsRootOfUnity y → y ∈ V → y⁻¹ ∈ V := by
    intro y hy hmem
    obtain ⟨n, hn, he⟩ := hy
    have he' : y⁻¹ = y ^ (n - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hn]
      exact he
    rw [he']
    exact pow_mem hmem _
  rcases V.mem_or_inv_mem x with h | h
  · exact ⟨h, aux x hx h⟩
  · exact ⟨by simpa using aux x⁻¹ hx.inv h, h⟩

end IsValUnit

namespace PrimitiveCylinderData

variable (C : PrimitiveCylinderData)

theorem a_val_unit (V : ValuationSubring ℂ) (hi : ∀ n : ℤ, (n : ℂ) ∈ V) :
    IsValUnit V C.a := by
  have he : C.a⁻¹ = C.a ^ 2 + C.A * C.a + C.B := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination C.cubic
  have he' : C.a = C.a⁻¹ ^ 2 - C.A - C.B * C.a⁻¹ := by
    have ha := C.a_ne
    field_simp
    linear_combination C.cubic
  rcases V.mem_or_inv_mem C.a with h | h
  · refine ⟨h, ?_⟩
    rw [he]
    exact add_mem (add_mem (pow_mem h _) (mul_mem (hi _) h)) (hi _)
  · refine ⟨?_, h⟩
    rw [he']
    exact sub_mem (sub_mem (pow_mem h _) (hi _)) (mul_mem (hi _) h)

theorem mu_val_unit (V : ValuationSubring ℂ) (hi : ∀ n : ℤ, (n : ℂ) ∈ V)
    (z : ℂ) (hz : InMuPowGroup C.a z) : IsValUnit V z := by
  obtain ⟨ζ, k, hζ, rfl⟩ := hz
  exact (IsValUnit.of_root V hζ).mul ((C.a_val_unit V hi).zpow k)

theorem valuation_statement : CylinderValuationStatement C := by
  constructor
  · intro V hi
    exact ⟨C.a_val_unit V hi, C.mu_val_unit V hi⟩
  · intro k _ _ V₀ hi V he
    have hi' : ∀ n : ℤ, (n : ℂ) ∈ V := by
      intro n
      simpa only [map_intCast] using (he (n : k)).mpr (hi n)
    refine ⟨C.mu_val_unit V hi', ?_, ?_⟩
    · intro α β ha hb P Q h
      exact C.mu_val_unit V hi' _ (C.conversion_mu ha hb P Q h)
    · intro h
      exact IsValUnit.of_root V (C.kappa_root h)

end PrimitiveCylinderData

theorem cylinder_real_root :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ 3 + 2 * r ^ 2 + r - 1 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + 2 * x ^ 2 + x - 1
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by norm_num [f]
  have h₁ : 0 < f 1 := by norm_num [f]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h₀.le, h₁.le⟩)
  have hr₀ : r ≠ 0 := by
    intro h
    subst r
    exact h₀.ne he
  have hr₁ : r ≠ 1 := by
    intro h
    subst r
    exact h₁.ne he.symm
  exact ⟨r, lt_of_le_of_ne hr.1 hr₀.symm, lt_of_le_of_ne hr.2 hr₁, he⟩

theorem cylinder_no_rat_root (q : ℚ) :
    q ^ 3 + 2 * q ^ 2 + q - 1 ≠ 0 := by
  intro he
  let p := q.num
  let d := q.den
  have hd : 0 < d := q.den_pos
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq : q = (p : ℚ) / d := (Rat.num_div_den q).symm
  have hpoly : p ^ 3 + 2 * p ^ 2 * d + p * d ^ 2 - (d : ℤ) ^ 3 = 0 := by
    have h' := he
    rw [hq] at h'
    field_simp at h'
    have h'' :
        ((p ^ 3 + 2 * p ^ 2 * d + p * d ^ 2 - (d : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast
      linear_combination h'
    exact_mod_cast h''
  have hdvd : d ∣ p.natAbs ^ 3 := by
    have he' : p ^ 3 = (d : ℤ) * ((d : ℤ) ^ 2 - 2 * p ^ 2 - p * d) := by
      linear_combination hpoly
    have h := congrArg Int.natAbs he'
    simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at h
    exact ⟨_, h⟩
  have hcop : Nat.Coprime d (p.natAbs ^ 3) := q.reduced.symm.pow_right 3
  have hd1 : d = 1 := hcop.eq_one_of_dvd hdvd
  rw [hd1] at hpoly
  norm_num at hpoly
  have hmul : p * (p + 1) ^ 2 = 1 := by linear_combination hpoly
  have hp : p ∣ (1 : ℤ) := ⟨(p + 1) ^ 2, hmul.symm⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hp) with hp | hp
  · rw [hp] at hmul
    norm_num at hmul
  · rw [hp] at hmul
    norm_num at hmul

def cylinderExampleA (r : ℝ) : ℂ :=
  ⟨-(r + 2) / 2, Real.sqrt (3 * r ^ 2 + 4 * r) / 2⟩

theorem cylinderExampleA_im (r : ℝ) (hr : 0 < r) :
    0 < (cylinderExampleA r).im := by
  change 0 < Real.sqrt (3 * r ^ 2 + 4 * r) / 2
  positivity

theorem cylinderExampleA_sum (r : ℝ) :
    cylinderExampleA r + starRingEnd ℂ (cylinderExampleA r) = -((r : ℂ) + 2) := by
  apply Complex.ext
  · simp [cylinderExampleA]
  · simp [cylinderExampleA]

theorem cylinderExampleA_prod (r : ℝ) (hr : 0 < r) :
    cylinderExampleA r * starRingEnd ℂ (cylinderExampleA r) = ((r : ℂ) + 1) ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 3 * r ^ 2 + 4 * r by positivity)
  simp only [pow_two] at hs
  apply Complex.ext
  · simp [cylinderExampleA, Complex.mul_re, pow_two]
    nlinarith
  · simp [cylinderExampleA, Complex.mul_im, pow_two]
    ring

theorem cylinderExample_split (r : ℝ) (hr : 0 < r)
    (he : r ^ 3 + 2 * r ^ 2 + r - 1 = 0) :
    (Polynomial.X - Polynomial.C (r : ℂ)) *
      (Polynomial.X - Polynomial.C (cylinderExampleA r)) *
      (Polynomial.X - Polynomial.C (starRingEnd ℂ (cylinderExampleA r))) =
    Polynomial.X ^ 3 + Polynomial.C ((2 : ℤ) : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((1 : ℤ) : ℂ) * Polynomial.X - 1 := by
  let a := cylinderExampleA r
  let b := starRingEnd ℂ a
  have hs : a + b = -((r : ℂ) + 2) := cylinderExampleA_sum r
  have hp : a * b = ((r : ℂ) + 1) ^ 2 := cylinderExampleA_prod r hr
  have he' : (r : ℂ) ^ 3 + 2 * r ^ 2 + (r : ℂ) - 1 = 0 := by
    exact_mod_cast he
  have hs' := congrArg (Polynomial.C : ℂ →+* Polynomial ℂ) hs
  have hp' := congrArg (Polynomial.C : ℂ →+* Polynomial ℂ) hp
  have he'' := congrArg (Polynomial.C : ℂ →+* Polynomial ℂ) he'
  simp only [map_add, map_neg, map_ofNat, map_mul, map_pow, map_one, map_sub,
    map_zero] at hs' hp' he''
  change (Polynomial.X - Polynomial.C (r : ℂ)) *
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) = _
  simp only [Int.cast_ofNat, Int.cast_one, map_ofNat, map_one]
  linear_combination
    -(Polynomial.X - Polynomial.C (r : ℂ)) * Polynomial.X * hs' +
    (Polynomial.X - Polynomial.C (r : ℂ)) * hp' - he''

def cylinderExampleS (r : ℝ) : ℂ := (cylinderExampleA r - 4) / 3

def cylinderExampleT (r : ℝ) : ℂ :=
  -(cylinderExampleA r ^ 2 + 2 * cylinderExampleA r) / 3

theorem cylinderExample_indep (r : ℝ) (hr : 0 < r)
    (he : r ^ 3 + 2 * r ^ 2 + r - 1 = 0) :
    LinearIndependent ℚ ![(1 : ℂ), cylinderExampleS r, cylinderExampleT r] := by
  have hi := cylinderExampleA_im r hr
  have hirr : ∀ q : ℚ, (q : ℝ) ≠ r := by
    intro q hq
    apply cylinder_no_rat_root q
    have h' : (q : ℝ) ^ 3 + 2 * (q : ℝ) ^ 2 + (q : ℝ) - 1 = 0 := by
      rw [hq]
      exact he
    exact_mod_cast h'
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  let x := f 0
  let y := f 1
  let z := f 2
  have hsum :
      (x : ℂ) + (y : ℂ) * cylinderExampleS r + (z : ℂ) * cylinderExampleT r = 0 := by
    simpa [Fin.sum_univ_succ, Algebra.smul_def, x, y, z, add_assoc] using hf
  have ha : (cylinderExampleA r).re = -(r + 2) / 2 := rfl
  have hs : (cylinderExampleS r).im = (cylinderExampleA r).im / 3 := by
    simp [cylinderExampleS]
  have ht : (cylinderExampleT r).im = r * (cylinderExampleA r).im / 3 := by
    simp [cylinderExampleT, pow_two, Complex.mul_im, ha]
    ring
  have him : (y : ℝ) * ((cylinderExampleA r).im / 3) +
      (z : ℝ) * (r * (cylinderExampleA r).im / 3) = 0 := by
    simpa [Complex.mul_im, hs, ht] using congrArg Complex.im hsum
  have hyz : (y : ℝ) + z * r = 0 := by
    apply mul_right_cancel₀ hi.ne'
    linear_combination 3 * him
  have hz : z = 0 := by
    by_contra hn
    have hn' : (z : ℝ) ≠ 0 := by exact_mod_cast hn
    apply hirr (-y / z)
    push_cast
    apply (div_eq_iff hn').mpr
    linear_combination -hyz
  have hy : y = 0 := by
    rw [hz] at hyz
    simpa using hyz
  have hx : x = 0 := by
    rw [hy, hz] at hsum
    simpa using hsum
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem cylinder_example_exists :
    ∃ C : PrimitiveCylinderData, CylinderExampleConstants C := by
  obtain ⟨r, hr, hr', he⟩ := cylinder_real_root
  let a := cylinderExampleA r
  let S := cylinderExampleS r
  let T := cylinderExampleT r
  have hsplit := cylinderExample_split r hr he
  have ha : a ^ 3 + 2 * a ^ 2 + a - 1 = 0 := by
    have h := congrArg (Polynomial.eval a) hsplit
    simpa [a] using h.symm
  have has : a = 4 + 3 * S := by
    unfold S cylinderExampleS a
    ring
  have hat : a * T = 1 + S := by
    change a * (-(a ^ 2 + 2 * a) / 3) = 1 + (a - 4) / 3
    linear_combination -ha / 3
  have hsa : a * S = -8 + -6 * S - T := by
    change a * ((a - 4) / 3) =
      -8 + -6 * ((a - 4) / 3) - (-(a ^ 2 + 2 * a) / 3)
    ring
  have hw : a * (((15 : ℤ) : ℂ) * S + T) / 17 =
      -7 + 8 * S - 15 * ((15 * S + T) / 17) := by
    norm_num
    linear_combination (15 * hsa + hat) / 17
  have hw' : a * ((((15 : ℤ) : ℂ) * S + T) / (17 : ℕ)) ∈
      dividedLattice S T 17 15 := by
    rw [dividedLattice_mem]
    refine ⟨-7, 8, 0, -15, ?_⟩
    norm_num at hw ⊢
    linear_combination hw
  let C : PrimitiveCylinderData :=
    { A := 2
      B := 1
      d₀ := 4
      c := 3
      b := 1
      g₁ := 1
      f₀ := -8
      E := -6
      a_R := r
      a_R_pos := hr
      a_R_lt_one := hr'
      a := a
      S := S
      T := T
      γ := 1
      γ_ne_zero := one_ne_zero
      S_im_pos := by
        have hi := cylinderExampleA_im r hr
        have hs : (cylinderExampleS r).im = (cylinderExampleA r).im / 3 := by
          simp [cylinderExampleS]
        change 0 < (cylinderExampleS r).im
        rw [hs]
        positivity
      a_im_ne_zero := (cylinderExampleA_im r hr).ne'
      cubic_split := hsplit
      linIndep := cylinderExample_indep r hr he
      a_eq := by norm_num; exact has
      aT_eq := by norm_num; exact hat
      aS_eq := by
        norm_num
        linear_combination hsa
      K := 17
      K_pos := by norm_num
      lam := 15
      nu := 8
      nu_lam := ⟨-7, by norm_num⟩
      K_one_norm := by norm_num
      a_preserves_w := hw' }
  exact ⟨C, by unfold CylinderExampleConstants; simp [C]⟩

theorem cylinder_prime_valuation {L : Type*} [Field L] (A : Subring L)
    (P : Ideal A) [P.IsPrime] :
    ∃ V : ValuationSubring L, ∀ a : A,
      (a : L) ∈ V ∧ ((a : L) ∈ V.nonunits ↔ a ∈ P) := by
  obtain ⟨V, hV⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hV
  refine ⟨V, fun a => ?_⟩
  have ha : (a : L) ∈ V := hle (LocalSubring.le_ofPrime A P a.property)
  refine ⟨ha, ?_⟩
  have hc : algebraMap A (LocalSubring.ofPrime A P).toSubring a ∈
      (IsLocalRing.maximalIdeal V.toLocalSubring.toSubring).comap
        (Subring.inclusion hle) ↔ a ∈ P := by
    rw [IsLocalRing.maximalIdeal_comap]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff
      (LocalSubring.ofPrime A P).toSubring P a
  exact (ValuationSubring.coe_mem_nonunits_iff (a := (⟨a, ha⟩ : V))).trans hc

theorem cylinder_three_valuation :
    ∃ (V₀ : ValuationSubring ℚ) (V : ValuationSubring ℂ),
      (3 : ℚ) ∈ V₀.nonunits ∧ ExtendsVal V₀ V := by
  let A : Subring ℂ := (Int.castRingHom ℂ).range
  have hnu : ¬ IsUnit (3 : A) := by
    intro hu
    obtain ⟨x, hx⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨n, hn⟩ := x.property
    have h₁ := congrArg (fun z : A => (z : ℂ)) hx
    change (3 : ℂ) * (x : ℂ) = 1 at h₁
    change (n : ℂ) = x at hn
    rw [← hn] at h₁
    have h₂ : (3 : ℤ) * n = 1 := by exact_mod_cast h₁
    omega
  have hproper : Ideal.span ({(3 : A)} : Set A) ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact hnu
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hproper
  let : P.IsPrime := hP.isPrime
  obtain ⟨V, hV⟩ := cylinder_prime_valuation A P
  have h₃ : (3 : A) ∈ P := hle (Ideal.subset_span (by simp))
  have hmem : (3 : ℂ) ∈ V := by simp
  have hnon : (3 : ℂ) ∈ V.nonunits := by
    have h3c : ((3 : A) : ℂ) = 3 := map_ofNat A.subtype 3
    rw [← h3c]
    exact (hV 3).2.mpr h₃
  let V₀ : ValuationSubring ℚ := V.comap (algebraMap ℚ ℂ)
  have he : ExtendsVal V₀ V := fun _ => Iff.rfl
  have hmem₀ : (3 : ℚ) ∈ V₀ := by simp
  let f : V₀ →+* V :=
    { toFun := fun x => ⟨algebraMap ℚ ℂ x.1, (he _).mpr x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1) }
  refine ⟨V₀, V, ?_, he⟩
  rw [ValuationSubring.coe_mem_nonunits_iff (a := (⟨3, hmem₀⟩ : V₀))]
  rw [ValuationSubring.coe_mem_nonunits_iff (a := (⟨3, hmem⟩ : V))] at hnon
  change ¬ IsUnit (⟨3, hmem⟩ : V) at hnon
  change ¬ IsUnit (⟨3, hmem₀⟩ : V₀)
  intro hu
  apply hnon
  have hf : f (⟨3, hmem₀⟩ : V₀) = (⟨3, hmem⟩ : V) := by
    apply Subtype.ext
    change algebraMap ℚ ℂ 3 = 3
    norm_num
  rw [← hf]
  exact hu.map f

theorem ee_third_ne : ee (1 / 3) ≠ 1 := by
  intro h
  unfold ee at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hp : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have he : (1 / 3 : ℂ) = n := by
    apply mul_left_cancel₀ hp
    linear_combination hn
  have he' : (3 : ℂ) * n = 1 := by linear_combination -3 * he
  have he'' : (3 : ℤ) * n = 1 := by exact_mod_cast he'
  omega

theorem ee_third_pow : ee (1 / 3) ^ 3 = 1 := by
  rw [← ee_nat_mul]
  norm_num [ee_one]

namespace PrimitiveCylinderData

variable (C : PrimitiveCylinderData)

theorem example_compatible (hc : C.c = 3) (hd : C.d₀ = 4) :
    C.IsCompatibleDisp (1 / 3) := by
  unfold IsCompatibleDisp
  rw [hc, hd]
  exact ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

theorem example_kappa (hc : C.c = 3) (hd : C.d₀ = 4) :
    C.kappaH (1 / 3) = ee (1 / 3) := by
  unfold kappaH
  rw [hc, hd]
  have hn : ⌊((3 : ℤ) : ℚ) * (1 / 3)⌋ = 1 := by norm_num
  rw [hn, zpow_one, ← ee_half, ← ee_add]
  congr 1
  norm_num

theorem example_third_not_period : (1 / 3 : ℂ) ∉ pureSLattice C.S := by
  intro h
  obtain ⟨m, n, he⟩ := (pureSLattice_mem _ _).mp h
  have hi : (n : ℝ) * C.S.im = 0 := by
    simpa [Complex.mul_im] using (congrArg Complex.im he).symm
  have hn : (n : ℝ) = 0 :=
    (mul_eq_zero.mp hi).resolve_right C.S_im_pos.ne'
  have hn' : n = 0 := by exact_mod_cast hn
  have he' : (1 / 3 : ℂ) = (m : ℂ) := by
    simpa [hn'] using he
  have hm : (3 : ℂ) * m = 1 := by linear_combination -3 * he'
  have hm' : (3 : ℤ) * m = 1 := by exact_mod_cast hm
  omega

theorem example_stepY (hk : C.K = 17) (hl : C.lam = 15) (hn : C.nu = 8) :
    C.stepY 0 = C.T := by
  have hv :
      (((C.nu : ZMod C.K) * ((0 : ZMod C.K) - C.lam)).val : ℕ) = 16 := by
    rw [hk, hl, hn]
    decide
  unfold stepY yArg
  rw [C.ratLift_zero]
  change 0 + (1 + (((C.nu : ZMod C.K) * ((0 : ZMod C.K) - C.lam)).val : ℂ)) *
    C.T₀ = C.T
  rw [hv]
  have hs := C.scaleT
  rw [hk] at hs
  norm_num at hs ⊢
  exact hs

theorem example_stepX : C.stepX 0 = 0 := by
  unfold stepX xArg
  rw [C.ratLift_zero]
  change 0 + ((-(0 : ZMod C.K)).val : ℂ) * C.S₀ = 0
  simp

theorem example_index (hb : C.b = 1) (hg : C.g₁ = 1) :
    C.periodIndex C.T 0 = 1 := by
  unfold periodIndex
  rw [C.aT_eq, hb, hg]
  have hs := C.S_im_pos.ne'
  simp [hs]

theorem example_step (hc : C.c = 3) (hd : C.d₀ = 4)
    (hb : C.b = 1) (hg : C.g₁ = 1) (hk : C.K = 17)
    (hl : C.lam = 15) (hn : C.nu = 8) :
    C.stepConversion 1 1 0 0 (1 / 3) = C.a⁻¹ := by
  classical
  unfold stepConversion
  dsimp only
  rw [C.example_stepX, C.example_stepY hk hl hn, C.example_index hb hg,
    C.example_kappa hc hd]
  have hz : (0 : ℂ) ∈ pureSLattice C.S := zero_mem _
  have hp : C.zeroFactor 1 1 0 = C.a := by simp [zeroFactor, hz]
  have hq : C.zeroFactor 1 1 (0 + ((1 / 3 : ℚ) : ℂ)) = 1 := by
    have h3 : (0 : ℂ) + ((1 / 3 : ℚ) : ℂ) = (1 / 3 : ℂ) := by norm_num
    rw [h3, zeroFactor]
    split_ifs with h
    · exact (C.example_third_not_period h).elim
    · rfl
  rw [hp, hq]
  have he : -((1 : ℤ) : ℂ) * ((1 / 3 : ℚ) : ℂ) = -(1 / 3 : ℂ) := by
    norm_num
  rw [he, ee_neg, mul_inv_cancel₀ (ee_ne_zero _), one_mul, one_div]

theorem example_match : C.IsMatched C.sigmaRat (-C.tauRat) := by
  change C.projX C.sigma = C.projY (-C.tau) ∧ C.projY C.sigma = C.projX (-C.tau)
  rw [map_neg, map_neg, C.X_sigma, C.Y_tau, C.Y_sigma, C.X_tau, neg_zero]
  exact ⟨rfl, rfl⟩

theorem example_unordered : ¬ C.IsOrderedRep C.sigmaRat := by
  intro h
  have hh := h.2.1
  rw [C.coord_sigma.1] at hh
  exact lt_irrefl _ hh

theorem example_conversion (hc : C.c = 3) (hd : C.d₀ = 4)
    (hb : C.b = 1) (hg : C.g₁ = 1) (hk : C.K = 17)
    (hl : C.lam = 15) (hn : C.nu = 8) :
    C.matchedConversionMult 1 1 C.sigmaRat (-C.tauRat) (1 / 3) = C.a⁻¹ := by
  have hp : C.ordered C.sigmaRat = 0 := by
    simp [ordered, C.coord_sigma.1, C.coord_sigma.2]
  have hq : C.ordered (-C.tauRat) = 0 := by
    simp [ordered, C.coord_tau.1, C.coord_tau.2]
  unfold matchedConversionMult
  dsimp only
  rw [hp, hq, C.coord_sigma.1, map_neg, C.coord_tau.1, neg_zero]
  norm_num [moveProduct, signedProduct, moveP, moveQ]
  exact C.example_step hc hd hb hg hk hl hn

end PrimitiveCylinderData

theorem cylinder_matched_example : CylinderMatchedExample := by
  obtain ⟨C, hC⟩ := cylinder_example_exists
  obtain ⟨_, _, hd, hc, hb, hg, _, _, hk, hl, hn⟩ := hC
  obtain ⟨V₀, V, h₃, he⟩ := cylinder_three_valuation
  have ha : IsCylinderSign 1 := Or.inl rfl
  have hmu := C.conversion_mu ha ha C.sigmaRat (-C.tauRat) (1 / 3)
  have hconv := C.example_conversion hc hd hb hg hk hl hn
  have hi : ∀ n : ℤ, (n : ℂ) ∈ V := by
    intro n
    simp
  refine ⟨C, C.sigmaRat, -C.tauRat, V₀, V, hk, C.example_compatible hc hd,
    ?_, ?_, C.example_match, C.example_unordered, hconv, ?_, hmu, h₃, he,
    C.mu_val_unit V hi _ hmu, IsValUnit.of_root V (C.kappa_root _)⟩
  · rw [C.example_kappa hc hd]
    exact ee_third_ne
  · rw [C.example_kappa hc hd]
    exact ee_third_pow
  · rw [hconv]
    intro h
    exact C.a_ne_one (inv_eq_one.mp h)

theorem spec_IX_1_PrimitiveCylinder : Spec_IX_1_PrimitiveCylinder := by
  refine ⟨cylinder_goursat, fun C => C.period_statement,
    fun C => C.projection_statement, fun C => C.fiber_statement, ?_⟩
  obtain ⟨C, hC⟩ := cylinder_example_exists
  have hk := hC.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hd, _, _, hp, _, hl⟩ := C.period_statement
  exact ⟨C, hC, by rw [hk]; norm_num, hd, hp, hl⟩

theorem spec_IX_2_MatchedProducts : Spec_IX_2_MatchedProducts :=
  ⟨fun C => C.coordinate_statement, fun C => C.matched_statement,
    cylinder_compatible, cylinder_germ, fun C => C.valuation_statement,
    cylinder_matched_example⟩

end

end Hilbert12

end
