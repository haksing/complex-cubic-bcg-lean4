module

public import Hilbert12.Spec
public import Hilbert12.NonCyclotomic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Cyclotomic.Gal

@[expose] public section

namespace Hilbert12.KroneckerRigidity

open Hilbert12.Spec Hilbert12.NonCyclotomic
open scoped ComplexConjugate

noncomputable section

theorem rangeInBar {K : Type} [Field K] [NumberField K]
    (f : K →ₐ[ℚ] ℂ) : f.fieldRange ≤ algebraicClosure ℚ ℂ := by
  rintro _ ⟨x, rfl⟩
  exact mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom f (Algebra.IsAlgebraic.isAlgebraic x))

def inBar {K : Type} [Field K] [NumberField K]
    (s : K →+* ℂ) : QEmb K :=
  (IntermediateField.inclusion (rangeInBar s.toRatAlgHom)).comp
    s.toRatAlgHom.equivFieldRange.toAlgHom

def toComplex {K : Type} [Field K] [NumberField K]
    (i : QEmb K) : K →+* ℂ :=
  (algebraicClosure ℚ ℂ).val.toRingHom.comp i.toRingHom

theorem inBar_apply {K : Type} [Field K] [NumberField K]
    (s : K →+* ℂ) (x : K) : (inBar s x : ℂ) = s x :=
  rfl

theorem toComplex_apply {K : Type} [Field K] [NumberField K]
    (i : QEmb K) (x : K) : toComplex i x = (i x : ℂ) :=
  rfl

def mirror : QAut :=
  (starRingEnd ℂ).toRatAlgHom.restrictNormal' Qbar

theorem mirror_apply (x : Qbar) : (mirror x : ℂ) = conj (x : ℂ) :=
  (starRingEnd ℂ).toRatAlgHom.restrictNormal_commutes Qbar x

theorem mirror_twice (x : Qbar) : mirror (mirror x) = x := by
  apply Subtype.ext
  rw [mirror_apply, mirror_apply]
  exact star_star _

theorem mirror_mul : mirror * mirror = 1 := by
  apply AlgEquiv.ext
  intro x
  exact mirror_twice x

theorem mirrorEmb {K : Type} [Field K] [NumberField K]
    (i : QEmb K) : onEmb mirror (onEmb mirror i) = i := by
  rw [← onEmb_mul, mirror_mul, onEmb_one]

private theorem complexNormOne (z : ℂ) :
    ‖z‖ = 1 ↔ conj z * z = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have hs : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg z]

private theorem inverseOfNormOne (z : ℂ) (h : ‖z‖ = 1) :
    conj z = z⁻¹ := by
  have hm := (complexNormOne z).mp h
  have hn : z ≠ 0 := by
    intro he
    rw [he, mul_zero] at hm
    exact zero_ne_one hm
  calc
    _ = (conj z * z) * z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
    _ = z⁻¹ := by rw [hm, one_mul]

private theorem mirrorOfNorm (y : Qbar) (h : ‖(y : ℂ)‖ = 1) :
    mirror y = y⁻¹ := by
  apply Subtype.ext
  rw [mirror_apply]
  exact inverseOfNormOne _ h

private theorem normOfMirror (y : Qbar) (hn : y ≠ 0)
    (h : mirror y = y⁻¹) : ‖(y : ℂ)‖ = 1 := by
  apply (complexNormOne _).mpr
  rw [← mirror_apply, h]
  exact congrArg (fun x : Qbar => (x : ℂ)) (inv_mul_cancel₀ hn)

private theorem nonzeroOfNorm (y : Qbar) (h : ‖(y : ℂ)‖ = 1) :
    y ≠ 0 := by
  intro he
  rw [he] at h
  norm_num at h

private theorem kroneckerFromOrbit {B : Type}
    [Field B] [NumberField B] (i : QEmb B) (x : B)
    (hx : IsIntegral ℤ x) (hn : i x ≠ 0)
    (h : ∀ g : QAut, mirror (g (i x)) = (g (i x))⁻¹) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  have hnorm : ∀ s : B →+* ℂ, ‖s x‖ = 1 := by
    intro s
    obtain ⟨g, hg⟩ := betweenEmb i (inBar s)
    rw [← inBar_apply s x, ← hg]
    have hne : g (i x) ≠ 0 := by
      intro he
      exact hn (g.injective (he.trans (map_zero g).symm))
    exact normOfMirror _ hne (h g)
  obtain ⟨n, hn0, hpow⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_eq_one B ℂ hx hnorm
  exact ⟨n, hn0, hpow⟩

def baseEmb {K B : Type} [Field K] [NumberField K]
    [Field B] [NumberField B] [Algebra K B] (i : QEmb B) : QEmb K :=
  i.comp (IsScalarTower.toAlgHom ℚ K B)

theorem baseEmb_apply {K B : Type} [Field K] [NumberField K]
    [Field B] [NumberField B] [Algebra K B] (i : QEmb B) (x : K) :
    baseEmb (K := K) i x = i (algebraMap K B x) :=
  rfl

private theorem nonrealMoves {K B : Type}
    [Field K] [NumberField K] [Field B] [NumberField B]
    [Algebra K B] (s : B →+* ℂ)
    (h : ¬ LiesAboveRealPlace (K := K) s) :
    baseEmb (K := K) (inBar s) ≠
      onEmb mirror (baseEmb (K := K) (inBar s)) := by
  intro he
  apply h
  intro x
  apply Complex.conj_eq_iff_im.mp
  have hh := DFunLike.congr_fun he.symm x
  have hc := congrArg (fun y : Qbar => (y : ℂ)) hh
  change (mirror (inBar s (algebraMap K B x)) : ℂ) =
    (inBar s (algebraMap K B x) : ℂ) at hc
  rw [mirror_apply, inBar_apply] at hc
  exact hc

private theorem realOfFixed {K B : Type}
    [Field K] [NumberField K] [Field B] [NumberField B]
    [Algebra K B] (i : QEmb B) (g : QAut)
    (h : onEmb mirror (onEmb g (baseEmb (K := K) i)) =
      onEmb g (baseEmb (K := K) i)) :
    LiesAboveRealPlace (K := K) (toComplex (onEmb g i)) := by
  intro x
  apply Complex.conj_eq_iff_im.mp
  change conj (g (i (algebraMap K B x)) : ℂ) =
    (g (i (algebraMap K B x)) : ℂ)
  rw [← mirror_apply]
  exact congrArg (fun y : Qbar => (y : ℂ)) (DFunLike.congr_fun h x)

private theorem thirdEmbedding {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 3) (a : QEmb K)
    (hab : a ≠ onEmb mirror a) :
    ∃ c : QEmb K,
      a ≠ c ∧ onEmb mirror a ≠ c ∧
      (∀ e, e = a ∨ e = onEmb mirror a ∨ e = c) ∧
      onEmb mirror c = c ∧
      (∀ e, onEmb mirror e = e → e = c) := by
  have hc := (embCard K).trans hd
  let b := onEmb mirror a
  obtain ⟨c, hac, hbc⟩ := thirdPoint hc hab
  have cases3 := threeCases hc hab hac hbc
  have hba : onEmb mirror b = a := mirrorEmb a
  have hfix : onEmb mirror c = c := by
    rcases cases3 (onEmb mirror c) with h | h | h
    · exact (hbc (onEmb_injective mirror (hba.trans h.symm))).elim
    · exact (hac (onEmb_injective mirror h.symm)).elim
    · exact h
  refine ⟨c, hac, hbc, cases3, hfix, ?_⟩
  intro e he
  rcases cases3 e with h | h | h
  · subst e
    exact (hab he.symm).elim
  · subst e
    exact (hab (hba.symm.trans he)).elim
  · exact h

private theorem adjustEmbedding {K : Type} [Field K] [NumberField K]
    (a b c : QEmb K) (hc : ∀ e, e = a ∨ e = b ∨ e = c)
    (t : QAut) (ht1 : onEmb t a = b) (ht2 : onEmb t b = c)
    (y : Qbar) (hty : t y = y) (g : QAut) (p : QEmb K) :
    ∃ h : QAut, h y = g y ∧ onEmb h a = p := by
  rcases hc (onEmb g⁻¹ p) with h | h | h
  · refine ⟨g, rfl, ?_⟩
    rw [← h, onEmb_forward]
  · refine ⟨g * t, ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, hty]
    · rw [onEmb_mul, ht1, ← h, onEmb_forward]
  · refine ⟨g * (t * t), ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hty, hty]
    · rw [onEmb_mul, onEmb_mul, ht1, ht2, ← h, onEmb_forward]

private theorem twoPlace {K B : Type}
    [Field K] [NumberField K] [Field B] [NumberField B]
    [Algebra K B] (hd : Module.finrank ℚ K = 3)
    (x : B) (hx : IsIntegral ℤ x) (s : B →+* ℂ)
    (hns : ¬ LiesAboveRealPlace (K := K) s) (hs : ‖s x‖ = 1)
    (hr : ∀ r : B →+* ℂ, LiesAboveRealPlace (K := K) r → ‖r x‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  let i := inBar s
  let a := baseEmb (K := K) i
  let b := onEmb mirror a
  let y := i x
  have hab : a ≠ b := nonrealMoves s hns
  have hnorm : ‖(y : ℂ)‖ = 1 := hs
  have hyn : y ≠ 0 := nonzeroOfNorm y hnorm
  have hdy : mirror y = y⁻¹ := mirrorOfNorm y hnorm
  obtain ⟨c, _, _, hc, hdc, huniq⟩ := thirdEmbedding hd a hab
  obtain ⟨r, hra⟩ := betweenEmb a c
  have hreal (g : QAut) (hg : onEmb g a = c) :
      mirror (g y) = (g y)⁻¹ := by
    have hf : onEmb mirror (onEmb g a) = onEmb g a := by
      rw [hg, hdc]
    have hplace := realOfFixed (K := K) i g hf
    exact mirrorOfNorm (g y) (hr (toComplex (onEmb g i)) hplace)
  let u := r⁻¹ * mirror * r
  have hua : onEmb u a = a := by
    dsimp only [u]
    rw [onEmb_mul, onEmb_mul, hra, hdc, ← hra, onEmb_back]
  have hub : onEmb u b ≠ b := by
    intro h
    have he : onEmb mirror (onEmb r b) = onEmb r b := by
      have he' := congrArg (onEmb r) h
      dsimp only [u] at he'
      rw [onEmb_mul, onEmb_mul, onEmb_forward] at he'
      exact he'
    have hrc := huniq _ he
    exact hab (onEmb_injective r (hra.trans hrc.symm))
  have huc : onEmb u b = c := by
    rcases hc (onEmb u b) with h | h | h
    · exact (hab (onEmb_injective u (hua.trans h.symm))).elim
    · exact (hub h).elim
    · exact h
  have huy : u y = y⁻¹ := by
    change r⁻¹ (mirror (r y)) = y⁻¹
    rw [hreal r hra, ← map_inv₀, aut_back]
  let t := mirror * u
  have ht1 : onEmb t a = b := by
    rw [show t = mirror * u from rfl, onEmb_mul, hua]
  have ht2 : onEmb t b = c := by
    rw [show t = mirror * u from rfl, onEmb_mul, huc, hdc]
  have hty : t y = y := by
    change mirror (u y) = y
    rw [huy, map_inv₀, hdy, inv_inv]
  apply kroneckerFromOrbit i x hx hyn
  intro g
  obtain ⟨h, hh, hp⟩ := adjustEmbedding a b c hc t ht1 ht2 y hty g c
  change mirror (g y) = (g y)⁻¹
  rw [← hh]
  exact hreal h hp

theorem proof_IV1_TwoPlaceNonAbelianRigidity :
    Hilbert12.Spec.Spec_IV1_TwoPlaceNonAbelianRigidity := by
  constructor
  · intro K B _ _ _ _ _ hd _ _ x hx hs hr
    obtain ⟨s, hns, hnorm⟩ := hs
    exact twoPlace hd x hx s hns hnorm hr
  · obtain ⟨r, _⟩ := real23
    obtain ⟨s, hs⟩ := complex23
    refine ⟨factIrreducible23, rank23, ⟨r⟩, ⟨s, rho23, hs⟩,
      isIntegral_one.neg, ?_, ?_⟩
    · refine ⟨s, ?_, ?_⟩
      · intro h
        exact hs (h rho23)
      · simp
    · intro t _
      simp

private theorem movingOverExtension {K E : Type}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (i : QEmb E)
    (hu : ∀ f : K →+* E, f = algebraMap K E)
    (b : QEmb K) (hne : baseEmb (K := K) i ≠ b) :
    ∃ u : QAut, onEmb u i = i ∧ onEmb u b ≠ b := by
  by_contra! h
  have hle : b.fieldRange ≤ i.fieldRange := by
    rintro _ ⟨x, rfl⟩
    apply rangeFixed i
    intro g hg
    exact DFunLike.congr_fun (h g hg) x
  let j := (IntermediateField.inclusion hle).comp b.equivFieldRange.toAlgHom
  let f := i.equivFieldRange.symm.toAlgHom.comp j
  have hf := hu f.toRingHom
  apply hne
  apply AlgHom.ext
  intro x
  change i (algebraMap K E x) = b x
  rw [← DFunLike.congr_fun hf x]
  have he := i.equivFieldRange.apply_symm_apply (j x)
  exact congrArg (fun t : i.fieldRange => (t : Qbar)) he

private theorem singleOrbit {K E : Type}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    (hd : Module.finrank ℚ K = 3)
    (hcomm : ∀ g h : E ≃ₐ[K] E, g * h = h * g)
    (hu : ∀ f : K →+* E, f = algebraMap K E)
    (i : QEmb E) (x : E)
    (hab : baseEmb (K := K) i ≠ onEmb mirror (baseEmb (K := K) i))
    (hdy : mirror (i x) = (i x)⁻¹) :
    ∀ g : QAut, mirror (g (i x)) = (g (i x))⁻¹ := by
  let a := baseEmb (K := K) i
  let b := onEmb mirror a
  let y := i x
  have hba : onEmb mirror b = a := mirrorEmb a
  obtain ⟨c, hac, hbc, hc, hdc, _⟩ := thirdEmbedding hd a hab
  obtain ⟨u, hui, hub'⟩ := movingOverExtension i hu b hab
  have hua : onEmb u a = a := by
    apply AlgHom.ext
    intro k
    exact DFunLike.congr_fun hui (algebraMap K E k)
  have huy : u y = y := DFunLike.congr_fun hui x
  have hub : onEmb u b = c := by
    rcases hc (onEmb u b) with h | h | h
    · exact (hab (onEmb_injective u (hua.trans h.symm))).elim
    · exact (hub' h).elim
    · exact h
  have huc : onEmb u c = b := by
    rcases hc (onEmb u c) with h | h | h
    · exact (hac (onEmb_injective u (hua.trans h.symm))).elim
    · exact h
    · exact (hbc (onEmb_injective u (hub.trans h.symm))).elim
  have commute (g h : QAut) (hg : onEmb g a = a) (hh : onEmb h a = a) :
      g (h y) = h (g y) := by
    apply commuteOn hcomm i g h _ _ x
    · intro k
      exact DFunLike.congr_fun hg k
    · intro k
      exact DFunLike.congr_fun hh k
  have ufix (h : QAut) (ha : onEmb h a = a) : u (h y) = h y := by
    rw [commute u h hua ha, huy]
  let v := mirror * u * mirror
  have hva : onEmb v a = c := by
    change onEmb mirror (onEmb u b) = c
    rw [hub, hdc]
  have hvb : onEmb v b = b := by
    change onEmb mirror (onEmb u (onEmb mirror b)) = b
    rw [hba, hua]
  have hvc : onEmb v c = a := by
    change onEmb mirror (onEmb u (onEmb mirror c)) = a
    rw [hdc, huc, hba]
  have hvy : v y = y := by
    change mirror (u (mirror y)) = y
    change mirror y = y⁻¹ at hdy
    rw [hdy, map_inv₀, huy, map_inv₀, hdy, inv_inv]
  have vfix (h : QAut) (hb : onEmb h b = b) : v (h y) = h y := by
    let k := mirror * h * mirror
    have hk : onEmb k a = a := by
      change onEmb mirror (onEmb h b) = a
      rw [hb, hba]
    have hky : k y = (mirror (h y))⁻¹ := by
      change mirror (h (mirror y)) = (mirror (h y))⁻¹
      change mirror y = y⁻¹ at hdy
      rw [hdy, map_inv₀, map_inv₀]
    have he := ufix k hk
    rw [hky, map_inv₀, inv_inj] at he
    change mirror (u (mirror (h y))) = h y
    rw [he, mirror_twice]
  let t := u * v
  have ht1 : onEmb t a = b := by
    change onEmb u (onEmb v a) = b
    rw [hva, huc]
  have ht2 : onEmb t b = c := by
    change onEmb u (onEmb v b) = c
    rw [hvb, hub]
  have ht3 : onEmb t c = a := by
    change onEmb u (onEmb v c) = a
    rw [hvc, hua]
  have hty : t y = y := by
    change u (v y) = y
    rw [hvy, huy]
  let w := t * u
  have hwa : onEmb w a = b := by
    change onEmb t (onEmb u a) = b
    rw [hua, ht1]
  have hwb : onEmb w b = a := by
    change onEmb t (onEmb u b) = a
    rw [hub, ht3]
  have hwy : w y = y := by
    change t (u y) = y
    rw [huy, hty]
  have wfix (h : QAut) (ha : onEmb h a = a) (hb : onEmb h b = b) :
      w (h y) = h y := by
    change u (v (u (h y))) = h y
    rw [ufix h ha, vfix h hb, ufix h ha]
  let r := w⁻¹ * mirror
  have hra : onEmb r a = a := by
    change onEmb w⁻¹ b = a
    rw [← hwa, onEmb_back]
  have hrb : onEmb r b = b := by
    change onEmb w⁻¹ (onEmb mirror b) = b
    rw [hba, ← hwb, onEmb_back]
  have hry : r y = y⁻¹ := by
    apply w.injective
    change w (w⁻¹ (mirror y)) = w (y⁻¹)
    rw [aut_forward, map_inv₀, hwy]
    exact hdy
  have hgood (h : QAut) (ha : onEmb h a = a) (hb : onEmb h b = b) :
      mirror (h y) = (h y)⁻¹ := by
    have hfa : onEmb (r * h) a = a := by
      rw [onEmb_mul, ha, hra]
    have hfb : onEmb (r * h) b = b := by
      rw [onEmb_mul, hb, hrb]
    calc
      mirror (h y) = w ((r * h) y) := by
        change mirror (h y) = w (w⁻¹ (mirror (h y)))
        rw [aut_forward]
      _ = (r * h) y := wfix (r * h) hfa hfb
      _ = h (r y) := commute r h hra ha
      _ = (h y)⁻¹ := by rw [hry, map_inv₀]
  intro g
  obtain ⟨h, hh, ha⟩ := adjustEmbedding a b c hc t ht1 ht2 y hty g a
  change mirror (g y) = (g y)⁻¹
  rw [← hh]
  rcases hc (onEmb h b) with hb | hb | hb
  · exact (hab (onEmb_injective h (ha.trans hb.symm))).elim
  · exact hgood h ha hb
  · have hcb : onEmb h c = b := by
      rcases hc (onEmb h c) with he | he | he
      · exact (hac (onEmb_injective h (ha.trans he.symm))).elim
      · exact he
      · exact (hbc (onEmb_injective h (hb.trans he.symm))).elim
    have h1 : onEmb (h * u) a = a := by rw [onEmb_mul, hua, ha]
    have h2 : onEmb (h * u) b = b := by rw [onEmb_mul, hub, hcb]
    have he := hgood (h * u) h1 h2
    rwa [AlgEquiv.mul_apply, huy] at he

private theorem singlePlace {K E : Type}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    (hd : Module.finrank ℚ K = 3)
    (hcomm : ∀ g h : E ≃ₐ[K] E, g * h = h * g)
    (hu : ∀ f : K →+* E, f = algebraMap K E)
    (x : E) (hx : IsIntegral ℤ x) (s : E →+* ℂ)
    (hns : ¬ LiesAboveRealPlace (K := K) s) (hs : ‖s x‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  let i := inBar s
  have hn : ‖(i x : ℂ)‖ = 1 := hs
  have hne := nonzeroOfNorm (i x) hn
  have hm := mirrorOfNorm (i x) hn
  exact kroneckerFromOrbit i x hx hne
    (singleOrbit hd hcomm hu i x (nonrealMoves s hns) hm)

private theorem noRatSquare23 (q : ℚ) (h : q ^ 2 = 23) : False := by
  have hi : IsIntegral ℤ q := by
    refine ⟨Polynomial.X ^ 2 - 23, by monicity!, ?_⟩
    change Polynomial.aeval q (Polynomial.X ^ 2 - 23 : Polynomial ℤ) = 0
    simpa only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat, sub_eq_zero] using h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (n : ℚ) = q at hn
  rw [← hn] at h
  have he : n ^ 2 = 23 := by exact_mod_cast h
  have hmod := congrArg (Int.castRingHom (ZMod 5)) he
  have hh : (n : ZMod 5) ^ 2 = 23 := by simpa using hmod
  exact (show ∀ t : ZMod 5, t ^ 2 ≠ 23 by decide) n hh

private theorem noSquare23 (a : K23) (ha : a ^ 2 = 23) : False := by
  have hh : a ^ 2 = algebraMap ℚ K23 23 := by
    rw [ha, map_ofNat]
  have hn := congrArg (Algebra.norm ℚ) hh
  rw [map_pow, Algebra.norm_algebraMap, rank23] at hn
  apply noRatSquare23 (Algebra.norm ℚ a / 23)
  rw [div_pow, hn]
  norm_num

private theorem noNegativeSquare23 (a : K23) (ha : a ^ 2 = -23) : False := by
  obtain ⟨r, _⟩ := real23
  have hh : (r a) ^ 2 = -23 := by
    simpa only [map_pow, map_neg, map_ofNat] using congrArg r ha
  nlinarith [sq_nonneg (r a)]

private theorem fourthSquare {E : Type} [Field E]
    {z : E} (hz : IsPrimitiveRoot z 4) : z ^ 2 = -1 := by
  have he : (z ^ 2) ^ 2 = (1 : E) ^ 2 := by
    rw [← pow_mul, one_pow]
    exact hz.pow_eq_one
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · have hd := hz.dvd_of_pow_eq_one 2 h
    norm_num at hd
  · exact h

private theorem fourthExt {K E : Type} [Field K] [Field E]
    [Algebra K E] [IsCyclotomicExtension {4} K E]
    {z : E} (hz : IsPrimitiveRoot z 4)
    {g h : E ≃ₐ[K] E} (he : g z = h z) : g = h := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply (hz.powerBasis K).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen]
  exact he

private theorem fourthDescent
    {E : Type} [Field E] [NumberField E] [Algebra K23 E]
    [IsGalois K23 E] [IsCyclotomicExtension {4} K23 E]
    (d : E) (hd : d ^ 2 = -23) : False := by
  let z := IsCyclotomicExtension.zeta 4 K23 E
  have hz : IsPrimitiveRoot z 4 :=
    IsCyclotomicExtension.zeta_spec 4 K23 E
  have hz2 := fourthSquare hz
  have hnot : ¬ ∀ g : E ≃ₐ[K23] E, g d = d := by
    intro h
    have hr : d ∈ Set.range (algebraMap K23 E) :=
      (IsGalois.mem_range_algebraMap_iff_fixed d).mpr h
    obtain ⟨a, ha⟩ := hr
    apply noNegativeSquare23 a
    apply (algebraMap K23 E).injective
    rw [map_pow, ha, hd, map_neg, map_ofNat]
  push Not at hnot
  obtain ⟨g, hg⟩ := hnot
  have gd : g d = -d := by
    have h : (g d) ^ 2 = d ^ 2 := by
      rw [← map_pow, hd, map_neg, map_ofNat]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hg
  have gz : g z = -z := by
    have h : (g z) ^ 2 = z ^ 2 := by
      rw [← map_pow, hz2, map_neg, map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
    · have h1 : g = 1 := fourthExt hz he
      exact (hg (by rw [h1]; rfl)).elim
    · exact he
  have hw (t : E ≃ₐ[K23] E) : t (d * z) = d * z := by
    have h : (t z) ^ 2 = z ^ 2 := by
      rw [← map_pow, hz2, map_neg, map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
    · have h1 : t = 1 := fourthExt hz he
      rw [h1]
      rfl
    · have ht : t = g := fourthExt hz (he.trans gz.symm)
      rw [ht, map_mul, gd, gz, neg_mul_neg]
  have hr : d * z ∈ Set.range (algebraMap K23 E) :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hw
  obtain ⟨a, ha⟩ := hr
  apply noSquare23 a
  apply (algebraMap K23 E).injective
  rw [map_pow, ha, mul_pow, hd, hz2, map_ofNat]
  ring

private theorem fourthEmbeddingUnique
    {E : Type} [Field E] [NumberField E] [Algebra K23 E]
    [IsGalois K23 E] [IsCyclotomicExtension {4} K23 E]
    (f : K23 →+* E) : f = algebraMap K23 E := by
  let i := algebraMap K23 E
  let a := i rho23
  let b := f rho23
  have ha : a ^ 3 - a - 1 = 0 := rootEquation i
  have hb : b ^ 3 - b - 1 = 0 := rootEquation f
  have he : b = a := by
    by_contra hne
    have hprod : (b - a) * (b ^ 2 + a * b + a ^ 2 - 1) = 0 := by
      linear_combination hb - ha
    have hq : b ^ 2 + a * b + a ^ 2 - 1 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
    let d := (3 * a ^ 2 - 1) * (2 * b + a)
    have hd : d ^ 2 = -23 := by
      dsimp only [d]
      linear_combination
        4 * (3 * a ^ 2 - 1) ^ 2 * hq - 27 * (a ^ 3 - a + 1) * ha
    exact fourthDescent d hd
  have h : f.toRatAlgHom = i.toRatAlgHom :=
    AdjoinRoot.algHom_ext he
  exact congrArg AlgHom.toRingHom h

private theorem fourthWitness :
    let E := CyclotomicField 4 K23
    IsGalois K23 E ∧
    (∀ g h : E ≃ₐ[K23] E, g * h = h * g) ∧
    (∀ f : K23 →+* E, f = algebraMap K23 E) ∧
    ∃ x : E, x ≠ 1 ∧ x ≠ -1 ∧ IsIntegral ℤ x ∧
      ∃ s : E →+* ℂ, ¬ LiesAboveRealPlace (K := K23) s ∧ ‖s x‖ = 1 := by
  let E := CyclotomicField 4 K23
  have hg : IsGalois K23 E := IsCyclotomicExtension.isGalois {4} K23 E
  let z := IsCyclotomicExtension.zeta 4 K23 E
  have hz : IsPrimitiveRoot z 4 :=
    IsCyclotomicExtension.zeta_spec 4 K23 E
  have hz2 := fourthSquare hz
  have h1 : z ≠ 1 := by
    intro he
    rw [he] at hz2
    norm_num at hz2
  have h2 : z ≠ -1 := by
    intro he
    rw [he] at hz2
    norm_num at hz2
  have hi : IsIntegral ℤ z := by
    refine ⟨Polynomial.X ^ 4 - 1, by monicity!, ?_⟩
    change Polynomial.aeval z (Polynomial.X ^ 4 - 1 : Polynomial ℤ) = 0
    simp [hz.pow_eq_one]
  obtain ⟨r, hr⟩ := complex23
  let s := NumberField.ComplexEmbedding.lift E r
  have hns : ¬ LiesAboveRealPlace (K := K23) s := by
    intro h
    have he := h rho23
    have hs : s (algebraMap K23 E rho23) = r rho23 :=
      NumberField.ComplexEmbedding.lift_algebraMap_apply E r rho23
    rw [hs] at he
    exact hr he
  have hs : ‖s z‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := 4)
    · rw [← map_pow, hz.pow_eq_one, map_one]
    · decide
  exact ⟨hg, cyclotomicComm 4 K23 E, fourthEmbeddingUnique,
    z, h1, h2, hi, s, hns, hs⟩

theorem proof_IV2_SingleComplexPlaceAbelianRigidity :
    Hilbert12.Spec.Spec_IV2_SingleComplexPlaceAbelianRigidity := by
  constructor
  · intro K E _ _ _ _ _ _ hd _ hc hu x hx hs
    obtain ⟨s, hns, hnorm⟩ := hs
    exact singlePlace hd hc hu x hx s hns hnorm
  · exact ⟨factIrreducible23, fourthWitness⟩

theorem proof_IV3_QuadraticTraceRigidity :
    Hilbert12.Spec.Spec_IV3_QuadraticTraceRigidity := by
  intro K E _ _ _ _ _ s hquad hreal z hne hn ht
  obtain ⟨t, ht⟩ := ht
  have hinv := inverseOfNormOne (s z) hn
  have him : (s (algebraMap K E t)).im = 0 := by
    rw [← ht, map_add, map_inv₀, ← hinv]
    simp
  obtain ⟨q, hq⟩ := hreal t him
  have htrace : z + z⁻¹ = algebraMap ℚ E q := by
    rw [ht, hq, ← IsScalarTower.algebraMap_apply]
  have hsq : (z - z⁻¹) ^ 2 = algebraMap ℚ E (q ^ 2 - 4) := by
    rw [map_sub, map_pow, map_ofNat, ← htrace]
    field_simp
    ring
  obtain ⟨r, hr⟩ := hquad (z - z⁻¹) (q ^ 2 - 4) hsq
  have hz : z = algebraMap ℚ E ((q + r) / 2) := by
    rw [map_div₀, map_add, map_ofNat, ← htrace, ← hr]
    ring
  have hre : (s z).im = 0 := by
    rw [hz]
    have he := s.toRatAlgHom.commutes ((q + r) / 2)
    change s (algebraMap ℚ E ((q + r) / 2)) =
      algebraMap ℚ ℂ ((q + r) / 2) at he
    rw [he]
    simp
  have hconj : conj (s z) = s z := Complex.conj_eq_iff_im.mpr hre
  have he : z ^ 2 = (1 : E) ^ 2 := by
    apply s.injective
    rw [map_pow, map_pow, map_one, one_pow, pow_two]
    have hm := (complexNormOne (s z)).mp hn
    rwa [hconj] at hm
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

end

end Hilbert12.KroneckerRigidity

end
