module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Cañulef-Aguilar, Duvan Henao,
   "Hölder estimates for the Neumann problem in a domain with holes and a relation formula
   between the Dirichlet and Neumann problems", arXiv:1906.09110 (v1),
   https://arxiv.org/abs/1906.09110. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09110.Defs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hölder Regularity of the Exterior Conjugate Poisson Convolution

This module formalizes Section 4 (Part 1, Lemmas 4.1–4.2 and Propositions 4.1–4.2) of
Cañulef-Aguilar and Henao (`arXiv:1906.09110`), establishing radial Hölder continuity, angular
Lipschitz estimates, annulus `C^{0,α}` seminorm bounds, and supremum bounds for the shifted
exterior conjugate Poisson convolution `ω(x) = ∫_{-π}^{π} g(τ + φ) K_r(τ) dτ` on `{1 < |x| ≤ 2}`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_09110.exteriorConjugateConvComplex`: complex-argument evaluation
  `ω(x) = exteriorConjugateConv g ‖x‖ (Complex.arg x)`.
* `Papers.arxiv_1906_09110.conjugateConv_radial_holder`: radial `α`-Hölder estimate
  `|ω(r₁ e^{iφ}) - ω(r₂ e^{iφ})| ≤ C r₁ [g]_{0,α} |r₁ - r₂|^α` for `1 < r₂ < r₁` (Lemma 4.1).
* `Papers.arxiv_1906_09110.conjugateConv_angular_lip`: angular Lipschitz estimate
  `|ω(x₁) - ω(x₂)| ≤ C r^2 [g]_{0,α} (r - 1)^{α - 1} ‖x₁ - x₂‖` for `‖x₁‖ = ‖x₂‖ = r > 1`
  (Lemma 4.2).
* `Papers.arxiv_1906_09110.conjugateConv_holder_annulus`: annulus Hölder seminorm bound
  `[ω]_{0,α({1 < ‖x‖ ≤ 2})} ≤ C [g]_{0,α}` (Proposition 4.1).
* `Papers.arxiv_1906_09110.conjugateConv_sup_annulus`: annulus supremum bound
  `‖ω‖_{∞({1 < ‖x‖ ≤ 2})} ≤ C [g]_{0,α}` (Proposition 4.2).

## Source correspondence

* Section 4, Lemma 4.1 (`lemma3`, lines 517–546 of `holder1906.tex`)
* Section 4, Lemma 4.2 (`lemma4`, lines 548–573 of `holder1906.tex`)
* Section 4, Proposition 4.1 (`prop5`, lines 575–598 of `holder1906.tex`)
* Section 4, Proposition 4.2 (`prop6`, lines 600–608 of `holder1906.tex`)

-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex MeasureTheory Metric Real Set
open scoped NNReal

/-! ### Complex Evaluation and Polar Coordinate Identities -/

/-- The exterior conjugate Poisson convolution `ω(x) = exteriorConjugateConv g ‖x‖ (Complex.arg x)`
evaluated at a point `x : ℂ`. -/
def exteriorConjugateConvComplex (g : ℝ → ℝ) (x : ℂ) : ℝ :=
  exteriorConjugateConv g ‖x‖ (Complex.arg x)

/-- Defining formula for `exteriorConjugateConvComplex`. -/
theorem exteriorConjugateConvComplex_def (g : ℝ → ℝ) (x : ℂ) :
    exteriorConjugateConvComplex g x = exteriorConjugateConv g ‖x‖ (Complex.arg x) := by
  rw [exteriorConjugateConvComplex]

private theorem periodicHolderSeminorm_nonneg (α : ℝ≥0) (g : ℝ → ℝ) :
    0 ≤ periodicHolderSeminorm α g := by
  rw [periodicHolderSeminorm_def]
  exact NNReal.coe_nonneg _

private theorem isPeriodicHolder_continuous {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) {g : ℝ → ℝ}
    (hg : IsPeriodicHolder α g) :
    Continuous g := by
  obtain ⟨_, C, hC⟩ := isPeriodicHolder_iff.mp hg
  exact hC.continuous (NNReal.coe_pos.mp hα0)

private theorem exteriorConjugateConv_periodic_angle {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (r : ℝ) :
    Function.Periodic (exteriorConjugateConv g r) (2 * Real.pi) := by
  intro φ
  simp only [exteriorConjugateConv_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hshift : τ + (φ + 2 * Real.pi) = (τ + φ) + 2 * Real.pi := by ring
  rw [hshift, hper (τ + φ)]

private theorem exteriorConjugateConvComplex_polar {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    exteriorConjugateConvComplex g ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      exteriorConjugateConv g r φ := by
  rw [exteriorConjugateConvComplex_def]
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * φ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hexp : Complex.exp ((Complex.arg (Complex.exp (Complex.I * φ)) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * φ) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (Complex.exp (Complex.I * φ))
    rwa [Complex.norm_exp_I_mul_ofReal, Complex.ofReal_one, one_mul] at h1
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : Complex.arg (Complex.exp (Complex.I * φ)) = (k : ℝ) * (2 * Real.pi) + φ := by
    have him := congrArg Complex.im hk
    simp [Complex.mul_re] at him
    linarith
  have harg : Complex.arg ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      Complex.arg (Complex.exp (Complex.I * φ)) :=
    Complex.arg_real_mul (Complex.exp (Complex.I * φ)) hr
  rw [hnorm, harg, hk_real, add_comm]
  exact (exteriorConjugateConv_periodic_angle hper r).int_mul k φ

private theorem exists_angle_eq_of_norm_eq {r : ℝ} (hr : 0 < r) {x₁ x₂ : ℂ}
    (hx₁ : ‖x₁‖ = r) (hx₂ : ‖x₂‖ = r) :
    ∃ φ₁ φ₂ : ℝ,
      x₁ = (r : ℂ) * Complex.exp (Complex.I * φ₁) ∧
      x₂ = (r : ℂ) * Complex.exp (Complex.I * φ₂) ∧
      |φ₂ - φ₁| ≤ Real.pi ∧
      |φ₂ - φ₁| ≤ (Real.pi / 2) * (‖x₁ - x₂‖ / r) := by
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx₁; linarith
  set φ₁ : ℝ := Complex.arg x₁
  set δ : ℝ := Complex.arg (x₂ / x₁)
  set φ₂ : ℝ := φ₁ + δ
  have hδ_abs : |δ| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg (x₂ / x₁)).le, Complex.arg_le_pi (x₂ / x₁)⟩
  have hx₁_eq : x₁ = (r : ℂ) * Complex.exp (Complex.I * φ₁) := by
    have h := Complex.norm_mul_exp_arg_mul_I x₁
    rw [hx₁, mul_comm (φ₁ : ℂ) Complex.I] at h
    exact h.symm
  have hquot_norm : ‖x₂ / x₁‖ = 1 := by rw [norm_div, hx₁, hx₂, div_self hr.ne']
  have hquot_eq : x₂ / x₁ = Complex.exp (Complex.I * δ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (x₂ / x₁)
    rw [hquot_norm, Complex.ofReal_one, one_mul, mul_comm (δ : ℂ) Complex.I] at h
    exact h.symm
  have hx₂_eq : x₂ = (r : ℂ) * Complex.exp (Complex.I * φ₂) := by
    calc x₂ = x₁ * (x₂ / x₁) := (mul_div_cancel₀ x₂ hx₁_ne).symm
      _ = ((r : ℂ) * Complex.exp (Complex.I * φ₁)) * Complex.exp (Complex.I * δ) := by
          rw [hquot_eq, hx₁_eq]
      _ = (r : ℂ) * Complex.exp (Complex.I * φ₂) := by
          push_cast [φ₂]; rw [mul_add, Complex.exp_add]; ring
  have hchord : ‖1 - Complex.exp (Complex.I * δ)‖ = 2 * |Real.sin (δ / 2)| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      mul_comm Complex.I (δ : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcs : Real.cos δ ^ 2 + Real.sin δ ^ 2 = 1 := Real.cos_sq_add_sin_sq δ
    have hcos2 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (δ / 2)
      have h2 := Real.cos_sq_add_sin_sq (δ / 2)
      have h3 : 2 * (δ / 2) = δ := by ring
      rw [h3] at h1; linarith
    have hsq : |Real.sin (δ / 2)| ^ 2 = Real.sin (δ / 2) ^ 2 := sq_abs _
    nlinarith
  have hjordan : |δ| ≤ (Real.pi / 2) * ‖1 - Complex.exp (Complex.I * δ)‖ := by
    have hhalf : |δ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; linarith
    have hj := Real.mul_abs_le_abs_sin hhalf
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hj
    rw [hchord]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ Real.pi / 2)
    have halg : (Real.pi / 2) * ((2 / Real.pi) * (|δ| / 2)) = |δ| / 2 := by field_simp
    linarith
  have hdiff_norm : ‖x₁ - x₂‖ = r * ‖1 - Complex.exp (Complex.I * δ)‖ := by
    have hsub : x₁ - x₂ = x₁ * (1 - x₂ / x₁) := by rw [mul_sub, mul_one, mul_div_cancel₀ x₂ hx₁_ne]
    rw [hsub, norm_mul, hx₁, hquot_eq]
  refine ⟨φ₁, φ₂, hx₁_eq, hx₂_eq, ?_, ?_⟩
  · simpa [φ₂] using hδ_abs
  · have hdiv : ‖1 - Complex.exp (Complex.I * δ)‖ = ‖x₁ - x₂‖ / r := by
      rw [hdiff_norm, mul_div_cancel_left₀ _ hr.ne']
    simpa [φ₂, hdiv] using hjordan

/-! ### Oddness Cancellation and Elementary Exponent Bounds -/

private theorem intervalIntegral_conjugatePoissonKernel_eq_zero (r : ℝ) :
    (∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r τ) = 0 := by
  have hneg : (∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (-τ)) =
      ∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r τ := by
    simpa using intervalIntegral.integral_comp_neg (fun τ ↦ conjugatePoissonKernel r τ)
      (a := -Real.pi) (b := Real.pi)
  simp only [conjugatePoissonKernel_neg, intervalIntegral.integral_neg] at hneg
  linarith

private theorem conjugatePoissonKernel_continuous {r : ℝ} (hr : 1 < r) :
    Continuous (conjugatePoissonKernel r) := by
  have hfun : conjugatePoissonKernel r =
      fun τ ↦ (r * Real.sin τ) / (r ^ 2 + 1 - 2 * r * Real.cos τ) := by
    ext τ; exact conjugatePoissonKernel_def r τ
  rw [hfun]
  refine (continuous_const.mul Real.continuous_sin).div ?_ fun τ ↦
    (poisson_denom_pos (by linarith) (by linarith) τ).ne'
  exact continuous_const.sub (continuous_const.mul Real.continuous_cos)

private theorem conjugatePoissonKernel_periodic (r : ℝ) :
    Function.Periodic (conjugatePoissonKernel r) (2 * Real.pi) := by
  intro τ
  simp [conjugatePoissonKernel_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem exteriorConjugateConv_eq_sub_center {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    {g : ℝ → ℝ} (hg : IsPeriodicHolder α g) {r : ℝ} (hr : 1 < r) (φ : ℝ) :
    exteriorConjugateConv g r φ =
      ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * conjugatePoissonKernel r τ := by
  rw [exteriorConjugateConv_def]
  have hcont_g : Continuous fun τ ↦ g (τ + φ) :=
    (isPeriodicHolder_continuous hα0 hg).comp (continuous_add_const φ)
  have hcont_k : Continuous (conjugatePoissonKernel r) := conjugatePoissonKernel_continuous hr
  have hint1 : IntervalIntegrable (fun τ ↦ g (τ + φ) * conjugatePoissonKernel r τ) volume
      (-Real.pi) Real.pi := (hcont_g.mul hcont_k).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun τ ↦ g φ * conjugatePoissonKernel r τ) volume
      (-Real.pi) Real.pi := (continuous_const.mul hcont_k).intervalIntegrable _ _
  have hsub : (∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * conjugatePoissonKernel r τ) =
      (∫ τ in (-Real.pi)..Real.pi, g (τ + φ) * conjugatePoissonKernel r τ) -
        ∫ τ in (-Real.pi)..Real.pi, g φ * conjugatePoissonKernel r τ := by
    simp_rw [sub_mul]; exact intervalIntegral.integral_sub hint1 hint2
  rw [hsub, intervalIntegral.integral_const_mul, intervalIntegral_conjugatePoissonKernel_eq_zero,
    mul_zero, sub_zero]

private theorem rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.zero_rpow hp0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [Real.zero_rpow hp0.ne']
  have hab : 0 < a + b := by linarith
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hab).mpr (by linarith)) hp1
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hab).mpr (by linarith)) hp1
  have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
    have hdiv : a / (a + b) + b / (a + b) = 1 := by field_simp
    linarith
  rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
    one_le_div (by positivity)] at hsum
  exact hsum

private theorem integral_rpow_sub_one_Icc {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    (∫ t in (0 : ℝ)..b, t ^ (p - 1)) = b ^ p / p := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p / p) (Icc 0 b) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hp.le).div_const p).continuousOn
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) b, HasDerivAt (fun s : ℝ ↦ s ^ p / p) (t ^ (p - 1)) t := by
    intro t ht
    have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')).div_const p
    have hsimp : p * t ^ (p - 1) / p = t ^ (p - 1) := by field_simp
    rwa [hsimp] at hd
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hb hcont hderiv
    (fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
  simp [Real.zero_rpow hp.ne']

private theorem integral_rpow_sub_one_outer {q b : ℝ} (hq : 0 < q) (hb0 : 0 < b)
    (hbpi : b ≤ Real.pi) :
    (∫ t in b..Real.pi, t ^ (-q - 1)) ≤ b ^ (-q) / q := by
  have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ (-q) / q)) (Icc b Real.pi) := by
    refine ContinuousOn.neg (ContinuousOn.div_const ?_ q)
    exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le hb0 ht.1).ne'
  have hderiv : ∀ t ∈ Ioo b Real.pi, HasDerivAt (fun s : ℝ ↦ -(s ^ (-q) / q)) (t ^ (-q - 1)) t := by
    intro t ht
    have hd := ((Real.hasDerivAt_rpow_const (p := -q)
      (Or.inl (lt_trans hb0 ht.1).ne')).div_const q).neg
    have hsimp : -((-q) * t ^ (-q - 1) / q) = t ^ (-q - 1) := by field_simp
    rwa [hsimp] at hd
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hbpi hcont hderiv
    (fun t ht ↦ Real.rpow_nonneg (lt_trans hb0 ht.1).le _)]
  have hnonneg : 0 ≤ Real.pi ^ (-q) / q := by positivity
  linarith

private theorem integral_rpow_div_denom_pow_le {r p : ℝ} (hr : 1 < r) (hp0 : 0 < p)
    {q : ℕ} (hq1 : 1 ≤ q) (hpq : p + 1 < 2 * (q : ℝ)) :
    (∫ τ in (-Real.pi)..Real.pi, |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) ≤
      2 * (1 + (Real.pi / 2) ^ (2 * q) / (2 * (q : ℝ) - 1 - p)) *
        (r - 1) ^ (p + 1 - 2 * (q : ℝ)) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgap : 0 < 2 * (q : ℝ) - 1 - p := by linarith
  set b : ℝ := min (r - 1) Real.pi
  have hb_pos : 0 < b := lt_min hr1 hpi
  have hb_le_r : b ≤ r - 1 := min_le_left _ _
  have hb_le_pi : b ≤ Real.pi := min_le_right _ _
  have hcont_major : Continuous fun τ : ℝ ↦
      |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q := by
    refine ((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).div ?_ fun τ ↦
      pow_ne_zero q (poisson_denom_pos (by linarith) (by linarith) τ).ne')
    exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow q
  have hsplit : (∫ τ in (-Real.pi)..Real.pi,
        |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) =
      (∫ τ in (-Real.pi)..(-b), |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) +
      (∫ τ in (-b)..b, |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) +
      (∫ τ in b..Real.pi, |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_major.intervalIntegrable (-Real.pi) (-b))
      (hcont_major.intervalIntegrable (-b) b)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_major.intervalIntegrable (-Real.pi) b)
      (hcont_major.intervalIntegrable b Real.pi)
    linarith
  have hinner : (∫ τ in (-b)..b, |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) ≤
      2 * (r - 1) ^ (p + 1 - 2 * (q : ℝ)) := by
    have hpt : ∀ τ ∈ Icc (-b) b,
        |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q ≤
          (r - 1) ^ p / ((r - 1) ^ 2) ^ q := by
      intro τ hτ
      have hτ_le : |τ| ≤ r - 1 := (abs_le.mpr hτ).trans hb_le_r
      have hnum : |τ| ^ p ≤ (r - 1) ^ p := Real.rpow_le_rpow (abs_nonneg _) hτ_le hp0.le
      have hden : ((r - 1) ^ 2) ^ q ≤ (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q :=
        pow_le_pow_left₀ (by positivity) (poisson_denom_ge_sub_one_sq (by linarith) τ) q
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    calc (∫ τ in (-b)..b, |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q)
        ≤ ∫ _ in (-b)..b, (r - 1) ^ p / ((r - 1) ^ 2) ^ q :=
          intervalIntegral.integral_mono_on (μ := volume) (by linarith)
            (hcont_major.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) hpt
      _ = (b - (-b)) * ((r - 1) ^ p / ((r - 1) ^ 2) ^ q) := by simp [mul_div_assoc]
      _ ≤ (2 * (r - 1)) * ((r - 1) ^ p / ((r - 1) ^ 2) ^ q) := by gcongr; linarith
      _ = 2 * (((r - 1) * (r - 1) ^ p) / ((r - 1) ^ 2) ^ q) := by ring
      _ = 2 * (r - 1) ^ (p + 1 - 2 * (q : ℝ)) := by
          have hpow1 : (r - 1) * (r - 1) ^ p = (r - 1) ^ (p + 1) := by
            rw [Real.rpow_add_one hr1.ne', mul_comm]
          have hpow2 : ((r - 1) ^ 2) ^ q = (r - 1) ^ (2 * (q : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast (r - 1) (2 * q), Nat.cast_mul, Nat.cast_ofNat]
          rw [hpow1, hpow2, ← Real.rpow_sub hr1]
  have houter_pos : (∫ τ in b..Real.pi, |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) ≤
      ((Real.pi / 2) ^ (2 * q) / (2 * (q : ℝ) - 1 - p)) *
        (r - 1) ^ (p + 1 - 2 * (q : ℝ)) := by
    rcases eq_or_lt_of_le hb_le_pi with hbeq | hblt
    · rw [hbeq, intervalIntegral.integral_same]; positivity
    · have hbr : b = r - 1 := min_eq_left_of_lt (by simpa [b] using hblt)
      have hpt : ∀ τ ∈ Icc b Real.pi,
          |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q ≤
            (Real.pi / 2) ^ (2 * q) * τ ^ (p - 2 * (q : ℝ)) := by
        intro τ hτ
        have hτ_pos : 0 < τ := lt_of_lt_of_le hb_pos hτ.1
        have hτ_abs : |τ| = τ := abs_of_pos hτ_pos
        have hden : ((4 / Real.pi ^ 2) * τ ^ 2) ^ q ≤
            (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q := by
          have hd1 := poisson_denom_ge_angle_sq (r := r) (by linarith)
            (abs_le.mpr ⟨by linarith, hτ.2⟩)
          have h4r : 4 ≤ 4 * r := by linarith
          have hd2 : (4 / Real.pi ^ 2) * τ ^ 2 ≤ (4 * r / Real.pi ^ 2) * τ ^ 2 := by gcongr
          exact pow_le_pow_left₀ (by positivity) (hd2.trans hd1) q
        have hden_eq : ((4 / Real.pi ^ 2) * τ ^ 2) ^ q =
            ((2 / Real.pi) ^ (2 * q)) * τ ^ (2 * (q : ℝ)) := by
          have h4 : 4 / Real.pi ^ 2 = (2 / Real.pi) ^ 2 := by ring
          rw [h4, mul_pow, ← pow_mul, ← pow_mul, ← Real.rpow_natCast τ (2 * q),
            Nat.cast_mul, Nat.cast_ofNat]
        have hinv : ((2 / Real.pi) ^ (2 * q))⁻¹ = (Real.pi / 2) ^ (2 * q) := by
          rw [← inv_pow, inv_div]
        rw [hτ_abs]
        calc τ ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q
            ≤ τ ^ p / (((2 / Real.pi) ^ (2 * q)) * τ ^ (2 * (q : ℝ))) := by
              rw [← hden_eq]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = ((2 / Real.pi) ^ (2 * q))⁻¹ * (τ ^ p / τ ^ (2 * (q : ℝ))) := by ring
          _ = (Real.pi / 2) ^ (2 * q) * τ ^ (p - 2 * (q : ℝ)) := by
              rw [hinv, ← Real.rpow_sub hτ_pos]
      have hcont_rhs : ContinuousOn
          (fun τ : ℝ ↦ (Real.pi / 2) ^ (2 * q) * τ ^ (p - 2 * (q : ℝ))) (uIcc b Real.pi) := by
        rw [uIcc_of_le hb_le_pi]
        exact continuousOn_const.mul (continuousOn_id.rpow_const fun τ hτ ↦
          Or.inl (lt_of_lt_of_le hb_pos hτ.1).ne')
      have hint_bound := integral_rpow_sub_one_outer hgap hb_pos hb_le_pi
      have hexp1 : -(2 * (q : ℝ) - 1 - p) - 1 = p - 2 * (q : ℝ) := by ring
      have hexp2 : -(2 * (q : ℝ) - 1 - p) = p + 1 - 2 * (q : ℝ) := by ring
      rw [hexp1, hexp2] at hint_bound
      calc (∫ τ in b..Real.pi, |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q)
          ≤ ∫ τ in b..Real.pi, (Real.pi / 2) ^ (2 * q) * τ ^ (p - 2 * (q : ℝ)) :=
            intervalIntegral.integral_mono_on hb_le_pi
              (hcont_major.intervalIntegrable _ _) hcont_rhs.intervalIntegrable hpt
        _ = (Real.pi / 2) ^ (2 * q) * ∫ τ in b..Real.pi, τ ^ (p - 2 * (q : ℝ)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (Real.pi / 2) ^ (2 * q) *
              (b ^ (p + 1 - 2 * (q : ℝ)) / (2 * (q : ℝ) - 1 - p)) := by gcongr
        _ = ((Real.pi / 2) ^ (2 * q) / (2 * (q : ℝ) - 1 - p)) *
              (r - 1) ^ (p + 1 - 2 * (q : ℝ)) := by rw [hbr]; ring
  have houter_neg : (∫ τ in (-Real.pi)..(-b),
        |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) ≤
      ((Real.pi / 2) ^ (2 * q) / (2 * (q : ℝ) - 1 - p)) *
        (r - 1) ^ (p + 1 - 2 * (q : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun τ ↦ |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) (a := b) (b := Real.pi)
    have hsymm : (∫ τ in (-Real.pi)..(-b),
          |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q) =
        ∫ τ in b..Real.pi, |τ| ^ p / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ q := by
      simpa [abs_neg, Real.cos_neg] using hcomp.symm
    rw [hsymm]; exact houter_pos
  have h_one_le_q : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
  rw [hsplit]
  have hsum : ((Real.pi / 2) ^ (2 * q) / (2 * (q : ℝ) - 1 - p)) * (r - 1) ^ (p + 1 - 2 * (q : ℝ)) +
      2 * (r - 1) ^ (p + 1 - 2 * (q : ℝ)) +
      ((Real.pi / 2) ^ (2 * q) / (2 * (q : ℝ) - 1 - p)) * (r - 1) ^ (p + 1 - 2 * (q : ℝ)) =
      2 * (1 + (Real.pi / 2) ^ (2 * q) / (2 * (q : ℝ) - 1 - p)) *
        (r - 1) ^ (p + 1 - 2 * (q : ℝ)) := by ring
  linarith

/-! ### Lemma 4.1: Radial Hölder Continuity -/

private def radialDerivConjugateKernel (r τ : ℝ) : ℝ :=
  ((1 - r ^ 2) * Real.sin τ) / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2

private theorem hasDerivAt_conjugatePoissonKernel_radius {r : ℝ} (hr : 1 < r) (τ : ℝ) :
    HasDerivAt (fun s ↦ conjugatePoissonKernel s τ) (radialDerivConjugateKernel r τ) r := by
  have hfun : (fun s ↦ conjugatePoissonKernel s τ) =
      fun s ↦ (s * Real.sin τ) / (s ^ 2 + 1 - 2 * s * Real.cos τ) := by
    ext s; exact conjugatePoissonKernel_def s τ
  rw [hfun]
  have hnum : HasDerivAt (fun s ↦ s * Real.sin τ) (1 * Real.sin τ) r :=
    (hasDerivAt_id r).mul_const (Real.sin τ)
  have hden : HasDerivAt (fun s ↦ s ^ 2 + 1 - 2 * s * Real.cos τ) (2 * r - 2 * Real.cos τ) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).add_const (1 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s * Real.cos τ) (2 * Real.cos τ) r := by
      simpa using (((hasDerivAt_id r).const_mul (2 : ℝ)).mul_const (Real.cos τ))
    exact h1.sub h2
  have hpos : r ^ 2 + 1 - 2 * r * Real.cos τ ≠ 0 :=
    (poisson_denom_pos (by linarith) (by linarith) τ).ne'
  convert hnum.div hden hpos using 1
  rw [radialDerivConjugateKernel]; congr 1; ring

private theorem integrable_radial_prod {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) {g : ℝ → ℝ}
    (hg : IsPeriodicHolder α g) {r₁ r₂ : ℝ} (hr₂ : 1 < r₂) (hr : r₂ < r₁) (φ : ℝ) :
    Integrable
      (Function.uncurry fun r τ ↦ (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ)
      ((volume.restrict (uIoc r₂ r₁)).prod (volume.restrict (uIoc (-Real.pi) Real.pi))) := by
  have hcont_prod : ContinuousOn
      (Function.uncurry fun r τ ↦ (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ)
      (Icc r₂ r₁ ×ˢ Icc (-Real.pi) Real.pi) := by
    have hsub_cont : Continuous fun τ ↦ g (τ + φ) - g φ :=
      ((isPeriodicHolder_continuous hα0 hg).comp (continuous_add_const φ)).sub continuous_const
    refine (hsub_cont.comp continuous_snd).continuousOn.mul ?_
    refine ContinuousOn.div ?_ ?_ fun p hp ↦ ?_
    · exact ((continuous_const.sub (continuous_fst.pow 2)).mul
        (Real.continuous_sin.comp continuous_snd)).continuousOn
    · exact (((continuous_fst.pow 2).add continuous_const).sub
        ((continuous_const.mul continuous_fst).mul
          (Real.continuous_cos.comp continuous_snd))).pow 2 |>.continuousOn
    · exact pow_ne_zero 2
        (poisson_denom_pos (by linarith [hp.1.1]) (by linarith [hp.1.1]) p.2).ne'
  have hint_icc := hcont_prod.integrableOn_compact (μ := volume.prod volume)
    (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.prod_restrict]
  refine hint_icc.mono_set ?_
  rw [uIoc_of_le hr.le, uIoc_of_le (by linarith [Real.pi_pos])]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private theorem intervalIntegral_swap {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d)))) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hle : ∀ {a' b' c' d' : ℝ}, a' ≤ b' → c' ≤ d' →
      Integrable (Function.uncurry f)
        ((volume.restrict (uIoc a' b')).prod (volume.restrict (uIoc c' d'))) →
      (∫ x in a'..b', ∫ y in c'..d', f x y) = ∫ y in c'..d', ∫ x in a'..b', f x y := by
    intro a' b' c' d' hab hcd h'
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
      uIoc_of_le hab, uIoc_of_le hcd] at h' ⊢
    exact MeasureTheory.integral_integral_swap h'
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · exact hle hab hcd hf
  · have h1 : (∫ x in a..b, ∫ y in c..d, f x y) = -(∫ x in a..b, ∫ y in d..c, f x y) := by
      simp_rw [intervalIntegral.integral_symm d c]; exact intervalIntegral.integral_neg
    rw [h1, intervalIntegral.integral_symm d c, hle hab hcd (uIoc_comm c d ▸ hf)]
  · have h1 : (∫ y in c..d, ∫ x in a..b, f x y) = -(∫ y in c..d, ∫ x in b..a, f x y) := by
      simp_rw [intervalIntegral.integral_symm b a]; exact intervalIntegral.integral_neg
    rw [intervalIntegral.integral_symm b a, h1, hle hab hcd (uIoc_comm a b ▸ hf)]
  · have h1 : (∫ x in a..b, ∫ y in c..d, f x y) = ∫ x in b..a, ∫ y in d..c, f x y := by
      simp_rw [intervalIntegral.integral_symm c d]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm a b, neg_neg]
    have h2 : (∫ y in c..d, ∫ x in a..b, f x y) = ∫ y in d..c, ∫ x in b..a, f x y := by
      simp_rw [intervalIntegral.integral_symm a b]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm c d, neg_neg]
    rw [h1, h2, hle hab hcd (uIoc_comm a b ▸ uIoc_comm c d ▸ hf)]

private theorem exteriorConjugateConv_sub_eq_radial_integral {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    {g : ℝ → ℝ} (hg : IsPeriodicHolder α g) {r₁ r₂ : ℝ} (hr₂ : 1 < r₂) (hr : r₂ < r₁) (φ : ℝ) :
    exteriorConjugateConv g r₁ φ - exteriorConjugateConv g r₂ φ =
      ∫ r in r₂..r₁,
        ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ := by
  have hcont_g := isPeriodicHolder_continuous hα0 hg
  rw [exteriorConjugateConv_eq_sub_center hα0 hg (hr₂.trans hr) φ,
    exteriorConjugateConv_eq_sub_center hα0 hg hr₂ φ]
  have hftc : ∀ τ ∈ uIcc (-Real.pi) Real.pi,
      (g (τ + φ) - g φ) * conjugatePoissonKernel r₁ τ -
        (g (τ + φ) - g φ) * conjugatePoissonKernel r₂ τ =
      ∫ r in r₂..r₁, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ := by
    intro τ _
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ (g (τ + φ) - g φ) * conjugatePoissonKernel r τ)
      (f' := fun r ↦ (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ)
      (a := r₂) (b := r₁)
      (fun r hmem ↦ by
        rw [uIcc_of_le hr.le] at hmem
        exact (hasDerivAt_conjugatePoissonKernel_radius (lt_of_lt_of_le hr₂ hmem.1) τ).const_mul _)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hr.le]
        refine continuousOn_const.mul (ContinuousOn.div
          ((continuousOn_const.sub ((continuousOn_id (α := ℝ)).pow 2)).mul continuousOn_const) ?_
          fun r hmem ↦ ?_)
        · exact ((((continuousOn_id (α := ℝ)).pow 2).add continuousOn_const).sub
            ((continuousOn_const.mul (continuousOn_id (α := ℝ))).mul continuousOn_const)).pow 2
        · exact pow_ne_zero 2
            (poisson_denom_pos (by linarith [hmem.1]) (by linarith [hmem.1]) τ).ne')
    exact h1.symm
  have hint_r1 : IntervalIntegrable
      (fun τ ↦ (g (τ + φ) - g φ) * conjugatePoissonKernel r₁ τ) volume (-Real.pi) Real.pi :=
    (((hcont_g.comp (continuous_add_const φ)).sub continuous_const).mul
      (conjugatePoissonKernel_continuous (hr₂.trans hr))).intervalIntegrable _ _
  have hint_r2 : IntervalIntegrable
      (fun τ ↦ (g (τ + φ) - g φ) * conjugatePoissonKernel r₂ τ) volume (-Real.pi) Real.pi :=
    (((hcont_g.comp (continuous_add_const φ)).sub continuous_const).mul
      (conjugatePoissonKernel_continuous hr₂)).intervalIntegrable _ _
  have hsub_int :
      (∫ τ in (-Real.pi)..Real.pi,
        ((g (τ + φ) - g φ) * conjugatePoissonKernel r₁ τ -
          (g (τ + φ) - g φ) * conjugatePoissonKernel r₂ τ)) =
      (∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * conjugatePoissonKernel r₁ τ) -
        (∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * conjugatePoissonKernel r₂ τ) :=
    intervalIntegral.integral_sub hint_r1 hint_r2
  rw [← hsub_int, intervalIntegral.integral_congr hftc]
  exact (intervalIntegral_swap (integrable_radial_prod hα0 hg hr₂ hr φ)).symm

private theorem abs_radial_integrand_bound {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {g : ℝ → ℝ} (hg : IsPeriodicHolder α g) {r r₁ : ℝ} (hr : 1 < r) (hrr₁ : r ≤ r₁) (φ : ℝ) :
    |∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ| ≤
      4 * (1 + (Real.pi / 2) ^ 4 / (2 - (α : ℝ))) * r₁ *
        periodicHolderSeminorm α g * (r - 1) ^ ((α : ℝ) - 1) := by
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr₁_pos : 0 < r₁ := by linarith
  have hpoint : ∀ τ : ℝ,
      |(g (τ + φ) - g φ) * radialDerivConjugateKernel r τ| ≤
        2 * r₁ * M * (r - 1) * (|τ| ^ (1 + (α : ℝ)) / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2) := by
    intro τ
    rw [abs_mul, radialDerivConjugateKernel, abs_div, abs_mul, abs_pow]
    have hg_bd : |g (τ + φ) - g φ| ≤ M * |τ| ^ (α : ℝ) := by
      simpa [M] using abs_sub_le_periodicHolderSeminorm hg (τ + φ) φ
    have hnum_bd : |1 - r ^ 2| ≤ 2 * r₁ * (r - 1) := by
      rw [abs_of_neg (by nlinarith : 1 - r ^ 2 < 0)]; nlinarith
    have hsin_bd : |Real.sin τ| ≤ |τ| := Real.abs_sin_le_abs
    have hden_pos1 : 0 < r ^ 2 + 1 - 2 * r * Real.cos τ :=
      poisson_denom_pos (by linarith) (by linarith) τ
    have hden_pos : 0 < (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2 := sq_pos_of_pos hden_pos1
    have hr1_nn : 0 ≤ 2 * r₁ * (r - 1) := by positivity
    have hrpow : |τ| ^ (α : ℝ) * |τ| = |τ| ^ (1 + (α : ℝ)) := by
      rw [add_comm, Real.rpow_add_one' (abs_nonneg τ) (by positivity)]
    rw [abs_of_pos hden_pos1]
    calc |g (τ + φ) - g φ| * (|1 - r ^ 2| * |Real.sin τ| / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2)
        ≤ (M * |τ| ^ (α : ℝ)) * (2 * r₁ * (r - 1) * |τ| /
            (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2) := by gcongr
      _ = 2 * r₁ * M * (r - 1) *
            (|τ| ^ (1 + (α : ℝ)) / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2) := by rw [← hrpow]; ring
  have hcont_major : Continuous fun τ : ℝ ↦
      |τ| ^ (1 + (α : ℝ)) / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2 := by
    refine ((continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).div ?_ fun τ ↦
      pow_ne_zero 2 (poisson_denom_pos (by linarith) (by linarith) τ).ne')
    exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2
  have hcont_orig : Continuous fun τ : ℝ ↦
      (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ := by
    refine (((isPeriodicHolder_continuous hα0 hg).comp (continuous_add_const φ)).sub
      continuous_const).mul ?_
    refine ((continuous_const.mul Real.continuous_sin).div ?_ fun τ ↦
      pow_ne_zero 2 (poisson_denom_pos (by linarith) (by linarith) τ).ne')
    exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2
  have hint_step1 :
      |∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ| ≤
        2 * r₁ * M * (r - 1) *
          ∫ τ in (-Real.pi)..Real.pi,
            |τ| ^ (1 + (α : ℝ)) / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2 := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (a := -Real.pi) (b := Real.pi)
      (f := fun τ ↦ (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ) (by linarith [Real.pi_pos])
    have h2 : (∫ τ in (-Real.pi)..Real.pi,
          |(g (τ + φ) - g φ) * radialDerivConjugateKernel r τ|) ≤
        ∫ τ in (-Real.pi)..Real.pi,
          2 * r₁ * M * (r - 1) *
            (|τ| ^ (1 + (α : ℝ)) / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont_orig.abs.intervalIntegrable _ _)
        ((continuous_const.mul hcont_major).intervalIntegrable _ _)
        fun τ _ ↦ hpoint τ
    rw [intervalIntegral.integral_const_mul] at h2; exact h1.trans h2
  have htot := integral_rpow_div_denom_pow_le hr (p := 1 + (α : ℝ)) (by positivity)
    (q := 2) (by decide) (by norm_num; linarith)
  have hexp_eq : 1 + (α : ℝ) + 1 - 2 * ((2 : ℕ) : ℝ) = (α : ℝ) - 2 := by norm_num; ring
  have hexp_gap : 2 * ((2 : ℕ) : ℝ) - 1 - (1 + (α : ℝ)) = 2 - (α : ℝ) := by norm_num; ring
  rw [hexp_eq, hexp_gap] at htot
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 2 * r₁ * M * (r - 1))
  have hpow : (r - 1) * (r - 1) ^ ((α : ℝ) - 2) = (r - 1) ^ ((α : ℝ) - 1) := by
    have h1 : (r - 1) ^ ((α : ℝ) - 1) = (r - 1) ^ (((α : ℝ) - 2) + 1) := by ring_nf
    rw [h1, Real.rpow_add_one hr1.ne', mul_comm]
  calc |∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ|
      ≤ 2 * r₁ * M * (r - 1) *
          (2 * (1 + (Real.pi / 2) ^ (2 * 2) / (2 - (α : ℝ))) * (r - 1) ^ ((α : ℝ) - 2)) :=
        hint_step1.trans hmul
    _ = 4 * (1 + (Real.pi / 2) ^ 4 / (2 - (α : ℝ))) * r₁ * M *
          ((r - 1) * (r - 1) ^ ((α : ℝ) - 2)) := by norm_num; ring
    _ = 4 * (1 + (Real.pi / 2) ^ 4 / (2 - (α : ℝ))) * r₁ * M * (r - 1) ^ ((α : ℝ) - 1) := by
        rw [hpow]

/-- **Lemma 4.1** (`lemma3`, lines 517–546 of `holder1906.tex`): radial `α`-Hölder continuity
`|ω(r₁ e^{iφ}) - ω(r₂ e^{iφ})| ≤ C r₁ [g]_{0,α} |r₁ - r₂|^α` for `1 < r₂ < r₁`. -/
theorem conjugateConv_radial_holder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g → ∀ (φ : ℝ) {r₁ r₂ : ℝ},
      1 < r₂ → r₂ < r₁ →
      |exteriorConjugateConv g r₁ φ - exteriorConjugateConv g r₂ φ| ≤
        C * r₁ * periodicHolderSeminorm α g * |r₁ - r₂| ^ (α : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : -Real.pi ≤ Real.pi := by linarith
  have h2α : 0 < 2 - (α : ℝ) := by linarith
  set C₁ : ℝ := 4 * (1 + (Real.pi / 2) ^ 4 / (2 - (α : ℝ)))
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁ / (α : ℝ), by positivity, fun {g} hg φ {r₁ r₂} hr₂ hr ↦ ?_⟩
  have hr₁_pos : 0 < r₁ := by linarith
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  rw [exteriorConjugateConv_sub_eq_radial_integral hα0 hg hr₂ hr φ]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := r₂) (b := r₁)
    (f := fun r ↦ ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ)
    hr.le
  have hint_lhs : IntervalIntegrable
      (fun r ↦ |∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ|)
      volume r₂ r₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    have h1 := (integrable_radial_prod hα0 hg hr₂ hr φ).integral_prod_left.norm
    simp only [uIoc_of_le hr.le, uIoc_of_le hpi2, intervalIntegral.integral_of_le hpi2,
      Function.uncurry] at h1 ⊢
    exact h1
  have hcont_rhs : ContinuousOn (fun r : ℝ ↦ C₁ * r₁ * M * (r - 1) ^ ((α : ℝ) - 1))
      (uIcc r₂ r₁) := by
    rw [uIcc_of_le hr.le]
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun r hmem ↦
      Or.inl (sub_pos.mpr (lt_of_lt_of_le hr₂ hmem.1)).ne')
  have hmono : (∫ r in r₂..r₁,
        |∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ|) ≤
      ∫ r in r₂..r₁, C₁ * r₁ * M * (r - 1) ^ ((α : ℝ) - 1) :=
    intervalIntegral.integral_mono_on hr.le hint_lhs hcont_rhs.intervalIntegrable fun r hmem ↦
      abs_radial_integrand_bound hα0 hα1 hg (lt_of_lt_of_le hr₂ hmem.1) hmem.2 φ
  have hftc_rad : (∫ r in r₂..r₁, (r - 1) ^ ((α : ℝ) - 1)) =
      ((r₁ - 1) ^ (α : ℝ) - (r₂ - 1) ^ (α : ℝ)) / (α : ℝ) := by
    have hcont : ContinuousOn (fun r : ℝ ↦ (r - 1) ^ (α : ℝ) / (α : ℝ)) (Icc r₂ r₁) :=
      (((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
        Or.inr hα0.le).div_const (α : ℝ))
    have hderiv : ∀ r ∈ Ioo r₂ r₁,
        HasDerivAt (fun s : ℝ ↦ (s - 1) ^ (α : ℝ) / (α : ℝ)) ((r - 1) ^ ((α : ℝ) - 1)) r := by
      intro r hmem
      have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 r := (hasDerivAt_id r).sub_const 1
      have hrpow := (Real.hasDerivAt_rpow_const (p := (α : ℝ))
        (Or.inl (sub_pos.mpr (lt_trans hr₂ hmem.1)).ne')).comp r hsub
      have hd := hrpow.div_const (α : ℝ)
      have hsimp : (α : ℝ) * (r - 1) ^ ((α : ℝ) - 1) * 1 / (α : ℝ) = (r - 1) ^ ((α : ℝ) - 1) := by
        field_simp
      rwa [hsimp] at hd
    rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hr.le hcont hderiv
      (fun r hmem ↦ Real.rpow_nonneg (sub_nonneg.mpr (lt_trans hr₂ hmem.1).le) _)]
    ring
  have hsub_rpow : (r₁ - 1) ^ (α : ℝ) - (r₂ - 1) ^ (α : ℝ) ≤ |r₁ - r₂| ^ (α : ℝ) := by
    have h1 : (r₁ - 1) ^ (α : ℝ) ≤ (r₂ - 1) ^ (α : ℝ) + (r₁ - r₂) ^ (α : ℝ) := by
      have heq : r₁ - 1 = (r₂ - 1) + (r₁ - r₂) := by ring
      rw [heq]; exact rpow_add_le_add_rpow (by linarith) (by linarith) hα0 hα1.le
    rw [abs_of_pos (sub_pos.mpr hr)]; linarith
  calc |∫ r in r₂..r₁,
          ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * radialDerivConjugateKernel r τ|
      ≤ ∫ r in r₂..r₁, C₁ * r₁ * M * (r - 1) ^ ((α : ℝ) - 1) := habs.trans hmono
    _ = C₁ * r₁ * M * ∫ r in r₂..r₁, (r - 1) ^ ((α : ℝ) - 1) :=
          intervalIntegral.integral_const_mul _ _
    _ = C₁ * r₁ * M * (((r₁ - 1) ^ (α : ℝ) - (r₂ - 1) ^ (α : ℝ)) / (α : ℝ)) := by rw [hftc_rad]
    _ ≤ C₁ * r₁ * M * (|r₁ - r₂| ^ (α : ℝ) / (α : ℝ)) := by gcongr
    _ = (C₁ / (α : ℝ)) * r₁ * M * |r₁ - r₂| ^ (α : ℝ) := by ring

/-! ### Lemma 4.2: Angular Lipschitz Estimate -/

private def angularDerivConjugateKernel (r τ : ℝ) : ℝ :=
  (r * (Real.cos τ * (r ^ 2 + 1) - 2 * r)) / (r ^ 2 + 1 - 2 * r * Real.cos τ) ^ 2

private theorem hasDerivAt_conjugatePoissonKernel_angle {r : ℝ} (hr : 1 < r) (τ : ℝ) :
    HasDerivAt (conjugatePoissonKernel r) (angularDerivConjugateKernel r τ) τ := by
  have hfun : conjugatePoissonKernel r =
      fun s ↦ (r * Real.sin s) / (r ^ 2 + 1 - 2 * r * Real.cos s) := by
    ext s; exact conjugatePoissonKernel_def r s
  rw [hfun]
  have hnum : HasDerivAt (fun s ↦ r * Real.sin s) (r * Real.cos τ) τ :=
    (Real.hasDerivAt_sin τ).const_mul r
  have hden : HasDerivAt (fun s ↦ r ^ 2 + 1 - 2 * r * Real.cos s) (2 * r * Real.sin τ) τ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * r * Real.cos s) (2 * r * (-Real.sin τ)) τ :=
      (Real.hasDerivAt_cos τ).const_mul (2 * r)
    convert (hasDerivAt_const τ (r ^ 2 + 1)).sub h1 using 1; ring
  have hpos : r ^ 2 + 1 - 2 * r * Real.cos τ ≠ 0 :=
    (poisson_denom_pos (by linarith) (by linarith) τ).ne'
  convert hnum.div hden hpos using 1
  rw [angularDerivConjugateKernel]
  have hcs : Real.cos τ ^ 2 + Real.sin τ ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
  congr 1; nlinarith

private theorem abs_angularDerivConjugateKernel_le {r : ℝ} (hr : 1 < r) (τ : ℝ) :
    |angularDerivConjugateKernel r τ| ≤ (2 * r ^ 2) / (r ^ 2 + 1 - 2 * r * Real.cos τ) := by
  set D : ℝ := r ^ 2 + 1 - 2 * r * Real.cos τ
  have hD : 0 < D := poisson_denom_pos (by linarith) (by linarith) τ
  have hDeq : D = (r - 1) ^ 2 + 2 * r * (1 - Real.cos τ) := poisson_denom_eq r τ
  have hcos : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
  have hsplit : Real.cos τ * (r ^ 2 + 1) - 2 * r =
      (r - 1) ^ 2 - (r ^ 2 + 1) * (1 - Real.cos τ) := by ring
  have hnum_bd : |Real.cos τ * (r ^ 2 + 1) - 2 * r| ≤ 2 * r * D := by
    rw [hsplit]
    have h1 : |(r - 1) ^ 2 - (r ^ 2 + 1) * (1 - Real.cos τ)| ≤
        (r - 1) ^ 2 + (r ^ 2 + 1) * (1 - Real.cos τ) := by
      calc |(r - 1) ^ 2 - (r ^ 2 + 1) * (1 - Real.cos τ)|
          ≤ |(r - 1) ^ 2| + |(r ^ 2 + 1) * (1 - Real.cos τ)| := abs_sub _ _
        _ = (r - 1) ^ 2 + (r ^ 2 + 1) * (1 - Real.cos τ) := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    have h2 : (r - 1) ^ 2 ≤ D := by nlinarith
    have h3 : (r ^ 2 + 1) * (1 - Real.cos τ) ≤ r * (2 * r * (1 - Real.cos τ)) := by
      have hr2 : r ^ 2 + 1 ≤ r * (2 * r) := by nlinarith
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr2 hcos
    have h4 : 2 * r * (1 - Real.cos τ) ≤ D := by nlinarith
    nlinarith
  rw [angularDerivConjugateKernel, abs_div, abs_mul, abs_pow, abs_of_pos (by linarith),
    abs_of_pos hD]
  calc (r * |Real.cos τ * (r ^ 2 + 1) - 2 * r|) / D ^ 2
      ≤ (r * (2 * r * D)) / D ^ 2 := by gcongr
    _ = (2 * r ^ 2) / D := by rw [sq]; field_simp

private theorem integrable_angular_prod {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) {g : ℝ → ℝ}
    (hg : IsPeriodicHolder α g) {r : ℝ} (hr : 1 < r) (φ₁ φ₂ : ℝ) :
    Integrable
      (Function.uncurry fun φ τ ↦ -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ)
      ((volume.restrict (uIoc φ₁ φ₂)).prod (volume.restrict (uIoc (-Real.pi) Real.pi))) := by
  have hcont_g := isPeriodicHolder_continuous hα0 hg
  have hcont : Continuous
      (Function.uncurry fun φ τ ↦ -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ) := by
    refine ((hcont_g.comp (continuous_snd.add continuous_fst)).sub
      (hcont_g.comp continuous_fst)).neg.mul ?_
    refine ((continuous_const.mul (((Real.continuous_cos.comp continuous_snd).mul
      continuous_const).sub continuous_const)).div ?_ fun p ↦
      pow_ne_zero 2 (poisson_denom_pos (by linarith) (by linarith) p.2).ne')
    exact (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp continuous_snd))).pow 2
  have hint_icc := hcont.continuousOn.integrableOn_compact (μ := volume.prod volume)
    (isCompact_uIcc.prod isCompact_Icc) (K := uIcc φ₁ φ₂ ×ˢ Icc (-Real.pi) Real.pi)
  rw [Measure.prod_restrict]
  refine hint_icc.mono_set ?_
  rw [uIoc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private theorem exteriorConjugateConv_shift_eq {α : ℝ≥0} {g : ℝ → ℝ}
    (hg : IsPeriodicHolder α g) (r φ : ℝ) :
    exteriorConjugateConv g r φ =
      ∫ u in (-Real.pi)..Real.pi, g u * conjugatePoissonKernel r (u - φ) := by
  have ⟨hper_g, _⟩ := isPeriodicHolder_iff.mp hg
  rw [exteriorConjugateConv_def]
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun u ↦ g u * conjugatePoissonKernel r (u - φ)) φ (a := -Real.pi) (b := Real.pi)
  have hper : Function.Periodic (fun u ↦ g u * conjugatePoissonKernel r (u - φ)) (2 * Real.pi) := by
    intro u; dsimp only
    have hshift : (u + 2 * Real.pi) - φ = (u - φ) + 2 * Real.pi := by ring
    rw [hshift, hper_g u, conjugatePoissonKernel_periodic r (u - φ)]
  have hper_int := hper.intervalIntegral_add_eq (-Real.pi + φ) (-Real.pi)
  have h1 : (-Real.pi + φ) + 2 * Real.pi = Real.pi + φ := by ring
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h1, h2] at hper_int
  have hsub : (∫ x in (-Real.pi)..Real.pi, g (x + φ) * conjugatePoissonKernel r (x + φ - φ)) =
      ∫ x in (-Real.pi)..Real.pi, g (x + φ) * conjugatePoissonKernel r x :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [add_sub_cancel_right]
  rw [← hsub, hcomp, hper_int]

private theorem angularDerivConjugateKernel_periodic (r τ : ℝ) :
    angularDerivConjugateKernel r (τ + 2 * Real.pi) = angularDerivConjugateKernel r τ := by
  simp only [angularDerivConjugateKernel, Real.cos_add_two_pi]

private theorem exteriorConjugateConv_sub_eq_angular_integral {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    {g : ℝ → ℝ} (hg : IsPeriodicHolder α g) {r : ℝ} (hr : 1 < r) (φ₁ φ₂ : ℝ) :
    exteriorConjugateConv g r φ₂ - exteriorConjugateConv g r φ₁ =
      ∫ φ in φ₁..φ₂,
        ∫ τ in (-Real.pi)..Real.pi, -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ := by
  have ⟨hper_g, _⟩ := isPeriodicHolder_iff.mp hg
  have hcont_g := isPeriodicHolder_continuous hα0 hg
  rw [exteriorConjugateConv_shift_eq hg r φ₂, exteriorConjugateConv_shift_eq hg r φ₁]
  have hcont_k : Continuous (conjugatePoissonKernel r) := conjugatePoissonKernel_continuous hr
  have hcont_dk : Continuous (angularDerivConjugateKernel r) := by
    refine ((continuous_const.mul ((Real.continuous_cos.mul continuous_const).sub
      continuous_const)).div ?_ fun τ ↦
      pow_ne_zero 2 (poisson_denom_pos (by linarith) (by linarith) τ).ne')
    exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2
  have hftc : ∀ u ∈ uIcc (-Real.pi) Real.pi,
      g u * conjugatePoissonKernel r (u - φ₂) - g u * conjugatePoissonKernel r (u - φ₁) =
        ∫ φ in φ₁..φ₂, g u * (-angularDerivConjugateKernel r (u - φ)) := by
    intro u _
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ ↦ g u * conjugatePoissonKernel r (u - φ))
      (f' := fun φ ↦ g u * (-angularDerivConjugateKernel r (u - φ)))
      (a := φ₁) (b := φ₂)
      (fun φ _ ↦ by
        have hsub : HasDerivAt (fun s : ℝ ↦ u - s) (-1) φ := (hasDerivAt_id φ).const_sub u
        have hd := (hasDerivAt_conjugatePoissonKernel_angle hr (u - φ)).comp φ hsub
        simpa [mul_neg] using hd.const_mul (g u))
      ((continuous_const.mul
        (hcont_dk.comp (continuous_const.sub continuous_id)).neg).intervalIntegrable _ _)
    exact h1.symm
  have hint_f2 : IntervalIntegrable
      (fun u ↦ g u * conjugatePoissonKernel r (u - φ₂)) volume (-Real.pi) Real.pi :=
    (hcont_g.mul (hcont_k.comp (continuous_sub_right φ₂))).intervalIntegrable _ _
  have hint_f1 : IntervalIntegrable
      (fun u ↦ g u * conjugatePoissonKernel r (u - φ₁)) volume (-Real.pi) Real.pi :=
    (hcont_g.mul (hcont_k.comp (continuous_sub_right φ₁))).intervalIntegrable _ _
  have hsub_int :
      (∫ u in (-Real.pi)..Real.pi,
        (g u * conjugatePoissonKernel r (u - φ₂) - g u * conjugatePoissonKernel r (u - φ₁))) =
      (∫ u in (-Real.pi)..Real.pi, g u * conjugatePoissonKernel r (u - φ₂)) -
        (∫ u in (-Real.pi)..Real.pi, g u * conjugatePoissonKernel r (u - φ₁)) :=
    intervalIntegral.integral_sub hint_f2 hint_f1
  rw [← hsub_int, intervalIntegral.integral_congr hftc]
  have hcont_prod : Continuous
      (Function.uncurry fun u φ ↦ g u * (-angularDerivConjugateKernel r (u - φ))) :=
    (hcont_g.comp continuous_fst).mul (hcont_dk.comp (continuous_fst.sub continuous_snd)).neg
  have hint_prod : Integrable
      (Function.uncurry fun u φ ↦ g u * (-angularDerivConjugateKernel r (u - φ)))
      ((volume.restrict (uIoc (-Real.pi) Real.pi)).prod (volume.restrict (uIoc φ₁ φ₂))) := by
    have hint_icc := hcont_prod.continuousOn.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_uIcc) (K := Icc (-Real.pi) Real.pi ×ˢ uIcc φ₁ φ₂)
    rw [Measure.prod_restrict]
    refine hint_icc.mono_set ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  rw [intervalIntegral_swap hint_prod]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  have hzero : (∫ u in (-Real.pi)..Real.pi, angularDerivConjugateKernel r (u - φ)) = 0 := by
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ conjugatePoissonKernel r (u - φ))
      (f' := fun u ↦ angularDerivConjugateKernel r (u - φ))
      (a := -Real.pi) (b := Real.pi)
      (fun u _ ↦ by
        have hd := (hasDerivAt_conjugatePoissonKernel_angle hr (u - φ)).comp u
          ((hasDerivAt_id u).sub_const φ)
        simpa [Function.comp_def] using hd)
      ((hcont_dk.comp (continuous_sub_right φ)).intervalIntegrable _ _)
    rw [hftc2]
    have hper_eq : conjugatePoissonKernel r (Real.pi - φ) =
        conjugatePoissonKernel r (-Real.pi - φ) := by
      have hshift : Real.pi - φ = (-Real.pi - φ) + 2 * Real.pi := by ring
      rw [hshift, conjugatePoissonKernel_periodic r (-Real.pi - φ)]
    linarith
  have hsub_u : (∫ u in (-Real.pi)..Real.pi, g u * (-angularDerivConjugateKernel r (u - φ))) =
      ∫ u in (-Real.pi)..Real.pi, -(g u - g φ) * angularDerivConjugateKernel r (u - φ) := by
    have hint_a : IntervalIntegrable
        (fun u ↦ g u * (-angularDerivConjugateKernel r (u - φ))) volume (-Real.pi) Real.pi :=
      (hcont_g.mul (hcont_dk.comp (continuous_sub_right φ)).neg).intervalIntegrable _ _
    have hint_b : IntervalIntegrable
        (fun u ↦ g φ * angularDerivConjugateKernel r (u - φ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hcont_dk.comp (continuous_sub_right φ))).intervalIntegrable _ _
    have hdiff := intervalIntegral.integral_add hint_a hint_b
    rw [intervalIntegral.integral_const_mul, hzero, mul_zero, add_zero] at hdiff
    rw [← hdiff]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [hsub_u]
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun u ↦ -(g u - g φ) * angularDerivConjugateKernel r (u - φ)) φ
    (a := -Real.pi) (b := Real.pi)
  have hper2 : Function.Periodic
      (fun u ↦ -(g u - g φ) * angularDerivConjugateKernel r (u - φ)) (2 * Real.pi) := by
    intro u; dsimp only
    have hshift : (u + 2 * Real.pi) - φ = (u - φ) + 2 * Real.pi := by ring
    rw [hshift, hper_g u, angularDerivConjugateKernel_periodic r (u - φ)]
  have hper2_int := hper2.intervalIntegral_add_eq (-Real.pi + φ) (-Real.pi)
  have h1 : (-Real.pi + φ) + 2 * Real.pi = Real.pi + φ := by ring
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h1, h2] at hper2_int
  have hsub2 : (∫ x in (-Real.pi)..Real.pi,
        -(g (x + φ) - g φ) * angularDerivConjugateKernel r (x + φ - φ)) =
      ∫ x in (-Real.pi)..Real.pi, -(g (x + φ) - g φ) * angularDerivConjugateKernel r x :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [add_sub_cancel_right]
  rw [← hsub2, hcomp, hper2_int]

private theorem abs_angular_integrand_bound {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {g : ℝ → ℝ} (hg : IsPeriodicHolder α g) {r : ℝ} (hr : 1 < r) (φ : ℝ) :
    |∫ τ in (-Real.pi)..Real.pi, -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ| ≤
      4 * (1 + (Real.pi / 2) ^ 2 / (1 - (α : ℝ))) * r ^ 2 *
        periodicHolderSeminorm α g * (r - 1) ^ ((α : ℝ) - 1) := by
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  have hpoint : ∀ τ : ℝ,
      |-(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ| ≤
        2 * r ^ 2 * M * (|τ| ^ (α : ℝ) / (r ^ 2 + 1 - 2 * r * Real.cos τ)) := by
    intro τ
    rw [abs_mul, abs_neg]
    have hg_bd : |g (τ + φ) - g φ| ≤ M * |τ| ^ (α : ℝ) := by
      simpa [M] using abs_sub_le_periodicHolderSeminorm hg (τ + φ) φ
    have hk_bd := abs_angularDerivConjugateKernel_le hr τ
    calc |g (τ + φ) - g φ| * |angularDerivConjugateKernel r τ|
        ≤ (M * |τ| ^ (α : ℝ)) * ((2 * r ^ 2) / (r ^ 2 + 1 - 2 * r * Real.cos τ)) := by gcongr
      _ = 2 * r ^ 2 * M * (|τ| ^ (α : ℝ) / (r ^ 2 + 1 - 2 * r * Real.cos τ)) := by ring
  have hcont_major : Continuous fun τ : ℝ ↦
      |τ| ^ (α : ℝ) / (r ^ 2 + 1 - 2 * r * Real.cos τ) := by
    refine (continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le).div ?_ fun τ ↦
      (poisson_denom_pos (by linarith) (by linarith) τ).ne'
    exact continuous_const.sub (continuous_const.mul Real.continuous_cos)
  have hcont_orig : Continuous fun τ : ℝ ↦
      -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ := by
    refine (((isPeriodicHolder_continuous hα0 hg).comp (continuous_add_const φ)).sub
      continuous_const).neg.mul ?_
    refine ((continuous_const.mul ((Real.continuous_cos.mul continuous_const).sub
      continuous_const)).div ?_ fun τ ↦
      pow_ne_zero 2 (poisson_denom_pos (by linarith) (by linarith) τ).ne')
    exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2
  have hint_step1 :
      |∫ τ in (-Real.pi)..Real.pi, -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ| ≤
        2 * r ^ 2 * M *
          ∫ τ in (-Real.pi)..Real.pi, |τ| ^ (α : ℝ) / (r ^ 2 + 1 - 2 * r * Real.cos τ) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (a := -Real.pi) (b := Real.pi)
      (f := fun τ ↦ -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ)
      (by linarith [Real.pi_pos])
    have h2 : (∫ τ in (-Real.pi)..Real.pi,
          |-(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ|) ≤
        ∫ τ in (-Real.pi)..Real.pi,
          2 * r ^ 2 * M * (|τ| ^ (α : ℝ) / (r ^ 2 + 1 - 2 * r * Real.cos τ)) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont_orig.abs.intervalIntegrable _ _)
        ((continuous_const.mul hcont_major).intervalIntegrable _ _)
        fun τ _ ↦ hpoint τ
    rw [intervalIntegral.integral_const_mul] at h2; exact h1.trans h2
  have htot := integral_rpow_div_denom_pow_le hr hα0 (q := 1) le_rfl (by norm_num; linarith)
  have hexp_eq : (α : ℝ) + 1 - 2 * ((1 : ℕ) : ℝ) = (α : ℝ) - 1 := by norm_num; ring
  have hexp_gap : 2 * ((1 : ℕ) : ℝ) - 1 - (α : ℝ) = 1 - (α : ℝ) := by norm_num
  simp only [pow_one, Nat.mul_one, hexp_eq, hexp_gap] at htot
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 2 * r ^ 2 * M)
  calc |∫ τ in (-Real.pi)..Real.pi, -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ|
      ≤ 2 * r ^ 2 * M *
          (2 * (1 + (Real.pi / 2) ^ 2 / (1 - (α : ℝ))) * (r - 1) ^ ((α : ℝ) - 1)) :=
        hint_step1.trans hmul
    _ = 4 * (1 + (Real.pi / 2) ^ 2 / (1 - (α : ℝ))) * r ^ 2 * M * (r - 1) ^ ((α : ℝ) - 1) := by
        ring

/-- **Lemma 4.2** (`lemma4`, lines 548–573 of `holder1906.tex`): angular Lipschitz estimate
`|ω(x₁) - ω(x₂)| ≤ C r^2 [g]_{0,α} (r - 1)^{α - 1} ‖x₁ - x₂‖` for `‖x₁‖ = ‖x₂‖ = r > 1`. -/
theorem conjugateConv_angular_lip {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g → ∀ {r : ℝ}, 1 < r →
      ∀ {x₁ x₂ : ℂ}, ‖x₁‖ = r → ‖x₂‖ = r →
      |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g x₂| ≤
        C * r ^ 2 * periodicHolderSeminorm α g * (r - 1) ^ ((α : ℝ) - 1) * ‖x₁ - x₂‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : -Real.pi ≤ Real.pi := by linarith
  have h1α : 0 < 1 - (α : ℝ) := by linarith
  set C₂ : ℝ := 4 * (1 + (Real.pi / 2) ^ 2 / (1 - (α : ℝ)))
  refine ⟨C₂ * (Real.pi / 2), by positivity, fun {g} hg {r} hr {x₁ x₂} hx₁ hx₂ ↦ ?_⟩
  have ⟨hper_g, _⟩ := isPeriodicHolder_iff.mp hg
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  have hr_pos : 0 < r := by linarith
  obtain ⟨φ₁, φ₂, hx₁_eq, hx₂_eq, _, hchord⟩ := exists_angle_eq_of_norm_eq hr_pos hx₁ hx₂
  conv_lhs =>
    rw [hx₁_eq, hx₂_eq, exteriorConjugateConvComplex_polar hper_g hr_pos φ₁,
      exteriorConjugateConvComplex_polar hper_g hr_pos φ₂,
      abs_sub_comm, exteriorConjugateConv_sub_eq_angular_integral hα0 hg hr φ₁ φ₂]
  have hint_uIoc : IntegrableOn
      (fun φ ↦ |∫ τ in (-Real.pi)..Real.pi,
        -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ|) (uIoc φ₁ φ₂) volume := by
    have h1 := (integrable_angular_prod hα0 hg hr φ₁ φ₂).integral_prod_left.norm
    simp only [uIoc_of_le hpi2, intervalIntegral.integral_of_le hpi2, Function.uncurry] at h1 ⊢
    exact h1
  have hint_lhs : IntervalIntegrable
      (fun φ ↦ |∫ τ in (-Real.pi)..Real.pi,
        -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ|) volume φ₁ φ₂ :=
    ⟨hint_uIoc.mono_set Ioc_subset_uIoc, hint_uIoc.mono_set Ioc_subset_uIoc'⟩
  set B : ℝ := C₂ * r ^ 2 * M * (r - 1) ^ ((α : ℝ) - 1)
  have hB : 0 ≤ B := by positivity
  have hmono : |∫ φ in φ₁..φ₂,
        ∫ τ in (-Real.pi)..Real.pi, -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ| ≤
      B * |φ₂ - φ₁| := by
    rcases le_total φ₁ φ₂ with hle | hge
    · calc |∫ φ in φ₁..φ₂,
              ∫ τ in (-Real.pi)..Real.pi, -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ|
          ≤ ∫ φ in φ₁..φ₂,
              |∫ τ in (-Real.pi)..Real.pi,
                -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ| :=
            intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in φ₁..φ₂, B :=
            intervalIntegral.integral_mono_on hle hint_lhs (intervalIntegrable_const (μ := volume))
              fun φ _ ↦ abs_angular_integrand_bound hα0 hα1 hg hr φ
        _ = B * (φ₂ - φ₁) := by simp [mul_comm]
        _ = B * |φ₂ - φ₁| := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ φ in φ₂..φ₁,
              ∫ τ in (-Real.pi)..Real.pi, -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ|
          ≤ ∫ φ in φ₂..φ₁,
              |∫ τ in (-Real.pi)..Real.pi,
                -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ| :=
            intervalIntegral.abs_integral_le_integral_abs hge
        _ ≤ ∫ _ in φ₂..φ₁, B :=
            intervalIntegral.integral_mono_on hge hint_lhs.symm
              (intervalIntegrable_const (μ := volume))
              fun φ _ ↦ abs_angular_integrand_bound hα0 hα1 hg hr φ
        _ = B * (φ₁ - φ₂) := by simp [mul_comm]
        _ = B * |φ₂ - φ₁| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
  have hangle_le : |φ₂ - φ₁| ≤ (Real.pi / 2) * ‖x₁ - x₂‖ := by
    have hdiv : ‖x₁ - x₂‖ / r ≤ ‖x₁ - x₂‖ := div_le_self (norm_nonneg _) hr.le
    exact hchord.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
  calc |∫ φ in φ₁..φ₂,
          ∫ τ in (-Real.pi)..Real.pi, -(g (τ + φ) - g φ) * angularDerivConjugateKernel r τ|
      ≤ B * |φ₂ - φ₁| := hmono
    _ ≤ B * ((Real.pi / 2) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hangle_le hB
    _ = C₂ * (Real.pi / 2) * r ^ 2 * M * (r - 1) ^ ((α : ℝ) - 1) * ‖x₁ - x₂‖ := by
        simp only [B]; ring

/-! ### Proposition 4.1: Annulus Hölder Seminorm Bound -/

private theorem conjugateConvComplex_holder_pair {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {C₃ C₄ : ℝ} (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hrad : ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g → ∀ (φ : ℝ) {r₁ r₂ : ℝ},
      1 < r₂ → r₂ < r₁ →
      |exteriorConjugateConv g r₁ φ - exteriorConjugateConv g r₂ φ| ≤
        C₃ * r₁ * periodicHolderSeminorm α g * |r₁ - r₂| ^ (α : ℝ))
    (hang : ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g → ∀ {r : ℝ}, 1 < r →
      ∀ {x₁ x₂ : ℂ}, ‖x₁‖ = r → ‖x₂‖ = r →
      |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g x₂| ≤
        C₄ * r ^ 2 * periodicHolderSeminorm α g * (r - 1) ^ ((α : ℝ) - 1) * ‖x₁ - x₂‖)
    {g : ℝ → ℝ} (hg : IsPeriodicHolder α g) {x₁ x₂ : ℂ}
    (hr₂ : 1 < ‖x₂‖) (hr₁₂ : ‖x₂‖ ≤ ‖x₁‖) (hr₁ : ‖x₁‖ ≤ 2) :
    |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g x₂| ≤
      (10 * C₃ + 75 * C₄) * periodicHolderSeminorm α g * ‖x₁ - x₂‖ ^ (α : ℝ) := by
  have ⟨hper_g, _⟩ := isPeriodicHolder_iff.mp hg
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  set r₁ : ℝ := ‖x₁‖
  set r₂ : ℝ := ‖x₂‖
  set φ₁ : ℝ := Complex.arg x₁
  set φ₂ : ℝ := Complex.arg x₂
  set ρ : ℝ := ‖x₁ - x₂‖
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hx₁_polar : x₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) := by
    have h := Complex.norm_mul_exp_arg_mul_I x₁
    rw [mul_comm (φ₁ : ℂ) Complex.I] at h; exact h.symm
  have hx₂_polar : x₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) := by
    have h := Complex.norm_mul_exp_arg_mul_I x₂
    rw [mul_comm (φ₂ : ℂ) Complex.I] at h; exact h.symm
  have hr_diff : |r₁ - r₂| ≤ ρ := abs_norm_sub_norm_le x₁ x₂
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with hρ0 | hρ_pos
  · have heq : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp hρ0.symm)
    rw [heq, sub_self, abs_zero]; positivity
  by_cases hcase : ρ ≤ r₁ - 1
  · set y : ℂ := (r₁ : ℂ) * Complex.exp (Complex.I * φ₂)
    have hy_norm : ‖y‖ = r₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hy_x₂ : ‖y - x₂‖ = |r₁ - r₂| := by
      have hsub : y - x₂ = ((r₁ - r₂ : ℝ) : ℂ) * Complex.exp (Complex.I * φ₂) := by
        rw [hx₂_polar]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hx₁_y : ‖x₁ - y‖ ≤ 2 * ρ := by
      calc ‖x₁ - y‖ = ‖(x₁ - x₂) + (x₂ - y)‖ := by congr 1; abel
        _ ≤ ‖x₁ - x₂‖ + ‖x₂ - y‖ := norm_add_le _ _
        _ = ρ + ‖y - x₂‖ := by rw [norm_sub_rev x₂ y]
        _ = ρ + |r₁ - r₂| := by rw [hy_x₂]
        _ ≤ ρ + ρ := by linarith
        _ = 2 * ρ := by ring
    have hang_term : |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g y| ≤
        8 * C₄ * M * ρ ^ (α : ℝ) := by
      have h1 := hang hg (by linarith : 1 < r₁) (rfl : ‖x₁‖ = r₁) hy_norm
      have hr1_sq : r₁ ^ 2 ≤ 4 := by nlinarith
      have hpow_nn : 0 ≤ (r₁ - 1) ^ ((α : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
      have hrpow_mono : (r₁ - 1) ^ ((α : ℝ) - 1) ≤ ρ ^ ((α : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hρ_pos hcase (by linarith)
      have hρ_split : ρ ^ ((α : ℝ) - 1) * ρ = ρ ^ (α : ℝ) := by
        have h1' : ρ ^ (α : ℝ) = ρ ^ (((α : ℝ) - 1) + 1) := by ring_nf
        rw [h1', Real.rpow_add_one hρ_pos.ne']
      calc |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g y|
          ≤ C₄ * r₁ ^ 2 * M * (r₁ - 1) ^ ((α : ℝ) - 1) * ‖x₁ - y‖ := h1
        _ ≤ C₄ * 4 * M * ρ ^ ((α : ℝ) - 1) * (2 * ρ) := by gcongr
        _ = 8 * C₄ * M * (ρ ^ ((α : ℝ) - 1) * ρ) := by ring
        _ = 8 * C₄ * M * ρ ^ (α : ℝ) := by rw [hρ_split]
    have hrad_term : |exteriorConjugateConvComplex g y - exteriorConjugateConvComplex g x₂| ≤
        2 * C₃ * M * ρ ^ (α : ℝ) := by
      rw [exteriorConjugateConvComplex_polar hper_g hr₁_pos φ₂,
        hx₂_polar, exteriorConjugateConvComplex_polar hper_g hr₂_pos φ₂]
      rcases eq_or_lt_of_le hr₁₂ with heq | hlt
      · rw [heq, sub_self, abs_zero]; positivity
      · have h1 := hrad hg φ₂ hr₂ hlt
        have hrpow_le : |r₁ - r₂| ^ (α : ℝ) ≤ ρ ^ (α : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) hr_diff hα0.le
        calc |exteriorConjugateConv g r₁ φ₂ - exteriorConjugateConv g r₂ φ₂|
            ≤ C₃ * r₁ * M * |r₁ - r₂| ^ (α : ℝ) := h1
          _ ≤ C₃ * 2 * M * ρ ^ (α : ℝ) := by gcongr
          _ = 2 * C₃ * M * ρ ^ (α : ℝ) := by ring
    have htri : |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g x₂| ≤
        |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g y| +
          |exteriorConjugateConvComplex g y - exteriorConjugateConvComplex g x₂| :=
      abs_sub_le _ _ _
    have hconst : 2 * C₃ + 8 * C₄ ≤ 10 * C₃ + 75 * C₄ := by linarith
    calc |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g x₂|
        ≤ (2 * C₃ + 8 * C₄) * M * ρ ^ (α : ℝ) := by linarith
      _ ≤ (10 * C₃ + 75 * C₄) * M * ρ ^ (α : ℝ) := by gcongr
  · push Not at hcase
    set r : ℝ := 1 + ρ
    have hr_gt1 : 1 < r := by linarith
    have hr_pos : 0 < r := by linarith
    have hρ_le4 : ρ ≤ 4 := by
      calc ‖x₁ - x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := norm_sub_le _ _
        _ ≤ 2 + 2 := by linarith
        _ = 4 := by norm_num
    have hr_le5 : r ≤ 5 := by linarith
    have hr_gt_r₁ : r₁ < r := by linarith
    have hr_gt_r₂ : r₂ < r := by linarith
    have hr_sub_r₁ : |r - r₁| ≤ ρ := by rw [abs_of_pos (sub_pos.mpr hr_gt_r₁)]; linarith
    have hr_sub_r₂ : |r - r₂| ≤ ρ := by rw [abs_of_pos (sub_pos.mpr hr_gt_r₂)]; linarith
    set z₁ : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ₁)
    set z₂ : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ₂)
    have hz₁_norm : ‖z₁‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hz₂_norm : ‖z₂‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hz₁_x₁ : ‖z₁ - x₁‖ = |r - r₁| := by
      have hsub : z₁ - x₁ = ((r - r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * φ₁) := by
        rw [hx₁_polar]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hz₂_x₂ : ‖x₂ - z₂‖ = |r - r₂| := by
      have hsub : x₂ - z₂ = ((r₂ - r : ℝ) : ℂ) * Complex.exp (Complex.I * φ₂) := by
        rw [hx₂_polar]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one, abs_sub_comm]
    have hz₁_z₂ : ‖z₁ - z₂‖ ≤ 3 * ρ := by
      have htri2 : ‖z₁ - z₂‖ ≤ ‖z₁ - x₁‖ + ‖x₁ - x₂‖ + ‖x₂ - z₂‖ := by
        calc ‖z₁ - z₂‖ = ‖(z₁ - x₁) + ((x₁ - x₂) + (x₂ - z₂))‖ := by congr 1; abel
          _ ≤ ‖z₁ - x₁‖ + ‖(x₁ - x₂) + (x₂ - z₂)‖ := norm_add_le _ _
          _ ≤ ‖z₁ - x₁‖ + (‖x₁ - x₂‖ + ‖x₂ - z₂‖) := by gcongr; exact norm_add_le _ _
          _ = _ := by ring
      rw [hz₁_x₁, hz₂_x₂] at htri2
      linarith
    have hrad1 : |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g z₁| ≤
        5 * C₃ * M * ρ ^ (α : ℝ) := by
      rw [abs_sub_comm, exteriorConjugateConvComplex_polar hper_g hr_pos φ₁,
        hx₁_polar, exteriorConjugateConvComplex_polar hper_g hr₁_pos φ₁]
      have h1 := hrad hg φ₁ (by linarith : 1 < r₁) hr_gt_r₁
      have hrpow_le : |r - r₁| ^ (α : ℝ) ≤ ρ ^ (α : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hr_sub_r₁ hα0.le
      calc |exteriorConjugateConv g r φ₁ - exteriorConjugateConv g r₁ φ₁|
          ≤ C₃ * r * M * |r - r₁| ^ (α : ℝ) := h1
        _ ≤ C₃ * 5 * M * ρ ^ (α : ℝ) := by gcongr
        _ = 5 * C₃ * M * ρ ^ (α : ℝ) := by ring
    have hrad2 : |exteriorConjugateConvComplex g z₂ - exteriorConjugateConvComplex g x₂| ≤
        5 * C₃ * M * ρ ^ (α : ℝ) := by
      rw [exteriorConjugateConvComplex_polar hper_g hr_pos φ₂,
        hx₂_polar, exteriorConjugateConvComplex_polar hper_g hr₂_pos φ₂]
      have h1 := hrad hg φ₂ hr₂ hr_gt_r₂
      have hrpow_le : |r - r₂| ^ (α : ℝ) ≤ ρ ^ (α : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hr_sub_r₂ hα0.le
      calc |exteriorConjugateConv g r φ₂ - exteriorConjugateConv g r₂ φ₂|
          ≤ C₃ * r * M * |r - r₂| ^ (α : ℝ) := h1
        _ ≤ C₃ * 5 * M * ρ ^ (α : ℝ) := by gcongr
        _ = 5 * C₃ * M * ρ ^ (α : ℝ) := by ring
    have hang_mid : |exteriorConjugateConvComplex g z₁ - exteriorConjugateConvComplex g z₂| ≤
        75 * C₄ * M * ρ ^ (α : ℝ) := by
      have h1 := hang hg hr_gt1 hz₁_norm hz₂_norm
      have hr_sq : r ^ 2 ≤ 25 := by nlinarith
      have hr_sub_eq : r - 1 = ρ := by ring
      have hρ_split : ρ ^ ((α : ℝ) - 1) * ρ = ρ ^ (α : ℝ) := by
        have h1' : ρ ^ (α : ℝ) = ρ ^ (((α : ℝ) - 1) + 1) := by ring_nf
        rw [h1', Real.rpow_add_one hρ_pos.ne']
      calc |exteriorConjugateConvComplex g z₁ - exteriorConjugateConvComplex g z₂|
          ≤ C₄ * r ^ 2 * M * (r - 1) ^ ((α : ℝ) - 1) * ‖z₁ - z₂‖ := h1
        _ = C₄ * r ^ 2 * M * ρ ^ ((α : ℝ) - 1) * ‖z₁ - z₂‖ := by rw [hr_sub_eq]
        _ ≤ C₄ * 25 * M * ρ ^ ((α : ℝ) - 1) * (3 * ρ) := by gcongr
        _ = 75 * C₄ * M * (ρ ^ ((α : ℝ) - 1) * ρ) := by ring
        _ = 75 * C₄ * M * ρ ^ (α : ℝ) := by rw [hρ_split]
    have htri : |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g x₂| ≤
        |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g z₁| +
          |exteriorConjugateConvComplex g z₁ - exteriorConjugateConvComplex g z₂| +
          |exteriorConjugateConvComplex g z₂ - exteriorConjugateConvComplex g x₂| := by
      calc |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g x₂|
          ≤ |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g z₁| +
              |exteriorConjugateConvComplex g z₁ - exteriorConjugateConvComplex g x₂| :=
            abs_sub_le _ _ _
        _ ≤ |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g z₁| +
              (|exteriorConjugateConvComplex g z₁ - exteriorConjugateConvComplex g z₂| +
                |exteriorConjugateConvComplex g z₂ - exteriorConjugateConvComplex g x₂|) := by
            gcongr; exact abs_sub_le _ _ _
        _ = _ := by ring
    linarith

/-- **Proposition 4.1** (`prop5`, lines 575–598 of `holder1906.tex`): annulus `C^{0,α}` seminorm
bound `[ω]_{0,α({1 < ‖x‖ ≤ 2})} ≤ C [g]_{0,α}`. -/
theorem conjugateConv_holder_annulus {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g →
      holderSeminormOn α (exteriorConjugateConvComplex g) {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} ≤
        C * periodicHolderSeminorm α g := by
  obtain ⟨C₃, hC₃, hrad⟩ := conjugateConv_radial_holder hα0 hα1
  obtain ⟨C₄, hC₄, hang⟩ := conjugateConv_angular_lip hα0 hα1
  refine ⟨10 * C₃ + 75 * C₄, by positivity, fun {g} hg ↦ ?_⟩
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  have hC_pos : 0 ≤ (10 * C₃ + 75 * C₄) * M := by positivity
  refine holderSeminormOn_le_of_holderOnWith hC_pos ?_
  intro x₁ hx₁ x₂ hx₂
  rw [edist_dist, edist_dist]
  have hpair : dist (exteriorConjugateConvComplex g x₁) (exteriorConjugateConvComplex g x₂) ≤
      (10 * C₃ + 75 * C₄) * M * dist x₁ x₂ ^ (α : ℝ) := by
    rw [Real.dist_eq, Complex.dist_eq]
    rcases le_total ‖x₂‖ ‖x₁‖ with hle | hge
    · exact conjugateConvComplex_holder_pair hα0 hα1 hC₃ hC₄ hrad hang hg hx₂.1 hle hx₁.2
    · rw [abs_sub_comm, norm_sub_rev]
      exact conjugateConvComplex_holder_pair hα0 hα1 hC₃ hC₄ hrad hang hg hx₁.1 hge hx₂.2
  have hrpow : ENNReal.ofReal (dist x₁ x₂) ^ (α : ℝ) =
      ENNReal.ofReal (dist x₁ x₂ ^ (α : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α)
  rw [hrpow, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC_pos,
    ← ENNReal.ofReal_mul hC_pos]
  exact ENNReal.ofReal_le_ofReal hpair

/-! ### Proposition 4.2: Annulus Supremum Bound -/

private theorem abs_exteriorConjugateConv_le_of_one_lt {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    {g : ℝ → ℝ} (hg : IsPeriodicHolder α g) {r : ℝ} (hr : 1 < r) (φ : ℝ) :
    |exteriorConjugateConv g r φ| ≤
      (Real.pi ^ 2 / 4) * (2 * Real.pi ^ (α : ℝ) / (α : ℝ)) * periodicHolderSeminorm α g := by
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [exteriorConjugateConv_eq_sub_center hα0 hg hr φ]
  have hpt : ∀ τ ∈ Icc (-Real.pi) Real.pi,
      |(g (τ + φ) - g φ) * conjugatePoissonKernel r τ| ≤
        (Real.pi ^ 2 / 4) * M * |τ| ^ ((α : ℝ) - 1) := by
    intro τ hτ
    rcases eq_or_ne τ 0 with rfl | hτ0
    · simp only [zero_add, sub_self, zero_mul, abs_zero]; positivity
    · have habs_pos : 0 < |τ| := abs_pos.mpr hτ0
      have hr_pos : 0 < r := by linarith
      rw [abs_mul, conjugatePoissonKernel_def, abs_div, abs_mul, abs_of_pos hr_pos]
      have hg_bd : |g (τ + φ) - g φ| ≤ M * |τ| ^ (α : ℝ) := by
        simpa [M] using abs_sub_le_periodicHolderSeminorm hg (τ + φ) φ
      have hsin_bd : |Real.sin τ| ≤ |τ| := Real.abs_sin_le_abs
      have hden_pos : 0 < r ^ 2 + 1 - 2 * r * Real.cos τ :=
        poisson_denom_pos (by linarith) (by linarith) τ
      have hden_bd : (4 * r / Real.pi ^ 2) * |τ| ^ 2 ≤ |r ^ 2 + 1 - 2 * r * Real.cos τ| := by
        rw [abs_of_pos hden_pos, sq_abs]
        exact poisson_denom_ge_angle_sq (r := r) (by linarith) (abs_le.mpr hτ)
      have hpow_alg : |τ| ^ (α : ℝ) * |τ| / |τ| ^ 2 = |τ| ^ ((α : ℝ) - 1) := by
        have h1 : |τ| ^ ((α : ℝ) - 1) = |τ| ^ (α : ℝ) / |τ| := by
          rw [Real.rpow_sub habs_pos, Real.rpow_one]
        rw [h1, sq]; field_simp
      calc |g (τ + φ) - g φ| * (r * |Real.sin τ| / |r ^ 2 + 1 - 2 * r * Real.cos τ|)
          ≤ (M * |τ| ^ (α : ℝ)) * (r * |τ| / ((4 * r / Real.pi ^ 2) * |τ| ^ 2)) := by gcongr
        _ = (Real.pi ^ 2 / 4) * M * (|τ| ^ (α : ℝ) * |τ| / |τ| ^ 2) := by field_simp
        _ = (Real.pi ^ 2 / 4) * M * |τ| ^ ((α : ℝ) - 1) := by rw [hpow_alg]
  have hcont_orig : Continuous fun τ : ℝ ↦ (g (τ + φ) - g φ) * conjugatePoissonKernel r τ :=
    (((isPeriodicHolder_continuous hα0 hg).comp (continuous_add_const φ)).sub
      continuous_const).mul (conjugatePoissonKernel_continuous hr)
  have hint_rpow_pos : IntervalIntegrable (fun τ : ℝ ↦ τ ^ ((α : ℝ) - 1)) volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_rpow_abs_pos : IntervalIntegrable (fun τ : ℝ ↦ |τ| ^ ((α : ℝ) - 1)) volume 0 Real.pi :=
    hint_rpow_pos.congr fun τ hτ ↦ by
      rw [uIoc_of_le hpi.le] at hτ; rw [abs_of_pos hτ.1]
  have hint_rpow_abs_neg : IntervalIntegrable (fun τ : ℝ ↦ |τ| ^ ((α : ℝ) - 1)) volume
      (-Real.pi) 0 := by
    have hcomp := (IntervalIntegrable.iff_comp_neg (f := fun τ : ℝ ↦ |τ| ^ ((α : ℝ) - 1))
      (a := -Real.pi) (b := 0)).mpr (by simpa [abs_neg] using hint_rpow_abs_pos.symm)
    simpa [abs_neg] using hcomp
  have hint_rpow_abs : IntervalIntegrable (fun τ : ℝ ↦ |τ| ^ ((α : ℝ) - 1)) volume
      (-Real.pi) Real.pi :=
    hint_rpow_abs_neg.trans hint_rpow_abs_pos
  have hint_eval : (∫ τ in (-Real.pi)..Real.pi, |τ| ^ ((α : ℝ) - 1)) =
      2 * Real.pi ^ (α : ℝ) / (α : ℝ) := by
    have hsplit :=
      intervalIntegral.integral_add_adjacent_intervals hint_rpow_abs_neg hint_rpow_abs_pos
    have hpos_eq : (∫ τ in (0 : ℝ)..Real.pi, |τ| ^ ((α : ℝ) - 1)) =
        Real.pi ^ (α : ℝ) / (α : ℝ) := by
      have hcongr : (∫ τ in (0 : ℝ)..Real.pi, |τ| ^ ((α : ℝ) - 1)) =
          ∫ τ in (0 : ℝ)..Real.pi, τ ^ ((α : ℝ) - 1) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le hpi.le] at hτ; rw [abs_of_nonneg hτ.1]
      rw [hcongr, integral_rpow_sub_one_Icc hα0 hpi.le]
    have hneg_eq : (∫ τ in (-Real.pi)..(0 : ℝ), |τ| ^ ((α : ℝ) - 1)) =
        Real.pi ^ (α : ℝ) / (α : ℝ) := by
      have hcomp := intervalIntegral.integral_comp_neg (fun τ : ℝ ↦ |τ| ^ ((α : ℝ) - 1))
        (a := 0) (b := Real.pi)
      have hsymm : (∫ τ in (-Real.pi)..(0 : ℝ), |τ| ^ ((α : ℝ) - 1)) =
          ∫ τ in (0 : ℝ)..Real.pi, |τ| ^ ((α : ℝ) - 1) := by
        simpa [abs_neg] using hcomp.symm
      rw [hsymm, hpos_eq]
    rw [← hsplit, hneg_eq, hpos_eq]; ring
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (a := -Real.pi) (b := Real.pi)
    (f := fun τ ↦ (g (τ + φ) - g φ) * conjugatePoissonKernel r τ) (by linarith)
  have h2 : (∫ τ in (-Real.pi)..Real.pi, |(g (τ + φ) - g φ) * conjugatePoissonKernel r τ|) ≤
      ∫ τ in (-Real.pi)..Real.pi, (Real.pi ^ 2 / 4) * M * |τ| ^ ((α : ℝ) - 1) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hcont_orig.abs.intervalIntegrable _ _) (hint_rpow_abs.const_mul _) hpt
  rw [intervalIntegral.integral_const_mul, hint_eval] at h2
  calc |∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * conjugatePoissonKernel r τ|
      ≤ (Real.pi ^ 2 / 4) * M * (2 * Real.pi ^ (α : ℝ) / (α : ℝ)) := h1.trans h2
    _ = (Real.pi ^ 2 / 4) * (2 * Real.pi ^ (α : ℝ) / (α : ℝ)) * M := by ring

/-- **Proposition 4.2** (`prop6`, lines 600–608 of `holder1906.tex`): supremum bound
`‖ω‖_{∞({1 < ‖x‖ ≤ 2})} ≤ C [g]_{0,α}`. -/
theorem conjugateConv_sup_annulus {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g →
      supNormOn (exteriorConjugateConvComplex g) {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} ≤
        C * periodicHolderSeminorm α g := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨Real.pi ^ 3 / (2 * (α : ℝ)), by positivity, fun {g} hg ↦ ?_⟩
  have hne : ({x : ℂ | 1 < ‖x‖ ∧ ‖x‖ ≤ 2}).Nonempty := ⟨(3 / 2 : ℂ), by norm_num⟩
  refine supNormOn_le hne fun x hx ↦ ?_
  rw [Real.norm_eq_abs, exteriorConjugateConvComplex_def]
  have hb := abs_exteriorConjugateConv_le_of_one_lt hα0 hg hx.1 (Complex.arg x)
  have hM : 0 ≤ periodicHolderSeminorm α g := periodicHolderSeminorm_nonneg α g
  have hpi_pow : Real.pi ^ (α : ℝ) ≤ Real.pi := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) hα1.le
  calc |exteriorConjugateConv g ‖x‖ (Complex.arg x)|
      ≤ (Real.pi ^ 2 / 4) * (2 * Real.pi ^ (α : ℝ) / (α : ℝ)) * periodicHolderSeminorm α g := hb
    _ ≤ (Real.pi ^ 2 / 4) * (2 * Real.pi / (α : ℝ)) * periodicHolderSeminorm α g := by gcongr
    _ = (Real.pi ^ 3 / (2 * (α : ℝ))) * periodicHolderSeminorm α g := by ring

end Papers.arxiv_1906_09110
