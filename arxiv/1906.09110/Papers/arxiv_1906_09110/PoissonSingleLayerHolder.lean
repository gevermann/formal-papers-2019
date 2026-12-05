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
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hölder Regularity of the Exterior Poisson Integral on an Annulus

This module formalizes Section 4 (Part 2) of Cañulef-Aguilar and Henao (`arXiv:1906.09110`),
establishing the normalization identity for the exterior Poisson kernel and proving supremum and
`C^{0,α}` Hölder estimates on the exterior annulus `1 < |x| ≤ 2`, together with the product
Hölder seminorm inequality. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_09110.exterior_poisson_kernel_integral`,
  `Papers.arxiv_1906_09110.exterior_poisson_kernel_integral_of_lt_one`,
  `Papers.arxiv_1906_09110.exterior_poisson_kernel_integral_of_one_lt`: the Poisson kernel
  normalization identity `(4.3)` for `0 ≤ r` and `r ≠ 1`.
* `Papers.arxiv_1906_09110.exteriorPoisson_sup_bound`: supremum norm bound
  `|u(r e^{iφ})| ≤ ‖g‖_∞` for `r > 1` (Lemma 4.3).
* `Papers.arxiv_1906_09110.exteriorPoisson_angular_holder`: angular `α`-Hölder continuity of
  `u(r e^{iφ})` for `r > 1` (Lemma 4.4).
* `Papers.arxiv_1906_09110.exteriorPoisson_radial_holder`: radial `α`-Hölder continuity of
  `u(r e^{iφ})` for `1 < r₂ < r₁ ≤ 2` (Lemma 4.5).
* `Papers.arxiv_1906_09110.norm_sub_polar_sq_sub_angular_sq_ge`: cosine-law Euclidean distance
  inequality separating radial and angular increments.
* `Papers.arxiv_1906_09110.exteriorPoisson_holder_annulus`: full `C^{0,α}` seminorm bound
  `[u]_{0,α(B(0,2) \ \overline{B(0,1)})} ≤ C [g]_{0,α}` on the exterior annulus (Proposition 4.3).
* `Papers.arxiv_1906_09110.holderSeminormOn_mul_le`: product Hölder seminorm inequality
  `[f * h]_{0,α(S)} ≤ ‖f‖_{∞(S)} [h]_{0,α(S)} + ‖h‖_{∞(S)} [f]_{0,α(S)}`.

## Source correspondence

* Section 4, `(4.3)` (`Poisson`), Lemma 4.3 (`lemma5`), Lemma 4.4 (`lemma6`), Lemma 4.5 (`lemma7`),
  Proposition 4.3 (`prop7`), and the product seminorm inequality in the proof of Proposition 4.4
  (`prop8`).

## Formalization notes

* In Lemma 4.4 (`lemma6`, line 627 of `holder1906.tex`), the conclusion is printed with exponent
  `1` on `|r e^{i\phi_1} - r e^{i\phi_2}|`, whereas lines 631–635 of the proof derive
  `[g]_{0,\alpha} |\phi_1 - \phi_2|^\alpha`, giving the exponent-`α` bound required by
  Proposition 4.3. `exteriorPoisson_angular_lip_false` refutes the literal exponent-`1` display
  for every `0 < α < 1`, and `exteriorPoisson_angular_holder` proves the sharp exponent-`α` bound.
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ### Normalization of the Exterior Poisson Kernel -/

private theorem integral_poissonKernelRadial_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi, poissonKernelRadial r τ = 1 := by
  have hw : (r : ℂ) ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by simp [abs_of_nonneg hr0, hr1]
  have havg := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := (1 : ℝ)) hw
  rw [Real.circleAverage_def] at havg
  have hper : Function.Periodic (fun τ : ℝ ↦ poissonKernel 0 (r : ℂ) (circleMap 0 1 τ))
      (2 * Real.pi) := fun τ ↦ by
    dsimp only; have hmap : circleMap (0 : ℂ) 1 (τ + 2 * Real.pi) = circleMap 0 1 τ := by
      simp [circleMap, add_mul, Complex.exp_add]
    rw [hmap]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [← hshift] at havg
  have hcongr : ∫ τ in (-Real.pi)..Real.pi, poissonKernelRadial r τ =
      ∫ τ in (-Real.pi)..Real.pi, poissonKernel 0 (r : ℂ) (circleMap 0 1 τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      simpa [circleMap, mul_comm Complex.I (τ : ℂ)] using poissonKernelRadial_eq_poissonKernel r 0 τ
  rw [hcongr]; simpa [smul_eq_mul] using havg

/-- Interior case `0 ≤ r < 1` of the Poisson kernel normalization identity `(4.3)`. -/
theorem exterior_poisson_kernel_integral_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((r ^ 2 - 1) / (2 * Real.pi)) *
        ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹ = -1 := by
  have hrad := integral_poissonKernelRadial_of_lt_one hr0 hr1
  have hrew : ((r ^ 2 - 1) / (2 * Real.pi)) *
      ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹ =
      -((2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi, poissonKernelRadial r τ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [poissonKernelRadial_def]; ring
  rw [hrew, hrad]

/-- Exterior case `1 < r` of the Poisson kernel normalization identity `(4.3)`. -/
theorem exterior_poisson_kernel_integral_of_one_lt {r : ℝ} (hr1 : 1 < r) :
    ((r ^ 2 - 1) / (2 * Real.pi)) *
        ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹ = 1 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hrpos.le
  have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hrad := integral_poissonKernelRadial_of_lt_one hinv0 hinv1
  have hrew : ((r ^ 2 - 1) / (2 * Real.pi)) *
      ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹ =
      (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi, poissonKernelRadial r⁻¹ τ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_; rw [poissonKernelRadial_def]
    have hden_ne : r⁻¹ ^ 2 + 1 - 2 * r⁻¹ * Real.cos τ ≠ 0 :=
      (poisson_denom_pos hinv0 hinv1.ne τ).ne'
    have hden_eq : 1 + r ^ 2 - 2 * r * Real.cos τ =
        r ^ 2 * (r⁻¹ ^ 2 + 1 - 2 * r⁻¹ * Real.cos τ) := by field_simp [hrpos.ne']
    rw [hden_eq]; field_simp [hrpos.ne', hden_ne]
  rw [hrew, hrad]

/-- The Poisson kernel normalization identity `(4.3)`:
`((r^2 - 1) / (2π)) ∫_{-π}^{π} (1 + r^2 - 2 r cos τ)⁻¹ dτ = (r - 1) / |r - 1|` for `r ≥ 0`,
`r ≠ 1`. -/
theorem exterior_poisson_kernel_integral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) :
    ((r ^ 2 - 1) / (2 * Real.pi)) *
        ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹ =
      (r - 1) / |r - 1| := by
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · rw [exterior_poisson_kernel_integral_of_lt_one hr0 hlt, abs_of_neg (sub_neg.mpr hlt)]
    field_simp [sub_ne_zero.mpr hr1]
  · rw [exterior_poisson_kernel_integral_of_one_lt hgt, abs_of_pos (sub_pos.mpr hgt),
      div_self (sub_ne_zero.mpr hr1)]

private theorem integral_shifted_poisson_denom_inv (r φ : ℝ) :
    ∫ τ in (-Real.pi)..Real.pi, (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))⁻¹ =
      ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ (r ^ 2 + 1 - 2 * r * Real.cos u)⁻¹) φ (a := -Real.pi) (b := Real.pi)]
  have hper : Function.Periodic (fun u : ℝ ↦ (r ^ 2 + 1 - 2 * r * Real.cos u)⁻¹) (2 * Real.pi) :=
    fun u ↦ by simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
  rw [show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift]; exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf

private theorem exteriorPoissonConv_eq_shift {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (r φ : ℝ) :
    exteriorPoissonConv g r φ =
      ((1 - r ^ 2) / (2 * Real.pi)) *
        ∫ τ in (-Real.pi)..Real.pi, g (τ + φ) / (1 + r ^ 2 - 2 * r * Real.cos τ) := by
  rw [exteriorPoissonConv_def]; congr 1
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ g (u + φ) / (r ^ 2 + 1 - 2 * r * Real.cos u)) φ
    (a := -Real.pi) (b := Real.pi)
  have hper_int : Function.Periodic
      (fun u : ℝ ↦ g (u + φ) / (r ^ 2 + 1 - 2 * r * Real.cos u)) (2 * Real.pi) := fun u ↦ by
    dsimp only; rw [Real.cos_add_two_pi, show u + 2 * Real.pi + φ = (u + φ) + 2 * Real.pi by ring,
      hper (u + φ)]
  have hshift := hper_int.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
  rw [show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  have h1 : ∫ τ in (-Real.pi)..Real.pi,
      g τ / ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ ^ 2 =
      ∫ τ in (-Real.pi)..Real.pi,
        g ((τ - φ) + φ) / (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ)) :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [norm_sub_exp_sq, sub_add_cancel]
  rw [h1, hsub, hshift]; exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf

private theorem exteriorPoissonConv_periodic_angle (g : ℝ → ℝ) (r : ℝ) :
    Function.Periodic (fun φ ↦ exteriorPoissonConv g r φ) (2 * Real.pi) := fun φ ↦ by
  dsimp only; rw [exteriorPoissonConv_def, exteriorPoissonConv_def]; congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have h2pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
    rw [mul_comm]; exact Complex.exp_two_pi_mul_I
  have hexp : Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    push_cast; rw [mul_add, Complex.exp_add, h2pi, mul_one]
  rw [hexp]

private theorem exteriorPoissonConv_centered {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (hcont : Continuous g) {r : ℝ} (hr : 1 < r) (φ : ℝ) :
    exteriorPoissonConv g r φ =
      ((1 - r ^ 2) / (2 * Real.pi)) *
        (∫ τ in (-Real.pi)..Real.pi,
          (g (τ + φ) - g φ) / (1 + r ^ 2 - 2 * r * Real.cos τ)) - g φ := by
  rw [exteriorPoissonConv_eq_shift hper r φ]
  have hden_cont : Continuous (fun τ : ℝ ↦ 1 + r ^ 2 - 2 * r * Real.cos τ) := by fun_prop
  have hden_ne : ∀ τ : ℝ, 1 + r ^ 2 - 2 * r * Real.cos τ ≠ 0 := fun τ ↦ by
    have hp := poisson_denom_pos (zero_le_one.trans hr.le) hr.ne' τ; linarith
  have hint1 : IntervalIntegrable
      (fun τ : ℝ ↦ (g (τ + φ) - g φ) / (1 + r ^ 2 - 2 * r * Real.cos τ))
      volume (-Real.pi) Real.pi :=
    (((hcont.comp (continuous_id.add continuous_const)).sub continuous_const).div
      hden_cont hden_ne).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun τ : ℝ ↦ g φ / (1 + r ^ 2 - 2 * r * Real.cos τ)) volume (-Real.pi) Real.pi :=
    ((continuous_const : Continuous fun _ : ℝ ↦ g φ).div hden_cont hden_ne).intervalIntegrable _ _
  have hsplit : ∫ τ in (-Real.pi)..Real.pi, g (τ + φ) / (1 + r ^ 2 - 2 * r * Real.cos τ) =
      (∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) / (1 + r ^ 2 - 2 * r * Real.cos τ)) +
      (∫ τ in (-Real.pi)..Real.pi, g φ / (1 + r ^ 2 - 2 * r * Real.cos τ)) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [hsplit, mul_add]
  have hconst : ∫ τ in (-Real.pi)..Real.pi, g φ / (1 + r ^ 2 - 2 * r * Real.cos τ) =
      g φ * ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹ := by
    simp_rw [div_eq_mul_inv]; exact intervalIntegral.integral_const_mul _ _
  have hnorm := exterior_poisson_kernel_integral_of_one_lt hr
  have h2 : ((1 - r ^ 2) / (2 * Real.pi)) *
      ∫ τ in (-Real.pi)..Real.pi, g φ / (1 + r ^ 2 - 2 * r * Real.cos τ) = -g φ := by
    rw [hconst]
    calc ((1 - r ^ 2) / (2 * Real.pi)) *
          (g φ * ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹)
        = -g φ * (((r ^ 2 - 1) / (2 * Real.pi)) *
            ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹) := by ring
      _ = -g φ := by rw [hnorm]; ring
  rw [h2]; ring

/-! ### Supremum and Angular Hölder Bounds (Lemmas 4.5 and 4.6) -/

/-- Lemma 4.3 (`lemma5`): for `r > 1` and `2π`-periodic continuous `g`,
`|u(r e^{iφ})| ≤ ‖g‖_∞`. -/
theorem exteriorPoisson_sup_bound {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (hcont : Continuous g) {r : ℝ} (hr : 1 < r) (φ : ℝ) :
    |exteriorPoissonConv g r φ| ≤ periodicSupNorm g := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  rw [exteriorPoissonConv_def, abs_mul]
  have hpref : |(1 - r ^ 2) / (2 * Real.pi)| = (r ^ 2 - 1) / (2 * Real.pi) := by
    rw [abs_div, abs_of_neg (by nlinarith : 1 - r ^ 2 < 0),
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]; ring
  rw [hpref]
  have hden_pos : ∀ τ : ℝ, 0 < r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) := fun τ ↦
    poisson_denom_pos hr0 hr.ne' (τ - φ)
  have hint_maj : IntervalIntegrable
      (fun τ : ℝ ↦ periodicSupNorm g * (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))⁻¹)
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((by fun_prop : Continuous fun τ : ℝ ↦
      r ^ 2 + 1 - 2 * r * Real.cos (τ - φ)).inv₀
        fun τ ↦ (hden_pos τ).ne')).intervalIntegrable _ _
  have hint_le : ‖∫ τ in (-Real.pi)..Real.pi,
      g τ / ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ ^ 2‖ ≤
      ∫ τ in (-Real.pi)..Real.pi,
        periodicSupNorm g * (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) ?_ hint_maj
    refine Filter.Eventually.of_forall fun τ _ ↦ ?_
    rw [norm_sub_exp_sq, Real.norm_eq_abs, abs_div, abs_of_pos (hden_pos τ), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (abs_le_periodicSupNorm hper hcont τ)
      (inv_nonneg.mpr (hden_pos τ).le)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_shifted_poisson_denom_inv r φ] at hint_le
  have hnorm := exterior_poisson_kernel_integral_of_one_lt hr
  calc ((r ^ 2 - 1) / (2 * Real.pi)) *
        |∫ τ in (-Real.pi)..Real.pi,
          g τ / ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ ^ 2|
      ≤ ((r ^ 2 - 1) / (2 * Real.pi)) *
          (periodicSupNorm g *
            ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹) :=
        mul_le_mul_of_nonneg_left hint_le (div_nonneg (by nlinarith) (by positivity))
    _ = periodicSupNorm g *
          (((r ^ 2 - 1) / (2 * Real.pi)) *
            ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹) := by ring
    _ = periodicSupNorm g := by rw [hnorm, mul_one]

private theorem norm_sub_polar_sq (r₁ r₂ φ₁ φ₂ : ℝ) :
    ‖(r₁ : ℂ) * Complex.exp (Complex.I * φ₁) - (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂) := by
  rw [mul_comm Complex.I (φ₁ : ℂ), mul_comm Complex.I (φ₂ : ℂ),
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have hc1 : Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₁
  have hc2 : Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₂
  rw [Real.cos_sub]; nlinarith

private theorem angle_le_norm_sub_polar {r : ℝ} (hr : 1 ≤ r) {φ₁ φ₂ : ℝ}
    (hφ : |φ₁ - φ₂| ≤ Real.pi) :
    |φ₁ - φ₂| ≤ (Real.pi / 2) *
      ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) - (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ := by
  have hjordan := two_div_pi_sq_mul_sq_le_one_sub_cos hφ
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hcos_nn : 0 ≤ 1 - Real.cos (φ₁ - φ₂) := sub_nonneg.mpr (Real.cos_le_one _)
  have hsq2 : ((2 / Real.pi) * |φ₁ - φ₂|) ^ 2 ≤
      ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) - (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ 2 := by
    rw [norm_sub_polar_sq, mul_pow, sq_abs]
    have h4 : (2 / Real.pi) ^ 2 * (φ₁ - φ₂) ^ 2 = 2 * 1 * ((2 / Real.pi ^ 2) * (φ₁ - φ₂) ^ 2) := by
      ring
    rw [h4]; nlinarith
  have habs := abs_le_of_sq_le_sq' hsq2 (norm_nonneg _)
  calc |φ₁ - φ₂| = (Real.pi / 2) * ((2 / Real.pi) * |φ₁ - φ₂|) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ (Real.pi / 2) *
          ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) - (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ :=
        mul_le_mul_of_nonneg_left habs.2 (by positivity)

/-- Lemma 4.4 (`lemma6`, repaired with the exponent `α` from lines 631–635):
for `0 < α < 1`, `g ∈ C^{0,α}_{per}`, `r > 1`, and `|φ₁ - φ₂| ≤ π`,
`|u(r e^{iφ₁}) - u(r e^{iφ₂})| ≤ C [g]_{0,α} |r e^{iφ₁} - r e^{iφ₂}|^α`. -/
theorem exteriorPoisson_angular_holder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g → ∀ {r : ℝ}, 1 < r →
      ∀ {φ₁ φ₂ : ℝ}, |φ₁ - φ₂| ≤ Real.pi →
        |exteriorPoissonConv g r φ₁ - exteriorPoissonConv g r φ₂| ≤
          C * periodicHolderSeminorm α g *
            ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) -
              (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ (α : ℝ) := by
  refine ⟨(Real.pi / 2) ^ (α : ℝ), Real.rpow_pos_of_pos (by positivity) _,
    fun {g} hg {r} hr {φ₁ φ₂} hφ ↦ ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  obtain ⟨hper, _, hhol⟩ := isPeriodicHolder_iff.mp hg
  have hcont : Continuous g := hhol.continuous (NNReal.coe_pos.mp hα0)
  have hg_nn : 0 ≤ periodicHolderSeminorm α g := by
    rw [periodicHolderSeminorm_def]; exact NNReal.coe_nonneg _
  have hden_cont : Continuous (fun τ : ℝ ↦ 1 + r ^ 2 - 2 * r * Real.cos τ) := by fun_prop
  have hden_pos : ∀ τ : ℝ, 0 < 1 + r ^ 2 - 2 * r * Real.cos τ := fun τ ↦ by
    have hp := poisson_denom_pos hr0 hr.ne' τ; linarith
  have hint1 : IntervalIntegrable
      (fun τ : ℝ ↦ g (τ + φ₁) / (1 + r ^ 2 - 2 * r * Real.cos τ)) volume (-Real.pi) Real.pi :=
    ((hcont.comp (continuous_id.add continuous_const)).div
      hden_cont fun τ ↦ (hden_pos τ).ne').intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun τ : ℝ ↦ g (τ + φ₂) / (1 + r ^ 2 - 2 * r * Real.cos τ)) volume (-Real.pi) Real.pi :=
    ((hcont.comp (continuous_id.add continuous_const)).div
      hden_cont fun τ ↦ (hden_pos τ).ne').intervalIntegrable _ _
  rw [exteriorPoissonConv_eq_shift hper r φ₁, exteriorPoissonConv_eq_shift hper r φ₂, ← mul_sub,
    ← intervalIntegral.integral_sub hint1 hint2, abs_mul]
  have hpref : |(1 - r ^ 2) / (2 * Real.pi)| = (r ^ 2 - 1) / (2 * Real.pi) := by
    rw [abs_div, abs_of_neg (by nlinarith : 1 - r ^ 2 < 0),
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]; ring
  rw [hpref]
  set M := periodicHolderSeminorm α g * |φ₁ - φ₂| ^ (α : ℝ)
  have hint_maj : IntervalIntegrable
      (fun τ : ℝ ↦ M * (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hden_cont.inv₀ fun τ ↦ (hden_pos τ).ne')).intervalIntegrable _ _
  have hint_le : ‖∫ τ in (-Real.pi)..Real.pi,
      (g (τ + φ₁) / (1 + r ^ 2 - 2 * r * Real.cos τ) -
        g (τ + φ₂) / (1 + r ^ 2 - 2 * r * Real.cos τ))‖ ≤
      ∫ τ in (-Real.pi)..Real.pi, M * (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) ?_ hint_maj
    refine Filter.Eventually.of_forall fun τ _ ↦ ?_
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (hden_pos τ), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (hden_pos τ).le)
    have hinc := abs_sub_le_periodicHolderSeminorm hg (τ + φ₁) (τ + φ₂)
    have hdiff : τ + φ₁ - (τ + φ₂) = φ₁ - φ₂ := by ring
    rwa [hdiff] at hinc
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hint_le
  have hnorm := exterior_poisson_kernel_integral_of_one_lt hr
  have hang_pow : |φ₁ - φ₂| ^ (α : ℝ) ≤
      (Real.pi / 2) ^ (α : ℝ) *
        ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) -
          (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ (α : ℝ) := by
    calc |φ₁ - φ₂| ^ (α : ℝ)
        ≤ ((Real.pi / 2) *
            ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) -
              (r : ℂ) * Complex.exp (Complex.I * φ₂)‖) ^ (α : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) (angle_le_norm_sub_polar hr.le hφ) hα0.le
      _ = (Real.pi / 2) ^ (α : ℝ) *
            ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) -
              (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ (α : ℝ) :=
          Real.mul_rpow (by positivity : 0 ≤ Real.pi / 2) (norm_nonneg _)
  calc ((r ^ 2 - 1) / (2 * Real.pi)) *
        |∫ τ in (-Real.pi)..Real.pi,
          (g (τ + φ₁) / (1 + r ^ 2 - 2 * r * Real.cos τ) -
            g (τ + φ₂) / (1 + r ^ 2 - 2 * r * Real.cos τ))|
      ≤ ((r ^ 2 - 1) / (2 * Real.pi)) *
          (M * ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹) :=
        mul_le_mul_of_nonneg_left hint_le (div_nonneg (by nlinarith) (by positivity))
    _ = M * (((r ^ 2 - 1) / (2 * Real.pi)) *
          ∫ τ in (-Real.pi)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos τ)⁻¹) := by ring
    _ = periodicHolderSeminorm α g * |φ₁ - φ₂| ^ (α : ℝ) := by rw [hnorm, mul_one]
    _ ≤ periodicHolderSeminorm α g *
          ((Real.pi / 2) ^ (α : ℝ) *
            ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) -
              (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hang_pow hg_nn
    _ = (Real.pi / 2) ^ (α : ℝ) * periodicHolderSeminorm α g *
          ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) -
            (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ (α : ℝ) := by ring

/-! ### Radial Hölder Bound (Lemma 4.5) -/

private def extKernel (r τ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos τ)

private def extKernelDeriv (r τ : ℝ) : ℝ :=
  (2 * (r - 1) ^ 2 * Real.cos τ - 4 * r * (1 - Real.cos τ)) /
    (1 + r ^ 2 - 2 * r * Real.cos τ) ^ 2

private theorem hasDerivAt_extKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (τ : ℝ) :
    HasDerivAt (fun s ↦ extKernel s τ) (extKernelDeriv r τ) r := by
  have hden_pos : 0 < 1 + r ^ 2 - 2 * r * Real.cos τ := by
    have hp := poisson_denom_pos hr0 hr1 τ; linarith
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ))
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 - 2 * s * Real.cos τ)
      (2 * r - 2 * Real.cos τ) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 - s * (2 * Real.cos τ))
        ((2 : ℕ) * r ^ (2 - 1) - 1 * (2 * Real.cos τ)) r :=
      ((hasDerivAt_pow 2 r).const_add (1 : ℝ)).sub
        ((hasDerivAt_id r).mul_const (2 * Real.cos τ))
    convert h1 using 1
    · ext s; ring
    · norm_num
  convert hnum.div hden hden_pos.ne' using 1
  · ext s; simp [extKernel]
  · rw [extKernelDeriv]; ring

private theorem abs_extKernelDeriv_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (τ : ℝ) :
    |extKernelDeriv r τ| ≤ 4 / ((r - 1) ^ 2 + 2 * (1 - Real.cos τ)) := by
  have hcos_abs : |Real.cos τ| ≤ 1 := Real.abs_cos_le_one τ
  have h1c : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
  have hbase_pos : 0 < (r - 1) ^ 2 + 2 * (1 - Real.cos τ) := by
    have : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr1.ne'); linarith
  have hbase_le_den : (r - 1) ^ 2 + 2 * (1 - Real.cos τ) ≤ 1 + r ^ 2 - 2 * r * Real.cos τ := by
    nlinarith
  rw [extKernelDeriv, abs_div, abs_of_pos (sq_pos_of_pos (hbase_pos.trans_le hbase_le_den))]
  have hnum_le : |2 * (r - 1) ^ 2 * Real.cos τ - 4 * r * (1 - Real.cos τ)| ≤
      4 * ((r - 1) ^ 2 + 2 * (1 - Real.cos τ)) := by
    calc |2 * (r - 1) ^ 2 * Real.cos τ - 4 * r * (1 - Real.cos τ)|
        ≤ |2 * (r - 1) ^ 2 * Real.cos τ| + |4 * r * (1 - Real.cos τ)| := abs_sub _ _
      _ = 2 * (r - 1) ^ 2 * |Real.cos τ| + 4 * r * (1 - Real.cos τ) := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (r - 1) ^ 2),
            abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * r), abs_of_nonneg h1c]
      _ ≤ 4 * ((r - 1) ^ 2 + 2 * (1 - Real.cos τ)) := by nlinarith
  calc |2 * (r - 1) ^ 2 * Real.cos τ - 4 * r * (1 - Real.cos τ)| /
        (1 + r ^ 2 - 2 * r * Real.cos τ) ^ 2
      ≤ (4 * ((r - 1) ^ 2 + 2 * (1 - Real.cos τ))) /
          ((r - 1) ^ 2 + 2 * (1 - Real.cos τ)) ^ 2 :=
        div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hbase_pos)
          (pow_le_pow_left₀ hbase_pos.le hbase_le_den 2)
    _ = 4 / ((r - 1) ^ 2 + 2 * (1 - Real.cos τ)) := by field_simp [hbase_pos.ne']

private theorem abs_extKernelDeriv_ball_le {δ₀ s : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 2)
    (hs1 : 1 + δ₀ ≤ s) (hs2 : s ≤ 2 + δ₀) (τ : ℝ) :
    |extKernelDeriv s τ| ≤ 20 / δ₀ ^ 2 := by
  have hcos_abs : |Real.cos τ| ≤ 1 := Real.abs_cos_le_one τ
  have h1c : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
  have hbase_pos : 0 < (s - 1) ^ 2 + 2 * (1 - Real.cos τ) := by
    have : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (by linarith); linarith
  have hbase_le_den : (s - 1) ^ 2 + 2 * (1 - Real.cos τ) ≤ 1 + s ^ 2 - 2 * s * Real.cos τ := by
    nlinarith
  rw [extKernelDeriv, abs_div, abs_of_pos (sq_pos_of_pos (hbase_pos.trans_le hbase_le_den))]
  have hnum : |2 * (s - 1) ^ 2 * Real.cos τ - 4 * s * (1 - Real.cos τ)| ≤
      5 * ((s - 1) ^ 2 + 2 * (1 - Real.cos τ)) := by
    calc |2 * (s - 1) ^ 2 * Real.cos τ - 4 * s * (1 - Real.cos τ)|
        ≤ |2 * (s - 1) ^ 2 * Real.cos τ| + |4 * s * (1 - Real.cos τ)| := abs_sub _ _
      _ = 2 * (s - 1) ^ 2 * |Real.cos τ| + 4 * s * (1 - Real.cos τ) := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (s - 1) ^ 2),
            abs_mul, abs_of_nonneg (by linarith : 0 ≤ 4 * s), abs_of_nonneg h1c]
      _ ≤ 5 * ((s - 1) ^ 2 + 2 * (1 - Real.cos τ)) := by nlinarith
  have hδ₀_sq : δ₀ ^ 2 ≤ (s - 1) ^ 2 + 2 * (1 - Real.cos τ) := by
    have : δ₀ ^ 2 ≤ (s - 1) ^ 2 := pow_le_pow_left₀ hδ₀.le (by linarith) 2; linarith
  calc |2 * (s - 1) ^ 2 * Real.cos τ - 4 * s * (1 - Real.cos τ)| /
        (1 + s ^ 2 - 2 * s * Real.cos τ) ^ 2
      ≤ (5 * ((s - 1) ^ 2 + 2 * (1 - Real.cos τ))) /
          ((s - 1) ^ 2 + 2 * (1 - Real.cos τ)) ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos hbase_pos)
          (pow_le_pow_left₀ hbase_pos.le hbase_le_den 2)
    _ = 5 / ((s - 1) ^ 2 + 2 * (1 - Real.cos τ)) := by field_simp [hbase_pos.ne']
    _ ≤ 5 / δ₀ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 5) (sq_pos_of_pos hδ₀) hδ₀_sq
    _ ≤ 20 / δ₀ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ₀)

private theorem integral_rpow_div_delta_sq_add_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ τ in (-Real.pi)..Real.pi, |τ| ^ α / (δ ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2) ≤
      (2 * ((α + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - α)⁻¹)) * δ ^ (α - 1) := by
  set c : ℝ := 4 / Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  have hδ_lt_pi : δ < Real.pi := hδ1.trans_lt (by linarith [Real.two_le_pi])
  have hden_cont : Continuous (fun τ : ℝ ↦ δ ^ 2 + c * τ ^ 2) := by fun_prop
  have hden_pos : ∀ τ : ℝ, 0 < δ ^ 2 + c * τ ^ 2 := fun τ ↦ by positivity
  have hint_full : IntervalIntegrable
      (fun τ : ℝ ↦ |τ| ^ α / (δ ^ 2 + c * τ ^ 2)) volume (-Real.pi) Real.pi :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le).div
      hden_cont fun τ ↦ (hden_pos τ).ne').intervalIntegrable _ _
  have heven : ∫ τ in (-Real.pi)..Real.pi, |τ| ^ α / (δ ^ 2 + c * τ ^ 2) =
      2 * ∫ τ in (0 : ℝ)..Real.pi, τ ^ α / (δ ^ 2 + c * τ ^ 2) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ 0),
          Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
        exact Set.Icc_subset_Icc_right Real.pi_pos.le))
      (hint_full.mono_set (by
        rw [Set.uIcc_of_le Real.pi_pos.le,
          Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
        exact Set.Icc_subset_Icc_left (by linarith [Real.pi_pos])))
    have hcongr_pos : ∫ τ in (0 : ℝ)..Real.pi, |τ| ^ α / (δ ^ 2 + c * τ ^ 2) =
        ∫ τ in (0 : ℝ)..Real.pi, τ ^ α / (δ ^ 2 + c * τ ^ 2) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hτ; simp [abs_of_nonneg hτ.1]
    have hneg := intervalIntegral.integral_comp_neg
      (fun τ : ℝ ↦ |τ| ^ α / (δ ^ 2 + c * τ ^ 2)) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero, abs_neg, neg_sq] at hneg
    rw [← hsplit, ← hneg, hcongr_pos]; ring
  have hint_pos : IntervalIntegrable
      (fun τ : ℝ ↦ τ ^ α / (δ ^ 2 + c * τ ^ 2)) volume 0 Real.pi :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).div
      hden_cont fun τ ↦ (hden_pos τ).ne').intervalIntegrable _ _
  have hsplit_pos := intervalIntegral.integral_add_adjacent_intervals
    (hint_pos.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hδ0.le hδ_lt_pi.le)))
    (hint_pos.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hδ0.le hδ_lt_pi.le)))
  have hpart1 : ∫ τ in (0 : ℝ)..δ, τ ^ α / (δ ^ 2 + c * τ ^ 2) ≤ (α + 1)⁻¹ * δ ^ (α - 1) := by
    have hmaj : IntervalIntegrable (fun τ : ℝ ↦ (δ ^ 2)⁻¹ * τ ^ α) volume 0 δ :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on hδ0.le
      (hint_pos.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hδ0.le hδ_lt_pi.le)))
      hmaj fun τ hτ ↦ by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (sq_pos_of_pos hδ0) (by linarith [mul_nonneg hc_pos.le (sq_nonneg τ)]))
          (Real.rpow_nonneg hτ.1 _)
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero] at hle
    have hpow : (δ ^ 2)⁻¹ * (δ ^ (α + 1) / (α + 1)) = (α + 1)⁻¹ * δ ^ (α - 1) := by
      have h2 : δ ^ 2 = δ ^ (2 : ℝ) := by norm_cast
      rw [h2, ← Real.rpow_neg hδ0.le, div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hδ0,
        show -(2 : ℝ) + (α + 1) = α - 1 by ring, mul_comm]
    linarith
  have hpart2 : ∫ τ in δ..Real.pi, τ ^ α / (δ ^ 2 + c * τ ^ 2) ≤
      c⁻¹ * (1 - α)⁻¹ * δ ^ (α - 1) := by
    have h0_not : (0 : ℝ) ∉ Set.uIcc δ Real.pi := by
      rw [Set.uIcc_of_le hδ_lt_pi.le]; rintro ⟨h1, _⟩; linarith
    have hmaj : IntervalIntegrable (fun τ : ℝ ↦ c⁻¹ * τ ^ (α - 2)) volume δ Real.pi := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hδ_lt_pi.le]
      exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun τ hτ ↦
        Or.inl (by linarith [hτ.1]))
    have hle := intervalIntegral.integral_mono_on hδ_lt_pi.le
      (hint_pos.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hδ0.le hδ_lt_pi.le)))
      hmaj fun τ hτ ↦ by
        have hτ_pos : 0 < τ := hδ0.trans_le hτ.1
        have h1 : τ ^ α / (δ ^ 2 + c * τ ^ 2) ≤ τ ^ α / (c * τ ^ 2) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hτ_pos.le _) (by positivity)
            (by linarith [sq_nonneg δ])
        have h2 : τ ^ α / (c * τ ^ 2) = c⁻¹ * τ ^ (α - 2) := by
          have hsq : τ ^ 2 = τ ^ (2 : ℝ) := by norm_cast
          rw [hsq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hτ_pos.le, mul_comm (τ ^ α),
            mul_assoc, ← Real.rpow_add hτ_pos, show -(2 : ℝ) + α = α - 2 by ring]
        exact h1.trans_eq h2
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0_not⟩),
      show α - 2 + 1 = α - 1 by ring] at hle
    have hpi_nonneg : 0 ≤ Real.pi ^ (α - 1) := Real.rpow_nonneg Real.pi_pos.le _
    have hquot : (Real.pi ^ (α - 1) - δ ^ (α - 1)) / (α - 1) ≤ (1 - α)⁻¹ * δ ^ (α - 1) := by
      rw [show (Real.pi ^ (α - 1) - δ ^ (α - 1)) / (α - 1) =
          (1 - α)⁻¹ * (δ ^ (α - 1) - Real.pi ^ (α - 1)) by
        field_simp [show α - 1 ≠ 0 by linarith, show 1 - α ≠ 0 by linarith]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ∫ τ in δ..Real.pi, τ ^ α / (δ ^ 2 + c * τ ^ 2)
        ≤ c⁻¹ * ((Real.pi ^ (α - 1) - δ ^ (α - 1)) / (α - 1)) := hle
      _ ≤ c⁻¹ * ((1 - α)⁻¹ * δ ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hquot (inv_nonneg.mpr hc_pos.le)
      _ = c⁻¹ * (1 - α)⁻¹ * δ ^ (α - 1) := by ring
  have hc_inv : c⁻¹ = Real.pi ^ 2 / 4 := by simp only [c, inv_div]
  rw [heven, ← hsplit_pos]
  calc 2 * ((∫ τ in (0 : ℝ)..δ, τ ^ α / (δ ^ 2 + c * τ ^ 2)) +
          (∫ τ in δ..Real.pi, τ ^ α / (δ ^ 2 + c * τ ^ 2)))
      ≤ 2 * ((α + 1)⁻¹ * δ ^ (α - 1) + c⁻¹ * (1 - α)⁻¹ * δ ^ (α - 1)) := by linarith
    _ = (2 * ((α + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - α)⁻¹)) * δ ^ (α - 1) := by rw [hc_inv]; ring

private theorem radial_deriv_ball_props {g : ℝ → ℝ} (hcont : Continuous g) (φ : ℝ)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    let δ₀ : ℝ := (r - 1) / 2
    0 < δ₀ ∧
      (∀ s ∈ Metric.ball r δ₀, ∀ τ : ℝ, 0 < 1 + s ^ 2 - 2 * s * Real.cos τ) ∧
      ∃ B : ℝ, ∀ s ∈ Metric.ball r δ₀, ∀ τ ∈ Set.Ioc (-Real.pi) Real.pi,
        ‖(g (τ + φ) - g φ) * extKernelDeriv s τ‖ ≤ B := by
  set δ₀ : ℝ := (r - 1) / 2 with hδ₀
  have hδ₀_pos : 0 < δ₀ := by linarith
  have hsub_dom : ∀ s ∈ Metric.ball r δ₀, 1 + δ₀ ≤ s ∧ s ≤ 2 + δ₀ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs; refine ⟨?_, ?_⟩ <;> linarith
  have hden_pos : ∀ s ∈ Metric.ball r δ₀, ∀ τ : ℝ, 0 < 1 + s ^ 2 - 2 * s * Real.cos τ := by
    intro s hs τ; obtain ⟨hs1, _⟩ := hsub_dom s hs
    have hp := poisson_denom_pos (by linarith) (by linarith) τ; linarith
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcont.comp (continuous_id.add continuous_const)).sub continuous_const).continuousOn
  refine ⟨hδ₀_pos, hden_pos, max M₀ 0 * (20 / δ₀ ^ 2), fun s hs τ hτ ↦ ?_⟩
  obtain ⟨hs1, hs2⟩ := hsub_dom s hs
  have hg_le : |g (τ + φ) - g φ| ≤ max M₀ 0 := by
    have h1 := hM₀ τ (Set.Ioc_subset_Icc_self hτ)
    rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hg_le (abs_extKernelDeriv_ball_le hδ₀_pos (by linarith) hs1 hs2 τ)
    (abs_nonneg _) (le_max_right _ _)

private theorem hasDerivAt_radial_aux {g : ℝ → ℝ} (hcont : Continuous g) (φ : ℝ)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    HasDerivAt
      (fun s : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernel s τ)
      ((2 * Real.pi)⁻¹ *
        ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernelDeriv r τ) r := by
  obtain ⟨hδ₀_pos, hden_pos, B, hB⟩ := radial_deriv_ball_props hcont φ hr1 hr2
  set δ₀ : ℝ := (r - 1) / 2 with hδ₀
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F : ℝ → ℝ → ℝ := fun s τ ↦ (g (τ + φ) - g φ) * extKernel s τ
  let F' : ℝ → ℝ → ℝ := fun s τ ↦ (g (τ + φ) - g φ) * extKernelDeriv s τ
  have hball_mem : Metric.ball r δ₀ ∈ 𝓝 r := Metric.ball_mem_nhds r hδ₀_pos
  have hg_cont : Continuous (fun τ : ℝ ↦ g (τ + φ) - g φ) :=
    (hcont.comp (continuous_id.add continuous_const)).sub continuous_const
  have hF_meas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (F s) μ :=
    Filter.eventually_of_mem hball_mem fun s hs ↦
      (hg_cont.mul (continuous_const.div (by fun_prop) fun τ ↦
        (hden_pos s hs τ).ne')).aestronglyMeasurable
  have hF_int : Integrable (F r) μ := by
    rw [← IntegrableOn,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    exact (hg_cont.mul (continuous_const.div (by fun_prop) fun τ ↦
      (hden_pos r (Metric.mem_ball_self hδ₀_pos) τ).ne')).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' r) μ :=
    (hg_cont.mul (Continuous.div (by fun_prop) (by fun_prop) fun τ ↦
      pow_ne_zero 2 (hden_pos r (Metric.mem_ball_self hδ₀_pos) τ).ne')).aestronglyMeasurable
  have hbound : ∀ᵐ τ ∂μ, ∀ s ∈ Metric.ball r δ₀, ‖F' s τ‖ ≤ B := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun τ hτ s hs ↦ hB s hs τ hτ
  have hderiv_pt : ∀ᵐ τ ∂μ, ∀ s ∈ Metric.ball r δ₀, HasDerivAt (fun u ↦ F u τ) (F' s τ) s :=
    Filter.Eventually.of_forall fun τ s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
      exact (hasDerivAt_extKernel (by linarith) (by linarith) τ).const_mul (g (τ + φ) - g φ)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_mem hF_meas hF_int
    hF'_meas hbound (integrableOn_const (by simp)) hderiv_pt).2
  have heq_fn : (fun s : ℝ ↦ ∫ τ : ℝ, F s τ ∂μ) =
      (fun s : ℝ ↦ ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernel s τ) := by
    ext s; symm; exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  have heq_val : ∫ τ : ℝ, F' r τ ∂μ =
      ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernelDeriv r τ := by
    symm; exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  rw [heq_fn, heq_val] at hmain; exact hmain.const_mul (2 * Real.pi)⁻¹

private theorem continuousAt_radial_deriv_aux {g : ℝ → ℝ} (hcont : Continuous g) (φ : ℝ)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    ContinuousAt
      (fun s : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernelDeriv s τ) r := by
  obtain ⟨hδ₀_pos, hden_pos, B, hB⟩ := radial_deriv_ball_props hcont φ hr1 hr2
  set δ₀ : ℝ := (r - 1) / 2
  let F' : ℝ → ℝ → ℝ := fun s τ ↦ (g (τ + φ) - g φ) * extKernelDeriv s τ
  have hball_mem : Metric.ball r δ₀ ∈ 𝓝 r := Metric.ball_mem_nhds r hδ₀_pos
  have hg_cont : Continuous (fun τ : ℝ ↦ g (τ + φ) - g φ) :=
    (hcont.comp (continuous_id.add continuous_const)).sub continuous_const
  have hF'_meas : ∀ᶠ s in 𝓝 r,
      AEStronglyMeasurable (F' s) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    Filter.eventually_of_mem hball_mem fun s hs ↦
      (hg_cont.mul (Continuous.div (by fun_prop) (by fun_prop) fun τ ↦
        pow_ne_zero 2 (hden_pos s hs τ).ne')).aestronglyMeasurable
  have hbound : ∀ᶠ s in 𝓝 r, ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (-Real.pi) Real.pi → ‖F' s τ‖ ≤ B :=
    Filter.eventually_of_mem hball_mem fun s hs ↦ Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hτ; exact hB s hs τ hτ
  have hcont_pt : ∀ᵐ τ ∂volume,
      τ ∈ Set.uIoc (-Real.pi) Real.pi → ContinuousAt (fun s ↦ F' s τ) r :=
    Filter.Eventually.of_forall fun τ _ ↦ ContinuousAt.mul continuousAt_const
      (ContinuousAt.div (by fun_prop) (by fun_prop)
        (pow_ne_zero 2 (hden_pos r (Metric.mem_ball_self hδ₀_pos) τ).ne'))
  exact continuousAt_const.mul (intervalIntegral.continuousAt_of_dominated_interval
    hF'_meas hbound intervalIntegrable_const hcont_pt)

/-- Lemma 4.5 (`lemma7`): for `0 < α < 1`, `g ∈ C^{0,α}_{per}`, `φ : ℝ`, and
`1 < r₂ < r₁ ≤ 2`, `|u(r₁ e^{iφ}) - u(r₂ e^{iφ})| ≤ C [g]_{0,α} |r₁ - r₂|^α`. -/
theorem exteriorPoisson_radial_holder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g → ∀ (φ : ℝ) {r₁ r₂ : ℝ},
      1 < r₂ → r₂ < r₁ → r₁ ≤ 2 →
        |exteriorPoissonConv g r₁ φ - exteriorPoissonConv g r₂ φ| ≤
          C * periodicHolderSeminorm α g * |r₁ - r₂| ^ (α : ℝ) := by
  set C₀ : ℝ := (2 * Real.pi)⁻¹ * 4 *
    (2 * (((α : ℝ) + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - (α : ℝ))⁻¹))
  have hC₀_pos : 0 < C₀ := by
    have : 0 < ((α : ℝ) + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - (α : ℝ))⁻¹ := by positivity
    positivity
  refine ⟨C₀ / (α : ℝ), by positivity, fun {g} hg φ {r₁ r₂} hr₂ hlt hr₁ ↦ ?_⟩
  obtain ⟨hper, _, hhol⟩ := isPeriodicHolder_iff.mp hg
  have hcont : Continuous g := hhol.continuous (NNReal.coe_pos.mp hα0)
  have hg_nn : 0 ≤ periodicHolderSeminorm α g := by
    rw [periodicHolderSeminorm_def]; exact NNReal.coe_nonneg _
  let F : ℝ → ℝ := fun r ↦ (2 * Real.pi)⁻¹ *
    ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernel r τ
  let F' : ℝ → ℝ := fun r ↦ (2 * Real.pi)⁻¹ *
    ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernelDeriv r τ
  have hF_eq : ∀ {r : ℝ}, 1 < r → exteriorPoissonConv g r φ = F r - g φ := fun hr ↦ by
    rw [exteriorPoissonConv_centered hper hcont hr φ]; congr 1
    simp only [F, extKernel]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have hdiff_eq : exteriorPoissonConv g r₁ φ - exteriorPoissonConv g r₂ φ = F r₁ - F r₂ := by
    rw [hF_eq (hr₂.trans hlt), hF_eq hr₂]; ring
  have hderiv : ∀ r ∈ Set.uIcc r₂ r₁, HasDerivAt F (F' r) r := fun r hr ↦ by
    rw [Set.uIcc_of_le hlt.le] at hr
    exact hasDerivAt_radial_aux hcont φ (hr₂.trans_le hr.1) (hr.2.trans hr₁)
  have hderiv_bound : ∀ r ∈ Set.Icc r₂ r₁,
      |F' r| ≤ C₀ * periodicHolderSeminorm α g * (r - 1) ^ ((α : ℝ) - 1) := by
    intro r hr
    have hr_gt : 1 < r := hr₂.trans_le hr.1
    have hr_le : r ≤ 2 := hr.2.trans hr₁
    have hδ0 : 0 < r - 1 := sub_pos.mpr hr_gt
    simp only [F']; rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    set K : ℝ := 4 * periodicHolderSeminorm α g
    have hint_maj : IntervalIntegrable
        (fun τ : ℝ ↦ K * (|τ| ^ (α : ℝ) / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2)))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul ((continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le).div
        (by fun_prop) fun τ ↦ by positivity)).intervalIntegrable _ _
    have hint_le : ‖∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernelDeriv r τ‖ ≤
        ∫ τ in (-Real.pi)..Real.pi,
          K * (|τ| ^ (α : ℝ) / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le
        (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) ?_ hint_maj
      refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
      have hτ_abs : |τ| ≤ Real.pi := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hg_inc : |g (τ + φ) - g φ| ≤ periodicHolderSeminorm α g * |τ| ^ (α : ℝ) := by
        simpa [add_sub_cancel_right] using abs_sub_le_periodicHolderSeminorm hg (τ + φ) φ
      have hjord := two_div_pi_sq_mul_sq_le_one_sub_cos hτ_abs
      have hden_le : (r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2 ≤
          (r - 1) ^ 2 + 2 * (1 - Real.cos τ) := by
        have h2 : (4 / Real.pi ^ 2) * τ ^ 2 = 2 * ((2 / Real.pi ^ 2) * τ ^ 2) := by ring
        linarith
      have hker2 : |extKernelDeriv r τ| ≤ 4 / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2) :=
        (abs_extKernelDeriv_le hr_gt hr_le τ).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
      calc |g (τ + φ) - g φ| * |extKernelDeriv r τ|
          ≤ (periodicHolderSeminorm α g * |τ| ^ (α : ℝ)) *
              (4 / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2)) :=
            mul_le_mul hg_inc hker2 (abs_nonneg _) (by positivity)
        _ = K * (|τ| ^ (α : ℝ) / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2)) := by
            simp only [K]; ring
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hint_le
    have hint_rpow := integral_rpow_div_delta_sq_add_le hα0 hα1 hδ0 (by linarith)
    calc (2 * Real.pi)⁻¹ *
          |∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) * extKernelDeriv r τ|
        ≤ (2 * Real.pi)⁻¹ * (K * ((2 * (((α : ℝ) + 1)⁻¹ +
              (Real.pi ^ 2 / 4) * (1 - (α : ℝ))⁻¹)) * (r - 1) ^ ((α : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left
            (hint_le.trans (mul_le_mul_of_nonneg_left hint_rpow (by positivity))) (by positivity)
      _ = C₀ * periodicHolderSeminorm α g * (r - 1) ^ ((α : ℝ) - 1) := by
          simp only [C₀, K]; ring
  have hF'_int : IntervalIntegrable F' volume r₂ r₁ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hlt.le]
    exact fun r hr ↦ (continuousAt_radial_deriv_aux hcont φ
      (hr₂.trans_le hr.1) (hr.2.trans hr₁)).continuousWithinAt
  have hmaj_int : IntervalIntegrable
      (fun r : ℝ ↦ C₀ * periodicHolderSeminorm α g * (r - 1) ^ ((α : ℝ) - 1)) volume r₂ r₁ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hlt.le]
    exact continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
      fun r hr ↦ Or.inl (by linarith [hr.1]))
  have hnorm_ftc : ‖∫ r in r₂..r₁, F' r‖ ≤
      ∫ r in r₂..r₁, C₀ * periodicHolderSeminorm α g * (r - 1) ^ ((α : ℝ) - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hlt.le ?_ hmaj_int
    exact Filter.Eventually.of_forall fun r hr ↦
      (Real.norm_eq_abs _).trans_le (hderiv_bound r (Set.Ioc_subset_Icc_self hr))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hF'_int, Real.norm_eq_abs,
    intervalIntegral.integral_const_mul] at hnorm_ftc
  have hrpow_int : ∫ r in r₂..r₁, (r - 1) ^ ((α : ℝ) - 1) =
      ((r₁ - 1) ^ (α : ℝ) - (r₂ - 1) ^ (α : ℝ)) / (α : ℝ) := by
    have h0_not : (0 : ℝ) ∉ Set.uIcc (r₂ - 1) (r₁ - 1) := by
      rw [Set.uIcc_of_le (by linarith)]; rintro ⟨h1, _⟩; linarith
    rw [intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ u ^ ((α : ℝ) - 1)) (1 : ℝ) (a := r₂) (b := r₁),
      integral_rpow (Or.inr ⟨by linarith, h0_not⟩), show (α : ℝ) - 1 + 1 = (α : ℝ) by ring]
  rw [hrpow_int] at hnorm_ftc
  have hsub_rpow : (r₁ - 1) ^ (α : ℝ) - (r₂ - 1) ^ (α : ℝ) ≤ |r₁ - r₂| ^ (α : ℝ) := by
    have hadd := Real.rpow_add_le_add_rpow (by linarith : 0 ≤ r₂ - 1) (by linarith : 0 ≤ r₁ - r₂)
      hα0.le hα1.le
    rw [show (r₂ - 1) + (r₁ - r₂) = r₁ - 1 by ring] at hadd
    rw [abs_of_pos (sub_pos.mpr hlt)]; linarith
  calc |exteriorPoissonConv g r₁ φ - exteriorPoissonConv g r₂ φ|
      = |F r₁ - F r₂| := by rw [hdiff_eq]
    _ ≤ C₀ * periodicHolderSeminorm α g * (|r₁ - r₂| ^ (α : ℝ) / (α : ℝ)) :=
        hnorm_ftc.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hsub_rpow hα0.le) (by positivity))
    _ = (C₀ / (α : ℝ)) * periodicHolderSeminorm α g * |r₁ - r₂| ^ (α : ℝ) := by ring

/-! ### Annulus Hölder Bound and Product Seminorm Inequality (Proposition 4.3) -/

private theorem holderSeminormOn_le_of_dist {E F : Type*} [PseudoMetricSpace E] [MetricSpace F]
    {α : ℝ≥0} {f : E → F} {S : Set E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ M * dist x y ^ (α : ℝ)) :
    holderSeminormOn α f S ≤ M := by
  refine holderSeminormOn_le_of_holderOnWith hM fun x hx y hy ↦ ?_
  rw [edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), Real.coe_toNNReal M hM]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- Cosine-law Euclidean distance identity from Proposition 4.3:
`‖r₁ e^{iφ₁} - r₂ e^{iφ₂}‖^2 - ‖r₁ e^{iφ₁} - r₁ e^{iφ₂}‖^2 ≥ (r₂ - r₁)^2`
whenever `0 ≤ r₁ ≤ r₂`. -/
theorem norm_sub_polar_sq_sub_angular_sq_ge {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (φ₁ φ₂ : ℝ) :
    (r₂ - r₁) ^ 2 ≤
      ‖(r₁ : ℂ) * Complex.exp (Complex.I * φ₁) - (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ 2 -
        ‖(r₁ : ℂ) * Complex.exp (Complex.I * φ₁) -
          (r₁ : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ 2 := by
  rw [norm_sub_polar_sq, norm_sub_polar_sq]
  have hfac : (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂)) -
      (r₁ ^ 2 + r₁ ^ 2 - 2 * r₁ * r₁ * Real.cos (φ₁ - φ₂)) =
      (r₂ - r₁) * (r₁ + r₂ - 2 * r₁ * Real.cos (φ₁ - φ₂)) := by ring
  rw [hfac]
  have hcos : Real.cos (φ₁ - φ₂) ≤ 1 := Real.cos_le_one _
  have hge : r₂ - r₁ ≤ r₁ + r₂ - 2 * r₁ * Real.cos (φ₁ - φ₂) := by nlinarith
  nlinarith

/-- Proposition 4.3 (`prop7`): for `0 < α < 1`, the exterior Poisson integral
`x ↦ exteriorPoissonConv g ‖x‖ (Complex.arg x)` satisfies
`[u]_{0,α(B(0,2) \ \overline{B(0,1)})} ≤ C [g]_{0,α}` for all `g ∈ C^{0,α}_{per}`. -/
theorem exteriorPoisson_holder_annulus {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g →
      holderSeminormOn α (fun x : ℂ ↦ exteriorPoissonConv g ‖x‖ (Complex.arg x))
        {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ ≤ 2} ≤ C * periodicHolderSeminorm α g := by
  obtain ⟨C₁, hC₁, hang⟩ := exteriorPoisson_angular_holder hα0 hα1
  obtain ⟨C₂, hC₂, hrad⟩ := exteriorPoisson_radial_holder hα0 hα1
  refine ⟨C₁ + C₂, by linarith, fun {g} hg ↦ ?_⟩
  have hg_nn : 0 ≤ periodicHolderSeminorm α g := by
    rw [periodicHolderSeminorm_def]; exact NNReal.coe_nonneg _
  let u : ℂ → ℝ := fun x ↦ exteriorPoissonConv g ‖x‖ (Complex.arg x)
  let S : Set ℂ := {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ ≤ 2}
  have hpt : ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ ‖y‖ →
      |u x - u y| ≤ (C₁ + C₂) * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) := by
    intro x hx y hy hxy
    set r₁ : ℝ := ‖x‖; set r₂ : ℝ := ‖y‖; set φ₁ : ℝ := Complex.arg x
    have harg₁ : -Real.pi < φ₁ ∧ φ₁ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg x, Complex.arg_le_pi x⟩
    have harg₂ : -Real.pi < Complex.arg y ∧ Complex.arg y ≤ Real.pi :=
      ⟨Complex.neg_pi_lt_arg y, Complex.arg_le_pi y⟩
    obtain ⟨φ₂, hφ_diff, hu_y, hexp_y⟩ :
        ∃ φ₂ : ℝ, |φ₁ - φ₂| ≤ Real.pi ∧
          exteriorPoissonConv g r₂ (Complex.arg y) = exteriorPoissonConv g r₂ φ₂ ∧
          Complex.exp (Complex.I * Complex.arg y) = Complex.exp (Complex.I * φ₂) := by
      have h2pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
        rw [mul_comm]; exact Complex.exp_two_pi_mul_I
      by_cases hgt : Real.pi < φ₁ - Complex.arg y
      · refine ⟨Complex.arg y + 2 * Real.pi, abs_le.mpr ⟨by linarith, by linarith⟩,
          (exteriorPoissonConv_periodic_angle g r₂ _).symm, ?_⟩
        push_cast; rw [mul_add, Complex.exp_add, h2pi, mul_one]
      · by_cases hlt : φ₁ - Complex.arg y < -Real.pi
        · refine ⟨Complex.arg y - 2 * Real.pi, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
          · simpa [sub_add_cancel] using
              exteriorPoissonConv_periodic_angle g r₂ (Complex.arg y - 2 * Real.pi)
          · have heq : Complex.exp (Complex.I * (Complex.arg y : ℂ)) =
                Complex.exp (Complex.I * ((Complex.arg y - 2 * Real.pi : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * (2 * Real.pi)) := by
              push_cast; rw [← Complex.exp_add]; ring_nf
            rw [heq, h2pi, mul_one]
        · exact ⟨Complex.arg y, abs_le.mpr ⟨by linarith, by linarith⟩, rfl, rfl⟩
    have hx_polar : (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) = x := by
      simp [r₁, φ₁, mul_comm Complex.I]
    have hy_polar : (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) = y := by
      rw [← hexp_y]; simp [r₂, mul_comm Complex.I]
    have hcos_ge := norm_sub_polar_sq_sub_angular_sq_ge (zero_le_one.trans hx.1.le) hxy φ₁ φ₂
    rw [hy_polar] at hcos_ge; nth_rw 1 [hx_polar] at hcos_ge
    have hang_norm_le :
        ‖(r₁ : ℂ) * Complex.exp (Complex.I * φ₁) - (r₁ : ℂ) * Complex.exp (Complex.I * φ₂)‖ ≤
          dist x y := by
      rw [Complex.dist_eq]
      have hsq : ‖(r₁ : ℂ) * Complex.exp (Complex.I * φ₁) -
          (r₁ : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        linarith [sq_nonneg (r₂ - r₁)]
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    have hrad_norm_le : |r₂ - r₁| ≤ dist x y := by
      rw [Complex.dist_eq]; exact (abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x)
    have hang_term : |exteriorPoissonConv g r₁ φ₁ - exteriorPoissonConv g r₁ φ₂| ≤
        C₁ * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) :=
      (hang hg hx.1 hφ_diff).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hang_norm_le hα0.le) (by positivity))
    have hrad_term : |exteriorPoissonConv g r₁ φ₂ - exteriorPoissonConv g r₂ φ₂| ≤
        C₂ * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) := by
      rcases eq_or_lt_of_le hxy with heq | hlt
      · simp only [heq, sub_self, abs_zero]; positivity
      · rw [abs_sub_comm]
        exact (hrad hg φ₂ hx.1 hlt hy.2).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hrad_norm_le hα0.le) (by positivity))
    have hu_eq : u x - u y =
        (exteriorPoissonConv g r₁ φ₁ - exteriorPoissonConv g r₁ φ₂) +
          (exteriorPoissonConv g r₁ φ₂ - exteriorPoissonConv g r₂ φ₂) := by
      simp only [u, r₁, r₂, φ₁, hu_y]; ring
    rw [hu_eq]
    calc |(exteriorPoissonConv g r₁ φ₁ - exteriorPoissonConv g r₁ φ₂) +
            (exteriorPoissonConv g r₁ φ₂ - exteriorPoissonConv g r₂ φ₂)|
        ≤ |exteriorPoissonConv g r₁ φ₁ - exteriorPoissonConv g r₁ φ₂| +
            |exteriorPoissonConv g r₁ φ₂ - exteriorPoissonConv g r₂ φ₂| := abs_add_le _ _
      _ ≤ (C₁ + C₂) * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) := by linarith
  refine holderSeminormOn_le_of_dist (by positivity) fun x hx y hy ↦ ?_
  rw [Real.dist_eq]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact hpt x hx y hy hxy
  · rw [abs_sub_comm, dist_comm]; exact hpt y hy x hx hyx

/-- Product Hölder seminorm inequality from Proposition 4.4:
`[f * h]_{0,α(S)} ≤ ‖f‖_{∞(S)} [h]_{0,α(S)} + ‖h‖_{∞(S)} [f]_{0,α(S)}`. -/
theorem holderSeminormOn_mul_le {E R : Type*} [MetricSpace E] [NormedRing R] {α : ℝ≥0}
    {f h : E → R} {S : Set E}
    (hf_bdd : BddAbove ((fun x ↦ ‖f x‖) '' S)) (hh_bdd : BddAbove ((fun x ↦ ‖h x‖) '' S))
    (hf_hol : MemHolder α (S.domRestrict f)) (hh_hol : MemHolder α (S.domRestrict h)) :
    holderSeminormOn α (f * h) S ≤
      supNormOn f S * holderSeminormOn α h S + supNormOn h S * holderSeminormOn α f S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [supNormOn_def, Set.image_empty, Real.sSup_empty, zero_mul, add_zero]
    exact holderSeminormOn_le_of_holderOnWith le_rfl fun _ hx ↦ False.elim hx
  · set M : ℝ := supNormOn f S * holderSeminormOn α h S + supNormOn h S * holderSeminormOn α f S
    have hM : 0 ≤ M := add_nonneg
      (mul_nonneg (supNormOn_nonneg hne) (holderSeminormOn_nonneg α h S))
      (mul_nonneg (supNormOn_nonneg hne) (holderSeminormOn_nonneg α f S))
    refine holderSeminormOn_le_of_dist hM fun x hx y hy ↦ ?_
    rw [dist_eq_norm, Pi.mul_apply, Pi.mul_apply]
    have hid : f x * h x - f y * h y = f x * (h x - h y) + (f x - f y) * h y := by noncomm_ring
    rw [hid]
    calc ‖f x * (h x - h y) + (f x - f y) * h y‖
        ≤ ‖f x * (h x - h y)‖ + ‖(f x - f y) * h y‖ := norm_add_le _ _
      _ ≤ ‖f x‖ * dist (h x) (h y) + ‖h y‖ * dist (f x) (f y) := by
          rw [dist_eq_norm, dist_eq_norm, mul_comm ‖h y‖]
          exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ supNormOn f S * (holderSeminormOn α h S * dist x y ^ (α : ℝ)) +
            supNormOn h S * (holderSeminormOn α f S * dist x y ^ (α : ℝ)) :=
          add_le_add
            (mul_le_mul (norm_le_supNormOn hf_bdd hx) (dist_le_holderSeminormOn hh_hol hx hy)
              dist_nonneg (supNormOn_nonneg hne))
            (mul_le_mul (norm_le_supNormOn hh_bdd hy) (dist_le_holderSeminormOn hf_hol hx hy)
              dist_nonneg (supNormOn_nonneg hne))
      _ = M * dist x y ^ (α : ℝ) := by simp only [M]; ring

/-! ### Refutation of the Literal Exponent-1 Statement of Lemma 4.4 (`lemma6`) -/

private theorem abs_exteriorPoissonConv_add_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {g : ℝ → ℝ} (hg : IsPeriodicHolder α g) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (φ : ℝ) :
    |exteriorPoissonConv g r φ + g φ| ≤
      ((3 / (2 * Real.pi)) *
        (2 * (((α : ℝ) + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - (α : ℝ))⁻¹))) *
        periodicHolderSeminorm α g * (r - 1) ^ (α : ℝ) := by
  obtain ⟨hper, _, hhol⟩ := isPeriodicHolder_iff.mp hg
  have hcont : Continuous g := hhol.continuous (NNReal.coe_pos.mp hα0)
  have hg_nn : 0 ≤ periodicHolderSeminorm α g := by
    rw [periodicHolderSeminorm_def]; exact NNReal.coe_nonneg _
  have hδ0 : 0 < r - 1 := sub_pos.mpr hr1
  have hrew : exteriorPoissonConv g r φ + g φ =
      ((1 - r ^ 2) / (2 * Real.pi)) *
        ∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) / (1 + r ^ 2 - 2 * r * Real.cos τ) := by
    rw [exteriorPoissonConv_centered hper hcont hr1 φ]; ring
  rw [hrew, abs_mul]
  have hpref : |(1 - r ^ 2) / (2 * Real.pi)| ≤ (3 / (2 * Real.pi)) * (r - 1) := by
    rw [abs_div, abs_of_neg (by nlinarith : 1 - r ^ 2 < 0),
      abs_of_pos (by positivity : 0 < 2 * Real.pi), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  set M := periodicHolderSeminorm α g
  have hint_maj : IntervalIntegrable
      (fun τ : ℝ ↦ M * (|τ| ^ (α : ℝ) / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2)))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le).div
      (by fun_prop) fun τ ↦ by positivity)).intervalIntegrable _ _
  have hint_le : ‖∫ τ in (-Real.pi)..Real.pi,
      (g (τ + φ) - g φ) / (1 + r ^ 2 - 2 * r * Real.cos τ)‖ ≤
      ∫ τ in (-Real.pi)..Real.pi,
        M * (|τ| ^ (α : ℝ) / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) ?_ hint_maj
    refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
    have hτ_abs : |τ| ≤ Real.pi := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
    have hjord := two_div_pi_sq_mul_sq_le_one_sub_cos hτ_abs
    have h1c : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
    have hden_ge : (r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2 ≤ 1 + r ^ 2 - 2 * r * Real.cos τ := by
      have h2 : (4 / Real.pi ^ 2) * τ ^ 2 = 2 * ((2 / Real.pi ^ 2) * τ ^ 2) := by ring
      nlinarith
    have hden_pos : 0 < (r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hden_pos.trans_le hden_ge)]
    have hg_inc : |g (τ + φ) - g φ| ≤ M * |τ| ^ (α : ℝ) := by
      simpa [M, add_sub_cancel_right] using abs_sub_le_periodicHolderSeminorm hg (τ + φ) φ
    calc |g (τ + φ) - g φ| / (1 + r ^ 2 - 2 * r * Real.cos τ)
        ≤ (M * |τ| ^ (α : ℝ)) / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2) :=
          div_le_div₀ (by positivity) hg_inc hden_pos hden_ge
      _ = M * (|τ| ^ (α : ℝ) / ((r - 1) ^ 2 + (4 / Real.pi ^ 2) * τ ^ 2)) := by ring
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hint_le
  have hrpow := integral_rpow_div_delta_sq_add_le hα0 hα1 hδ0 (by linarith)
  have hpow : (r - 1) * (r - 1) ^ ((α : ℝ) - 1) = (r - 1) ^ (α : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (r - 1)]
    rw [← Real.rpow_add hδ0]; congr 1; ring
  calc |(1 - r ^ 2) / (2 * Real.pi)| *
        |∫ τ in (-Real.pi)..Real.pi, (g (τ + φ) - g φ) / (1 + r ^ 2 - 2 * r * Real.cos τ)|
      ≤ ((3 / (2 * Real.pi)) * (r - 1)) *
          (M * ((2 * (((α : ℝ) + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - (α : ℝ))⁻¹)) *
            (r - 1) ^ ((α : ℝ) - 1))) :=
        mul_le_mul hpref (hint_le.trans (mul_le_mul_of_nonneg_left hrpow hg_nn))
          (abs_nonneg _) (by positivity)
    _ = ((3 / (2 * Real.pi)) *
          (2 * (((α : ℝ) + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - (α : ℝ))⁻¹))) *
          M * ((r - 1) * (r - 1) ^ ((α : ℝ) - 1)) := by ring
    _ = ((3 / (2 * Real.pi)) *
          (2 * (((α : ℝ) + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - (α : ℝ))⁻¹))) *
          M * (r - 1) ^ (α : ℝ) := by rw [hpow]

/-- Counterexample refuting the literal printed exponent-`1` statement of Lemma 4.4 (`lemma6`,
`holder1906.tex` line 627): for every `0 < α < 1`, there is no universal constant `C > 0` such that
`|u(r e^{iφ₁}) - u(r e^{iφ₂})| ≤ C [g]_{0,α} ‖r e^{iφ₁} - r e^{iφ₂}‖` holds for all
`g ∈ C^{0,α}_{per}`, `r > 1`, and `|φ₁ - φ₂| ≤ π`. -/
theorem exteriorPoisson_angular_lip_false {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ¬ ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g → ∀ {r : ℝ}, 1 < r →
      ∀ {φ₁ φ₂ : ℝ}, |φ₁ - φ₂| ≤ Real.pi →
        |exteriorPoissonConv g r φ₁ - exteriorPoissonConv g r φ₂| ≤
          C * periodicHolderSeminorm α g *
            ‖(r : ℂ) * Complex.exp (Complex.I * φ₁) -
              (r : ℂ) * Complex.exp (Complex.I * φ₂)‖ := by
  rintro ⟨C, hC, hall⟩
  let g : ℝ → ℝ := fun τ ↦ |Real.sin (τ / 2)| ^ (α : ℝ)
  have hper : Function.Periodic g (2 * Real.pi) := fun τ ↦ by
    dsimp only [g]
    rw [show (τ + 2 * Real.pi) / 2 = τ / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]
  have hsin_lip : ∀ x y : ℝ, |(|Real.sin (x / 2)| - |Real.sin (y / 2)|)| ≤ |x - y| := by
    intro x y
    calc |(|Real.sin (x / 2)| - |Real.sin (y / 2)|)|
        ≤ |Real.sin (x / 2) - Real.sin (y / 2)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = 2 * |Real.sin ((x / 2 - y / 2) / 2)| * |Real.cos ((x / 2 + y / 2) / 2)| := by
          rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      _ ≤ 2 * |(x / 2 - y / 2) / 2| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = |x - y| / 2 := by
          rw [mul_one, show (x / 2 - y / 2) / 2 = (x - y) / 4 by ring, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < 4)]
          ring
      _ ≤ |x - y| := div_le_self (abs_nonneg _) (by norm_num)
  have hrpow_sub :
      ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → |u ^ (α : ℝ) - v ^ (α : ℝ)| ≤ |u - v| ^ (α : ℝ) := by
    have haux : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ^ (α : ℝ) - a ^ (α : ℝ) ≤ (b - a) ^ (α : ℝ) := by
      intro a b ha hab
      have h := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hα0.le hα1.le
      rw [add_sub_cancel] at h; linarith
    intro u v hu hv
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu huv hα0.le)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact haux hu huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv hvu hα0.le)),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact haux hv hvu
  have hhol : HolderWith 1 α g := fun x y ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg α)]
    exact ENNReal.ofReal_le_ofReal
      ((hrpow_sub (abs_nonneg _) (abs_nonneg _)).trans
        (Real.rpow_le_rpow (abs_nonneg _) (hsin_lip x y) hα0.le))
  have hg : IsPeriodicHolder α g := isPeriodicHolder_iff.mpr ⟨hper, ⟨1, hhol⟩⟩
  have hsem_le : periodicHolderSeminorm α g ≤ 1 := by
    rw [periodicHolderSeminorm_def]
    exact_mod_cast ENNReal.coe_le_coe.mp (coe_nnHolderNorm_le_eHolderNorm.trans hhol.eHolderNorm_le)
  have hcont_pow : ContinuousAt (fun t : ℝ ↦ t ^ (1 - (α : ℝ))) 0 :=
    ContinuousAt.rpow_const continuousAt_id (Or.inr (by linarith))
  have h0_pow : (0 : ℝ) ^ (1 - (α : ℝ)) = 0 := Real.zero_rpow (by linarith)
  set η : ℝ := (8 * (C + 1) * Real.pi)⁻¹
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_pow η hη_pos
  set φ : ℝ := min (1 / 2) (δ₁ / 2)
  have hφ_pos : 0 < φ := lt_min (by positivity) (by positivity)
  have hφ_le_half : φ ≤ 1 / 2 := min_le_left _ _
  have hφ_le_pi : |φ - 0| ≤ Real.pi := by
    rw [sub_zero, abs_of_pos hφ_pos]; linarith [Real.two_le_pi]
  have hφ_pow_lt : φ ^ (1 - (α : ℝ)) < η := by
    have hlt_δ₁ : dist φ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hφ_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hd := hδ₁ hlt_δ₁
    rw [Real.dist_eq, h0_pow, sub_zero, abs_of_nonneg (Real.rpow_nonneg hφ_pos.le _)] at hd
    exact hd
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hα0.ne']
  have hgφ_ge : (φ / Real.pi) ^ (α : ℝ) ≤ g φ := by
    dsimp only [g]
    have hhalf_le : |φ / 2| ≤ Real.pi / 2 := by
      rw [abs_of_pos (by positivity)]; linarith [Real.two_le_pi]
    have hj := Real.mul_abs_le_abs_sin hhalf_le
    rw [abs_of_pos (by positivity : 0 < φ / 2),
      show (2 / Real.pi) * (φ / 2) = φ / Real.pi by ring] at hj
    exact Real.rpow_le_rpow (by positivity) hj hα0.le
  set K_α : ℝ := ((3 / (2 * Real.pi)) *
    (2 * (((α : ℝ) + 1)⁻¹ + (Real.pi ^ 2 / 4) * (1 - (α : ℝ))⁻¹))) * periodicHolderSeminorm α g
  have hcont_r : ContinuousAt (fun t : ℝ ↦ t ^ (α : ℝ)) 0 :=
    ContinuousAt.rpow_const continuousAt_id (Or.inr hα0.le)
  have hgφ_pos : 0 < g φ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hgφ_ge
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_r
    (g φ / (4 * (K_α + 1))) (by
      have : 0 ≤ K_α := by
        have : 0 ≤ periodicHolderSeminorm α g := by
          rw [periodicHolderSeminorm_def]; exact NNReal.coe_nonneg _
        positivity
      positivity)
  set r : ℝ := 1 + min (1 / 2) (δ₂ / 2)
  have hr1 : 1 < r := by
    have : 0 < min (1 / 2) (δ₂ / 2) := lt_min (by positivity) (by positivity)
    linarith
  have hr2 : r ≤ 2 := by
    have : min (1 / 2) (δ₂ / 2) ≤ 1 / 2 := min_le_left _ _
    linarith
  have herr_small : 2 * (K_α * (r - 1) ^ (α : ℝ)) < (1 / 2) * g φ := by
    have hK_nn : 0 ≤ K_α := by
      have : 0 ≤ periodicHolderSeminorm α g := by
        rw [periodicHolderSeminorm_def]; exact NNReal.coe_nonneg _
      positivity
    have hlt_δ₂ : dist (r - 1) 0 < δ₂ := by
      have hr_sub : r - 1 = min (1 / 2) (δ₂ / 2) := by dsimp [r]; ring
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hr1), hr_sub]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hd := hδ₂ hlt_δ₂
    rw [Real.dist_eq, Real.zero_rpow hα0.ne', sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hr1).le _)] at hd
    have hmul : K_α * (r - 1) ^ (α : ℝ) < (K_α + 1) * (g φ / (4 * (K_α + 1))) :=
      mul_lt_mul'' (by linarith) hd hK_nn (Real.rpow_nonneg (sub_pos.mpr hr1).le _)
    have hsimp : (K_α + 1) * (g φ / (4 * (K_α + 1))) = g φ / 4 := by
      field_simp [show K_α + 1 ≠ 0 by linarith]
    linarith
  have hb_φ := abs_exteriorPoissonConv_add_le hα0 hα1 hg hr1 hr2 φ
  have hb_0 := abs_exteriorPoissonConv_add_le hα0 hα1 hg hr1 hr2 0
  rw [hg0, add_zero] at hb_0
  change |exteriorPoissonConv g r φ + g φ| ≤ K_α * (r - 1) ^ (α : ℝ) at hb_φ
  change |exteriorPoissonConv g r 0| ≤ K_α * (r - 1) ^ (α : ℝ) at hb_0
  have hlhs_gt : (1 / 2) * g φ < |exteriorPoissonConv g r φ - exteriorPoissonConv g r 0| := by
    have htri : g φ ≤ |exteriorPoissonConv g r φ - exteriorPoissonConv g r 0| +
        |exteriorPoissonConv g r φ + g φ| + |exteriorPoissonConv g r 0| := by
      have h1 := abs_add_le (exteriorPoissonConv g r φ + g φ)
        (-(exteriorPoissonConv g r φ - exteriorPoissonConv g r 0))
      have h2 := abs_add_le (g φ + exteriorPoissonConv g r 0) (-exteriorPoissonConv g r 0)
      rw [abs_neg] at h1 h2
      have eq1 : (exteriorPoissonConv g r φ + g φ) +
          -(exteriorPoissonConv g r φ - exteriorPoissonConv g r 0) =
          g φ + exteriorPoissonConv g r 0 := by ring
      have eq2 : (g φ + exteriorPoissonConv g r 0) + -exteriorPoissonConv g r 0 = g φ := by ring
      rw [eq1] at h1; rw [eq2] at h2
      have hgf : |g φ| = g φ := abs_of_pos hgφ_pos
      linarith
    linarith
  have hchord : ‖(r : ℂ) * Complex.exp (Complex.I * φ) -
      (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))‖ ≤ r * φ := by
    have hsq : ‖(r : ℂ) * Complex.exp (Complex.I * φ) -
        (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))‖ ^ 2 ≤ (r * φ) ^ 2 := by
      rw [norm_sub_polar_sq, sub_zero]
      have hcos := one_sub_cos_le φ
      have hr_sq : 0 ≤ r ^ 2 := sq_nonneg r
      have h1 : r ^ 2 + r ^ 2 - 2 * r ^ 2 * Real.cos φ = 2 * r ^ 2 * (1 - Real.cos φ) := by ring
      have h2 : 2 * r * r * Real.cos φ = 2 * r ^ 2 * Real.cos φ := by ring
      rw [h2, h1]
      calc 2 * r ^ 2 * (1 - Real.cos φ)
          ≤ 2 * r ^ 2 * (φ ^ 2 / 2) := mul_le_mul_of_nonneg_left hcos (by positivity)
        _ = (r * φ) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hclaim := hall hg hr1 hφ_le_pi
  have hrhs_le : C * periodicHolderSeminorm α g *
      ‖(r : ℂ) * Complex.exp (Complex.I * φ) - (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))‖ ≤
      2 * C * φ := by
    calc C * periodicHolderSeminorm α g *
          ‖(r : ℂ) * Complex.exp (Complex.I * φ) - (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))‖
        ≤ C * 1 * (r * φ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsem_le hC.le) hchord (norm_nonneg _)
            (by positivity)
      _ ≤ 2 * C * φ := by
          rw [mul_one, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hC.le)
            hφ_pos.le).trans_eq (by ring)
  have hpi_pow : Real.pi ^ (α : ℝ) ≤ Real.pi := by
    conv_rhs => rw [← Real.rpow_one Real.pi]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) hα1.le
  have hφ_split : φ = φ ^ (1 - (α : ℝ)) * φ ^ (α : ℝ) := by
    rw [← Real.rpow_add hφ_pos, show 1 - (α : ℝ) + (α : ℝ) = 1 by ring, Real.rpow_one]
  have h2Cφ_lt : 2 * C * φ < (1 / 2) * (φ / Real.pi) ^ (α : ℝ) := by
    rw [Real.div_rpow hφ_pos.le Real.pi_pos.le]
    conv_lhs => rw [hφ_split]
    have hstep1 : 2 * C * (φ ^ (1 - (α : ℝ)) * φ ^ (α : ℝ)) <
        2 * (C + 1) * (η * φ ^ (α : ℝ)) := by
      have hφa_pos : 0 < φ ^ (α : ℝ) := Real.rpow_pos_of_pos hφ_pos _
      have h1 : 2 * C * φ ^ (1 - (α : ℝ)) < 2 * (C + 1) * η :=
        mul_lt_mul'' (by linarith) hφ_pow_lt (by positivity)
          (Real.rpow_nonneg hφ_pos.le _)
      nlinarith
    have hstep2 : 2 * (C + 1) * (η * φ ^ (α : ℝ)) = (1 / 4) * (φ ^ (α : ℝ) / Real.pi) := by
      simp only [η]
      field_simp [show C + 1 ≠ 0 by linarith, Real.pi_pos.ne']
      ring
    have hstep3 : φ ^ (α : ℝ) / Real.pi ≤ φ ^ (α : ℝ) / Real.pi ^ (α : ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hφ_pos.le _)
        (Real.rpow_pos_of_pos Real.pi_pos _) hpi_pow
    linarith [div_pos (Real.rpow_pos_of_pos hφ_pos (α : ℝ))
      (Real.rpow_pos_of_pos Real.pi_pos (α : ℝ))]
  linarith

end Papers.arxiv_1906_09110
