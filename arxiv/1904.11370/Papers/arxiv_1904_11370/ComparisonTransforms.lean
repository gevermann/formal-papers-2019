module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New integral
   transform: Shehu transform a generalization of Sumudu and Laplace transform for solving
   differential equations", arXiv:1904.11370 (v1), https://arxiv.org/abs/1904.11370v1, DOI:
   https://doi.org/10.28924/2291-8639-17-2019-167. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ZTransform
public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.MellinTransform
public import Papers.arxiv_1904_11370.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_1904_11370.SpecialTransforms

/-!
# Comparison Integral Transforms and Reduction Identities

Formalization of the remaining Section 1 and Appendix Table 3 integral transforms and reduction
identities (`Template.tex` lines 82–209 and 1388–1409) of `arXiv:1904.11370v1`: the Fourier
transform, the two-sided Laplace transform, the bilateral z-transform, the Mellin transform,
the Hankel transform, the $\mathbb{M}$-transform, and the Atangana–Kilicman transform. All
proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_11370.fourierTransform`, `fourierTransform_def`,
  `fourierTransform_eq_integral`: normalized Fourier transform (Eq. (1.1), Table 3 Row 2).
* `Papers.arxiv_1904_11370.twoSidedLaplaceTransform`, `twoSidedLaplaceTransform_def`,
  `fourierTransform_eq_inv_sqrt_two_pi_mul_twoSidedLaplace`,
  `twoSidedLaplaceTransform_eq_laplaceTransform_of_eq_zero_Iio`: two-sided Laplace transform
  (Eq. (1.2)) and its reductions to Fourier and unilateral Laplace transforms.
* `Papers.arxiv_1904_11370.bilateralZTransform`, `bilateralZTransform_def`,
  `bilateralZTransform_eq_of_hasBilateralZTransformOn`, `bilateralZTransform_unitImpulse_add`:
  bilateral z-transform (Table 3 Row 11).
* `Papers.arxiv_1904_11370.mellinTransform`, `mellinTransform_def`,
  `mellinTransform_eq_integral`, `mellinTransform_indicator_Ioc_one`: Mellin transform (Table 3
  Row 3).
* `Papers.arxiv_1904_11370.hankelTransform`, `hankelTransform_def`,
  `ofReal_hankelTransform_int`, `hankelTransform_zero_exp_neg_div`: Hankel transform of real
  order (Table 3 Row 4).
* `Papers.arxiv_1904_11370.mTransform`, `mTransform_def`, `mTransform_zero_one`,
  `mTransform_zero_one_ofReal`, `integrableOn_mTransform_of_bounded`: the $\mathbb{M}$-transform
  (Table 3 Row 12), its reduction to the Laplace transform, and an integrability criterion.
* `Papers.arxiv_1904_11370.atanganaKilicmanTransform`, `atanganaKilicmanTransform_def`,
  `atanganaKilicmanTransform_zero`, `atanganaKilicmanTransform_zero_eq_shehu`,
  `atanganaKilicmanTransform_eq_realLaplaceTransform_pow_mul`: the Atangana–Kilicman transform
  (Table 3 Row 7) and its reductions to the Laplace and Shehu transforms.

## Source correspondence

Formalizes Section 1 (`Template.tex` lines 82–209) and Appendix Table 3 (`Template.tex` lines
1388–1409) of `arXiv:1904.11370v1`, complementing the Laplace, Sumudu, natural, Yang, Elzaki,
and Laplace–Carson transforms already formalized in `Papers/arxiv_1904_11370/Defs.lean`.

## Formalization Notes

None in these comparison definitions and reductions.
-/

public section

namespace Papers.arxiv_1904_11370

open MeasureTheory Set
open scoped ENNReal FourierTransform

/-! ### Fourier transform (Eq. (1.1), Table 3 Row 2) -/

/-- The normalized Fourier integral transform of $f : \mathbb{R} \to \mathbb{C}$ at angular
frequency $\omega \in \mathbb{R}$:
$\mathcal{F}[f](\omega) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\infty} e^{-i\omega t} f(t)\,dt$,
defined in terms of Mathlib's Fourier transform `𝓕`. -/
noncomputable def fourierTransform (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * 𝓕 f (ω / (2 * Real.pi))

/-- Unfolding lemma for `fourierTransform`. -/
theorem fourierTransform_def (f : ℝ → ℂ) (ω : ℝ) :
    fourierTransform f ω =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * 𝓕 f (ω / (2 * Real.pi)) := by
  rfl

/-- Integral representation of the normalized Fourier transform (Eq. (1.1)):
$\mathcal{F}[f](\omega) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\infty} e^{-i\omega t}
f(t)\,dt$. -/
theorem fourierTransform_eq_integral (f : ℝ → ℂ) (ω : ℝ) :
    fourierTransform f ω =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * f t := by
  rw [fourierTransform_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, show (-2 * Real.pi * t * (ω / (2 * Real.pi)) : ℝ) = -(ω * t) by
    field_simp [Real.pi_ne_zero]]
  congr 2
  push_cast
  ring

/-! ### Two-sided Laplace transform (Eq. (1.2)) -/

/-- The two-sided (bilateral) Laplace integral transform of $f : \mathbb{R} \to \mathbb{C}$ at
complex frequency $s \in \mathbb{C}$:
$\pounds[f](s) = \int_{-\infty}^{\infty} e^{-s t} f(t)\,dt$. -/
noncomputable def twoSidedLaplaceTransform (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * f t

/-- Unfolding lemma for `twoSidedLaplaceTransform`. -/
theorem twoSidedLaplaceTransform_def (f : ℝ → ℂ) (s : ℂ) :
    twoSidedLaplaceTransform f s = ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * f t := by
  rfl

/-- Relation between the Fourier transform and the two-sided Laplace transform along the
imaginary axis $s = i\omega$:
$\mathcal{F}[f](\omega) = \frac{1}{\sqrt{2\pi}} \pounds[f](i\omega)$. -/
theorem fourierTransform_eq_inv_sqrt_two_pi_mul_twoSidedLaplace (f : ℝ → ℂ) (ω : ℝ) :
    fourierTransform f ω =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        twoSidedLaplaceTransform f (Complex.I * (ω : ℂ)) := by
  rw [fourierTransform_eq_integral, twoSidedLaplaceTransform_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [show -(Complex.I * (ω : ℂ)) * (t : ℂ) = -Complex.I * (ω : ℂ) * (t : ℂ) by ring]

/-- For a causal function $f : \mathbb{R} \to \mathbb{R}$ vanishing for $t < 0$, the two-sided
Laplace transform coincides with the unilateral complex Laplace transform
`LaplaceTransform.laplaceTransform`. -/
theorem twoSidedLaplaceTransform_eq_laplaceTransform_of_eq_zero_Iio {f : ℝ → ℝ}
    (hf : ∀ t < 0, f t = 0) (s : ℂ) :
    twoSidedLaplaceTransform (fun t ↦ (f t : ℂ)) s = LaplaceTransform.laplaceTransform f s := by
  rw [twoSidedLaplaceTransform_def, LaplaceTransform.laplaceTransform_def]
  have hind :
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) =
        Set.indicator (Ici (0 : ℝ))
          (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) := by
    ext t
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem ht]
    · have hlt : t < 0 := lt_of_not_ge ht
      rw [Set.indicator_of_notMem ht, hf t hlt, Complex.ofReal_zero, mul_zero]
  conv_lhs => rw [hind, integral_indicator measurableSet_Ici]
  exact setIntegral_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := (0 : ℝ))).symm

/-! ### Bilateral z-transform (Table 3 Row 11) -/

/-- The bilateral z-transform of a discrete-time signal $x : \mathbb{Z} \to \mathbb{C}$ at
$z \in \mathbb{C}$:
$Z\{x\}(z) = \sum_{n = -\infty}^{\infty} x[n] z^{-n}$. -/
noncomputable def bilateralZTransform (x : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, x n * z ^ (-n)

/-- Unfolding lemma for `bilateralZTransform`. -/
theorem bilateralZTransform_def (x : ℤ → ℂ) (z : ℂ) :
    bilateralZTransform x z = ∑' n : ℤ, x n * z ^ (-n) := by
  rfl

/-- Inside its region of convergence `Metric.eball 0 R \ Metric.closedBall 0 r`, a signal
satisfying `Complex.HasBilateralZTransformOn x X r R` has `bilateralZTransform x z = X z`. -/
theorem bilateralZTransform_eq_of_hasBilateralZTransformOn {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ}
    {R : ℝ≥0∞} (h : Complex.HasBilateralZTransformOn x X r R) {z : ℂ}
    (hz : z ∈ Metric.eball 0 R \ Metric.closedBall 0 r) :
    bilateralZTransform x z = X z := by
  rw [bilateralZTransform_def]
  exact (h.hasSum hz).tsum_eq

/-- Bilateral z-transform of the shifted discrete unit impulse $\delta[n + k]$ for $z \ne 0$:
$Z\{\delta[\cdot + k]\}(z) = z^k$. -/
theorem bilateralZTransform_unitImpulse_add (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    bilateralZTransform (fun n : ℤ ↦ Complex.unitImpulse (n + k)) z = z ^ k := by
  refine bilateralZTransform_eq_of_hasBilateralZTransformOn
    (Complex.hasBilateralZTransformOn_unitImpulse_add k) ⟨edist_lt_top z 0, ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-! ### Mellin transform (Table 3 Row 3) -/

/-- The Mellin integral transform of $f : \mathbb{R} \to \mathbb{C}$ at $s \in \mathbb{C}$:
$M[f](s) = \int_0^\infty x^{s - 1} f(x)\,dx$, defined directly via Mathlib's `mellin`. -/
noncomputable def mellinTransform (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  mellin f s

/-- Unfolding lemma for `mellinTransform`. -/
theorem mellinTransform_def (f : ℝ → ℂ) (s : ℂ) :
    mellinTransform f s = mellin f s := by
  rfl

/-- Integral representation of the Mellin transform (Table 3 Row 3):
$M[f](s) = \int_0^\infty x^{s - 1} f(x)\,dx$. -/
theorem mellinTransform_eq_integral (f : ℝ → ℂ) (s : ℂ) :
    mellinTransform f s = ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * f x := by
  rfl

/-- Mellin transform of the indicator function of $(0, 1]$ for $\mathrm{Re}(s) > 0$:
$M[\mathbf{1}_{(0, 1]}](s) = 1 / s$. -/
theorem mellinTransform_indicator_Ioc_one {s : ℂ} (hs : 0 < s.re) :
    mellinTransform (Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℂ))) s = 1 / s := by
  rw [mellinTransform_def]
  exact (hasMellin_one_Ioc hs).2

/-! ### Hankel transform (Table 3 Row 4) -/

/-- The Hankel integral transform of order $\nu \in \mathbb{R}$ of $f : \mathbb{R} \to \mathbb{R}$
at $s \in \mathbb{R}$:
$H_\nu[f](s) = \int_0^\infty r f(r) J_\nu(s r)\,dr$. -/
noncomputable def hankelTransform (ν : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r * f r * Real.besselJ ν (s * r)

/-- Unfolding lemma for `hankelTransform`. -/
theorem hankelTransform_def (ν : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    hankelTransform ν f s = ∫ r in Set.Ioi (0 : ℝ), r * f r * Real.besselJ ν (s * r) := by
  rfl

/-- For integer orders $n \in \mathbb{Z}$, coercing `hankelTransform (n : ℝ) f s` to $\mathbb{C}$
agrees with the canonical order-$n$ Hankel transform `MeasureTheory.hankelTransform`. -/
theorem ofReal_hankelTransform_int (n : ℤ) (f : ℝ → ℝ) (s : ℝ) :
    (hankelTransform (n : ℝ) f s : ℂ) =
      MeasureTheory.hankelTransform n (fun r ↦ (f r : ℂ)) s := by
  rw [hankelTransform_def, MeasureTheory.hankelTransform_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  push_cast
  rw [mul_comm s r]
  ring

/-- Order-$0$ Hankel transform (noting $-1 / 2 \le (0 : \mathbb{R})$) of
$r \mapsto r^{-1} e^{-a r}$ for $a > 0$:
$H_0[r \mapsto r^{-1} e^{-a r}](s) = (a^2 + s^2)^{-1/2}$. -/
theorem hankelTransform_zero_exp_neg_div {a : ℝ} (ha : 0 < a) (s : ℝ) :
    hankelTransform 0 (fun r ↦ r⁻¹ * Real.exp (-a * r)) s = (√(a ^ 2 + s ^ 2))⁻¹ := by
  rw [hankelTransform_def, ← realLaplaceTransform_besselJ_zero ha s,
    LaplaceTransform.realLaplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-! ### $\mathbb{M}$-transform (Table 3 Row 12) -/

/-- The $\mathbb{M}$-transform of $f : \mathbb{R} \to \mathbb{C}$ with parameters
$\rho \in \mathbb{C}$ ($\mathrm{Re}(\rho) \ge 0$), $m \in \mathbb{Z}_+$, $u \in \mathbb{C}$,
and $v \in \mathbb{R}_+$:
$\mathbb{M}_{\rho, m}[f](u, v) = \int_0^\infty \frac{e^{-u t} f(v t)}{(t^m + v^m)^\rho}\,dt$. -/
noncomputable def mTransform (ρ : ℂ) (m : ℕ) (f : ℝ → ℂ) (u : ℂ) (v : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    Complex.exp (-u * (t : ℂ)) * f (v * t) / (((t : ℂ) ^ m + (v : ℂ) ^ m) ^ ρ)

/-- Unfolding lemma for `mTransform`. -/
theorem mTransform_def (ρ : ℂ) (m : ℕ) (f : ℝ → ℂ) (u : ℂ) (v : ℝ) :
    mTransform ρ m f u v =
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-u * (t : ℂ)) * f (v * t) / (((t : ℂ) ^ m + (v : ℂ) ^ m) ^ ρ) := by
  rfl

/-- At $\rho = 0$ and $v = 1$, the $\mathbb{M}$-transform reduces to the complex unilateral
Laplace integral $\int_0^\infty e^{-u t} f(t)\,dt$. -/
theorem mTransform_zero_one (m : ℕ) (f : ℝ → ℂ) (u : ℂ) :
    mTransform 0 m f u 1 = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-u * (t : ℂ)) * f t := by
  rw [mTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [Complex.cpow_zero]

/-- At $\rho = 0$ and $v = 1$, the $\mathbb{M}$-transform of a real-valued function coerced to
$\mathbb{C}$ equals `LaplaceTransform.laplaceTransform f u`. -/
theorem mTransform_zero_one_ofReal (m : ℕ) (f : ℝ → ℝ) (u : ℂ) :
    mTransform 0 m (fun t ↦ (f t : ℂ)) u 1 = LaplaceTransform.laplaceTransform f u := by
  rw [mTransform_zero_one, LaplaceTransform.laplaceTransform_def]

/-- Integrability of the $\mathbb{M}$-transform integrand on $(0, \infty)$ for
$\mathrm{Re}(\rho) \ge 0$, $v > 0$, $\mathrm{Re}(u) > 0$, $t \mapsto f(v t)$ measurable and
bounded on $(0, \infty)$, and all $m \in \mathbb{N}$ (generalizing $m \in \mathbb{Z}_+$). -/
theorem integrableOn_mTransform_of_bounded {ρ : ℂ} (m : ℕ) {f : ℝ → ℂ} {u : ℂ} {v C : ℝ}
    (hρ : 0 ≤ ρ.re) (hv : 0 < v) (hu : 0 < u.re)
    (hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ f (v * t)) (volume.restrict (Ioi 0)))
    (hf_bound : ∀ t > 0, ‖f (v * t)‖ ≤ C) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-u * (t : ℂ)) * f (v * t) / (((t : ℂ) ^ m + (v : ℂ) ^ m) ^ ρ))
      (Ioi 0) := by
  have hden_cont : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) ^ m + (v : ℂ) ^ m) ^ ρ) (Ioi 0) := by
    refine ContinuousOn.cpow_const (by fun_prop) fun t ht ↦ ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_mem_slitPlane.mpr (add_pos (pow_pos ht m) (pow_pos hv m))
  have hexp_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-u * (t : ℂ)))
      (volume.restrict (Ioi 0)) := by
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-u * (t : ℂ))) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-u * (t : ℂ)) * f (v * t) / (((t : ℂ) ^ m + (v : ℂ) ^ m) ^ ρ))
      (volume.restrict (Ioi 0)) :=
    (hexp_meas.mul hf_meas).div₀ (hden_cont.aestronglyMeasurable measurableSet_Ioi)
  have hdom : IntegrableOn (fun t : ℝ ↦ (C / (v ^ m) ^ ρ.re) * Real.exp (-u.re * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).const_mul (C / (v ^ m) ^ ρ.re)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hden_pos : 0 < t ^ m + v ^ m :=
    add_pos (pow_pos ht m) (pow_pos hv m)
  have hden_norm : (v ^ m) ^ ρ.re ≤ ‖((t : ℂ) ^ m + (v : ℂ) ^ m) ^ ρ‖ := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Complex.norm_cpow_eq_rpow_re_of_pos hden_pos ρ]
    exact Real.rpow_le_rpow (pow_pos hv m).le (le_add_of_nonneg_left (pow_pos ht m).le) hρ
  have hvm_pos : 0 < (v ^ m) ^ ρ.re := Real.rpow_pos_of_pos (pow_pos hv m) ρ.re
  have hnum_le : ‖Complex.exp (-u * (t : ℂ)) * f (v * t)‖ ≤ C * Real.exp (-u.re * t) := by
    rw [norm_mul, Complex.norm_exp, show (-u * (t : ℂ)).re = -u.re * t by simp]
    exact (mul_le_mul_of_nonneg_left (hf_bound t ht) (Real.exp_nonneg _)).trans_eq
      (mul_comm _ C)
  rw [norm_div, div_le_iff₀ (hvm_pos.trans_le hden_norm)]
  calc
    ‖Complex.exp (-u * (t : ℂ)) * f (v * t)‖ ≤ C * Real.exp (-u.re * t) := hnum_le
    _ = (C / (v ^ m) ^ ρ.re * Real.exp (-u.re * t)) * (v ^ m) ^ ρ.re := by
      field_simp [hvm_pos.ne']
    _ ≤ (C / (v ^ m) ^ ρ.re * Real.exp (-u.re * t)) * ‖((t : ℂ) ^ m + (v : ℂ) ^ m) ^ ρ‖ := by
      have hC : 0 ≤ C := (norm_nonneg (f (v * t))).trans (hf_bound t ht)
      exact mul_le_mul_of_nonneg_left hden_norm (by positivity)

/-! ### Atangana–Kilicman transform (Table 3 Row 7) -/

/-- The Atangana–Kilicman integral transform of order $n \in \mathbb{N}$ of
$f : \mathbb{R} \to \mathbb{R}$ at $s \in \mathbb{R}$:
$M_n[f](s) = \int_0^\infty x^n e^{-x s} f(x)\,dx$. -/
noncomputable def atanganaKilicmanTransform (n : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-x * s) * f x

/-- Unfolding lemma for `atanganaKilicmanTransform`. -/
theorem atanganaKilicmanTransform_def (n : ℕ) (f : ℝ → ℝ) (s : ℝ) :
    atanganaKilicmanTransform n f s =
      ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-x * s) * f x := by
  rfl

/-- At order $n = 0$, the Atangana–Kilicman transform reduces to the unilateral real Laplace
transform `LaplaceTransform.realLaplaceTransform`. -/
theorem atanganaKilicmanTransform_zero (f : ℝ → ℝ) (s : ℝ) :
    atanganaKilicmanTransform 0 f s = LaplaceTransform.realLaplaceTransform f s := by
  rw [atanganaKilicmanTransform_def, LaplaceTransform.realLaplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [pow_zero, one_mul, show -x * s = -s * x by ring]

/-- At order $n = 0$, the Atangana–Kilicman transform agrees with the Shehu transform at
$u = 1$. -/
theorem atanganaKilicmanTransform_zero_eq_shehu (f : ℝ → ℝ) (s : ℝ) :
    atanganaKilicmanTransform 0 f s = shehuTransform f s 1 := by
  rw [atanganaKilicmanTransform_zero, shehuTransform_u_one]

/-- The order-$n$ Atangana–Kilicman transform of $f$ equals the real Laplace transform of
$x \mapsto x^n f(x)$. -/
theorem atanganaKilicmanTransform_eq_realLaplaceTransform_pow_mul (n : ℕ) (f : ℝ → ℝ) (s : ℝ) :
    atanganaKilicmanTransform n f s =
      LaplaceTransform.realLaplaceTransform (fun x ↦ x ^ n * f x) s := by
  rw [atanganaKilicmanTransform_def, LaplaceTransform.realLaplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [show -x * s = -s * x by ring]
  ring

end Papers.arxiv_1904_11370

end
