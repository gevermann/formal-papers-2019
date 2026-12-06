module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "Generalized Fourier
   transform applied to fractional derivatives and Quantum Statistics Distributions",
   arXiv:1912.11614 (v1), https://arxiv.org/abs/1912.11614. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_1912_11614.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Generalized Fourier Transforms of Quantum Statistics Distributions

This module formalizes the distributional Fourier transform theory for the one-dimensional
Fermi–Dirac and Bose–Einstein distribution functions at inverse temperature $\beta > 0$ (with
vanishing chemical potential $\mu = 0$) from Section III of Cyril Belardinelli, *Generalized Fourier
transform applied to fractional derivatives and Quantum Statistics Distributions*
(`arXiv:1912.11614v1`).

## Main declarations

* `Papers.arxiv_1912_11614.fermiDiracFun`, `Papers.arxiv_1912_11614.fermiDiracDist`:
  Fermi–Dirac weight $(e^{\beta x} + 1)^{-1}$ and its tempered distribution on $\mathbb{R}$.
* `Papers.arxiv_1912_11614.boseEinsteinFun`, `Papers.arxiv_1912_11614.halfCothFun`,
  `Papers.arxiv_1912_11614.boseEinsteinPV`,
  `Papers.arxiv_1912_11614.boseEinsteinFun_eq_neg_half_add_half_coth`,
  `Papers.arxiv_1912_11614.tendsto_boseEinsteinPV_trunc`: Bose–Einstein weight
  $(e^{\beta x} - 1)^{-1}$, $-1/2 + \frac{1}{2}\coth(\beta x / 2)$ decomposition, and principal
  value tempered distribution.
* `Papers.arxiv_1912_11614.tendsto_fermiDiracFun_atTop`,
  `Papers.arxiv_1912_11614.tendsto_fermiDiracDist_atTop`,
  `Papers.arxiv_1912_11614.tendsto_fourierPhysCLM_fermiDiracDist_atTop`: zero-temperature
  limits $\beta \to \infty$ to $\Theta(-x)$ and $\hat{\Theta}(-k)$.
* `Papers.arxiv_1912_11614.hasSum_fermiDirac_series`,
  `Papers.arxiv_1912_11614.hasSum_boseEinstein_series`: Mittag-Leffler partial-fraction series.
* `Papers.arxiv_1912_11614.fermiDiracSeriesFun`, `Papers.arxiv_1912_11614.fermiDiracSeriesPV`,
  `Papers.arxiv_1912_11614.fermiDiracFourierFun`, `Papers.arxiv_1912_11614.fermiDiracFourierPV`,
  `Papers.arxiv_1912_11614.boseEinsteinFourierFun`,
  `Papers.arxiv_1912_11614.boseEinsteinFourierPV`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_fermiDiracDist_eq_series`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_fermiDiracDist`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_boseEinsteinPV`: distributional Fourier transforms.

## Source correspondence

* `Generalized_Fourier_Fresnel.tex` (`arXiv:1912.11614v1`), Section III:
  * Section III definitions: `fermiDiracFun`, `fermiDiracDist`, `boseEinsteinFun`, `boseEinsteinPV`.
  * Eq. (20): `tendsto_fermiDiracFun_atTop`, `tendsto_fermiDiracDist_atTop`.
  * Eqs. (24)–(25): `fermiDiracSeriesPV`, `fourierPhysCLM_fermiDiracDist_eq_series`.
  * Eq. (26): `hasSum_fermiDirac_series`.
  * Eq. (28) and zero-temperature limit: `fermiDiracFourierPV`, `fourierPhysCLM_fermiDiracDist`,
    `tendsto_fourierPhysCLM_fermiDiracDist_atTop`.
  * Eq. (29): `hasSum_boseEinstein_series`, `boseEinsteinFourierPV`,
    `fourierPhysCLM_boseEinsteinPV`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal Real RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_1912_11614

/-! ### Analytic, Fubini, and partial-fraction helpers -/

private lemma norm_cexp_I_mul_real (a : ℝ) : ‖exp (I * (a : ℂ))‖ = 1 := by rw [norm_exp]; simp

private lemma norm_cexp_neg_I_mul_real (a : ℝ) : ‖exp (-I * (a : ℂ))‖ = 1 := by
  rw [norm_exp]; simp
private lemma setIntegral_Iio_neg_eq_Ioi (f : ℝ → ℂ) (ε : ℝ) :
    ∫ x in Iio (-ε), f x = ∫ x in Ioi ε, f (-x) := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self (fun t : ℝ ↦ (Iio (-ε)).indicator f t) volume]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : ε < x <;> simp [hx, show (-x < -ε) ↔ ε < x from neg_lt_neg_iff]
private lemma integral_Iic_zero_eq_Ioi_neg (f : ℝ → ℂ) :
    ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f (-x) := by
  rw [integral_Iic_eq_integral_Iio (μ := volume) (f := f) (x := 0),
    show (0 : ℝ) = -0 from neg_zero.symm, setIntegral_Iio_neg_eq_Ioi f 0, neg_zero]
private lemma integral_odd_mul_eq_Ioi {g : ℝ → ℂ}
    (hg_int : ∀ φ : 𝓢(ℝ, ℂ), Integrable (fun x : ℝ ↦ g x * φ x))
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, g x * φ x) = ∫ x in Ioi (0 : ℝ), g x * (φ x - φ (-x)) := by
  have hsplit : (∫ x : ℝ, g x * φ x) =
      (∫ x in Iic (0 : ℝ), g x * φ x) + ∫ x in Ioi (0 : ℝ), g x * φ x := by
    rw [← setIntegral_univ, ← Iic_union_Ioi]
    exact setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_int φ).integrableOn (hg_int φ).integrableOn
  have hneg : (∫ x in Iic (0 : ℝ), g x * φ x) = -(∫ x in Ioi (0 : ℝ), g x * φ (-x)) := by
    rw [integral_Iic_zero_eq_Ioi_neg, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp only [hg_odd]; ring
  rw [hsplit, hneg, add_comm, ← sub_eq_add_neg]
  have hrefl_eq : (fun x : ℝ ↦ g x * φ (-x)) = fun x : ℝ ↦ g x * (reflectSchwartzCLM φ) x :=
    funext fun x ↦ by simp [reflectSchwartzCLM_apply]
  rw [hrefl_eq, ← integral_sub ((hg_int φ).integrableOn (s := Ioi (0 : ℝ)))
    ((hg_int (reflectSchwartzCLM φ)).integrableOn (s := Ioi (0 : ℝ)))]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
    simp only [reflectSchwartzCLM_apply]; ring
private lemma integrable_schwartz_mul_abs (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun k : ℝ ↦ |k| * ‖φ k‖) := by
  refine ((SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ (k : ℂ)) φ).integrable
    (μ := volume)).norm.congr (Eventually.of_forall fun k ↦ ?_)
  dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_coord_complex, norm_smul,
    norm_real, Real.norm_eq_abs]
private lemma integral_odd_mul_of_norm_le_mul_abs {g : ℝ → ℂ} (hg : Measurable g)
    {C0 : ℝ} (hb : ∀ k : ℝ, ‖g k‖ ≤ C0 * |k|) (hg_odd : ∀ x : ℝ, g (-x) = -g x)
    (φ : 𝓢(ℝ, ℂ)) : (∫ x : ℝ, g x * φ x) = ∫ x in Ioi (0 : ℝ), g x * (φ x - φ (-x)) := by
  refine integral_odd_mul_eq_Ioi (fun ψ ↦ ?_) hg_odd φ
  refine ((integrable_schwartz_mul_abs ψ).const_mul C0).mono'
    (hg.mul ψ.continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun k ↦ ?_)
  rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg (ψ k))
private lemma summable_one_add_sq_inv : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
private lemma abs_div_sq_add_sq_le {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    |k / (ε ^ 2 + k ^ 2)| ≤ (2 * ε)⁻¹ := by
  have hp : 0 < ε ^ 2 + k ^ 2 := by positivity
  rw [abs_div, abs_of_pos hp, ← one_div, div_le_div_iff₀ hp (by positivity), one_mul]
  nlinarith [sq_nonneg (ε - |k|), sq_abs k]
private lemma integrableOn_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ ↦ -Real.exp (-a * t) / a) (l := 0)
    (fun x _ ↦ ?_) (fun x _ ↦ (Real.exp_pos _).le) ?_
  · have hd : HasDerivAt (fun t : ℝ ↦ -Real.exp (-a * t) / a) (-(Real.exp (-a * x) * (-a)) / a) x :=
      (((Real.hasDerivAt_exp (-a * x)).comp x
        (((hasDerivAt_id x).const_mul (-a)).congr_deriv (mul_one (-a)))).neg).div_const a
    exact (by field_simp [ha.ne'] : -(Real.exp (-a * x) * (-a)) / a = Real.exp (-a * x)) ▸ hd
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).neg.div_const a
private lemma integrableOn_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ exp (-z * (x : ℂ))) (Ioi 0) := by
  refine (integrableOn_Ioi_exp_neg_mul hz).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_exp]; simp [mul_comm]
private lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    ∫ x in Ioi (0 : ℝ), exp (-z * (x : ℂ)) = z⁻¹ := by
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(exp (-z * (t : ℂ)) / z)) (exp (-z * (x : ℂ))) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ -(exp (-z * (t : ℂ)) / z))
        (-(exp (-z * (x : ℂ)) * (-z) / z)) x := (((hasDerivAt_exp (-z * (x : ℂ))).comp x
        (((ofRealCLM.hasDerivAt (x := x)).const_mul (-z)).congr_deriv (mul_one (-z)))).div_const
          z).neg
    exact (by field_simp [hzne] : -(exp (-z * (x : ℂ)) * (-z) / z) = exp (-z * (x : ℂ))) ▸ h2
  have ht : Tendsto (fun t : ℝ ↦ -(exp (-z * (t : ℂ)) / z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn : (fun t : ℝ ↦ ‖-(exp (-z * (t : ℂ)) / z)‖) = fun t : ℝ ↦ Real.exp (-z.re * t) / ‖z‖ :=
      funext fun t ↦ by rw [norm_neg, norm_div, norm_exp]; simp [mul_comm]
    rw [hn]; simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))).div_const ‖z‖
  simpa [ofReal_zero, mul_zero, exp_zero, one_div] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_Ioi_cexp_neg_mul hz) ht
private lemma mul_exp_neg_mul_le {a x : ℝ} (ha : 0 < a) :
    x * Real.exp (-a * x) ≤ (2 / a) * Real.exp (-(a / 2) * x) := by
  have h1 : a / 2 * x ≤ Real.exp (a / 2 * x) := by linarith [Real.add_one_le_exp (a / 2 * x)]
  calc x * Real.exp (-a * x) = 2 / a * Real.exp (-a * x) * (a / 2 * x) := by field_simp [ha.ne']
    _ ≤ 2 / a * Real.exp (-a * x) * Real.exp (a / 2 * x) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 / a) * Real.exp (-(a / 2) * x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma integrableOn_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x)) (Ioi 0) := by
  refine ((integrableOn_Ioi_exp_neg_mul (half_pos ha)).const_mul (2 / a)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg hx.le (Real.exp_pos _).le)]; exact mul_exp_neg_mul_le ha
private lemma integral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-a * x) = (a ^ 2)⁻¹ := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -((a * t + 1) / a ^ 2) * Real.exp (-a * t))
        (x * Real.exp (-a * x)) x := fun x _ ↦ by
    have h1 := ((((hasDerivAt_id x).const_mul a).add_const 1).div_const (a ^ 2)).neg
    have h2 := (Real.hasDerivAt_exp (-a * x)).comp x
      (((hasDerivAt_id x).const_mul (-a)).congr_deriv (mul_one (-a)))
    exact (by field_simp [ha.ne']; ring : -(a * 1 / a ^ 2) * Real.exp (-a * x) +
      -((a * x + 1) / a ^ 2) * (Real.exp (-a * x) * (-a)) = x * Real.exp (-a * x)) ▸ h1.mul h2
  have ht : Tendsto (fun t : ℝ ↦ -((a * t + 1) / a ^ 2) * Real.exp (-a * t)) atTop (𝓝 0) := by
    rw [show (fun t : ℝ ↦ -((a * t + 1) / a ^ 2) * Real.exp (-a * t)) =
      fun t : ℝ ↦ -(1 / a) * (t * Real.exp (-a * t)) - (1 / a ^ 2) * Real.exp (-a * t) from
      funext fun t ↦ by field_simp [ha.ne']; ring]
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-a * t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((mul_zero (2 / a)) ▸ (((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (half_pos ha)))).const_mul (2 / a)).congr (fun _ ↦ rfl)))
        (eventually_ge_atTop (0 : ℝ) |>.mono fun _ ht ↦ mul_nonneg ht (Real.exp_pos _).le)
        (Eventually.of_forall fun _ ↦ mul_exp_neg_mul_le ha)
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    exact (by ring : -(1 / a) * (0 : ℝ) - (1 / a ^ 2) * 0 = 0) ▸
      (h1.const_mul (-(1 / a))).sub (h2.const_mul (1 / a ^ 2))
  simpa [one_div] using integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_Ioi_mul_exp_neg_mul ha) ht
private lemma norm_cexp_I_sub_cexp_neg_I (t : ℝ) :
    ‖exp (I * (t : ℂ)) - exp (-I * (t : ℂ))‖ ≤ 2 * |t| := by
  have h1 : exp (I * (t : ℂ)) - exp (-I * (t : ℂ)) = 2 * I * (Real.sin t : ℂ) := by
    rw [show I * (t : ℂ) = (t : ℂ) * I by ring, show -I * (t : ℂ) = ((-t : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [ofReal_neg, cos_neg, sin_neg]; push_cast; ring
  rw [h1, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
private lemma norm_cexp_neg_I_sub_cexp_I_pos {x : ℝ} (hx : 0 < x) (k : ℝ) :
    ‖exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ))‖ ≤ 2 * (|k| * x) := by
  have hrew : exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ)) =
      -(exp (I * ((k * x : ℝ) : ℂ)) - exp (-I * ((k * x : ℝ) : ℂ))) := by
    rw [neg_sub]; congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hrew, norm_neg]
  exact (norm_cexp_I_sub_cexp_neg_I (k * x)).trans_eq (by rw [abs_mul, abs_of_pos hx])
private lemma integrable_schwartz_step_mul (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (if x < 0 then (1 : ℂ) else 0) * φ x) := by
  have hm : Measurable (fun x : ℝ ↦ if x < 0 then (1 : ℂ) else 0) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  refine (φ.integrable (μ := volume)).norm.mono'
    (hm.mul φ.continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]; by_cases hx : x < 0 <;> simp [hx]
private lemma integrableOn_Ioi_odd_of_norm_le_mul_abs {g : ℝ → ℂ} (hg : Measurable g)
    {C0 : ℝ} (hb : ∀ k : ℝ, ‖g k‖ ≤ C0 * |k|) (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun k : ℝ ↦ g k * (φ k - φ (-k))) (Ioi 0) := by
  refine (((integrable_schwartz_mul_abs φ).add
    (integrable_schwartz_mul_abs (reflectSchwartzCLM φ))).const_mul C0).integrableOn.mono'
    (hg.mul (φ.continuous.sub (φ.continuous.comp continuous_neg)).measurable).aestronglyMeasurable
    (Eventually.of_forall fun k ↦ ?_)
  simp only [Pi.add_apply, reflectSchwartzCLM_apply]; rw [norm_mul]
  calc ‖g k‖ * ‖φ k - φ (-k)‖ ≤ (C0 * |k|) * (‖φ k‖ + ‖φ (-k)‖) :=
        mul_le_mul (hb k) (norm_sub_le _ _) (norm_nonneg _) ((norm_nonneg (g k)).trans (hb k))
    _ = C0 * (|k| * ‖φ k‖ + |k| * ‖φ (-k)‖) := by ring
private lemma integrableOn_Ioi_odd_pv_zero {g : ℝ → ℂ} {c M C : ℝ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_small : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ c / x + M)
    (hg_large : ∀ x ∈ Ioi (1 : ℝ), ‖g x‖ ≤ C * (1 + x) ^ 0) (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ g x * (φ x - φ (-x))) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono'
      (integrableOn_const (hs := by simp) (C := 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ))
      ((hg_meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).mul
        ((φ.continuous.sub (φ.continuous.comp continuous_neg)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; have hx0 : 0 < x := hx.1
    have hbound : ∀ t : ℝ, ‖fderiv ℝ (φ : ℝ → ℂ) t 1‖ ≤ SchwartzMap.seminorm ℝ 0 1 φ := fun t ↦ by
      have h1 := φ.le_seminorm ℝ 0 1 t; rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at h1
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using h1)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (φ.differentiableAt (x := t)).hasDerivAt.hasDerivWithinAt)
      (fun t _ ↦ hbound t) convex_univ (x := -x) (y := x) trivial trivial
    rw [show ‖x - -x‖ = 2 * x by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat, abs_of_pos hx0]]
      at hmvt; rw [norm_mul]
    calc ‖g x‖ * ‖φ x - φ (-x)‖ ≤ (c / x + M) * (SchwartzMap.seminorm ℝ 0 1 φ * (2 * x)) :=
          mul_le_mul (hg_small x hx) hmvt (norm_nonneg _) (add_nonneg (div_nonneg hc hx0.le) hM)
      _ = 2 * (c + M * x) * SchwartzMap.seminorm ℝ 0 1 φ := by field_simp [hx0.ne']
      _ ≤ 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ := by
          have : M * x ≤ M * 1 := mul_le_mul_of_nonneg_left hx.2 hM
          nlinarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 1) φ]
  · refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (2 * C * SchwartzMap.seminorm ℝ 2 0 φ))
      ((hg_meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)).mul
        ((φ.continuous.sub (φ.continuous.comp continuous_neg)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hφ_b : ∀ y : ℝ, ‖y‖ = x → ‖φ y‖ ≤ SchwartzMap.seminorm ℝ 2 0 φ * x ^ (-2 : ℝ) :=
      fun y hy ↦ by
        have hsem := φ.le_seminorm ℝ 2 0 y; rw [hy, iteratedFDeriv_zero_eq_comp] at hsem
        simp only [Function.comp_apply, LinearIsometryEquiv.norm_map] at hsem
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast,
          ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx0 _), mul_comm]; exact hsem
    have hsub : ‖φ x - φ (-x)‖ ≤ 2 * SchwartzMap.seminorm ℝ 2 0 φ * x ^ (-2 : ℝ) :=
      (norm_sub_le _ _).trans (by
        linarith [hφ_b x (Real.norm_of_nonneg hx0.le),
          hφ_b (-x) (by rw [Real.norm_eq_abs, abs_neg, abs_of_pos hx0])])
    rw [norm_mul]
    calc ‖g x‖ * ‖φ x - φ (-x)‖ ≤ C * (2 * SchwartzMap.seminorm ℝ 2 0 φ * x ^ (-2 : ℝ)) :=
          mul_le_mul (by simpa using hg_large x hx) hsub (norm_nonneg _) hC
      _ = 2 * C * SchwartzMap.seminorm ℝ 2 0 φ * x ^ (-2 : ℝ) := by ring
private lemma integrableOn_Ioi_pvInv_diff (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun k : ℝ ↦ ((k : ℂ))⁻¹ * (φ k - φ (-k))) (Ioi 0) := by
  have hc : ContinuousOn (fun k : ℝ ↦ ((k : ℂ))⁻¹) (Ioi 0) := fun k hk ↦
    (continuous_ofReal.continuousAt.inv₀
      (ofReal_ne_zero.mpr (mem_Ioi.mp hk).ne')).continuousWithinAt
  exact integrableOn_Ioi_odd_pv_zero zero_le_one le_rfl zero_le_one
    (hc.aestronglyMeasurable measurableSet_Ioi)
    (fun _ hk ↦ by rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hk.1, add_zero, one_div])
    (fun _ hk ↦ by
      rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hk),
        pow_zero, mul_one]; exact inv_le_one_of_one_le₀ hk.le) φ
private lemma integral_L1_mul_fourierPhysCLM {f : ℝ → ℂ} (hf : Integrable f) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, f x * SchwartzMap.fourierPhysCLM ℝ ℂ φ x) =
      ∫ k : ℝ, (∫ x : ℝ, f x * exp (-I * (x : ℂ) * (k : ℂ))) * φ k := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      f p.1 * (exp (-I * (p.1 : ℂ) * (p.2 : ℂ)) * φ p.2)) (volume.prod volume) := by
    refine (hf.norm.mul_prod (φ.integrable (μ := volume)).norm).mono'
      ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul (by fun_prop))
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, show -I * (p.1 : ℂ) * (p.2 : ℂ) =
      -I * ((p.1 * p.2 : ℝ) : ℂ) by push_cast; ring, norm_cexp_neg_I_mul_real, one_mul]
  calc (∫ x : ℝ, f x * SchwartzMap.fourierPhysCLM ℝ ℂ φ x)
      = ∫ x : ℝ, f x * ∫ k : ℝ, exp (-I * (x : ℂ) * (k : ℂ)) * φ k := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [SchwartzMap.fourierPhysCLM_apply_eq_integral]; congr 1
        exact integral_congr_ae (Eventually.of_forall fun k ↦ by
          simp [smul_eq_mul, mul_comm, mul_left_comm])
    _ = ∫ x : ℝ, ∫ k : ℝ, f x * (exp (-I * (x : ℂ) * (k : ℂ)) * φ k) := by
        simp_rw [integral_const_mul]
    _ = ∫ k : ℝ, ∫ x : ℝ, f x * (exp (-I * (x : ℂ) * (k : ℂ)) * φ k) :=
        integral_integral_swap hprod
    _ = ∫ k : ℝ, (∫ x : ℝ, f x * exp (-I * (x : ℂ) * (k : ℂ))) * φ k := by
        simp_rw [← integral_mul_const]; exact integral_congr_ae (Eventually.of_forall fun k ↦
          integral_congr_ae (Eventually.of_forall fun x ↦ by ring))
private lemma integral_Ioi_series_laplace_sub {c : ℕ → ℂ} (hc : ∀ n : ℕ, ‖c n‖ ≤ 1)
    {β k : ℝ} (hβ : 0 < β) :
    (∫ x in Ioi (0 : ℝ), (∑' n : ℕ, c n * exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ)) * (x : ℂ)) *
        (exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ))))) =
      -(2 * I * (k : ℂ)) * ∑' n : ℕ, c n / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2) := by
  let F : ℕ → ℝ → ℂ := fun n x ↦ c n * exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ)) * (x : ℂ)) *
      (exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ)))
  have hF_norm_le : ∀ (n : ℕ) {x : ℝ}, 0 < x →
      ‖F n x‖ ≤ (2 * |k|) * (x * Real.exp (-(β * (n + 1 : ℝ)) * x)) := fun n {x} hx0 ↦ by
    dsimp only [F]; rw [norm_mul, norm_mul, norm_exp,
      show (-((β : ℂ) * ((n + 1 : ℕ) : ℂ)) * (x : ℂ)).re = -(β * (n + 1 : ℝ)) * x by simp]
    calc ‖c n‖ * Real.exp (-(β * (n + 1 : ℝ)) * x) *
            ‖exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ))‖
        ≤ 1 * Real.exp (-(β * (n + 1 : ℝ)) * x) * (2 * (|k| * x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)
            (norm_cexp_neg_I_sub_cexp_I_pos hx0 k) (norm_nonneg _) (by positivity)
      _ = (2 * |k|) * (x * Real.exp (-(β * (n + 1 : ℝ)) * x)) := by ring
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi 0) := fun n ↦ by
    refine ((integrableOn_Ioi_mul_exp_neg_mul (by positivity : 0 < β * (n + 1 : ℝ))).const_mul
      (2 * |k|)).mono' (by dsimp only [F]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hF_norm_le n hx
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    refine (summable_one_add_sq_inv.mul_left (2 * |k| / β ^ 2)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hbn : 0 < β * (n + 1 : ℝ) := by positivity
    calc ∫ x in Ioi (0 : ℝ), ‖F n x‖
        ≤ ∫ x in Ioi (0 : ℝ), (2 * |k|) * (x * Real.exp (-(β * (n + 1 : ℝ)) * x)) :=
          setIntegral_mono_on (hF_int n).norm
            ((integrableOn_Ioi_mul_exp_neg_mul hbn).const_mul (2 * |k|))
            measurableSet_Ioi fun x hx ↦ hF_norm_le n hx
      _ = (2 * |k| / β ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
          rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul hbn]
          field_simp [hβ.ne', (show (n + 1 : ℝ) ≠ 0 by positivity)]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hterm_int : ∀ n : ℕ, (∫ x in Ioi (0 : ℝ), F n x) =
      -(2 * I * (k : ℂ)) * (c n / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)) := fun n ↦ by
    have hz1 : 0 < ((β : ℂ) * ((n + 1 : ℕ) : ℂ) + I * (k : ℂ)).re := by
      simp only [add_re, mul_re, ofReal_re, natCast_re, ofReal_im, natCast_im, mul_zero,
        sub_zero, I_re, zero_mul, I_im, sub_self, add_zero]; positivity
    have hz2 : 0 < ((β : ℂ) * ((n + 1 : ℕ) : ℂ) - I * (k : ℂ)).re := by
      simp only [sub_re, mul_re, ofReal_re, natCast_re, ofReal_im, natCast_im, mul_zero,
        sub_zero, I_re, zero_mul, I_im, sub_self, sub_zero]; positivity
    have hrew : (∫ x in Ioi (0 : ℝ), F n x) = c n * ((∫ x in Ioi (0 : ℝ),
            exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ) + I * (k : ℂ)) * (x : ℂ))) - ∫ x in Ioi (0 : ℝ),
            exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ) - I * (k : ℂ)) * (x : ℂ))) := by
      rw [← integral_sub (integrableOn_Ioi_cexp_neg_mul hz1) (integrableOn_Ioi_cexp_neg_mul hz2),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [F]; rw [mul_assoc, mul_sub, ← exp_add, ← exp_add]; congr 2 <;> congr 1 <;> ring
    rw [hrew, integral_Ioi_cexp_neg_mul hz1, integral_Ioi_cexp_neg_mul hz2]
    have hd1 : ((β : ℂ) * ((n + 1 : ℕ) : ℂ) + I * (k : ℂ)) ≠ 0 :=
      fun h ↦ by rw [h] at hz1; simp at hz1
    have hd2 : ((β : ℂ) * ((n + 1 : ℕ) : ℂ) - I * (k : ℂ)) ≠ 0 :=
      fun h ↦ by rw [h] at hz2; simp at hz2
    have hden : ((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast ofReal_ne_zero.mpr
        (by positivity : (0 : ℝ) < (β * ((n + 1 : ℕ) : ℝ)) ^ 2 + k ^ 2).ne'
    have hden2 : (β : ℂ) ^ 2 * ((n + 1 : ℕ) : ℂ) ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by
      convert hden using 1; ring
    field_simp [hd1, hd2, hden, hden2]; ring_nf; rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]; ring
  simp_rw [hterm_int]; rw [tsum_mul_left]
private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f i = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ac_rfl
private lemma cot_half_sub_cot {w : ℂ} (h1 : sin (w / 2) ≠ 0) :
    cot (w / 2) - cot w = (sin w)⁻¹ := by
  have hsin2 : sin w = 2 * sin (w / 2) * cos (w / 2) := by
    simpa [mul_div_cancel₀ w two_ne_zero] using sin_two_mul (w / 2)
  have hcos2 : cos w = 2 * cos (w / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ w two_ne_zero] using cos_two_mul (w / 2)
  rw [cot, cot, hsin2, hcos2]; field_simp [h1]; ring
private lemma im_I_mul_div_mem_integerComplement {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0) :
    (I * (k : ℂ) / (β : ℂ)) ∈ integerComplement := by
  rintro ⟨n, hn⟩; have him := congrArg Complex.im hn
  have hlhs : (I * (k : ℂ) / (β : ℂ)).im = k / β := by
    rw [show I * (k : ℂ) / (β : ℂ) = (((k / β : ℝ) : ℂ)) * I by push_cast; ring,
      mul_I_im, ofReal_re]
  rw [hlhs, intCast_im] at him; exact div_ne_zero hk hβ.ne' him.symm
private lemma inv_sub_add_inv_add {w m : ℂ} (h1 : w - m ≠ 0) (h2 : w + m ≠ 0) :
    (w - m)⁻¹ + (w + m)⁻¹ = 2 * w / (w ^ 2 - m ^ 2) := by
  rw [show w ^ 2 - m ^ 2 = (w - m) * (w + m) by ring]; field_simp [h1, h2]; ring
private lemma hasSum_alt_cotTerm {z : ℂ} (hz : z ∈ integerComplement)
    (hz2 : z / 2 ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (2 * z / (z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2)))
      ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * z) - z⁻¹) := by
  let a : ℕ → ℂ := fun n ↦ 2 * z / (z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2)
  have hne : ∀ {w : ℂ}, w ∈ integerComplement → ∀ m : ℕ,
      w - ((m + 1 : ℕ) : ℂ) ≠ 0 ∧ w + ((m + 1 : ℕ) : ℂ) ≠ 0 := fun hw m ↦
    ⟨by simpa [sub_eq_add_neg] using integerComplement_add_ne_zero hw (-((m + 1 : ℕ) : ℤ)),
      integerComplement_add_ne_zero hw ((m + 1 : ℕ) : ℤ)⟩
  have ha_eq : ∀ n : ℕ, cotTerm z n = a n := fun n ↦ by
    unfold cotTerm; simp only [one_div, ← Nat.cast_succ]
    exact inv_sub_add_inv_add (hne hz n).1 (hne hz n).2
  have ha2_eq : ∀ n : ℕ, cotTerm (z / 2) n = 2 * a (2 * n + 1) := fun n ↦ by
    obtain ⟨h1, h2⟩ := hne hz2 n; unfold cotTerm; simp only [one_div, ← Nat.cast_succ]
    rw [inv_sub_add_inv_add h1 h2]; dsimp only [a]
    have hcast : ((2 * n + 1 + 1 : ℕ) : ℂ) = 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    have hden2 : (z / 2) ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 :=
      fun h ↦ mul_ne_zero h1 h2 (by linear_combination h)
    have hden : z ^ 2 - (2 * ((n + 1 : ℕ) : ℂ)) ^ 2 ≠ 0 :=
      fun h ↦ mul_ne_zero h1 h2 (by linear_combination (1 / 4 : ℂ) * h)
    rw [hcast]; field_simp [hden, hden2]
  let b : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * a n
  have hb_sum : Summable b := by
    refine (summable_one_add_sq_inv.mul_left (4 * ‖z‖)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (⌈2 * ‖z‖⌉₊ + 1)] with n hn
    have hzn : 2 * ‖z‖ ≤ (n + 1 : ℝ) := by
      have h1 : (⌈2 * ‖z‖⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.le_ceil (2 * ‖z‖)]
    have hzsq : ‖z ^ 2‖ ≤ (1 / 2 : ℝ) * (n + 1 : ℝ) ^ 2 := by
      rw [norm_pow]; nlinarith [norm_nonneg z]
    have hden : (1 / 2 : ℝ) * (n + 1 : ℝ) ^ 2 ≤ ‖z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2‖ := by
      have hrev := norm_sub_norm_le (((n + 1 : ℕ) : ℂ) ^ 2) (z ^ 2)
      rw [norm_sub_rev, norm_pow, Complex.norm_natCast] at hrev
      push_cast at hrev hzsq ⊢; linarith
    have hden_pos : 0 < ‖z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2‖ := by
      push_cast at hden ⊢; linarith [sq_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hbn : ‖b n‖ = 2 * ‖z‖ / ‖z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2‖ := by simp [b, a]
    rw [hbn, ← div_eq_mul_inv, div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith [norm_nonneg z]
  have h2_tendsto : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      (fun m ↦ ⟨m, by omega⟩)
  have hlim1 := (hb_sum.hasSum.tendsto_sum_nat.comp h2_tendsto).congr (sum_range_two_mul b)
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (b (2 * k) + b (2 * k + 1)))
      atTop (𝓝 ((∑' n : ℕ, 2 * a (2 * n + 1)) - ∑' n : ℕ, a n)) := by
    refine (((summable_cotTerm hz2).congr ha2_eq).hasSum.tendsto_sum_nat.sub
      ((((summable_cotTerm hz).congr ha_eq).hasSum.tendsto_sum_nat.comp h2_tendsto).congr
        (sum_range_two_mul a))).congr fun N ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_add, pow_add, pow_mul]; norm_num
    simp only [b, h1, h2]; ring
  have htsum : ∑' n : ℕ, b n = (Real.pi : ℂ) / sin ((Real.pi : ℂ) * z) - z⁻¹ := by
    rw [tendsto_nhds_unique hlim1 hlim2, ← tsum_congr ha2_eq, ← cot_series_rep' hz2,
      ← tsum_congr ha_eq, ← cot_series_rep' hz, ← mul_div_assoc]
    have hcot := cot_half_sub_cot (w := (Real.pi : ℂ) * z)
      (by simpa [mul_div_assoc] using sin_pi_mul_ne_zero hz2)
    calc (Real.pi : ℂ) * cot ((Real.pi : ℂ) * z / 2) - 1 / (z / 2) -
            ((Real.pi : ℂ) * cot ((Real.pi : ℂ) * z) - 1 / z)
        = (Real.pi : ℂ) * (cot ((Real.pi : ℂ) * z / 2) - cot ((Real.pi : ℂ) * z)) - z⁻¹ := by ring
      _ = (Real.pi : ℂ) / sin ((Real.pi : ℂ) * z) - z⁻¹ := by rw [hcot, div_eq_mul_inv]
  exact htsum ▸ hb_sum.hasSum
/-! ### Fermi–Dirac and Bose–Einstein functions and tempered distributions -/

/-- The Fermi–Dirac weight $F_{\mathrm{FD}}(x) = (e^{\beta x} + 1)^{-1}$ at inverse temperature
$\beta$. -/
def fermiDiracFun (β x : ℝ) : ℂ := (exp ((β : ℂ) * (x : ℂ)) + 1)⁻¹
/-- Definitional unfolding of `fermiDiracFun`. -/
theorem fermiDiracFun_def (β x : ℝ) :
    fermiDiracFun β x = (exp ((β : ℂ) * (x : ℂ)) + 1)⁻¹ := by unfold fermiDiracFun; rfl
@[simp, grind =]
theorem fermiDiracFun_apply (β x : ℝ) :
    fermiDiracFun β x = (exp ((β : ℂ) * (x : ℂ)) + 1)⁻¹ := fermiDiracFun_def β x
/-- Pointwise uniform bound `‖fermiDiracFun β x‖ ≤ 1` for all `β, x : ℝ`. -/
theorem norm_fermiDiracFun_le_one (β x : ℝ) : ‖fermiDiracFun β x‖ ≤ 1 := by
  have hreal : fermiDiracFun β x = (((Real.exp (β * x) + 1)⁻¹ : ℝ) : ℂ) := by
    rw [fermiDiracFun_def, ← ofReal_mul, ← ofReal_exp]; push_cast; rfl
  rw [hreal, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (β * x)])
lemma fermiDiracFun_measurable (β : ℝ) : Measurable (fermiDiracFun β) :=
  ((continuous_exp.comp (continuous_const.mul continuous_ofReal)).add
    continuous_const).measurable.inv
private lemma integrable_fermiDiracFun_mul (β : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ fermiDiracFun β x * φ x) := (φ.integrable (μ := volume)).norm.mono'
    ((fermiDiracFun_measurable β).mul φ.continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_fermiDiracFun_le_one β x))
/-- The Fermi–Dirac tempered distribution $\varphi \mapsto \int_{\mathbb{R}} (e^{\beta x} +
1)^{-1}\varphi(x)\,dx$. -/
def fermiDiracDist (β : ℝ) (_hβ : 0 < β) : 𝓢'(ℝ, ℂ) :=
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ : 𝓢(ℝ, ℂ) ↦ ∫ x : ℝ, fermiDiracFun β x * φ x
      map_add' := fun φ ψ ↦ by
        simp_rw [add_apply, mul_add]
        exact integral_add (integrable_fermiDiracFun_mul β φ) (integrable_fermiDiracFun_mul β ψ)
      map_smul' := fun a φ ↦ by
        simp_rw [smul_apply, smul_eq_mul, mul_left_comm (fermiDiracFun β _)]
        rw [integral_const_mul]; rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ ℝ ℂ)
        (norm_withSeminorms ℝ ℂ) (L.restrictScalars ℝ) fun _ ↦
        ⟨{(0, 0), (2, 0)}, ⟨8, by norm_num⟩, fun φ ↦ ?_⟩
      set S := ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ
      have hs0 : SchwartzMap.seminorm ℝ 0 0 φ ≤ S := Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ) (by simp : (0, 0) ∈ _)) φ
      have hs2 : SchwartzMap.seminorm ℝ 2 0 φ ≤ S := Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ) (by simp : (2, 0) ∈ _)) φ
      change ‖∫ x : ℝ, fermiDiracFun β x * φ x‖ ≤ 8 * S
      calc ‖∫ x : ℝ, fermiDiracFun β x * φ x‖ ≤ ∫ x : ℝ, ‖fermiDiracFun β x * φ x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, (2 * S) * (1 + x ^ 2)⁻¹ := by
            refine integral_mono (integrable_fermiDiracFun_mul β φ).norm
              (integrable_inv_one_add_sq.const_mul _) fun x ↦ ?_
            have h0 : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
              simpa [iteratedFDeriv_zero_eq_comp] using φ.le_seminorm ℝ 0 0 x
            have h2 : x ^ 2 * ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 2 0 φ := by
              simpa [Real.norm_eq_abs, sq_abs, iteratedFDeriv_zero_eq_comp] using
                φ.le_seminorm ℝ 2 0 x
            rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            calc ‖fermiDiracFun β x‖ * ‖φ x‖ * (1 + x ^ 2) ≤ 1 * ‖φ x‖ * (1 + x ^ 2) := by
                  gcongr; exact norm_fermiDiracFun_le_one β x
              _ = ‖φ x‖ + x ^ 2 * ‖φ x‖ := by ring
              _ ≤ 2 * S := by linarith
        _ = 2 * S * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
        _ ≤ 8 * S := by
            have hS : 0 ≤ S := (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ).trans hs0
            nlinarith [Real.pi_le_four] }
/-- Definitional unfolding of `fermiDiracDist`. -/
theorem fermiDiracDist_def (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    fermiDiracDist β hβ φ = ∫ x : ℝ, fermiDiracFun β x * φ x := by unfold fermiDiracDist; rfl
@[simp, grind =]
theorem fermiDiracDist_apply (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    fermiDiracDist β hβ φ = ∫ x : ℝ, fermiDiracFun β x * φ x := fermiDiracDist_def β hβ φ
/-- The Bose–Einstein weight $F_{\mathrm{BE}}(x) = (e^{\beta x} - 1)^{-1}$ at inverse temperature
$\beta$. -/
def boseEinsteinFun (β x : ℝ) : ℂ := (exp ((β : ℂ) * (x : ℂ)) - 1)⁻¹
/-- Definitional unfolding of `boseEinsteinFun`. -/
theorem boseEinsteinFun_def (β x : ℝ) :
    boseEinsteinFun β x = (exp ((β : ℂ) * (x : ℂ)) - 1)⁻¹ := by unfold boseEinsteinFun; rfl
@[simp, grind =]
theorem boseEinsteinFun_apply (β x : ℝ) :
    boseEinsteinFun β x = (exp ((β : ℂ) * (x : ℂ)) - 1)⁻¹ := boseEinsteinFun_def β x
lemma boseEinsteinFun_measurable (β : ℝ) : Measurable (boseEinsteinFun β) :=
  ((continuous_exp.comp (continuous_const.mul continuous_ofReal)).sub
    continuous_const).measurable.inv
private lemma norm_boseEinsteinFun_pos_le {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    ‖boseEinsteinFun β x‖ ≤ (β * x)⁻¹ := by
  have hreal : boseEinsteinFun β x = (((Real.exp (β * x) - 1)⁻¹ : ℝ) : ℂ) := by
    rw [boseEinsteinFun_def, ← ofReal_mul, ← ofReal_exp]; push_cast; rfl
  rw [hreal, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hx))))]
  exact inv_anti₀ (mul_pos hβ hx) (by linarith [Real.add_one_le_exp (β * x)])
private lemma norm_boseEinsteinFun_large_le {β x : ℝ} (hβ : 0 < β) (hx : 1 < x) :
    ‖boseEinsteinFun β x‖ ≤ (1 - Real.exp (-β))⁻¹ * Real.exp (-β * x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx; have hc1_den : 0 < 1 - Real.exp (-β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))
  have hreal : boseEinsteinFun β x = (((Real.exp (β * x) - 1)⁻¹ : ℝ) : ℂ) := by
    rw [boseEinsteinFun_def, ← ofReal_mul, ← ofReal_exp]; push_cast; rfl
  rw [hreal, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hx0)))),
    show (1 - Real.exp (-β))⁻¹ * Real.exp (-β * x) = (Real.exp (β * x) * (1 - Real.exp (-β)))⁻¹ by
      rw [mul_inv, show (Real.exp (β * x))⁻¹ = Real.exp (-β * x) by
        rw [neg_mul, Real.exp_neg], mul_comm]]
  refine inv_anti₀ (mul_pos (Real.exp_pos _) hc1_den) ?_
  have hexp_le : Real.exp (-β * x) ≤ Real.exp (-β) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hx.le hβ.le])
  have hprod : Real.exp (β * x) * Real.exp (-β * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  nlinarith [Real.exp_pos (β * x)]
/-- Decomposition $(e^{\beta x} - 1)^{-1} = -1/2 + (1/2) \coth(\beta x / 2)$ for $\beta > 0, x \ne
0$. -/
theorem boseEinsteinFun_eq_neg_half_add_half_coth {β x : ℝ} (hβ : 0 < β) (hx : x ≠ 0) :
    boseEinsteinFun β x = (-1 / 2 : ℂ) + (1 / 2 : ℂ) * coth ((β : ℂ) * (x : ℂ) / 2) := by
  have hbx : β * x ≠ 0 := mul_ne_zero hβ.ne' hx; have hexp_ne : Real.exp (β * x) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hbx (Real.exp_injective (h.trans Real.exp_zero.symm)))
  have hreal : (Real.exp (β * x) - 1)⁻¹ = -1 / 2 + (1 / 2) * Real.coth (β * x / 2) := by
    have hsub_ne : Real.exp (β * x / 2) - Real.exp (-(β * x / 2)) ≠ 0 := by
      have : Real.exp (β * x / 2) - Real.exp (-(β * x / 2)) = 2 * Real.sinh (β * x / 2) := by
        rw [Real.sinh_eq]; ring
      rw [this]; exact mul_ne_zero two_ne_zero (Real.sinh_ne_zero.mpr (div_ne_zero hbx two_ne_zero))
    have hsq : Real.exp (β * x) = Real.exp (β * x / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq] at hexp_ne; rw [Real.coth_def, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hsq]
    field_simp [hexp_ne, hsub_ne, (Real.exp_pos (β * x / 2)).ne']; ring
  have hcast := congrArg ofReal hreal
  have harg : (β : ℂ) * (x : ℂ) / 2 = ((β * x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [boseEinsteinFun_def, harg, coth_ofReal, ← ofReal_mul, ← ofReal_exp]
  push_cast at hcast ⊢; exact hcast
/-- Odd hyperbolic cotangent kernel $x \mapsto \frac{1}{2}\coth(\beta x / 2)$. -/
def halfCothFun (β x : ℝ) : ℂ := (1 / 2 : ℂ) * coth ((β : ℂ) * (x : ℂ) / 2)

/-- Definitional unfolding of `halfCothFun`. -/
theorem halfCothFun_def (β x : ℝ) :
    halfCothFun β x = (1 / 2 : ℂ) * coth ((β : ℂ) * (x : ℂ) / 2) := by unfold halfCothFun; rfl
@[simp, grind =]
theorem halfCothFun_apply (β x : ℝ) :
    halfCothFun β x = (1 / 2 : ℂ) * coth ((β : ℂ) * (x : ℂ) / 2) := halfCothFun_def β x
private lemma half_coth_aestronglyMeasurable (β : ℝ) :
    AEStronglyMeasurable (halfCothFun β) (volume.restrict (Ioi 0)) := by
  have hrew : halfCothFun β =
      fun x : ℝ ↦ (((1 / 2 : ℝ) * Real.coth (β * x / 2) : ℝ) : ℂ) := funext fun x ↦ by
    rw [halfCothFun_def, show (β : ℂ) * (x : ℂ) / 2 = ((β * x / 2 : ℝ) : ℂ) by push_cast; ring,
      coth_ofReal]; push_cast; ring
  rw [hrew]; refine continuous_ofReal.comp_aestronglyMeasurable
    ((Measurable.aestronglyMeasurable ?_).const_mul (1 / 2))
  rw [show Real.coth = fun t : ℝ ↦ Real.cosh t / Real.sinh t from funext Real.coth_def]
  exact (Real.continuous_cosh.measurable.div Real.continuous_sinh.measurable).comp
    ((measurable_id.const_mul β).div_const 2)
private lemma half_coth_pos_bound {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    ‖halfCothFun β x‖ ≤ (1 / β) / x + 1 / 2 := by
  have h1 : halfCothFun β x = boseEinsteinFun β x + 1 / 2 := by
    have hde := boseEinsteinFun_eq_neg_half_add_half_coth hβ hx.ne'
    rw [halfCothFun_def]; linear_combination -hde
  rw [h1, show (1 / β) / x = (β * x)⁻¹ by field_simp [hβ.ne', hx.ne']]
  exact (norm_add_le _ _).trans (by
    linarith [norm_boseEinsteinFun_pos_le hβ hx, (by norm_num : ‖(1 / 2 : ℂ)‖ = 1 / 2)])
private lemma half_coth_large_bound {β x : ℝ} (hβ : 0 < β) (hx : x ∈ Ioi (1 : ℝ)) :
    ‖halfCothFun β x‖ ≤ (1 / β + 1 / 2) * (1 + x) ^ 0 := by
  have hx0 : 0 < x := zero_lt_one.trans hx; have h1 : (1 / β) / x ≤ 1 / β := by
    rw [div_le_iff₀ hx0]; exact le_mul_of_one_le_right (by positivity) (mem_Ioi.mp hx).le
  rw [pow_zero, mul_one]; exact (half_coth_pos_bound hβ hx0).trans (add_le_add_left h1 (1 / 2 : ℝ))
/-- Principal value Bose–Einstein distribution $-\frac{1}{2} +
\mathrm{p.v.}\,\frac{1}{2}\coth(\frac{\beta x}{2})$. -/
def boseEinsteinPV (β : ℝ) (hβ : 0 < β) : 𝓢'(ℝ, ℂ) :=
  (-1 / 2 : ℂ) • volume.toTemperedDistribution +
    pvOddTempered (halfCothFun β) (by positivity) (by norm_num) (by positivity)
      (half_coth_aestronglyMeasurable β)
      (fun _ hx ↦ half_coth_pos_bound hβ hx.1) (fun _ hx ↦ half_coth_large_bound hβ hx)
/-- Definitional unfolding of `boseEinsteinPV`. -/
theorem boseEinsteinPV_def (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    boseEinsteinPV β hβ φ = (-1 / 2 : ℂ) * (∫ x : ℝ, φ x) +
        ∫ x in Ioi (0 : ℝ), (1 / 2 : ℂ) * coth ((β : ℂ) * (x : ℂ) / 2) * (φ x - φ (-x)) := by
  unfold boseEinsteinPV halfCothFun; simp
@[simp, grind =]
theorem boseEinsteinPV_apply (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    boseEinsteinPV β hβ φ = (-1 / 2 : ℂ) * (∫ x : ℝ, φ x) +
        ∫ x in Ioi (0 : ℝ), (1 / 2 : ℂ) * coth ((β : ℂ) * (x : ℂ) / 2) * (φ x - φ (-x)) :=
  boseEinsteinPV_def β hβ φ
private lemma tendsto_setIntegral_Ioi_atRightZero (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioi ε, ψ x) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), ψ x)) := by
  have h0 : Tendsto (fun ε : ℝ ↦ ∫ x in Ioc (0 : ℝ) ε, ψ x) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
    let M : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ + 1; have hM : 0 < M := by positivity
    refine ⟨δ / M, div_pos hδ hM, fun ε hε0 hεlt ↦ ?_⟩
    have hε_pos : 0 < ε := mem_Ioi.mp hε0; rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hεlt
    rw [dist_zero_right]
    calc ‖∫ x in Ioc (0 : ℝ) ε, ψ x‖ ≤ ∫ x in Ioc (0 : ℝ) ε, ‖ψ x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc (0 : ℝ) ε, M :=
          setIntegral_mono_on ((ψ.integrable (μ := volume)).norm.integrableOn)
            (integrableOn_const (hs := by simp)) measurableSet_Ioc fun x _ ↦ by
              have hsem : ‖ψ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
                simpa [iteratedFDeriv_zero_eq_comp] using ψ.le_seminorm ℝ 0 0 x
              linarith
      _ = ε * M := by simp [Measure.real, Real.volume_Ioc, hε_pos.le]
      _ < δ := by rwa [lt_div_iff₀ hM] at hεlt
  rw [← sub_zero (∫ x in Ioi (0 : ℝ), ψ x)]; refine (tendsto_const_nhds.sub h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hun := setIntegral_union (s := Ioc (0 : ℝ) ε) (t := Ioi ε) (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi ((ψ.integrable (μ := volume)).integrableOn (s := Ioc (0 : ℝ) ε))
    ((ψ.integrable (μ := volume)).integrableOn (s := Ioi ε))
  rw [Ioc_union_Ioi_eq_Ioi (mem_Ioi.mp hε).le] at hun; exact (eq_sub_of_add_eq' hun.symm).symm
/-- Symmetric Cauchy principal value truncation limit converging to `boseEinsteinPV β hβ φ`. -/
theorem tendsto_boseEinsteinPV_trunc (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
        (∫ x in Ioi ε, boseEinsteinFun β x * φ x) + ∫ x in Iio (-ε), boseEinsteinFun β x * φ x)
      (𝓝[>] 0) (𝓝 (boseEinsteinPV β hβ φ)) := by
  have hodd_lim := tendsto_pvOddTempered_Ioi (halfCothFun β)
    (by positivity) (by norm_num) (by positivity) (half_coth_aestronglyMeasurable β)
    (fun _ hx ↦ half_coth_pos_bound hβ hx.1) (fun _ hx ↦ half_coth_large_bound hβ hx) φ
  have hvol_lim : Tendsto (fun ε : ℝ ↦
      (-1 / 2 : ℂ) * ((∫ x in Ioi ε, φ x) + ∫ x in Iio (-ε), φ x))
      (𝓝[>] 0) (𝓝 ((-1 / 2 : ℂ) * ∫ x : ℝ, φ x)) := by
    have h2 : Tendsto (fun ε : ℝ ↦ ∫ x in Iio (-ε), φ x) (𝓝[>] 0)
        (𝓝 (∫ x in Iio (0 : ℝ), φ x)) := by
      simp_rw [setIntegral_Iio_neg_eq_Ioi]
      rw [show (0 : ℝ) = -0 from neg_zero.symm, setIntegral_Iio_neg_eq_Ioi (φ : ℝ → ℂ) 0, neg_zero]
      simpa only [reflectSchwartzCLM_apply] using
        tendsto_setIntegral_Ioi_atRightZero (reflectSchwartzCLM φ)
    have hsum_eq : (∫ x in Ioi (0 : ℝ), φ x) + (∫ x in Iio (0 : ℝ), φ x) = ∫ x : ℝ, φ x := by
      simpa [TemperedDistribution.heavisideReal_apply, heavisideNegReal_apply,
        Measure.toTemperedDistribution_apply] using
        congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u φ) heavisideReal_add_heavisideNegReal
    simpa [hsum_eq] using ((tendsto_setIntegral_Ioi_atRightZero φ).add h2).const_mul (-1 / 2 : ℂ)
  refine (hvol_lim.add hodd_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε; have hε_pos : 0 < ε := mem_Ioi.mp hε
  have hint_pos : IntegrableOn (fun x : ℝ ↦ boseEinsteinFun β x * φ x) (Ioi ε) := by
    refine ((φ.integrable (μ := volume)).norm.const_mul ((β * ε)⁻¹)).integrableOn.mono'
      ((boseEinsteinFun_measurable β).mul φ.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_boseEinsteinFun_pos_le hβ (hε_pos.trans hx)).trans
      (inv_anti₀ (mul_pos hβ hε_pos) (mul_le_mul_of_nonneg_left (mem_Ioi.mp hx).le hβ.le)))
      (norm_nonneg (φ x))
  have hint_coth : IntegrableOn (fun x : ℝ ↦ halfCothFun β x * (φ x - φ (-x))) (Ioi ε) :=
    (integrableOn_Ioi_odd_pv_zero (by positivity) (by norm_num) (by positivity)
      (half_coth_aestronglyMeasurable β) (fun _ hx ↦ half_coth_pos_bound hβ hx.1)
      (fun _ hx ↦ half_coth_large_bound hβ hx) φ).mono_set (Ioi_subset_Ioi hε_pos.le)
  have hrefl_int : Integrable (fun x : ℝ ↦ φ (-x)) :=
    ((reflectSchwartzCLM φ).integrable (μ := volume)).congr
      (Eventually.of_forall fun x ↦ reflectSchwartzCLM_apply φ x)
  have hint_half : IntegrableOn (fun x : ℝ ↦ (-1 / 2 : ℂ) * (φ x + φ (-x))) (Ioi ε) :=
    (((φ.integrable (μ := volume)).add hrefl_int).const_mul (-1 / 2 : ℂ)).integrableOn
  have hid : ∀ x ∈ Ioi ε, (-1 / 2 : ℂ) * (φ x + φ (-x)) + halfCothFun β x * (φ x - φ (-x)) =
      boseEinsteinFun β x * φ x + boseEinsteinFun β (-x) * φ (-x) := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hε_pos.trans hx).ne'
    rw [halfCothFun_def, boseEinsteinFun_eq_neg_half_add_half_coth hβ hx0,
      boseEinsteinFun_eq_neg_half_add_half_coth hβ (neg_ne_zero.mpr hx0),
      show (β : ℂ) * ((-x : ℝ) : ℂ) / 2 = -((β : ℂ) * (x : ℂ) / 2) by push_cast; ring, coth_neg]
    ring
  have hint_neg : IntegrableOn (fun x : ℝ ↦ boseEinsteinFun β (-x) * φ (-x)) (Ioi ε) := by
    refine ((hint_half.add hint_coth).sub hint_pos).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply, Pi.sub_apply]; rw [hid x hx]; ring
  have h1 : (-1 / 2 : ℂ) * ((∫ x in Ioi ε, φ x) + ∫ x in Iio (-ε), φ x) =
      ∫ x in Ioi ε, (-1 / 2 : ℂ) * (φ x + φ (-x)) := by
    rw [setIntegral_Iio_neg_eq_Ioi (φ : ℝ → ℂ) ε,
      ← integral_add (φ.integrable (μ := volume)).integrableOn hrefl_int.integrableOn,
      ← integral_const_mul]
  rw [h1, setIntegral_Iio_neg_eq_Ioi (fun y : ℝ ↦ boseEinsteinFun β y * φ y) ε,
    ← integral_add hint_pos hint_neg, ← integral_add hint_half hint_coth]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hid x hx
/-! ### Zero-temperature limit $\beta \to \infty$ -/

/-- Pointwise zero-temperature limit $\lim_{\beta \to \infty} (e^{\beta x} + 1)^{-1} = \Theta(-x)$
for $x \ne 0$. -/
theorem tendsto_fermiDiracFun_atTop (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun β : ℝ ↦ fermiDiracFun β x) atTop (𝓝 (if x < 0 then 1 else 0)) := by
  have hrew : (fun β : ℝ ↦ fermiDiracFun β x) =
      fun β : ℝ ↦ (((Real.exp (β * x) + 1)⁻¹ : ℝ) : ℂ) := funext fun β ↦ by
    rw [fermiDiracFun_def, ← ofReal_mul, ← ofReal_exp]; push_cast; rfl
  rw [hrew]; rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp only [hneg, ↓reduceIte]
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
    exact continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using (hexp.add tendsto_const_nhds).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0))
  · simp only [not_lt.mpr hpos.le, ↓reduceIte]
    have hexp := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hpos)
    exact (ofReal_zero : ((0 : ℝ) : ℂ) = 0) ▸ continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (hexp.atTop_add tendsto_const_nhds))
/-- Distributional zero-temperature limit $\lim_{\beta \to \infty} F_{\mathrm{FD}}(\varphi) =
\Theta(-x)(\varphi)$. -/
theorem tendsto_fermiDiracDist_atTop (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun β : {β : ℝ // 0 < β} ↦ fermiDiracDist β.1 β.2 φ) atTop
      (𝓝 (heavisideNegReal φ)) := by
  have heq : heavisideNegReal φ = ∫ x : ℝ, (if x < 0 then (1 : ℂ) else 0) * φ x := by
    rw [heavisideNegReal_apply, ← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x < 0 <;> simp [hx])
  have hreal : Tendsto (fun β : ℝ ↦ ∫ x : ℝ, fermiDiracFun β x * φ x) atTop
      (𝓝 (heavisideNegReal φ)) := by
    rw [heq]; refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖φ x‖)
      (Eventually.of_forall fun β ↦ (integrable_fermiDiracFun_mul β φ).aestronglyMeasurable)
      (Eventually.of_forall fun β ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_fermiDiracFun_le_one β x))
      (φ.integrable (μ := volume)).norm ?_
    filter_upwards [show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 by rw [ae_iff]; simp] with x hx
    exact (tendsto_fermiDiracFun_atTop x hx).mul_const (φ x)
  exact hreal.comp (tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max b 1, by positivity⟩, fun _ hx ↦ (le_max_left b 1).trans hx⟩)
/-- Distributional zero-temperature limit $\lim_{\beta \to \infty} \hat{F}_{\mathrm{FD}}(\varphi) =
\hat{\Theta}(-k)(\varphi)$. -/
theorem tendsto_fourierPhysCLM_fermiDiracDist_atTop (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun β : {β : ℝ // 0 < β} ↦
        TemperedDistribution.fourierPhysCLM ℝ ℂ (fermiDiracDist β.1 β.2) φ)
      atTop (𝓝 (TemperedDistribution.fourierPhysCLM ℝ ℂ heavisideNegReal φ)) := by
  simpa only [TemperedDistribution.fourierPhysCLM_apply] using
    tendsto_fermiDiracDist_atTop (SchwartzMap.fourierPhysCLM ℝ ℂ φ)
/-! ### Mittag-Leffler partial-fraction series identities -/

private lemma two_mul_I_div_sq_sub_eq {β k : ℝ} (hβ : 0 < β) (n : ℕ) :
    2 * (I * (k : ℂ) / (β : ℂ)) / ((I * (k : ℂ) / (β : ℂ)) ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2) =
      -(2 * I * (k : ℂ) * (β : ℂ)) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2) := by
  have hβc : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  have hden : ((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast ofReal_ne_zero.mpr
      (by positivity : (0 : ℝ) < (β * ((n + 1 : ℕ) : ℝ)) ^ 2 + k ^ 2).ne'
  have hzden : (I * (k : ℂ) / (β : ℂ)) ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2 =
      -(((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2) / (β : ℂ) ^ 2 := by
    field_simp [hβc]; linear_combination I_sq * (k : ℂ) ^ 2
  rw [hzden]; field_simp [hβc, hden]
/-- Partial-fraction series for the Fermi–Dirac Fourier kernel (`β > 0`, `k ≠ 0`). -/
theorem hasSum_fermiDirac_series {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2))
      (((2 * I * (k : ℂ))⁻¹) *
        ((I * (Real.pi : ℂ)) / ((β : ℂ) * sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ))) +
          (I * (k : ℂ))⁻¹)) := by
  let z : ℂ := I * (k : ℂ) / (β : ℂ); have hβc : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hz : z ∈ integerComplement := im_I_mul_div_mem_integerComplement hβ hk
  have hz2 : z / 2 ∈ integerComplement := by
    rw [show z / 2 = I * (k : ℂ) / ((2 * β : ℝ) : ℂ) by simp only [z]; push_cast; ring]
    exact im_I_mul_div_mem_integerComplement (by positivity) hk
  have hsin : sin ((Real.pi : ℂ) * z) = I * sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) * I by
      simp only [z]; ring, sin_mul_I, mul_comm]
  have hsinh_ne : sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) ≠ 0 := by
    have hsin_ne := sin_pi_mul_ne_zero hz; rw [hsin, mul_ne_zero_iff] at hsin_ne; exact hsin_ne.2
  have hscaled := (hasSum_alt_cotTerm hz hz2).mul_left (-((2 * I * (k : ℂ) * (β : ℂ))⁻¹))
  have hterm : (fun n : ℕ ↦ -((2 * I * (k : ℂ) * (β : ℂ))⁻¹) *
      ((-1 : ℂ) ^ (n + 1) * (2 * z / (z ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2)))) =
      fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2) := by
    ext n; dsimp only [z]; rw [two_mul_I_div_sq_sub_eq hβ n]; field_simp [hβc, hkc, I_ne_zero]
  have hrhs : -((2 * I * (k : ℂ) * (β : ℂ))⁻¹) * ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * z) - z⁻¹) =
      ((2 * I * (k : ℂ))⁻¹) *
        ((I * (Real.pi : ℂ)) / ((β : ℂ) * sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ))) +
          (I * (k : ℂ))⁻¹) := by
    have hsinh_comm : sinh ((k : ℂ) * (Real.pi : ℂ) / (β : ℂ)) =
        sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) := by ring_nf
    rw [hsin]; simp only [z]; field_simp [hβc, hkc, I_ne_zero, hsinh_ne]
    rw [hsinh_comm, I_sq]; ring
  rwa [hterm, hrhs] at hscaled
/-- Partial-fraction series for the Bose–Einstein Fourier kernel (`β > 0`, `k ≠ 0`). -/
theorem hasSum_boseEinstein_series {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0) :
    HasSum
      (fun n : ℕ ↦ (1 : ℂ) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2))
      (((2 * (k : ℂ))⁻¹) *
        ((Real.pi : ℂ) / (β : ℂ) * coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) - ((k : ℂ))⁻¹)) := by
  let z : ℂ := I * (k : ℂ) / (β : ℂ); have hβc : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hz := im_I_mul_div_mem_integerComplement hβ hk
  have ha_eq : ∀ n : ℕ, cotTerm z n = -(2 * I * (k : ℂ) * (β : ℂ)) *
        ((1 : ℂ) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)) := fun n ↦ by
    have h1 : z - ((n + 1 : ℕ) : ℂ) ≠ 0 := by
      simpa [sub_eq_add_neg] using integerComplement_add_ne_zero hz (-((n + 1 : ℕ) : ℤ))
    have h2 : z + ((n + 1 : ℕ) : ℂ) ≠ 0 := integerComplement_add_ne_zero hz ((n + 1 : ℕ) : ℤ)
    unfold cotTerm; simp only [one_div, ← Nat.cast_succ]; rw [inv_sub_add_inv_add h1 h2]
    dsimp only [z]; rw [two_mul_I_div_sq_sub_eq hβ n]; ring
  have hcot : HasSum (fun n : ℕ ↦ cotTerm z n)
      ((Real.pi : ℂ) * cot ((Real.pi : ℂ) * z) - 1 / z) :=
    cot_series_rep' hz ▸ (summable_cotTerm hz).hasSum
  have hmul_ne : (2 * I * (k : ℂ) * (β : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hkc) hβc
  have hscaled := (hcot.mul_left (-((2 * I * (k : ℂ) * (β : ℂ))⁻¹))).congr_fun fun n ↦ by
    rw [ha_eq n, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hmul_ne, one_mul]
  have hcot_sinh : cot ((Real.pi : ℂ) * z) = -I * coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) := by
    rw [cot, coth_def, show (Real.pi : ℂ) * z = ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) * I by
        simp only [z]; ring, sin_mul_I, cos_mul_I]
    field_simp [I_ne_zero]; rw [I_sq]; ring
  have hrhs : -((2 * I * (k : ℂ) * (β : ℂ))⁻¹) *
      ((Real.pi : ℂ) * cot ((Real.pi : ℂ) * z) - 1 / z) = ((2 * (k : ℂ))⁻¹) *
        ((Real.pi : ℂ) / (β : ℂ) * coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) - ((k : ℂ))⁻¹) := by
    rw [hcot_sinh]; simp only [z]; field_simp [hβc, hkc, I_ne_zero]; rw [I_sq]; ring
  rwa [hrhs] at hscaled
/-! ### Fourier transform of $\Theta(-x)$ and the quantum statistics distributions -/

private lemma tendsto_cauchy_real_integral (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ k : ℝ, (((ε / (ε ^ 2 + k ^ 2) : ℝ) : ℂ)) * φ k)
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * φ 0)) := by
  have hdom : Tendsto (fun ε : ℝ ↦ ∫ u : ℝ, (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) * φ (ε * u))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) * φ 0)) := by
    let M : ℝ := SchwartzMap.seminorm ℝ 0 0 φ + 1
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * M)
      (Eventually.of_forall fun ε ↦ (by fun_prop))
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun u ↦ ?_)
      (integrable_inv_one_add_sq.mul_const M) ?_
    · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      have hsem : ‖φ (ε * u)‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
        simpa [iteratedFDeriv_zero_eq_comp] using φ.le_seminorm ℝ 0 0 (ε * u)
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))
    · refine Eventually.of_forall fun u ↦ ?_
      have h0 : Tendsto (fun ε : ℝ ↦ φ (ε * u)) (𝓝 0) (𝓝 (φ 0)) := by
        simpa only [Function.comp_def, Pi.mul_apply, id_eq, zero_mul] using
          ((φ.continuous.comp (continuous_id.mul continuous_const)).tendsto (0 : ℝ))
      exact (h0.mono_left nhdsWithin_le_nhds).const_mul _
  have hint_ofReal : (∫ u : ℝ, (((1 + u ^ 2)⁻¹ : ℝ) : ℂ)) =
      ((∫ u : ℝ, (1 + u ^ 2)⁻¹ : ℝ) : ℂ) := integral_ofReal
  rw [integral_mul_const, hint_ofReal, integral_univ_inv_one_add_sq] at hdom
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε; have hε0 : 0 < ε := mem_Ioi.mp hε
  have hch := Measure.integral_comp_mul_left
    (fun k : ℝ ↦ (((ε / (ε ^ 2 + k ^ 2) : ℝ) : ℂ)) * φ k) ε
  rw [real_smul, abs_inv, abs_of_pos hε0, ofReal_inv] at hch
  have hlhs : (∫ u : ℝ, (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) * φ (ε * u)) =
      (ε : ℂ) * ∫ u : ℝ, (((ε / (ε ^ 2 + (ε * u) ^ 2) : ℝ) : ℂ)) * φ (ε * u) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hre : ε * (ε / (ε ^ 2 + (ε * u) ^ 2)) = (1 + u ^ 2)⁻¹ := by
      field_simp [hε0.ne', (by positivity : ε ^ 2 + (ε * u) ^ 2 ≠ 0),
        (by positivity : 1 + u ^ 2 ≠ 0)]
    have hc := congrArg ofReal hre; push_cast at hc ⊢; rw [← mul_assoc, ← hc]
  rw [hlhs, hch, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hε0.ne'), one_mul]
private lemma tendsto_cauchy_imag_integral (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ k : ℝ, I * (((k / (ε ^ 2 + k ^ 2) : ℝ) : ℂ)) * φ k)
      (𝓝[>] 0) (𝓝 (-((1 / I) * ∫ x in Ioi (0 : ℝ), ((x : ℂ))⁻¹ * (φ x - φ (-x))))) := by
  have hm_k : ∀ ε : ℝ, Measurable (fun k : ℝ ↦ (((k / (ε ^ 2 + k ^ 2) : ℝ) : ℂ))) := fun ε ↦
    continuous_ofReal.measurable.comp
      (measurable_id.div (measurable_const.add (measurable_id.pow_const 2)))
  have hlim_pos : Tendsto (fun ε : ℝ ↦ ∫ k in Ioi (0 : ℝ),
      (((k / (ε ^ 2 + k ^ 2) : ℝ) : ℂ)) * (φ k - φ (-k))) (𝓝[>] 0)
      (𝓝 (∫ k in Ioi (0 : ℝ), ((k : ℂ))⁻¹ * (φ k - φ (-k)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : ℝ ↦ ‖((k : ℂ))⁻¹ * (φ k - φ (-k))‖)
      (Eventually.of_forall fun ε ↦ ((hm_k ε).mul
        (φ.continuous.sub (φ.continuous.comp continuous_neg)).measurable).aestronglyMeasurable)
      ?_ (integrableOn_Ioi_pvInv_diff φ).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := hk; rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hk0.le (by positivity)),
        norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hk0]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _); rw [div_le_iff₀ (by positivity)]
      calc k = k⁻¹ * k ^ 2 := by field_simp [hk0.ne']
        _ ≤ k⁻¹ * (ε ^ 2 + k ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ε]) (inv_nonneg.mpr hk0.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := hk
      have h0 : Tendsto (fun ε : ℝ ↦ k / (ε ^ 2 + k ^ 2)) (𝓝 0) (𝓝 (k / (0 ^ 2 + k ^ 2))) :=
        ((continuous_const.div (continuous_id.pow 2 |>.add continuous_const)
          fun x ↦ (by positivity : (0 : ℝ) < x ^ 2 + k ^ 2).ne').tendsto (0 : ℝ))
      rw [show k / ((0 : ℝ) ^ 2 + k ^ 2) = k⁻¹ by simp [sq, div_self_mul_self']] at h0
      have hcont : Tendsto (fun ε : ℝ ↦ (((k / (ε ^ 2 + k ^ 2) : ℝ) : ℂ))) (𝓝 0)
          (𝓝 (((k : ℂ))⁻¹)) := by
        simpa only [Function.comp_def, ofReal_inv] using (continuous_ofReal.tendsto (k⁻¹)).comp h0
      exact (hcont.mono_left nhdsWithin_le_nhds).mul_const (φ k - φ (-k))
  have hcoeff : -((1 / I) * ∫ x in Ioi (0 : ℝ), ((x : ℂ))⁻¹ * (φ x - φ (-x))) =
      I * ∫ x in Ioi (0 : ℝ), ((x : ℂ))⁻¹ * (φ x - φ (-x)) := by
    simp only [div_eq_mul_inv]; field_simp [I_ne_zero]; rw [I_sq]; ring
  rw [hcoeff]; refine (hlim_pos.const_mul I).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε; have hε0 : 0 < ε := mem_Ioi.mp hε
  have hassoc : (∫ k : ℝ, I * (((k / (ε ^ 2 + k ^ 2) : ℝ) : ℂ)) * φ k) =
      I * ∫ k : ℝ, (((k / (ε ^ 2 + k ^ 2) : ℝ) : ℂ)) * φ k := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun k ↦ by ring)
  rw [hassoc]; congr 1
  refine (integral_odd_mul_of_norm_le_mul_abs (hm_k ε)
    (fun k ↦ by
      rw [norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < ε ^ 2 + k ^ 2), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hε0) (le_add_of_nonneg_right (sq_nonneg k))) (abs_nonneg k))
    (fun k ↦ by simp [neg_div]) φ).symm
private theorem fourierPhysCLM_heavisideNegReal :
    TemperedDistribution.fourierPhysCLM ℝ ℂ heavisideNegReal =
      (Real.pi : ℂ) • TemperedDistribution.delta (0 : ℝ) - ((1 / I) • pvInvReal) := by
  ext φ; rw [TemperedDistribution.fourierPhysCLM_apply, sub_apply, smul_apply, smul_apply,
    TemperedDistribution.delta_apply, pvInvReal_apply, smul_eq_mul, smul_eq_mul]
  let f : ℝ → ℝ → ℂ := fun ε x ↦ if x < 0 then exp ((ε : ℂ) * (x : ℂ)) else 0
  have hf_meas : ∀ ε : ℝ, Measurable (f ε) := fun ε ↦ Measurable.ite measurableSet_Iio
      (continuous_exp.comp (continuous_const.mul continuous_ofReal)).measurable measurable_const
  have hf_int : ∀ ε : ℝ, 0 < ε → Integrable (f ε) := fun ε hε ↦ by
    have hcomp := (integrableOn_Ioi_cexp_neg_mul (z := (ε : ℂ)) (by simp [hε])).comp_neg
    rw [neg_Ioi, show (-0 : ℝ) = 0 from neg_zero] at hcomp
    rw [show f ε = (Iio (0 : ℝ)).indicator (fun x : ℝ ↦ exp ((ε : ℂ) * (x : ℂ))) from
      funext fun x ↦ by by_cases hx : x < 0 <;> simp [f, hx]]
    exact (hcomp.congr_fun (fun x _ ↦ by simp [mul_neg]) measurableSet_Iio).integrable_indicator
      measurableSet_Iio
  have hlim1 : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, f ε x * SchwartzMap.fourierPhysCLM ℝ ℂ φ x)
      (𝓝[>] 0) (𝓝 (heavisideNegReal (SchwartzMap.fourierPhysCLM ℝ ℂ φ))) := by
    have heq : heavisideNegReal (SchwartzMap.fourierPhysCLM ℝ ℂ φ) =
        ∫ x : ℝ, (if x < 0 then (1 : ℂ) else 0) * SchwartzMap.fourierPhysCLM ℝ ℂ φ x := by
      rw [heavisideNegReal_apply, ← integral_indicator measurableSet_Iio]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x < 0 <;> simp [hx])
    rw [heq]; refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ ‖SchwartzMap.fourierPhysCLM ℝ ℂ φ x‖)
      (Eventually.of_forall fun ε ↦ ((hf_meas ε).mul
          (SchwartzMap.fourierPhysCLM ℝ ℂ φ).continuous.measurable).aestronglyMeasurable)
      ?_ ((SchwartzMap.fourierPhysCLM ℝ ℂ φ).integrable (μ := volume)).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε; refine Eventually.of_forall fun x ↦ ?_
      rw [norm_mul]; refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases hx : x < 0
      · simp only [f, hx, ↓reduceIte, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (mem_Ioi.mp hε).le hx.le)
      · simp [f, hx]
    · refine Eventually.of_forall fun x ↦ ?_; by_cases hx : x < 0
      · have h0 : Tendsto (fun ε : ℝ ↦ exp ((ε : ℂ) * (x : ℂ))) (𝓝 0) (𝓝 1) := by
          simpa only [Function.comp_def, Pi.mul_apply, ofReal_zero, zero_mul, exp_zero] using
            ((continuous_exp.comp (continuous_ofReal.mul continuous_const)).tendsto (0 : ℝ))
        simp only [f, hx, ↓reduceIte]
        exact (h0.mono_left nhdsWithin_le_nhds).mul_const (SchwartzMap.fourierPhysCLM ℝ ℂ φ x)
      · simp [f, hx]
  have hft_eval : ∀ ε : ℝ, 0 < ε → (∫ x : ℝ, f ε x * SchwartzMap.fourierPhysCLM ℝ ℂ φ x) =
        ∫ k : ℝ, ((ε : ℂ) - I * (k : ℂ))⁻¹ * φ k := fun ε hε ↦ by
    rw [integral_L1_mul_fourierPhysCLM (hf_int ε hε) φ]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_); dsimp only; congr 1
    have hind : (fun x : ℝ ↦ f ε x * exp (-I * (x : ℂ) * (k : ℂ))) =
        (Iio (0 : ℝ)).indicator (fun x : ℝ ↦ exp (((ε : ℂ) - I * (k : ℂ)) * (x : ℂ))) :=
      funext fun x ↦ by
        by_cases hx : x < 0
        · simp only [f, hx, ↓reduceIte, indicator_of_mem (mem_Iio.mpr hx), ← exp_add]; congr 1; ring
        · simp [f, hx]
    rw [hind, integral_indicator measurableSet_Iio, show (0 : ℝ) = -0 from neg_zero.symm,
      setIntegral_Iio_neg_eq_Ioi]
    convert integral_Ioi_cexp_neg_mul (z := (ε : ℂ) - I * (k : ℂ)) (by simp [hε]) using 2
    ext x; congr 1; push_cast; ring
  have hsum_lim : Tendsto (fun ε : ℝ ↦ ∫ k : ℝ, ((ε : ℂ) - I * (k : ℂ))⁻¹ * φ k) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) * φ 0 - (1 / I) * ∫ x in Ioi (0 : ℝ), ((x : ℂ))⁻¹ * (φ x - φ (-x)))) := by
    have hadd := (tendsto_cauchy_real_integral φ).add (tendsto_cauchy_imag_integral φ)
    rw [← sub_eq_add_neg] at hadd; refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; have hε0 : 0 < ε := mem_Ioi.mp hε
    have hint1 : Integrable (fun k : ℝ ↦ (((ε / (ε ^ 2 + k ^ 2) : ℝ) : ℂ)) * φ k) := by
      refine ((φ.integrable (μ := volume)).norm.const_mul (ε⁻¹)).mono'
        (((continuous_ofReal.measurable.comp (measurable_const.div
          (measurable_const.add (measurable_id.pow_const 2)))).mul
            φ.continuous.measurable).aestronglyMeasurable) (Eventually.of_forall fun k ↦ ?_)
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hε0 (by positivity))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (φ k)); rw [div_le_iff₀ (by positivity)]
      calc ε = ε⁻¹ * ε ^ 2 := by field_simp [hε0.ne']
        _ ≤ ε⁻¹ * (ε ^ 2 + k ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg k]) (inv_nonneg.mpr hε0.le)
    have hint2 : Integrable (fun k : ℝ ↦ I * (((k / (ε ^ 2 + k ^ 2) : ℝ) : ℂ)) * φ k) := by
      refine ((φ.integrable (μ := volume)).norm.const_mul (2 * ε)⁻¹).mono'
        (((measurable_const.mul (continuous_ofReal.measurable.comp (measurable_id.div
          (measurable_const.add (measurable_id.pow_const 2))))).mul
            φ.continuous.measurable).aestronglyMeasurable) (Eventually.of_forall fun k ↦ ?_)
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_div_sq_add_sq_le hε0 k) (norm_nonneg (φ k))
    rw [← integral_add hint1 hint2]; refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    have hden : ((ε : ℂ) - I * (k : ℂ)) ≠ 0 :=
      fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre; linarith [hε0]
    have hden2 : ((ε ^ 2 + k ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    push_cast at hden2 ⊢; rw [← add_mul, inv_eq_one_div]; congr 1; rw [eq_div_iff hden]
    field_simp [hden2]
    calc ((ε : ℂ) + (k : ℂ) * I) * ((ε : ℂ) - (k : ℂ) * I)
        = (ε : ℂ) ^ 2 - (k : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (ε : ℂ) ^ 2 + (k : ℂ) ^ 2 := by rw [I_sq]; ring
  exact tendsto_nhds_unique (hlim1.congr'
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hft_eval ε hε)) hsum_lim
/-- Partial-fraction kernel $k \mapsto 2 i k \sum_{n=1}^{\infty} (-1)^n / (\beta^2 n^2 + k^2)$. -/
def fermiDiracSeriesFun (β k : ℝ) : ℂ := 2 * I * (k : ℂ) *
    ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)
/-- Definitional unfolding of `fermiDiracSeriesFun`. -/
theorem fermiDiracSeriesFun_def (β k : ℝ) : fermiDiracSeriesFun β k = 2 * I * (k : ℂ) *
    ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2) := by
  unfold fermiDiracSeriesFun; rfl
@[simp, grind =]
theorem fermiDiracSeriesFun_apply (β k : ℝ) : fermiDiracSeriesFun β k = 2 * I * (k : ℂ) *
    ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2) :=
  fermiDiracSeriesFun_def β k
private lemma norm_series_kernel_le {c : ℕ → ℂ} (hc : ∀ n : ℕ, ‖c n‖ ≤ 1)
    {β : ℝ} (hβ : 0 < β) (k : ℝ) :
    ‖2 * I * (k : ℂ) * ∑' n : ℕ, c n / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)‖ ≤
      (2 / β ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹) * |k| := by
  have hterm_le : ∀ n : ℕ, ‖c n / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)‖ ≤
        (1 / β ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := fun n ↦ by
    have hden_eq : (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2) =
        (((β * (n + 1 : ℝ)) ^ 2 + k ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, hden_eq, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ‖c n‖ / ((β * (n + 1 : ℝ)) ^ 2 + k ^ 2) ≤ 1 / (β ^ 2 * (n + 1 : ℝ) ^ 2) := by
          refine div_le_div₀ zero_le_one (hc n) (by positivity) ?_
          have : β ^ 2 * (n + 1 : ℝ) ^ 2 = (β * (n + 1 : ℝ)) ^ 2 := by ring
          linarith [sq_nonneg k]
      _ = (1 / β ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
          field_simp [hβ.ne', (show (n + 1 : ℝ) ≠ 0 by positivity)]
  have hdom := summable_one_add_sq_inv.mul_left (1 / β ^ 2)
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖c n / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)‖) :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have htsum_le : ‖∑' n : ℕ, c n / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)‖ ≤
        (1 / β ^ 2) * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ := (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((Summable.tsum_le_tsum hterm_le hnorm_sum hdom).trans_eq tsum_mul_left)
  rw [norm_mul, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  calc 2 * |k| * ‖∑' n : ℕ, c n / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)‖
      ≤ 2 * |k| * ((1 / β ^ 2) * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (2 / β ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹) * |k| := by ring
private lemma measurable_series_sum (c : ℕ → ℂ) (β : ℝ) :
    Measurable (fun k : ℝ ↦ ∑' n : ℕ, c n / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)) :=
  Measurable.tsum fun _ ↦ measurable_const.div (by fun_prop)
lemma fermiDiracSeriesFun_measurable (β : ℝ) : Measurable (fermiDiracSeriesFun β) :=
  (measurable_const.mul continuous_ofReal.measurable).mul (measurable_series_sum _ β)
/-- Tempered distribution for $k \mapsto 2 i k \sum_{n=1}^{\infty} (-1)^n / (\beta^2 n^2 + k^2)$. -/
def fermiDiracSeriesPV (β : ℝ) (hβ : 0 < β) : 𝓢'(ℝ, ℂ) :=
  let C0 : ℝ := 2 / β ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹
  have hC0 : 0 ≤ C0 := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  pvOddTempered (fermiDiracSeriesFun β) le_rfl hC0 hC0 (N := 1)
    (fermiDiracSeriesFun_measurable β).aestronglyMeasurable
    (fun k hk ↦ by
      have hb := norm_series_kernel_le (c := fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1))
        (fun _ ↦ by simp) hβ k
      rw [abs_of_pos hk.1] at hb; rw [zero_div, zero_add]
      exact hb.trans ((mul_le_mul_of_nonneg_left hk.2 hC0).trans_eq (mul_one C0)))
    (fun k hk ↦ by
      have hb := norm_series_kernel_le (c := fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1))
        (fun _ ↦ by simp) hβ k
      rw [abs_of_pos (zero_lt_one.trans hk)] at hb; rw [pow_one]
      exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hC0))
/-- Definitional unfolding of `fermiDiracSeriesPV`. -/
theorem fermiDiracSeriesPV_def (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    fermiDiracSeriesPV β hβ φ = ∫ k in Ioi (0 : ℝ), fermiDiracSeriesFun β k * (φ k - φ (-k)) := by
  unfold fermiDiracSeriesPV; dsimp only; exact pvOddTempered_apply ..
@[simp, grind =]
theorem fermiDiracSeriesPV_apply (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    fermiDiracSeriesPV β hβ φ = ∫ k in Ioi (0 : ℝ), fermiDiracSeriesFun β k * (φ k - φ (-k)) :=
  fermiDiracSeriesPV_def β hβ φ
/-- Spectral density $k \mapsto \frac{i \pi}{\beta \sinh(\pi k / \beta)}$. -/
def fermiDiracFourierFun (β k : ℝ) : ℂ :=
  (I * (Real.pi : ℂ)) / ((β : ℂ) * sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)))
/-- Definitional unfolding of `fermiDiracFourierFun`. -/
theorem fermiDiracFourierFun_def (β k : ℝ) : fermiDiracFourierFun β k =
    (I * (Real.pi : ℂ)) / ((β : ℂ) * sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ))) := by
  unfold fermiDiracFourierFun; rfl
@[simp, grind =]
theorem fermiDiracFourierFun_apply (β k : ℝ) : fermiDiracFourierFun β k =
    (I * (Real.pi : ℂ)) / ((β : ℂ) * sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ))) :=
  fermiDiracFourierFun_def β k
private lemma fermiDiracFourierFun_aestronglyMeasurable (β : ℝ) :
    AEStronglyMeasurable (fermiDiracFourierFun β) (volume.restrict (Ioi 0)) :=
  (measurable_const.div (by fun_prop)).aestronglyMeasurable
private lemma fermiDiracFourierFun_pos_bound {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) :
    ‖fermiDiracFourierFun β k‖ ≤ 1 / k := by
  have hy : 0 < Real.pi * k / β := by positivity
  have hsinh : Real.pi * k / β ≤ Real.sinh (Real.pi * k / β) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      fun t ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    simpa using monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi * k / β))
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
      (fun t _ ↦ sub_nonneg.mpr (Real.one_le_cosh t)) ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy.le
  have hsinh_pos : 0 < Real.sinh (Real.pi * k / β) := hy.trans_le hsinh
  have harg : (Real.pi : ℂ) * (k : ℂ) / (β : ℂ) = ((Real.pi * k / β : ℝ) : ℂ) := by push_cast; ring
  rw [fermiDiracFourierFun_def, harg, ← ofReal_sinh, norm_div, norm_mul, norm_I, one_mul,
    norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hβ, norm_real, Real.norm_eq_abs, abs_of_pos hsinh_pos,
    div_le_div_iff₀ (mul_pos hβ hsinh_pos) hk, one_mul]
  have hmul : Real.pi * k ≤ β * Real.sinh (Real.pi * k / β) := by
    calc Real.pi * k = β * (Real.pi * k / β) := by field_simp [hβ.ne']
      _ ≤ β * Real.sinh (Real.pi * k / β) := mul_le_mul_of_nonneg_left hsinh hβ.le
  nlinarith
private lemma fermiDiracFourierFun_large_bound {β k : ℝ} (hβ : 0 < β) (hk : k ∈ Ioi (1 : ℝ)) :
    ‖fermiDiracFourierFun β k‖ ≤ 1 * (1 + k) ^ 0 := by
  have hk0 : 0 < k := zero_lt_one.trans hk; rw [pow_zero, mul_one]
  exact (fermiDiracFourierFun_pos_bound hβ hk0).trans
    (by rw [div_le_one hk0]; exact (mem_Ioi.mp hk).le)
/-- Principal value spectral density $\mathrm{p.v.}\,\frac{i \pi}{\beta \sinh(\pi k / \beta)}$ on
$\mathbb{R}$. -/
def fermiDiracFourierPV (β : ℝ) (hβ : 0 < β) : 𝓢'(ℝ, ℂ) := pvOddTempered
    (fermiDiracFourierFun β) zero_le_one le_rfl zero_le_one (N := 0)
    (fermiDiracFourierFun_aestronglyMeasurable β)
    (fun _ hk ↦ (fermiDiracFourierFun_pos_bound hβ hk.1).trans_eq (add_zero (1 / _)).symm)
    (fun _ hk ↦ fermiDiracFourierFun_large_bound hβ hk)
/-- Definitional unfolding of `fermiDiracFourierPV`. -/
theorem fermiDiracFourierPV_def (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    fermiDiracFourierPV β hβ φ = ∫ k in Ioi (0 : ℝ),
        ((I * (Real.pi : ℂ)) / ((β : ℂ) * sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)))) *
          (φ k - φ (-k)) := by
  unfold fermiDiracFourierPV fermiDiracFourierFun; exact pvOddTempered_apply ..
@[simp, grind =]
theorem fermiDiracFourierPV_apply (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    fermiDiracFourierPV β hβ φ = ∫ k in Ioi (0 : ℝ),
        ((I * (Real.pi : ℂ)) / ((β : ℂ) * sinh ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)))) *
          (φ k - φ (-k)) := fermiDiracFourierPV_def β hβ φ
/-- Spectral density $k \mapsto \frac{\pi}{i \beta} \coth(\frac{\pi k}{\beta})$. -/
def boseEinsteinFourierFun (β k : ℝ) : ℂ :=
  (Real.pi : ℂ) / (I * (β : ℂ)) * coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ))
/-- Definitional unfolding of `boseEinsteinFourierFun`. -/
theorem boseEinsteinFourierFun_def (β k : ℝ) : boseEinsteinFourierFun β k =
    (Real.pi : ℂ) / (I * (β : ℂ)) * coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) := by
  unfold boseEinsteinFourierFun; rfl
@[simp, grind =]
theorem boseEinsteinFourierFun_apply (β k : ℝ) : boseEinsteinFourierFun β k =
    (Real.pi : ℂ) / (I * (β : ℂ)) * coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) :=
  boseEinsteinFourierFun_def β k
private lemma boseEinsteinFourierFun_aestronglyMeasurable (β : ℝ) :
    AEStronglyMeasurable (boseEinsteinFourierFun β) (volume.restrict (Ioi 0)) := by
  have hrew : boseEinsteinFourierFun β =
      fun k : ℝ ↦ (Real.pi : ℂ) / (I * (β : ℂ)) * ((Real.coth (Real.pi * k / β) : ℝ) : ℂ) :=
    funext fun k ↦ by
      rw [boseEinsteinFourierFun_def,
        show (Real.pi : ℂ) * (k : ℂ) / (β : ℂ) = ((Real.pi * k / β : ℝ) : ℂ) by push_cast; ring,
        coth_ofReal]
  rw [hrew]
  refine (measurable_const.mul (continuous_ofReal.measurable.comp ?_)).aestronglyMeasurable
  rw [show Real.coth = fun t : ℝ ↦ Real.cosh t / Real.sinh t from funext Real.coth_def]
  exact (Real.continuous_cosh.measurable.div Real.continuous_sinh.measurable).comp
    ((measurable_id.const_mul Real.pi).div_const β)
private lemma coth_pos_bound {y : ℝ} (hy : 0 < y) : Real.coth y ≤ 1 / y + 1 := by
  have h2y : 0 < 2 * y := by positivity
  have hcoth_eq : Real.coth y = 2 * (Real.exp (2 * y) - 1)⁻¹ + 1 := by
    have hexp_ne : Real.exp (2 * y) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ h2y.ne' (Real.exp_injective (h.trans Real.exp_zero.symm)))
    have hsub_ne : Real.exp y - Real.exp (-y) ≠ 0 := by
      have : Real.exp y - Real.exp (-y) = 2 * Real.sinh y := by rw [Real.sinh_eq]; ring
      rw [this]; exact mul_ne_zero two_ne_zero (Real.sinh_pos_iff.mpr hy).ne'
    have hsq : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq] at hexp_ne; rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, hsq]
    field_simp [hexp_ne, hsub_ne, (Real.exp_pos y).ne']; ring
  have hinv_le : (Real.exp (2 * y) - 1)⁻¹ ≤ (2 * y)⁻¹ :=
    inv_anti₀ h2y (by linarith [Real.add_one_le_exp (2 * y)])
  have hdiv : 2 * (2 * y)⁻¹ = 1 / y := by field_simp [hy.ne']
  rw [hcoth_eq]; linarith
private lemma boseEinsteinFourierFun_bound {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) :
    ‖boseEinsteinFourierFun β k‖ ≤ 1 / k + Real.pi / β := by
  have hy : 0 < Real.pi * k / β := by positivity
  have harg : (Real.pi : ℂ) * (k : ℂ) / (β : ℂ) = ((Real.pi * k / β : ℝ) : ℂ) := by push_cast; ring
  rw [boseEinsteinFourierFun_def, harg, coth_ofReal, norm_mul, norm_div, norm_mul, norm_I, one_mul,
    norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_real, Real.norm_eq_abs,
    abs_of_pos hβ, norm_real, Real.norm_eq_abs, abs_of_pos (Real.coth_pos_of_pos hy)]
  calc Real.pi / β * Real.coth (Real.pi * k / β) ≤ Real.pi / β * (1 / (Real.pi * k / β) + 1) :=
        mul_le_mul_of_nonneg_left (coth_pos_bound hy) (by positivity)
    _ = 1 / k + Real.pi / β := by field_simp [hβ.ne', hk.ne', Real.pi_pos.ne']
private lemma boseEinsteinFourierFun_large_bound {β k : ℝ} (hβ : 0 < β) (hk : k ∈ Ioi (1 : ℝ)) :
    ‖boseEinsteinFourierFun β k‖ ≤ (1 + Real.pi / β) * (1 + k) ^ 0 := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have h1 : 1 / k ≤ 1 := by rw [div_le_one hk0]; exact (mem_Ioi.mp hk).le
  rw [pow_zero, mul_one]; exact (boseEinsteinFourierFun_bound hβ hk0).trans (by linarith)
/-- Principal value spectral density $\mathrm{p.v.}\,\frac{\pi}{i \beta} \coth(\frac{\pi k}{\beta})$
on $\mathbb{R}$. -/
def boseEinsteinFourierPV (β : ℝ) (hβ : 0 < β) : 𝓢'(ℝ, ℂ) := pvOddTempered
    (boseEinsteinFourierFun β) zero_le_one (by positivity) (by positivity) (N := 0)
    (boseEinsteinFourierFun_aestronglyMeasurable β)
    (fun _ hk ↦ boseEinsteinFourierFun_bound hβ hk.1)
    (fun _ hk ↦ boseEinsteinFourierFun_large_bound hβ hk)
/-- Definitional unfolding of `boseEinsteinFourierPV`. -/
theorem boseEinsteinFourierPV_def (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    boseEinsteinFourierPV β hβ φ = ∫ k in Ioi (0 : ℝ),
        ((Real.pi : ℂ) / (I * (β : ℂ)) * coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ))) *
          (φ k - φ (-k)) := by
  unfold boseEinsteinFourierPV boseEinsteinFourierFun; exact pvOddTempered_apply ..
@[simp, grind =]
theorem boseEinsteinFourierPV_apply (β : ℝ) (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    boseEinsteinFourierPV β hβ φ = ∫ k in Ioi (0 : ℝ),
        ((Real.pi : ℂ) / (I * (β : ℂ)) * coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ))) *
          (φ k - φ (-k)) := boseEinsteinFourierPV_def β hβ φ
private lemma geom_exp_series_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) {s : ℂ} (hs : ‖s‖ = 1) :
    HasSum (fun n : ℕ ↦ s ^ n * exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ)) * (x : ℂ)))
      (exp (-((β : ℂ) * (x : ℂ))) * (1 - s * exp (-((β : ℂ) * (x : ℂ))))⁻¹) := by
  have hnorm : ‖s * exp (-((β : ℂ) * (x : ℂ)))‖ < 1 := by
    rw [norm_mul, hs, one_mul, norm_exp, show (-((β : ℂ) * (x : ℂ))).re = -(β * x) by simp]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hx))
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (exp (-((β : ℂ) * (x : ℂ))))
  refine hgeom.congr_fun fun n ↦ ?_
  rw [mul_pow, mul_left_comm, ← exp_nat_mul, ← exp_add]; congr 2; push_cast; ring
private lemma fermiDirac_geom_series_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    HasSum
      (fun n : ℕ ↦ -((-1 : ℂ) ^ (n + 1) * exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ)) * (x : ℂ))))
      (fermiDiracFun β x) := by
  have h := geom_exp_series_pos hβ hx (s := -1) (by simp)
  have hrhs : exp (-((β : ℂ) * (x : ℂ))) * (1 - (-1 : ℂ) * exp (-((β : ℂ) * (x : ℂ))))⁻¹ =
      fermiDiracFun β x := by
    rw [fermiDiracFun_def, exp_neg]; field_simp [exp_ne_zero ((β : ℂ) * (x : ℂ))]; ring
  rw [hrhs] at h; exact h.congr_fun fun n ↦ by rw [pow_succ', neg_one_mul, neg_mul, neg_neg]
private lemma boseEinstein_geom_series_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ)) * (x : ℂ)))
      (boseEinsteinFun β x) := by
  have h := geom_exp_series_pos hβ hx (s := 1) (by simp)
  have hrhs : exp (-((β : ℂ) * (x : ℂ))) * (1 - (1 : ℂ) * exp (-((β : ℂ) * (x : ℂ))))⁻¹ =
      boseEinsteinFun β x := by
    rw [boseEinsteinFun_def, exp_neg]; field_simp [exp_ne_zero ((β : ℂ) * (x : ℂ))]
  rw [hrhs] at h; simpa using h
/-- Series form of `fourierPhysCLM ℝ ℂ (fermiDiracDist β hβ)` (Eq. (25)). -/
theorem fourierPhysCLM_fermiDiracDist_eq_series (β : ℝ) (hβ : 0 < β) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (fermiDiracDist β hβ) =
      TemperedDistribution.fourierPhysCLM ℝ ℂ heavisideNegReal + fermiDiracSeriesPV β hβ := by
  ext φ; rw [add_apply, TemperedDistribution.fourierPhysCLM_apply, fermiDiracDist_apply,
    TemperedDistribution.fourierPhysCLM_apply, heavisideNegReal_apply, fermiDiracSeriesPV_apply]
  let g : ℝ → ℂ := fun x ↦ fermiDiracFun β x - if x < 0 then 1 else 0
  have hg_meas : Measurable g := (fermiDiracFun_measurable β).sub
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hg_odd_pos : ∀ t : ℝ, 0 < t → g (-t) = -g t := fun t ht0 ↦ by
    simp only [g, neg_lt_zero.mpr ht0, not_lt.mpr ht0.le, ↓reduceIte, sub_zero,
      fermiDiracFun_def, ofReal_neg]
    have hexp_ne' : exp ((β : ℂ) * (t : ℂ)) + 1 ≠ 0 := by
      exact_mod_cast ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < Real.exp (β * t) + 1).ne'
    have h1 : (exp (-((β : ℂ) * (t : ℂ))) + 1)⁻¹ =
        exp ((β : ℂ) * (t : ℂ)) * (exp ((β : ℂ) * (t : ℂ)) + 1)⁻¹ := by
      rw [exp_neg]; field_simp [hexp_ne', add_comm (1 : ℂ)]; ring
    have hcancel := mul_inv_cancel₀ hexp_ne'; rw [mul_neg, h1]; linear_combination hcancel
  have hg_int : Integrable g := by
    have hpos : IntegrableOn g (Ioi 0) := by
      refine (integrableOn_Ioi_exp_neg_mul hβ).mono' hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx; have hge : 1 ≤ Real.exp (β * x) := Real.one_le_exp (mul_pos hβ hx0).le
      have hval : g x = (((Real.exp (β * x) + 1)⁻¹ : ℝ) : ℂ) := by
        simp only [g, not_lt.mpr hx0.le, ↓reduceIte, sub_zero, fermiDiracFun_def,
          ← ofReal_mul, ← ofReal_exp]; push_cast; rfl
      rw [hval, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        show Real.exp (-β * x) = (Real.exp (β * x))⁻¹ by rw [neg_mul, Real.exp_neg]]
      exact inv_anti₀ (Real.exp_pos _) (by linarith)
    have hneg : IntegrableOn g (Iio 0) := by
      have hcomp := (hpos.neg.congr_fun (fun t ht ↦ (hg_odd_pos t ht).symm)
        measurableSet_Ioi).comp_neg
      rw [neg_Ioi, show (-0 : ℝ) = 0 from neg_zero] at hcomp
      exact hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
    rw [← integrableOn_univ]; refine (integrableOn_congr_set_ae ?_).mp (hneg.union hpos)
    rw [ae_eq_set]; exact ⟨by simp, by
      have : (univ : Set ℝ) \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = {(0 : ℝ)} := by ext x; simp
      rw [this]; simp⟩
  have hsub_eq : (∫ x : ℝ, fermiDiracFun β x * SchwartzMap.fourierPhysCLM ℝ ℂ φ x) -
      (∫ x in Iio (0 : ℝ), SchwartzMap.fourierPhysCLM ℝ ℂ φ x) =
      ∫ x : ℝ, g x * SchwartzMap.fourierPhysCLM ℝ ℂ φ x := by
    have hheav : (∫ x in Iio (0 : ℝ), SchwartzMap.fourierPhysCLM ℝ ℂ φ x) =
        ∫ x : ℝ, (if x < 0 then (1 : ℂ) else 0) * SchwartzMap.fourierPhysCLM ℝ ℂ φ x := by
      rw [← integral_indicator measurableSet_Iio]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x < 0 <;> simp [hx])
    rw [hheav, ← integral_sub (integrable_fermiDiracFun_mul β _)
      (integrable_schwartz_step_mul (SchwartzMap.fourierPhysCLM ℝ ℂ φ))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [g]; ring)
  rw [eq_add_of_sub_eq hsub_eq, integral_L1_mul_fourierPhysCLM hg_int φ]
  have hinner : ∀ k : ℝ, (∫ x : ℝ, g x * exp (-I * (x : ℂ) * (k : ℂ))) =
      fermiDiracSeriesFun β k := fun k ↦ by
    have hint_k : Integrable (fun x : ℝ ↦ g x * exp (-I * (x : ℂ) * (k : ℂ))) :=
      hg_int.norm.mono' (hg_meas.mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_exp]; simp)
    have hsplit : (∫ x : ℝ, g x * exp (-I * (x : ℂ) * (k : ℂ))) =
        (∫ x in Iic (0 : ℝ), g x * exp (-I * (x : ℂ) * (k : ℂ))) +
          ∫ x in Ioi (0 : ℝ), g x * exp (-I * (x : ℂ) * (k : ℂ)) :=
      (integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_k).symm.trans
        (by simp only [compl_Iic])
    have hneg_fold : (∫ x in Iic (0 : ℝ), g x * exp (-I * (x : ℂ) * (k : ℂ))) =
        -(∫ x in Ioi (0 : ℝ), fermiDiracFun β x * exp (I * (x : ℂ) * (k : ℂ))) := by
      rw [integral_Iic_zero_eq_Ioi_neg, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [hg_odd_pos x hx]
      simp only [g, not_lt.mpr (mem_Ioi.mp hx).le, ↓reduceIte, sub_zero, ofReal_neg]; ring_nf
    have hpos_fold : (∫ x in Ioi (0 : ℝ), g x * exp (-I * (x : ℂ) * (k : ℂ))) =
        ∫ x in Ioi (0 : ℝ), fermiDiracFun β x * exp (-I * (x : ℂ) * (k : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        simp [g, not_lt.mpr (mem_Ioi.mp hx).le]
    have hint_fd : ∀ c : ℂ, c.re = 0 → IntegrableOn
        (fun x : ℝ ↦ fermiDiracFun β x * exp (c * (x : ℂ) * (k : ℂ))) (Ioi 0) := fun c hc ↦ by
      refine hg_int.norm.integrableOn.mono' ((fermiDiracFun_measurable β).mul
        (continuous_exp.comp (by fun_prop : Continuous fun x : ℝ ↦
          c * (x : ℂ) * (k : ℂ))).measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, norm_exp, show (c * (x : ℂ) * (k : ℂ)).re = 0 by simp [hc],
        Real.exp_zero, mul_one]; simp [g, not_lt.mpr (mem_Ioi.mp hx).le]
    rw [hsplit, hneg_fold, hpos_fold, add_comm, ← sub_eq_add_neg,
      ← integral_sub (hint_fd (-I) (by simp)) (hint_fd I (by simp)),
      setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦ ∑' n : ℕ, (-((-1 : ℂ) ^ (n + 1))) *
          exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ)) * (x : ℂ)) *
            (exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ)))) fun x hx ↦ by
        rw [← mul_sub, ← (fermiDirac_geom_series_pos hβ hx).tsum_eq, ← tsum_mul_right]
        exact tsum_congr fun n ↦ by push_cast; ring_nf]
    rw [integral_Ioi_series_laplace_sub (c := fun n : ℕ ↦ -((-1 : ℂ) ^ (n + 1)))
      (fun _ ↦ by simp) hβ]; simp_rw [neg_div]; rw [tsum_neg, neg_mul_neg]; rfl
  simp_rw [hinner]
  rw [integral_odd_mul_of_norm_le_mul_abs (fermiDiracSeriesFun_measurable β)
    (norm_series_kernel_le (c := fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1)) (fun _ ↦ by simp) hβ)
    (fun k ↦ by simp) φ, add_comm]
/-- Distributional Fourier transform of `fermiDiracDist β hβ` (Eq. (28)). -/
theorem fourierPhysCLM_fermiDiracDist (β : ℝ) (hβ : 0 < β) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (fermiDiracDist β hβ) =
      (Real.pi : ℂ) • TemperedDistribution.delta (0 : ℝ) + fermiDiracFourierPV β hβ := by
  rw [fourierPhysCLM_fermiDiracDist_eq_series β hβ, fourierPhysCLM_heavisideNegReal,
    sub_add_eq_add_sub, add_sub_assoc]; congr 1; ext φ
  rw [sub_apply, smul_apply, fermiDiracSeriesPV_apply, pvInvReal_apply, fermiDiracFourierPV_apply,
    smul_eq_mul, ← integral_const_mul, ← integral_sub
      (integrableOn_Ioi_odd_of_norm_le_mul_abs (fermiDiracSeriesFun_measurable β)
        (norm_series_kernel_le (fun _ ↦ by simp) hβ) φ)
      ((integrableOn_Ioi_pvInv_diff φ).const_mul (1 / I))]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
  have hk0 : k ≠ 0 := (mem_Ioi.mp hk).ne'; have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk0
  rw [fermiDiracSeriesFun_def, (hasSum_fermiDirac_series hβ hk0).tsum_eq,
    ← mul_assoc (1 / I), ← sub_mul]; congr 1; field_simp [I_ne_zero, hkc]; ring
private lemma integrable_boseEinstein_fourier_prod {β : ℝ} (hβ : 0 < β) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ boseEinsteinFun β p.1 *
      ((exp (-I * (p.1 : ℂ) * (p.2 : ℂ)) - exp (I * (p.1 : ℂ) * (p.2 : ℂ))) * φ p.2))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hG_meas : Measurable (fun p : ℝ × ℝ ↦ boseEinsteinFun β p.1 *
      ((exp (-I * (p.1 : ℂ) * (p.2 : ℂ)) - exp (I * (p.1 : ℂ) * (p.2 : ℂ))) * φ p.2)) :=
    ((boseEinsteinFun_measurable β).comp measurable_fst).mul
      (((continuous_exp.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          -I * (p.1 : ℂ) * (p.2 : ℂ))).sub
        (continuous_exp.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          I * (p.1 : ℂ) * (p.2 : ℂ)))).measurable.mul
        (φ.continuous.measurable.comp measurable_snd))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    Measure.restrict_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, Measure.add_prod]
  refine Integrable.add_measure ?_ ?_
  · refine ((integrableOn_const (hs := by simp) (C := 2 / β)).mul_prod
      (integrable_schwartz_mul_abs φ)).mono' hG_meas.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hG_meas.norm
      (measurable_const.mul (measurable_snd.norm.mul
        (φ.continuous.measurable.comp measurable_snd).norm)))).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine Eventually.of_forall fun y ↦ ?_; have hx0 : 0 < x := hx.1; rw [norm_mul, norm_mul]
    calc ‖boseEinsteinFun β x‖ *
            (‖exp (-I * (x : ℂ) * (y : ℂ)) - exp (I * (x : ℂ) * (y : ℂ))‖ * ‖φ y‖)
        ≤ (β * x)⁻¹ * ((2 * (|y| * x)) * ‖φ y‖) := mul_le_mul (norm_boseEinsteinFun_pos_le hβ hx0)
            (mul_le_mul_of_nonneg_right (norm_cexp_neg_I_sub_cexp_I_pos hx0 y)
              (norm_nonneg (φ y))) (by positivity) (by positivity)
      _ = (2 / β) * (|y| * ‖φ y‖) := by field_simp [hβ.ne', hx0.ne']
  · have hc1_den : 0 < 1 - Real.exp (-β) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))
    refine ((((integrableOn_Ioi_exp_neg_mul hβ).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul
      (2 * (1 - Real.exp (-β))⁻¹)).mul_prod (φ.integrable (μ := volume)).norm).mono'
      hG_meas.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hG_meas.norm
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_fst))).mul
        (φ.continuous.measurable.comp measurable_snd).norm))).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine Eventually.of_forall fun y ↦ ?_
    have hexp2 : ‖exp (-I * (x : ℂ) * (y : ℂ)) - exp (I * (x : ℂ) * (y : ℂ))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_exp, norm_exp]; simp; norm_num)
    rw [norm_mul, norm_mul]
    calc ‖boseEinsteinFun β x‖ *
            (‖exp (-I * (x : ℂ) * (y : ℂ)) - exp (I * (x : ℂ) * (y : ℂ))‖ * ‖φ y‖)
        ≤ ((1 - Real.exp (-β))⁻¹ * Real.exp (-β * x)) * (2 * ‖φ y‖) :=
          mul_le_mul (norm_boseEinsteinFun_large_le hβ hx)
            (mul_le_mul_of_nonneg_right hexp2 (norm_nonneg (φ y))) (by positivity) (by positivity)
      _ = 2 * (1 - Real.exp (-β))⁻¹ * Real.exp (-β * x) * ‖φ y‖ := by ring
/-- Distributional Fourier transform of `boseEinsteinPV β hβ` (Eq. (29)). -/
theorem fourierPhysCLM_boseEinsteinPV (β : ℝ) (hβ : 0 < β) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (boseEinsteinPV β hβ) =
      boseEinsteinFourierPV β hβ - (Real.pi : ℂ) • TemperedDistribution.delta (0 : ℝ) := by
  have hsgn_eq : sgnDist = volume.toTemperedDistribution - (2 : ℂ) • heavisideNegReal := by
    ext ψ; simp only [sgnDist_def, sub_apply, smul_apply, smul_eq_mul]
    have h := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u ψ) heavisideReal_add_heavisideNegReal
    simp only [add_apply] at h; linear_combination 2 * h
  have hf_sgn : TemperedDistribution.fourierPhysCLM ℝ ℂ sgnDist = (2 / I) • pvInvReal := by
    rw [hsgn_eq, map_sub, map_smul, fourierPhysCLM_volume, fourierPhysCLM_heavisideNegReal]
    ext ψ; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  let halfCothPV : 𝓢'(ℝ, ℂ) := pvOddTempered (halfCothFun β)
    (by positivity) (by norm_num) (by positivity) (half_coth_aestronglyMeasurable β)
    (fun _ hx ↦ half_coth_pos_bound hβ hx.1) (fun _ hx ↦ half_coth_large_bound hβ hx)
  have hmain : TemperedDistribution.fourierPhysCLM ℝ ℂ halfCothPV = boseEinsteinFourierPV β hβ := by
    ext φ
    have hdecomp : halfCothPV =
        (1 / 2 : ℂ) • sgnDist + (halfCothPV - (1 / 2 : ℂ) • sgnDist) := by abel
    rw [hdecomp, map_add, map_smul, hf_sgn, add_apply, smul_apply, smul_apply, pvInvReal_apply,
      boseEinsteinFourierPV_apply, smul_eq_mul, smul_eq_mul]
    have hdiff_eval : ∀ ψ : 𝓢(ℝ, ℂ), (halfCothPV - (1 / 2 : ℂ) • sgnDist) ψ =
          ∫ x in Ioi (0 : ℝ), boseEinsteinFun β x * (ψ x - ψ (-x)) := fun ψ ↦ by
      have hrefl_int : Integrable (fun x : ℝ ↦ ψ (-x)) :=
        ((reflectSchwartzCLM ψ).integrable (μ := volume)).congr
          (Eventually.of_forall fun x ↦ reflectSchwartzCLM_apply ψ x)
      have hsub_int : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℂ) * (ψ x - ψ (-x))) (Ioi 0) :=
        (((ψ.integrable (μ := volume)).sub hrefl_int).const_mul (1 / 2 : ℂ)).integrableOn
      dsimp only [halfCothPV]; rw [sub_apply, smul_apply, pvOddTempered_apply, sgnDist_apply,
        show (0 : ℝ) = -0 from neg_zero.symm, setIntegral_Iio_neg_eq_Ioi (ψ : ℝ → ℂ) 0, neg_zero,
        smul_eq_mul,
        ← integral_sub (ψ.integrable (μ := volume)).integrableOn hrefl_int.integrableOn,
        ← integral_const_mul, ← integral_sub (integrableOn_Ioi_odd_pv_zero (by positivity)
          (by norm_num) (by positivity) (half_coth_aestronglyMeasurable β)
          (fun _ hx ↦ half_coth_pos_bound hβ hx.1) (fun _ hx ↦ half_coth_large_bound hβ hx) ψ)
          hsub_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hde := boseEinsteinFun_eq_neg_half_add_half_coth hβ (mem_Ioi.mp hx).ne'
      rw [halfCothFun_def]; linear_combination -hde * (ψ x - ψ (-x))
    rw [TemperedDistribution.fourierPhysCLM_apply, hdiff_eval]
    have hhat_diff : ∀ x : ℝ,
        SchwartzMap.fourierPhysCLM ℝ ℂ φ x - SchwartzMap.fourierPhysCLM ℝ ℂ φ (-x) =
          ∫ k : ℝ, (exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ))) * φ k :=
      fun x ↦ by
        have hint_e : ∀ s : ℝ, Integrable (fun k : ℝ ↦ exp (-I * ((s : ℂ) * (k : ℂ))) * φ k) :=
          fun s ↦ (φ.integrable (μ := volume)).norm.mono' (by fun_prop)
            (Eventually.of_forall fun k ↦ by rw [norm_mul, norm_exp]; simp [mul_comm])
        simp only [SchwartzMap.fourierPhysCLM_apply_eq_integral, smul_eq_mul,
          RCLike.inner_apply, conj_trivial, ofReal_mul, ofReal_neg, mul_assoc]
        rw [← integral_sub (hint_e x) (by simpa using hint_e (-x))]
        refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_); ring_nf
    have hswap : (∫ x in Ioi (0 : ℝ), boseEinsteinFun β x *
            (SchwartzMap.fourierPhysCLM ℝ ℂ φ x - SchwartzMap.fourierPhysCLM ℝ ℂ φ (-x))) =
        ∫ k : ℝ, (∫ x in Ioi (0 : ℝ),
          boseEinsteinFun β x * (exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ)))) *
          φ k := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦ ∫ k : ℝ,
            boseEinsteinFun β x *
              ((exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ))) * φ k)) fun x _ ↦ by
          rw [hhat_diff x, ← integral_const_mul],
        integral_integral_swap (integrable_boseEinstein_fourier_prod hβ φ)]
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      simp_rw [← mul_assoc]; rw [integral_mul_const]
    let I_in : ℝ → ℂ := fun k ↦ -(2 * I * (k : ℂ)) *
        ∑' n : ℕ, (1 : ℂ) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)
    have hI_eq : ∀ k : ℝ, (∫ x in Ioi (0 : ℝ),
        boseEinsteinFun β x * (exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ)))) =
        I_in k := fun k ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦
            ∑' n : ℕ, (1 : ℂ) * exp (-((β : ℂ) * ((n + 1 : ℕ) : ℂ)) * (x : ℂ)) *
              (exp (-I * (x : ℂ) * (k : ℂ)) - exp (I * (x : ℂ) * (k : ℂ)))) fun x hx ↦ by
          rw [← (boseEinstein_geom_series_pos hβ hx).tsum_eq, ← tsum_mul_right]
          exact tsum_congr fun n ↦ by ring]
      exact integral_Ioi_series_laplace_sub (c := fun _ ↦ 1) (fun _ ↦ by simp) hβ
    have hI_meas : Measurable I_in :=
      ((measurable_const.mul continuous_ofReal.measurable).neg).mul (measurable_series_sum _ β)
    have hI_le : ∀ k : ℝ, ‖I_in k‖ ≤ (2 / β ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹) * |k| := fun k ↦ by
      rw [show I_in k = -(2 * I * (k : ℂ) *
        ∑' n : ℕ, (1 : ℂ) / (((β : ℂ) * ((n + 1 : ℕ) : ℂ)) ^ 2 + (k : ℂ) ^ 2)) by
          dsimp only [I_in]; ring, norm_neg]
      exact norm_series_kernel_le (c := fun _ : ℕ ↦ (1 : ℂ)) (fun _ ↦ by simp) hβ k
    rw [hswap]; simp_rw [hI_eq]
    rw [integral_odd_mul_of_norm_le_mul_abs hI_meas hI_le
        (fun k ↦ by dsimp only [I_in]; simp only [ofReal_neg, neg_sq]; ring) φ,
      ← integral_const_mul, ← integral_const_mul, ← integral_add
        (((integrableOn_Ioi_pvInv_diff φ).const_mul (2 / I)).const_mul (1 / 2 : ℂ))
        (integrableOn_Ioi_odd_of_norm_le_mul_abs hI_meas hI_le φ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (mem_Ioi.mp hk).ne'; have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk0
    have hβc : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
    dsimp only [I_in]; rw [(hasSum_boseEinstein_series hβ hk0).tsum_eq,
      ← mul_assoc (1 / 2 : ℂ), ← mul_assoc ((1 / 2 : ℂ) * (2 / I)), ← add_mul]; congr 1
    have hcoth_comm : coth ((k : ℂ) * (Real.pi : ℂ) / (β : ℂ)) =
        coth ((Real.pi : ℂ) * (k : ℂ) / (β : ℂ)) := by ring_nf
    field_simp [I_ne_zero, hkc, hβc]; rw [hcoth_comm, I_sq]; ring
  have hbose_eq :
      boseEinsteinPV β hβ = (-1 / 2 : ℂ) • volume.toTemperedDistribution + halfCothPV := by
    ext ψ; simp [boseEinsteinPV_apply, halfCothPV]
  rw [hbose_eq, map_add, map_smul, fourierPhysCLM_volume, hmain, sub_eq_add_neg, add_comm]
  congr 1; ext φ; simp only [smul_apply, neg_apply, smul_eq_mul]; ring
end Papers.arxiv_1912_11614
