module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari, "Bound on
   FWER for correlated normal distribution", arXiv:1908.02193v2, https://arxiv.org/abs/1908.02193,
   DOI: https://doi.org/10.1016/j.spl.2020.108943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02193.Derivatives
public import Papers.arxiv_1908_02193.QuantileScaling

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Quantile Change-of-Variables and Uniform Second-Moment Decay Criterion

This module formalizes the quantile change-of-variables formula $u = n\,Q(d(\rho, c, z))$ on the
upper tail $\{z \mid 1 < d(\rho, c, z)\}$ and the uniform $L^1$ decay criterion
`tendstoUniformlyOn_secondMoment_integral_abs_zero` on compact correlation subintervals
$[a, b] \subset (0, 1)$ used in Section 4.1 and the Appendix of Nabaneet Das and Subir K. Bhandari,
*Bound on FWER for correlated normal distribution* (`main.tex`,
`arXiv:1908.02193v2`).

## Main declarations

- `Papers.arxiv_1908_02193.latentQuantilePoint`,
  `Papers.arxiv_1908_02193.latentQuantilePoint_def`,
  `Papers.arxiv_1908_02193.latentQuantilePoint_one`,
  `Papers.arxiv_1908_02193.shift_latentQuantilePoint`: the quantile parametrization
  $z_n(\rho, c, u) = (\sqrt{1 - \rho}\,d_n(u) - c) / \sqrt{\rho}$ inverting
  $u = n\,Q(d(\rho, c, z))$.
- `Papers.arxiv_1908_02193.hasDerivAt_gaussianCriticalValue`,
  `Papers.arxiv_1908_02193.hasDerivAt_scaledTailThreshold`,
  `Papers.arxiv_1908_02193.hasDerivAt_latentQuantilePoint`: differentiability and derivatives of
  the upper-tail quantile $z_u$, rescaled quantile $d_n(u) = z_{u / n}$, and latent point
  $z_n(\rho, c, u)$.
- `Papers.arxiv_1908_02193.integral_Ioi_shift_one_eq_integral_Ioo`: master one-dimensional
  Jacobian change-of-variables identity transforming tail integrals over
  $z > (\sqrt{1 - \rho} - c) / \sqrt{\rho}$ into integrals over $u \in (0, n\,Q(1))$.
- `Papers.arxiv_1908_02193.tendstoUniformlyOn_secondMoment_integral_abs_zero`,
  `Papers.arxiv_1908_02193.tendstoUniformlyOn_integral_of_abs`,
  `Papers.arxiv_1908_02193.norm_secondMoment_integrand_le`,
  `Papers.arxiv_1908_02193.abs_latentQuantilePoint_le_on_Icc`,
  `Papers.arxiv_1908_02193.abs_shiftDeriv_at_latentQuantilePoint_le`: uniform $L^1$ decay
  criterion for second-derivative moment integrals on $[a, b] \subset (0, 1)$ and uniform kernel
  bounds in the quantile parametrization.

## Source correspondence

`main.tex` (`arXiv:1908.02193v2`):
- Section 4.1 (`lines 210–213`) and Section 6 (`lines 274–277`), quantile change of variables:
  `Papers.arxiv_1908_02193.latentQuantilePoint`,
  `Papers.arxiv_1908_02193.latentQuantilePoint_def`,
  `Papers.arxiv_1908_02193.latentQuantilePoint_one`,
  `Papers.arxiv_1908_02193.shift_latentQuantilePoint`,
  `Papers.arxiv_1908_02193.hasDerivAt_gaussianCriticalValue`,
  `Papers.arxiv_1908_02193.hasDerivAt_scaledTailThreshold`,
  `Papers.arxiv_1908_02193.hasDerivAt_latentQuantilePoint`,
  `Papers.arxiv_1908_02193.integral_Ioi_shift_one_eq_integral_Ioo`,
  `Papers.arxiv_1908_02193.tendstoUniformlyOn_secondMoment_integral_abs_zero`,
  `Papers.arxiv_1908_02193.tendstoUniformlyOn_integral_of_abs`,
  `Papers.arxiv_1908_02193.norm_secondMoment_integrand_le`,
  `Papers.arxiv_1908_02193.abs_latentQuantilePoint_le_on_Icc`,
  `Papers.arxiv_1908_02193.abs_shiftDeriv_at_latentQuantilePoint_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal

namespace Papers.arxiv_1908_02193

/-! ### Quantile parametrization and master Jacobian identity -/

/-- The latent point $z_n(\rho, c, u) = (\sqrt{1 - \rho}\,d_n(u) - c) / \sqrt{\rho}$ at which the
standardized threshold shift equals the rescaled upper-tail quantile $d_n(u) = Q^{-1}(u / n)$. -/
def latentQuantilePoint (n : ℕ) (ρ c u : ℝ) : ℝ :=
  (√(1 - ρ) * scaledTailThreshold n u - c) / √ρ

/-- Defining formula for `Papers.arxiv_1908_02193.latentQuantilePoint`. -/
theorem latentQuantilePoint_def (n : ℕ) (ρ c u : ℝ) :
    latentQuantilePoint n ρ c u = (√(1 - ρ) * scaledTailThreshold n u - c) / √ρ := by
  rfl

/-- At $u = 1$, `latentQuantilePoint n ρ c 1` reduces to `criticalLatentPoint ρ c n`. -/
@[simp, grind =]
theorem latentQuantilePoint_one (n : ℕ) (ρ c : ℝ) :
    latentQuantilePoint n ρ c 1 = criticalLatentPoint ρ c n := by
  rw [latentQuantilePoint_def, criticalLatentPoint_def, scaledTailThreshold_one]

/-- Evaluating `equicorrelatedThresholdShift` at `latentQuantilePoint n ρ c u` recovers
`scaledTailThreshold n u` for every $\rho \in (0, 1)$. -/
theorem shift_latentQuantilePoint {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c u : ℝ) :
    equicorrelatedThresholdShift ρ c (latentQuantilePoint n ρ c u) = scaledTailThreshold n u := by
  have hsρ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ.1).ne'
  have hs1ρ : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hρ.2)).ne'
  rw [equicorrelatedThresholdShift_def, latentQuantilePoint_def, mul_div_cancel₀ _ hsρ]
  field_simp [hs1ρ]
  ring

/-- On the open unit interval $(0, 1)$, `gaussianCriticalValue` has derivative
$-1 / \phi(z_u)$ at $u$. -/
theorem hasDerivAt_gaussianCriticalValue {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt gaussianCriticalValue
      (-(gaussianPDFReal 0 1 (gaussianCriticalValue u))⁻¹) u := by
  have hcont : ContinuousAt gaussianCriticalValue u :=
    continuousOn_gaussianCriticalValue.continuousAt (Ioo_mem_nhds hu.1 hu.2)
  have hQ : HasDerivAt gaussianQ (-gaussianPDFReal 0 1 (gaussianCriticalValue u))
      (gaussianCriticalValue u) :=
    hasDerivAt_gaussianQ (gaussianCriticalValue u)
  have hne : -gaussianPDFReal 0 1 (gaussianCriticalValue u) ≠ 0 :=
    neg_ne_zero.mpr (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hinv : ∀ᶠ y in 𝓝 u, gaussianQ (gaussianCriticalValue y) = y := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
    exact gaussianQ_gaussianCriticalValue hy
  exact (HasDerivAt.of_local_left_inverse hcont hQ hne hinv).congr_deriv inv_neg

/-- On $(0, n)$, `scaledTailThreshold n` has derivative $-1 / (n\,\phi(d_n(u)))$ at $u$. -/
theorem hasDerivAt_scaledTailThreshold {n : ℕ} {u : ℝ} (hu : u ∈ Set.Ioo 0 (n : ℝ)) :
    HasDerivAt (scaledTailThreshold n)
      (-(1 / ((n : ℝ) * gaussianPDFReal 0 1 (scaledTailThreshold n u)))) u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hu.1.trans hu.2
  have hu_mem : u / (n : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hu.1 hn_pos, (div_lt_one hn_pos).mpr hu.2⟩
  have hcomp := (hasDerivAt_gaussianCriticalValue hu_mem).comp u
    ((hasDerivAt_id u).div_const (n : ℝ))
  rw [funext (scaledTailThreshold_def n)]
  refine hcomp.congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [← scaledTailThreshold_def]
  ring

/-- For $\rho \in (0, 1)$ and $u \in (0, n)$, `latentQuantilePoint n ρ c` has derivative
$-\sqrt{1 - \rho} / (\sqrt{\rho}\,n\,\phi(d_n(u)))$ at $u$. -/
theorem hasDerivAt_latentQuantilePoint {n : ℕ} {ρ : ℝ} (_hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (n : ℝ)) :
    HasDerivAt (latentQuantilePoint n ρ c)
      (-(√(1 - ρ) / (√ρ * ((n : ℝ) * gaussianPDFReal 0 1 (scaledTailThreshold n u))))) u := by
  have h1 := ((hasDerivAt_scaledTailThreshold hu).const_mul (√(1 - ρ))).sub_const c
  have h2 := h1.div_const (√ρ)
  rw [funext (latentQuantilePoint_def n ρ c)]
  refine h2.congr_deriv ?_
  ring

private lemma strictAntiOn_scaledTailThreshold (n : ℕ) :
    StrictAntiOn (scaledTailThreshold n) (Set.Ioo 0 (n : ℝ)) := by
  intro u hu v hv huv
  have hn_pos : (0 : ℝ) < (n : ℝ) := hu.1.trans hu.2
  have hu' : u / (n : ℝ) ∈ Set.Ioo 0 1 := ⟨div_pos hu.1 hn_pos, (div_lt_one hn_pos).mpr hu.2⟩
  have hv' : v / (n : ℝ) ∈ Set.Ioo 0 1 := ⟨div_pos hv.1 hn_pos, (div_lt_one hn_pos).mpr hv.2⟩
  rw [scaledTailThreshold_def, scaledTailThreshold_def]
  exact strictAntiOn_gaussianCriticalValue hu' hv' (div_lt_div_of_pos_right huv hn_pos)

private lemma image_latentQuantilePoint_Ioo {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    (latentQuantilePoint n ρ c) '' Set.Ioo 0 ((n : ℝ) * gaussianQ 1) =
      Set.Ioi ((√(1 - ρ) * 1 - c) / √ρ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsρ_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ.1
  have hs1ρ_pos : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ.2)
  have huMax_lt : (n : ℝ) * gaussianQ 1 < (n : ℝ) :=
    mul_lt_of_lt_one_right hn_pos (gaussianQ_lt_one 1)
  ext z
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have hu_mem : u / (n : ℝ) ∈ Set.Ioo 0 1 :=
      ⟨div_pos hu0 hn_pos, (div_lt_one hn_pos).mpr (hu1.trans huMax_lt)⟩
    have hQ1_mem : gaussianQ 1 ∈ Set.Ioo 0 1 := ⟨gaussianQ_pos 1, gaussianQ_lt_one 1⟩
    have hd_gt1 : 1 < scaledTailThreshold n u := by
      rw [← gaussianCriticalValue_gaussianQ 1, scaledTailThreshold_def]
      exact strictAntiOn_gaussianCriticalValue hu_mem hQ1_mem
        ((div_lt_iff₀ hn_pos).mpr (hu1.trans_eq (mul_comm _ _)))
    rw [latentQuantilePoint_def]
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (mul_lt_mul_of_pos_left hd_gt1 hs1ρ_pos) c) hsρ_pos
  · intro hz
    set d : ℝ := equicorrelatedThresholdShift ρ c z
    have hd_gt1 : 1 < d := by
      rw [show d = (c + √ρ * z) / √(1 - ρ) from equicorrelatedThresholdShift_def ρ c z,
        lt_div_iff₀ hs1ρ_pos]
      have h1 : √(1 - ρ) * 1 - c < z * √ρ := (div_lt_iff₀ hsρ_pos).mp hz
      linarith [show z * √ρ = √ρ * z by ring]
    refine ⟨(n : ℝ) * gaussianQ d, ⟨mul_pos hn_pos (gaussianQ_pos d),
      mul_lt_mul_of_pos_left (strictAnti_gaussianQ hd_gt1) hn_pos⟩, ?_⟩
    have hscaled : scaledTailThreshold n ((n : ℝ) * gaussianQ d) = d := by
      rw [scaledTailThreshold_def, mul_div_cancel_left₀ _ hn_pos.ne',
        gaussianCriticalValue_gaussianQ]
    rw [latentQuantilePoint_def, hscaled,
      show d = (c + √ρ * z) / √(1 - ρ) from equicorrelatedThresholdShift_def ρ c z,
      mul_div_cancel₀ _ hs1ρ_pos.ne']
    field_simp [hsρ_pos.ne']
    ring

/-- Master quantile change-of-variables identity on $\{z \mid 1 < d(\rho, c, z)\}$: for $n \ge 1$,
$\rho \in (0, 1)$, and any weight function $W : \mathbb{R} \to \mathbb{R}$, changing variables via
$z = z_n(\rho, c, u)$ transforms the integral over $z > (\sqrt{1 - \rho} - c) / \sqrt{\rho}$ into
an integral over $u \in (0, n\,Q(1))$. -/
theorem integral_Ioi_shift_one_eq_integral_Ioo {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) (W : ℝ → ℝ) :
    ∫ z in Set.Ioi ((√(1 - ρ) * 1 - c) / √ρ),
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) * W z *
          gaussianPDFReal 0 1 z =
      ∫ u in Set.Ioo 0 ((n : ℝ) * gaussianQ 1),
        (1 - u / (n : ℝ)) ^ (n - 2) * (√(1 - ρ) / √ρ) *
          W (latentQuantilePoint n ρ c u) *
          gaussianPDFReal 0 1 (latentQuantilePoint n ρ c u) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsρ_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ.1
  have hs1ρ_pos : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ.2)
  have huMax_lt : (n : ℝ) * gaussianQ 1 < (n : ℝ) :=
    mul_lt_of_lt_one_right hn_pos (gaussianQ_lt_one 1)
  have hinj : Set.InjOn (latentQuantilePoint n ρ c) (Set.Ioo 0 ((n : ℝ) * gaussianQ 1)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : u₁ ∈ Set.Ioo 0 (n : ℝ) := ⟨hu₁.1, hu₁.2.trans huMax_lt⟩
    have hu₂' : u₂ ∈ Set.Ioo 0 (n : ℝ) := ⟨hu₂.1, hu₂.2.trans huMax_lt⟩
    have hd_eq : scaledTailThreshold n u₁ = scaledTailThreshold n u₂ := by
      have h1 := congrArg (fun x ↦ (√ρ * x + c) / √(1 - ρ)) heq
      rw [latentQuantilePoint_def, latentQuantilePoint_def, mul_div_cancel₀ _ hsρ_pos.ne',
        mul_div_cancel₀ _ hsρ_pos.ne'] at h1
      simp only [sub_add_cancel] at h1
      exact mul_left_cancel₀ hs1ρ_pos.ne' ((div_left_inj₀ hs1ρ_pos.ne').mp h1)
    exact (strictAntiOn_scaledTailThreshold n).injOn hu₁' hu₂' hd_eq
  rw [← image_latentQuantilePoint_Ioo hn hρ c,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦
        (hasDerivAt_latentQuantilePoint hρ c ⟨hu.1, hu.2.trans huMax_lt⟩).hasDerivWithinAt)
      hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu_lt_n : u < (n : ℝ) := hu.2.trans huMax_lt
  have hφd_pos : 0 < gaussianPDFReal 0 1 (scaledTailThreshold n u) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have habs : |-(√(1 - ρ) / (√ρ * ((n : ℝ) * gaussianPDFReal 0 1 (scaledTailThreshold n u))))| =
      √(1 - ρ) / (√ρ * ((n : ℝ) * gaussianPDFReal 0 1 (scaledTailThreshold n u))) := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have hcdf_eq : cdf (gaussianReal 0 1) (scaledTailThreshold n u) = 1 - u / (n : ℝ) := by
    linarith [gaussianQ_eq_one_sub_cdf (scaledTailThreshold n u),
      gaussianQ_scaledTailThreshold hu.1 hu_lt_n]
  rw [smul_eq_mul, habs, shift_latentQuantilePoint hρ c u, hcdf_eq]
  field_simp [hsρ_pos.ne', hn_pos.ne', hφd_pos.ne']

/-! ### Uniform tail-region and Gaussian-kernel domination helpers -/

private lemma one_sub_div_nat_pow_le_exp_neg_half {n : ℕ} (hn : 4 ≤ n) {u : ℝ}
    (hu₀ : 0 ≤ u) (hun : u ≤ (n : ℝ)) :
    (1 - u / (n : ℝ)) ^ (n - 2) ≤ Real.exp (-u / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 - u / (n : ℝ) ≤ Real.exp (-u / (n : ℝ)) := by
    have h := Real.add_one_le_exp (-u / (n : ℝ))
    linarith [show -u / (n : ℝ) + 1 = 1 - u / (n : ℝ) by ring]
  have hpow : (1 - u / (n : ℝ)) ^ (n - 2) ≤
      Real.exp (((n - 2 : ℕ) : ℝ) * (-u / (n : ℝ))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn_pos).mpr hun)) h1 (n - 2)
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  rw [hcast, show ((n : ℝ) - 2) * (-u / (n : ℝ)) = -(((n : ℝ) - 2) * u / (n : ℝ)) by ring,
    show -u / 2 = -(u / 2) by ring, neg_le_neg_iff, div_le_div_iff₀ two_pos hn_pos]
  nlinarith

private lemma integrableOn_max_rpow_neg_half_mul_exp :
    IntegrableOn (fun u : ℝ ↦ max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)) (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have h_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).1
    refine h_rpow.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := hu.1
    have hge1 : 1 ≤ u ^ (-(1 : ℝ) / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu.2 (by norm_num)
    rw [Real.norm_of_nonneg (by positivity), max_eq_left hge1]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu_pos.le _)
      (Real.exp_le_one_iff.mpr (by linarith))
  · have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 1) :=
      integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 1
    refine hexp.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hle1 : u ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Set.mem_Ioi.mp hu).le (by norm_num)
    rw [max_eq_right hle1, one_mul]
    exact congrArg Real.exp (by ring)

private lemma integrableOn_mul_max_rpow_neg_half_mul_exp :
    IntegrableOn (fun u : ℝ ↦ u * max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)) (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_max_rpow_neg_half_mul_exp.mono_set Set.Ioc_subset_Ioi_self).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hu.1.le
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (le_max_of_le_right zero_le_one) hu.2) (Real.exp_nonneg _)
  · have hexp : IntegrableOn (fun u : ℝ ↦ 4 * Real.exp (-(1 / 4 : ℝ) * u)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 4 : ℝ)) < 0) 1).const_mul 4
    refine hexp.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
    have hu1 : 1 < u := Set.mem_Ioi.mp hu
    have hle1 : u ^ (-(1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by norm_num)
    have hu_exp : u ≤ 4 * Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
    have hprod : Real.exp (u / 4) * Real.exp (-u / 2) = Real.exp (-(1 / 4 : ℝ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_of_nonneg (by positivity), max_eq_right hle1, mul_one]
    calc
      u * Real.exp (-u / 2) ≤ (4 * Real.exp (u / 4)) * Real.exp (-u / 2) :=
        mul_le_mul_of_nonneg_right hu_exp (Real.exp_nonneg _)
      _ = 4 * Real.exp (-(1 / 4 : ℝ) * u) := by rw [mul_assoc, hprod]

/-- Boundedness of $|x|^k e^{-\kappa x^2}$ on $\mathbb{R}$ for every $k \in \mathbb{N}$ and
$\kappa > 0$. -/
theorem exists_rpow_mul_exp_neg_sq_le (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ M > 0, ∀ x : ℝ, |x| ^ k * Real.exp (-κ * x ^ 2) ≤ M := by
  have hlim : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-κ * x ^ 2)) atTop (nhds 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ κ⁻¹ ^ k * ((κ * x) ^ k * Real.exp (-(κ * x))))
        atTop (nhds 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop hκ)
      simpa using h1.const_mul (κ⁻¹ ^ k)
    refine squeeze_zero' ?_ ?_ hlin
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (pow_nonneg hx k) (Real.exp_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      have hx_sq : x ≤ x ^ 2 := by nlinarith
      have hexp : Real.exp (-κ * x ^ 2) ≤ Real.exp (-(κ * x)) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx_sq hκ.le])
      have hκx : x ^ k = κ⁻¹ ^ k * (κ * x) ^ k := by
        rw [← mul_pow, inv_mul_cancel_left₀ hκ.ne']
      calc
        x ^ k * Real.exp (-κ * x ^ 2) ≤ x ^ k * Real.exp (-(κ * x)) :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg hx0 k)
        _ = κ⁻¹ ^ k * ((κ * x) ^ k * Real.exp (-(κ * x))) := by rw [hκx, mul_assoc]
  rcases eventually_atTop.mp (hlim.eventually (eventually_lt_nhds one_pos)) with ⟨R, hR⟩
  let R₀ : ℝ := max R 0
  refine ⟨max 1 (R₀ ^ k), by positivity, fun x ↦ ?_⟩
  rcases le_total |x| R₀ with hle | hgt
  · have hp : |x| ^ k ≤ R₀ ^ k := pow_le_pow_left₀ (abs_nonneg x) hle k
    have he : Real.exp (-κ * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact ((mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) k) he).trans hp).trans
      (le_max_right 1 _)
  · have hgtR : R ≤ |x| := (le_max_left R 0).trans hgt
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    rw [← hsq]
    exact (hR |x| hgtR).le.trans (le_max_left 1 _)

private lemma cdf_pow_le_one_sub_gaussianQ_one {n : ℕ} {ρ c z : ℝ}
    (hz : z ≤ (√(1 - ρ) * 1 - c) / √ρ) (hρ : ρ ∈ Set.Ioo 0 1) :
    cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) ≤
      (1 - gaussianQ 1) ^ (n - 2) := by
  have hsρ_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ.1
  have hs1ρ_pos : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ.2)
  have hd_le1 : equicorrelatedThresholdShift ρ c z ≤ 1 := by
    rw [equicorrelatedThresholdShift_def, div_le_one hs1ρ_pos]
    have h1 : z * √ρ ≤ √(1 - ρ) * 1 - c := (le_div_iff₀ hsρ_pos).mp hz
    linarith [show z * √ρ = √ρ * z by ring]
  have hcdf_le : cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ≤ 1 - gaussianQ 1 := by
    have hQ : gaussianQ 1 ≤ gaussianQ (equicorrelatedThresholdShift ρ c z) :=
      strictAnti_gaussianQ.antitone hd_le1
    linarith [gaussianQ_eq_one_sub_cdf (equicorrelatedThresholdShift ρ c z)]
  exact pow_le_pow_left₀ (cdf_nonneg (gaussianReal 0 1) _) hcdf_le (n - 2)

private lemma tendsto_nat_pow_mul_rpow_mul_poly_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (p k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * q ^ (n - 2) * (Real.log (n : ℝ)) ^ k) atTop (nhds 0) := by
  have hlog_le : ∀ n : ℕ, 1 ≤ n → Real.log (n : ℝ) ≤ (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hbase : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (p + k) * ((n : ℝ) ^ (p + k) * q ^ n))
      atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one (p + k)
      (by rwa [abs_of_nonneg hq0] : |q| < 1)).const_mul ((3 : ℝ) ^ (p + k))
  have hshift' : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (p + k) * (((n - 2 : ℕ) : ℝ) ^ (p + k) *
      q ^ (n - 2))) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hbase ⊢
    intro ε hε
    rcases hbase ε hε with ⟨N, hN⟩
    exact ⟨N + 2, fun n hn ↦ hN (n - 2) (by omega)⟩
  refine squeeze_zero' ?_ ?_ hshift'
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    positivity
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    have hp : (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ k :=
      pow_le_pow_left₀ hlog0 (hlog_le n (by omega)) k
    have hn_le : (n : ℝ) ≤ 3 * ((n - 2 : ℕ) : ℝ) := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    have hpow_le : (n : ℝ) ^ (p + k) ≤ (3 : ℝ) ^ (p + k) * ((n - 2 : ℕ) : ℝ) ^ (p + k) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hn0 hn_le (p + k)
    calc
      (n : ℝ) ^ p * q ^ (n - 2) * (Real.log (n : ℝ)) ^ k ≤
          (n : ℝ) ^ p * q ^ (n - 2) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (n : ℝ) ^ (p + k) * q ^ (n - 2) := by rw [pow_add]; ring
      _ ≤ (3 : ℝ) ^ (p + k) * ((n - 2 : ℕ) : ℝ) ^ (p + k) * q ^ (n - 2) :=
        mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hq0 _)
      _ = (3 : ℝ) ^ (p + k) * (((n - 2 : ℕ) : ℝ) ^ (p + k) * q ^ (n - 2)) := by ring

private lemma tendsto_nat_pow_mul_rpow_mul_threshold_pow_zero {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (p k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * q ^ (n - 2) * |c n| ^ k) atTop (nhds 0) := by
  have htheta := isAsymptoticTheta_sq_threshold_log hα hc
  rw [isAsymptoticTheta_iff] at htheta
  obtain ⟨_, _, c₂, _, M, hM⟩ := htheta
  have hmaj : Tendsto (fun n : ℕ ↦ (c₂ + 1) ^ k *
      ((n : ℝ) ^ p * q ^ (n - 2) * (Real.log (n : ℝ)) ^ k)) atTop (nhds 0) := by
    simpa using (tendsto_nat_pow_mul_rpow_mul_poly_zero hq0 hq1 p k).const_mul ((c₂ + 1) ^ k)
  refine squeeze_zero' ?_ ?_ hmaj
  · exact Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [eventually_ge_atTop (max M 4),
      (tendsto_threshold_atTop hc).eventually (eventually_gt_atTop (1 : ℝ))] with n hn hcn1
    have hnM : M ≤ n := (le_max_left M 4).trans hn
    have hn4 : 4 ≤ n := (le_max_right M 4).trans hn
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))]
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at h1
        have hpos := Real.exp_pos (1 / 2 : ℝ)
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      have hexp4 : Real.exp 1 ≤ 4 := by
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 / 2)]
      exact hexp4.trans (by exact_mod_cast hn4)
    have hcsq : c n ^ 2 ≤ c₂ * Real.log (n : ℝ) := (hM n hnM).2
    have habs_le : |c n| ≤ (c₂ + 1) * Real.log (n : ℝ) := by
      rw [abs_of_pos (zero_lt_one.trans hcn1)]
      have h1 : c n ≤ c n ^ 2 := by nlinarith
      nlinarith
    have hp : |c n| ^ k ≤ (c₂ + 1) ^ k * (Real.log (n : ℝ)) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le k
    calc
      (n : ℝ) ^ p * q ^ (n - 2) * |c n| ^ k ≤
          (n : ℝ) ^ p * q ^ (n - 2) * ((c₂ + 1) ^ k * (Real.log (n : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (c₂ + 1) ^ k * ((n : ℝ) ^ p * q ^ (n - 2) * (Real.log (n : ℝ)) ^ k) := by ring

private lemma tendsto_sup_pow_mul_gaussianPDFReal_criticalLatentPoint_Icc {a b : ℝ} {c : ℕ → ℝ}
    {α : ℝ} (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) (k : ℕ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc a b,
      |c n| ^ k * gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n) < ε := by
  by_cases hab : a ≤ b
  · intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hex : ∀ m : ℕ, ∃ n ≥ m, ∃ ρ ∈ Set.Icc a b,
        ε ≤ |c n| ^ k * gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n) := by
      intro m
      obtain ⟨n, hρ_not, hn_ge⟩ := (hnot.and_eventually (eventually_ge_atTop m)).exists
      have hex' : ∃ ρ ∈ Set.Icc a b,
          ε ≤ |c n| ^ k * gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n) := by
        by_contra hall
        exact hρ_not fun ρ hρm ↦ lt_of_not_ge fun hge ↦ hall ⟨ρ, hρm, hge⟩
      rcases hex' with ⟨ρ, hρ_mem, hge⟩
      exact ⟨n, hn_ge, ρ, hρ_mem, hge⟩
    choose nSeq hnSeq ρSeq hρSeq hgeSeq using hex
    have hn_top : Tendsto nSeq atTop atTop :=
      tendsto_atTop_mono hnSeq tendsto_id
    obtain ⟨ρ₀, hρ₀_mem, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_Icc.tendsto_subseq hρSeq
    have hρ₀_ioo : ρ₀ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ₀_mem.1, hρ₀_mem.2.trans_lt hb⟩
    have hzero := tendsto_pow_mul_gaussianPDFReal_criticalLatentPoint
      (hn_top.comp hφ_mono.tendsto_atTop) hφ_lim hρ₀_ioo hα hc k
    have hev_lt := hzero.eventually (eventually_lt_nhds hε)
    rcases eventually_atTop.mp hev_lt with ⟨M₁, hM₁⟩
    rcases eventually_atTop.mp
      ((tendsto_threshold_atTop hc).eventually (eventually_gt_atTop (0 : ℝ))) with ⟨N₀, hN₀⟩
    let m' : ℕ := max M₁ N₀
    have hm'_lt := hM₁ m' (le_max_left M₁ N₀)
    have hm'_ge : N₀ ≤ m' := le_max_right M₁ N₀
    have hphi_ge : N₀ ≤ nSeq (φ m') :=
      hm'_ge.trans ((hφ_mono.id_le m').trans (hnSeq (φ m')))
    have hcn_pos : 0 < c (nSeq (φ m')) := hN₀ _ hphi_ge
    have hge' := hgeSeq (φ m')
    rw [abs_of_pos hcn_pos] at hge'
    dsimp only [Function.comp_apply] at hm'_lt
    linarith
  · intro ε _
    exact Eventually.of_forall fun _ ρ hρ ↦ False.elim (hab (hρ.1.trans hρ.2))

/-- Lebesgue integrability of $|z|^k \phi(z)$ on $\mathbb{R}$ for every $k \in \mathbb{N}$. -/
theorem integrable_abs_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ k * gaussianPDFReal 0 1 z) := by
  by_cases hk : k = 0
  · subst hk
    simpa using ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp (integrable_const (1 : ℝ))).congr
      (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_one])
  · have hmem := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (k : ℝ≥0)
      ENNReal.coe_ne_top
    have hint_g : Integrable (fun z : ℝ ↦ |z| ^ k) (gaussianReal 0 1) := by
      have h1 := hmem.norm.integrable_norm_rpow (by exact_mod_cast hk) ENNReal.coe_ne_top
      simpa [Real.norm_eq_abs, Real.rpow_natCast] using h1
    exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp hint_g).congr (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma continuous_cdf_gaussianReal_std : Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

private lemma continuous_gaussianPDFReal_std : Continuous (gaussianPDFReal 0 1) :=
  (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : WithTop ℕ∞)) 0 1).continuous

/-- Uniform $L^1$ decay of second-derivative moment integrals on compact correlation subintervals
$[a, b] \subset (0, 1)$: if $W_n(\rho, z)$ grows at most polynomially in $(n, |c_n|, |z|)$ on
$\{d(\rho, c_n, z) \le 1\}$ and is dominated by
$C_{\mathrm{main}}\,|c_n|^{k_m}(1 + u) e^{\kappa x^2}$
in the quantile parametrization $u = n\,Q(d)$, then the weighted absolute integral converges to $0$
uniformly for $\rho \in [a, b]$. -/
theorem tendstoUniformlyOn_secondMoment_integral_abs_zero
    {a b : ℝ} {c : ℕ → ℝ} {α : ℝ} (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (W : ℕ → ℝ → ℝ → ℝ) (hW_cont : ∀ n ρ, Continuous (W n ρ))
    {C_tail C_main : ℝ} (hCt : 0 < C_tail) (hCm : 0 < C_main)
    (pt kt mt km : ℕ) {κ : ℝ} (N₀ : ℕ)
    (hpdf_div : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, ∀ u ∈ Set.Ioo 0 (n : ℝ),
      gaussianPDFReal 0 1 ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) /
          gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n) ≤
        √2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
          Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2))
    (hW_int : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, Integrable (fun z ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
        |W n ρ z| * gaussianPDFReal 0 1 z))
    (hW_tail : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, ∀ z ≤ (√(1 - ρ) * 1 - c n) / √ρ,
      |W n ρ z| ≤ C_tail * (n : ℝ) ^ pt * |c n| ^ kt * (1 + |z| ^ mt))
    (hW_main : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, ∀ u ∈ Set.Ioo 0 ((n : ℝ) * gaussianQ 1),
      |W n ρ (latentQuantilePoint n ρ (c n) u)| *
          Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) ≤
        C_main * |c n| ^ km * (1 + u)) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ ∫ z,
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
          |W n ρ z| * gaussianPDFReal 0 1 z) (fun _ ↦ 0) atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hab : a ≤ b
  · have h1a : 0 < 1 - a := sub_pos.mpr (hab.trans_lt hb)
    have hq_nonneg : 0 ≤ 1 - gaussianQ 1 := sub_nonneg.mpr (gaussianQ_lt_one 1).le
    have hq_lt1 : 1 - gaussianQ 1 < 1 := sub_lt_self 1 (gaussianQ_pos 1)
    let J_z : ℝ := ∫ z : ℝ, (1 + |z| ^ mt) * gaussianPDFReal 0 1 z
    have hJz_int : Integrable (fun z : ℝ ↦ (1 + |z| ^ mt) * gaussianPDFReal 0 1 z) :=
      (Integrable.add (integrable_abs_pow_mul_gaussianPDFReal 0)
        (integrable_abs_pow_mul_gaussianPDFReal mt)).congr
        (ae_of_all _ fun z ↦ by simp only [Pi.add_apply, pow_zero, one_mul, add_mul])
    have hJz_nonneg : 0 ≤ J_z := integral_nonneg fun z ↦
      mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 z)
    let J_u : ℝ := ∫ u in Set.Ioi (0 : ℝ),
      (1 + u) * max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)
    have hJu_int : IntegrableOn (fun u : ℝ ↦
        (1 + u) * max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)) (Set.Ioi 0) :=
      (integrableOn_max_rpow_neg_half_mul_exp.add
        integrableOn_mul_max_rpow_neg_half_mul_exp).congr_fun
        (fun u _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hJu_nonneg : 0 ≤ J_u := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (mul_nonneg (by linarith [hu.out]) (le_max_of_le_right zero_le_one))
        (Real.exp_nonneg _)
    let K_tail : ℝ := C_tail * (J_z + 1)
    have hKt_pos : 0 < K_tail := by positivity
    let K_main : ℝ := (√(1 - a) / √a) * C_main * √2 * (J_u + 1)
    have hKm_pos : 0 < K_main :=
      mul_pos (mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr h1a) (Real.sqrt_pos.mpr ha)) hCm)
        (Real.sqrt_pos.mpr zero_lt_two)) (by linarith)
    have htail_lim : Tendsto (fun n : ℕ ↦
        K_tail * ((n : ℝ) ^ (1 + pt) * (1 - gaussianQ 1) ^ (n - 2) * |c n| ^ kt))
        atTop (nhds 0) := by
      simpa using (tendsto_nat_pow_mul_rpow_mul_threshold_pow_zero hα.1 hc hq_nonneg hq_lt1
        (1 + pt) kt).const_mul K_tail
    filter_upwards [eventually_ge_atTop (max N₀ 4),
      htail_lim.eventually (eventually_lt_nhds (half_pos hε)),
      tendsto_sup_pow_mul_gaussianPDFReal_criticalLatentPoint_Icc ha hb hα hc km
        (ε / (2 * K_main)) (div_pos hε (mul_pos zero_lt_two hKm_pos))] with n hn htail hmain ρ hρ
    have hnN₀ : N₀ ≤ n := (le_max_left N₀ 4).trans hn
    have hn4 : 4 ≤ n := (le_max_right N₀ 4).trans hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
    let z_cut : ℝ := (√(1 - ρ) * 1 - c n) / √ρ
    let f_abs : ℝ → ℝ := fun z ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
        |W n ρ z| * gaussianPDFReal 0 1 z
    have hf_abs_int : Integrable f_abs := hW_int n hnN₀ ρ hρ
    have hsplit : ∫ z, f_abs z =
        (∫ z in Set.Iic z_cut, f_abs z) + (∫ z in Set.Ioi z_cut, f_abs z) := by
      have h := setIntegral_union (Set.Iic_disjoint_Ioi (a := z_cut) (b := z_cut) le_rfl)
        measurableSet_Ioi hf_abs_int.integrableOn hf_abs_int.integrableOn
      rwa [Set.Iic_union_Ioi, setIntegral_univ] at h
    have hleft_le : ∫ z in Set.Iic z_cut, f_abs z ≤
        K_tail * ((n : ℝ) ^ (1 + pt) * (1 - gaussianQ 1) ^ (n - 2) * |c n| ^ kt) := by
      let M_t : ℝ := C_tail * ((n : ℝ) ^ (1 + pt) * (1 - gaussianQ 1) ^ (n - 2) * |c n| ^ kt)
      have hmt_nn : 0 ≤ M_t := by dsimp only [M_t]; positivity
      have hmaj_int : IntegrableOn (fun z ↦ M_t * ((1 + |z| ^ mt) * gaussianPDFReal 0 1 z))
          (Set.Iic z_cut) :=
        (hJz_int.const_mul M_t).integrableOn
      have hpt : ∀ z ∈ Set.Iic z_cut,
          f_abs z ≤ M_t * ((1 + |z| ^ mt) * gaussianPDFReal 0 1 z) := by
        intro z hz
        dsimp only [f_abs, M_t]
        have hcdf_le := cdf_pow_le_one_sub_gaussianQ_one (n := n) hz hρ_ioo
        have hφd_le : gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) ≤ 1 := by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          have hsq : 0 ≤ equicorrelatedThresholdShift ρ (c n) z ^ 2 := sq_nonneg _
          exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (Real.exp_le_one_iff.mpr (by nlinarith))).trans
            (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])))
        have hW_le := hW_tail n hnN₀ ρ hρ z hz
        have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
        have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ (c n) z)
        have hφz0 := gaussianPDFReal_nonneg 0 1 z
        calc
          (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ (n - 2) *
              gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ (c n) z) *
              |W n ρ z| * gaussianPDFReal 0 1 z ≤
            (n : ℝ) * (1 - gaussianQ 1) ^ (n - 2) * 1 *
              (C_tail * (n : ℝ) ^ pt * |c n| ^ kt * (1 + |z| ^ mt)) * gaussianPDFReal 0 1 z := by
            gcongr
          _ = C_tail * ((n : ℝ) ^ (1 + pt) * (1 - gaussianQ 1) ^ (n - 2) * |c n| ^ kt) *
              ((1 + |z| ^ mt) * gaussianPDFReal 0 1 z) := by rw [pow_add, pow_one]; ring
      calc
        ∫ z in Set.Iic z_cut, f_abs z ≤
            ∫ z in Set.Iic z_cut, M_t * ((1 + |z| ^ mt) * gaussianPDFReal 0 1 z) :=
          setIntegral_mono_on hf_abs_int.integrableOn hmaj_int measurableSet_Iic hpt
        _ ≤ ∫ z : ℝ, M_t * ((1 + |z| ^ mt) * gaussianPDFReal 0 1 z) :=
          setIntegral_le_integral (hJz_int.const_mul M_t) (ae_of_all _ fun z ↦
            mul_nonneg hmt_nn (mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 z)))
        _ = M_t * J_z := integral_const_mul M_t _
        _ ≤ K_tail * ((n : ℝ) ^ (1 + pt) * (1 - gaussianQ 1) ^ (n - 2) * |c n| ^ kt) := by
          dsimp only [K_tail, M_t]
          nlinarith [hJz_nonneg]
    have hright_le : ∫ z in Set.Ioi z_cut, f_abs z ≤
        K_main * (|c n| ^ km * gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n)) := by
      rw [integral_Ioi_shift_one_eq_integral_Ioo hn1 hρ_ioo (c n) (fun z ↦ |W n ρ z|)]
      let φ₀ : ℝ := gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n)
      have hφ₀_pos : 0 < φ₀ := gaussianPDFReal_pos 0 1 _ one_ne_zero
      let M_m : ℝ := (√(1 - a) / √a) * C_main * √2 * (|c n| ^ km * φ₀)
      have hmm_nn : 0 ≤ M_m := by dsimp only [M_m]; positivity
      have hmaj_u : IntegrableOn (fun u : ℝ ↦
          M_m * ((1 + u) * max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)))
          (Set.Ioo 0 ((n : ℝ) * gaussianQ 1)) :=
        IntegrableOn.mono_set (hJu_int.const_mul M_m) Set.Ioo_subset_Ioi_self
      have huMax_lt : (n : ℝ) * gaussianQ 1 < (n : ℝ) :=
        mul_lt_of_lt_one_right hn_pos (gaussianQ_lt_one 1)
      have hratio_le : √(1 - ρ) / √ρ ≤ √(1 - a) / √a :=
        div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith [hρ.1]))
          (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hρ.1)
      have hpt_u : ∀ u ∈ Set.Ioo 0 ((n : ℝ) * gaussianQ 1),
          (1 - u / (n : ℝ)) ^ (n - 2) * (√(1 - ρ) / √ρ) *
              |W n ρ (latentQuantilePoint n ρ (c n) u)| *
              gaussianPDFReal 0 1 (latentQuantilePoint n ρ (c n) u) ≤
            M_m * ((1 + u) * max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)) := by
        intro u hu
        have hu_lt_n : u < (n : ℝ) := hu.2.trans huMax_lt
        have hexp_u := one_sub_div_nat_pow_le_exp_neg_half hn4 hu.1.le hu_lt_n.le
        have hW_u := hW_main n hnN₀ ρ hρ u hu
        have hpdf_u : gaussianPDFReal 0 1 (latentQuantilePoint n ρ (c n) u) ≤
            φ₀ * (√2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
              Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2)) := by
          rw [latentQuantilePoint_def]
          calc
            gaussianPDFReal 0 1 ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) =
                φ₀ * (gaussianPDFReal 0 1
                  ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) / φ₀) := by
              field_simp [hφ₀_pos.ne']
            _ ≤ φ₀ * (√2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
                  Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hpdf_div n hnN₀ ρ hρ u ⟨hu.1, hu_lt_n⟩) hφ₀_pos.le
        have h1u_nn : 0 ≤ 1 - u / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hu_lt_n.le)
        have hmax_nn : 0 ≤ max (u ^ (-(1 : ℝ) / 2)) 1 := le_max_of_le_right zero_le_one
        have hexp_nn : 0 ≤ Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) :=
          Real.exp_nonneg _
        have hφ_lat_nn := gaussianPDFReal_nonneg 0 1 (latentQuantilePoint n ρ (c n) u)
        calc
          (1 - u / (n : ℝ)) ^ (n - 2) * (√(1 - ρ) / √ρ) *
              |W n ρ (latentQuantilePoint n ρ (c n) u)| *
              gaussianPDFReal 0 1 (latentQuantilePoint n ρ (c n) u) ≤
            Real.exp (-u / 2) * (√(1 - a) / √a) *
              |W n ρ (latentQuantilePoint n ρ (c n) u)| *
              (φ₀ * (√2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
                Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2))) := by
            gcongr
          _ = Real.exp (-u / 2) * (√(1 - a) / √a) * φ₀ * √2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
              (|W n ρ (latentQuantilePoint n ρ (c n) u)| *
                Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2)) := by ring
          _ ≤ Real.exp (-u / 2) * (√(1 - a) / √a) * φ₀ * √2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
              (C_main * |c n| ^ km * (1 + u)) := by
            gcongr
          _ = M_m * ((1 + u) * max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)) := by
            dsimp only [M_m]; ring
      have hint_lhs : IntegrableOn (fun u : ℝ ↦
          (1 - u / (n : ℝ)) ^ (n - 2) * (√(1 - ρ) / √ρ) *
            |W n ρ (latentQuantilePoint n ρ (c n) u)| *
            gaussianPDFReal 0 1 (latentQuantilePoint n ρ (c n) u))
          (Set.Ioo 0 ((n : ℝ) * gaussianQ 1)) := by
        refine hmaj_u.mono' ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
        · have hcont_t : ContinuousOn (scaledTailThreshold n)
              (Set.Ioo 0 ((n : ℝ) * gaussianQ 1)) :=
            fun u hu ↦ (hasDerivAt_scaledTailThreshold
              ⟨hu.1, hu.2.trans huMax_lt⟩).continuousAt.continuousWithinAt
          have hcont_z : ContinuousOn (latentQuantilePoint n ρ (c n))
              (Set.Ioo 0 ((n : ℝ) * gaussianQ 1)) := by
            rw [funext (latentQuantilePoint_def n ρ (c n))]
            exact ((continuousOn_const.mul hcont_t).sub continuousOn_const).div_const _
          exact (((continuousOn_const.sub (continuousOn_id.div_const _)).pow _).mul
            continuousOn_const |>.mul ((hW_cont n ρ).norm.comp_continuousOn hcont_z) |>.mul
            (continuous_gaussianPDFReal_std.comp_continuousOn hcont_z)).aestronglyMeasurable
            measurableSet_Ioo
        · have hu_lt_n : u < (n : ℝ) := hu.2.trans huMax_lt
          have h1u_nn : 0 ≤ 1 - u / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hu_lt_n.le)
          have hφ_lat_nn := gaussianPDFReal_nonneg 0 1 (latentQuantilePoint n ρ (c n) u)
          rw [Real.norm_of_nonneg (by positivity)]
          exact hpt_u u hu
      calc
        ∫ u in Set.Ioo 0 ((n : ℝ) * gaussianQ 1),
            (1 - u / (n : ℝ)) ^ (n - 2) * (√(1 - ρ) / √ρ) *
              |W n ρ (latentQuantilePoint n ρ (c n) u)| *
              gaussianPDFReal 0 1 (latentQuantilePoint n ρ (c n) u) ≤
            ∫ u in Set.Ioo 0 ((n : ℝ) * gaussianQ 1),
              M_m * ((1 + u) * max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)) :=
          setIntegral_mono_on hint_lhs hmaj_u measurableSet_Ioo hpt_u
        _ ≤ ∫ u in Set.Ioi (0 : ℝ),
              M_m * ((1 + u) * max (u ^ (-(1 : ℝ) / 2)) 1 * Real.exp (-u / 2)) :=
          setIntegral_mono_set (hJu_int.const_mul M_m)
            ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
              mul_nonneg hmm_nn
                (mul_nonneg (mul_nonneg (by linarith [hu.out]) (le_max_of_le_right zero_le_one))
                  (Real.exp_nonneg _)))
            (ae_of_all _ fun _ hu ↦ hu.1)
        _ = M_m * J_u := integral_const_mul M_m _
        _ ≤ K_main * (|c n| ^ km * gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n)) := by
          dsimp only [K_main, M_m, φ₀]
          nlinarith [hJu_nonneg]
    have hmain_bound : K_main *
        (|c n| ^ km * gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n)) < ε / 2 := by
      calc
        K_main * (|c n| ^ km * gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n)) <
            K_main * (ε / (2 * K_main)) :=
          mul_lt_mul_of_pos_left (hmain ρ hρ) hKm_pos
        _ = ε / 2 := by field_simp [hKm_pos.ne']
    have habs_nn : 0 ≤ ∫ z, f_abs z := integral_nonneg fun z ↦ by
      dsimp only [f_abs]
      have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
      have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ (c n) z)
      have hφz0 := gaussianPDFReal_nonneg 0 1 z
      positivity
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg habs_nn]
    linarith [hsplit, hleft_le, hright_le, htail, hmain_bound]
  · exact Eventually.of_forall fun _ ρ hρ ↦ False.elim (hab (hρ.1.trans hρ.2))

/-- Uniform convergence of a family of integrals to $0$ deduced from uniform convergence of a
nonnegative dominating family. -/
theorem tendstoUniformlyOn_integral_of_abs {a b : ℝ} {F F_abs : ℕ → ℝ → ℝ → ℝ}
    (h_abs : TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ ∫ z, F_abs n ρ z) (fun _ ↦ 0)
      atTop (Set.Icc a b))
    (N₀ : ℕ) (h_int : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, Integrable (F_abs n ρ))
    (h_le : ∀ n ≥ N₀, ∀ ρ ∈ Set.Icc a b, ∀ z : ℝ, ‖F n ρ z‖ ≤ F_abs n ρ z) :
    TendstoUniformlyOn (fun (n : ℕ) (ρ : ℝ) ↦ ∫ z, F n ρ z) (fun _ ↦ 0) atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at h_abs ⊢
  intro ε hε
  filter_upwards [eventually_ge_atTop N₀, h_abs ε hε] with n hn hlt ρ hρ
  have hnorm : ‖∫ z, F n ρ z‖ ≤ ∫ z, F_abs n ρ z :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (h_int n hn ρ hρ)
        (ae_of_all _ (h_le n hn ρ hρ)))
  have hnn : 0 ≤ ∫ z, F_abs n ρ z :=
    integral_nonneg fun z ↦ (norm_nonneg (F n ρ z)).trans (h_le n hn ρ hρ z)
  have hlt_ρ := hlt ρ hρ
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn] at hlt_ρ
  rw [Real.dist_eq, zero_sub, abs_neg, ← Real.norm_eq_abs]
  exact hnorm.trans_lt hlt_ρ

/-- Pointwise norm bound replacing a weight $w$ by $|w|$ inside a second-derivative moment
integrand. -/
theorem norm_secondMoment_integrand_le (n : ℕ) (ρ c z : ℝ) (w : ℝ) :
    ‖(n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) * w *
        gaussianPDFReal 0 1 z‖ ≤
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) * |w| *
        gaussianPDFReal 0 1 z := by
  have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z)
  have hφd0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ c z)
  have hφz0 := gaussianPDFReal_nonneg 0 1 z
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (pow_nonneg hcdf0 _),
    abs_of_nonneg hφd0, abs_of_nonneg hφz0]

/-- Uniform bound on $|(\sqrt{1 - \rho}\,d - c) / \sqrt{\rho}|$ over
$\rho \in [a, b] \subset (0, 1)$ when $0 \le d_0 \le c$. -/
theorem abs_latentQuantilePoint_le_on_Icc {a b ρ c d₀ d : ℝ}
    (ha : 0 < a) (_hb : b < 1) (hρ : ρ ∈ Set.Icc a b)
    (hd₀0 : 0 ≤ d₀) (hd₀c : d₀ ≤ c) :
    |(√(1 - ρ) * d - c) / √ρ| ≤ (2 / √a) * (|c| + |d - d₀|) := by
  have hρ0 : 0 < ρ := ha.trans_le hρ.1
  have hs1ρ_le1 : √(1 - ρ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hρ.1])
  have hc_pos : 0 ≤ c := hd₀0.trans hd₀c
  have hd_le : |d| ≤ |c| + |d - d₀| := by
    have h1 : |d| ≤ |d₀| + |d - d₀| := by simpa using abs_add_le d₀ (d - d₀)
    rw [abs_of_nonneg hd₀0] at h1; rw [abs_of_nonneg hc_pos]; linarith
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hρ0)]
  have hnum : |√(1 - ρ) * d - c| ≤ 2 * (|c| + |d - d₀|) := by
    calc
      |√(1 - ρ) * d - c| ≤ |√(1 - ρ) * d| + |c| := abs_sub _ _
      _ = √(1 - ρ) * |d| + |c| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ |d| + |c| := add_le_add (mul_le_of_le_one_left (abs_nonneg d) hs1ρ_le1) le_rfl
      _ ≤ 2 * (|c| + |d - d₀|) := by linarith [abs_nonneg (d - d₀)]
  exact (div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hρ.1)).trans_eq
    (by ring)

/-- Uniform bound on $|G(\rho, c, (\sqrt{1 - \rho}\,d - c) / \sqrt{\rho})|$ over
$\rho \in [a, b] \subset (0, 1)$ when $0 \le d_0 \le c$. -/
theorem abs_shiftDeriv_at_latentQuantilePoint_le {a b ρ c d₀ d : ℝ}
    (ha : 0 < a) (hb : b < 1) (hρ : ρ ∈ Set.Icc a b)
    (hd₀0 : 0 ≤ d₀) (hd₀c : d₀ ≤ c) :
    |equicorrelatedShiftDeriv ρ c ((√(1 - ρ) * d - c) / √ρ)| ≤
      ((1 + 2 / a) / (2 * ((1 - b) * √(1 - b)))) * (|c| + |d - d₀|) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1r : 1 - b ≤ 1 - ρ := sub_le_sub_left hρ.2 1
  have h1r_pos : 0 < 1 - ρ := h1b.trans_le h1r
  have hρ0 : 0 < ρ := ha.trans_le hρ.1
  have hsρ_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ0
  have hz := abs_latentQuantilePoint_le_on_Icc (d := d) ha hb hρ hd₀0 hd₀c
  rw [equicorrelatedShiftDeriv_def, abs_div,
    abs_of_pos (by positivity : 0 < 2 * ((1 - ρ) * √(1 - ρ)))]
  have hnum : |c + ((√(1 - ρ) * d - c) / √ρ) / √ρ| ≤ (1 + 2 / a) * (|c| + |d - d₀|) := by
    calc
      |c + ((√(1 - ρ) * d - c) / √ρ) / √ρ| ≤
          |c| + |((√(1 - ρ) * d - c) / √ρ) / √ρ| := abs_add_le _ _
      _ = |c| + |(√(1 - ρ) * d - c) / √ρ| / √ρ := by rw [abs_div, abs_of_pos hsρ_pos]
      _ ≤ |c| + ((2 / √a) * (|c| + |d - d₀|)) / √a :=
        add_le_add le_rfl (div_le_div₀ (by positivity) hz (Real.sqrt_pos.mpr ha)
          (Real.sqrt_le_sqrt hρ.1))
      _ = |c| + (2 / (√a * √a)) * (|c| + |d - d₀|) := by ring
      _ = |c| + (2 / a) * (|c| + |d - d₀|) := by rw [Real.mul_self_sqrt ha.le]
      _ ≤ (1 + 2 / a) * (|c| + |d - d₀|) := by nlinarith [abs_nonneg (d - d₀)]
  have hden : 2 * ((1 - b) * √(1 - b)) ≤ 2 * ((1 - ρ) * √(1 - ρ)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul h1r (Real.sqrt_le_sqrt h1r) (Real.sqrt_nonneg _) h1r_pos.le) zero_le_two
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)

end Papers.arxiv_1908_02193
