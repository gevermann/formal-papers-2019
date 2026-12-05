module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Tveten, "Which principal components
   are most sensitive to distributional changes?", arXiv:1905.06318 (v1),
   https://arxiv.org/abs/1905.06318. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_06318.Definitions

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hellinger Distance Equivalence for Zero-Mean Normal Distributions

Formalizes Lemma 5 from Appendix A of Martin Tveten, *Which principal components are most
sensitive to distributional changes?* (`arXiv:1905.06318v1`), reducing comparisons of Hellinger
distances between zero-mean univariate normal distributions to comparisons of absolute logarithmic
variance ratios $|\log(\sigma_q^2 / \sigma_p^2)|$, together with the resulting bivariate zero-mean
reductions for $H_2$ versus $H_1$.

## Main declarations

- `Papers.arxiv_1905_06318.hellinger_lt_iff_abs_log_ratio_lt`: Lemma 5, showing
  $H(\mathcal{N}(0, \sigma_{p_1}^2), \mathcal{N}(0, \sigma_{q_1}^2)) <
  H(\mathcal{N}(0, \sigma_{p_2}^2), \mathcal{N}(0, \sigma_{q_2}^2))$ if and only if
  $|\log(\sigma_{q_1}^2 / \sigma_{p_1}^2)| < |\log(\sigma_{q_2}^2 / \sigma_{p_2}^2)|$.
- `Papers.arxiv_1905_06318.hellinger_eq_iff_abs_log_ratio_eq`: equality companion to Lemma 5
  used in Proposition 2.
- `Papers.arxiv_1905_06318.bivariateMinorSensitivity_gt_principal_iff_abs_log_ratio`,
  `Papers.arxiv_1905_06318.bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio`:
  reduction of $H_2 > H_1$ and $H_2 = H_1$ under zero mean shift ($\mu_1 = \mu_2 = 0$) to
  comparisons of $|\log(c_2^2 / o_2^2)|$ and $|\log(c_1^2 / o_1^2)|$.

## Source correspondence

- `2d_theory_arxiv1.tex` (`arXiv:1905.06318v1`):
  - Lemma 5 (Appendix A, lines 382–422): `hellinger_lt_iff_abs_log_ratio_lt`,
    `hellinger_eq_iff_abs_log_ratio_eq`.
  - Proof of Proposition 2 (line 439) and setup of Propositions 3–4 (lines 452–457, 503–507):
    `bivariateMinorSensitivity_gt_principal_iff_abs_log_ratio`,
    `bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1905_06318

open MeasureTheory ProbabilityTheory InformationTheory NNReal
open scoped RealInnerProductSpace

private lemma exp_abs_log_add_inv {u : ℝ} (hu : 0 < u) :
    Real.exp |Real.log u| + (Real.exp |Real.log u|)⁻¹ = u + u⁻¹ := by
  by_cases hlog : 0 ≤ Real.log u
  · rw [abs_of_nonneg hlog, Real.exp_log hu]
  · push Not at hlog
    rw [abs_of_neg hlog, Real.exp_neg, Real.exp_log hu, inv_inv]
    ring

private lemma add_inv_lt_iff_abs_log_lt {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    u₁ + u₁⁻¹ < u₂ + u₂⁻¹ ↔ |Real.log u₁| < |Real.log u₂| := by
  let r₁ : ℝ := Real.exp |Real.log u₁|
  let r₂ : ℝ := Real.exp |Real.log u₂|
  have hr₁_ge : 1 ≤ r₁ := Real.one_le_exp (abs_nonneg _)
  have hr₂_ge : 1 ≤ r₂ := Real.one_le_exp (abs_nonneg _)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le zero_lt_one hr₁_ge
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le zero_lt_one hr₂_ge
  have hfact : (r₂ + r₂⁻¹) - (r₁ + r₁⁻¹) = (r₂ - r₁) * (1 - (r₁ * r₂)⁻¹) := by
    field_simp
    ring
  rw [← exp_abs_log_add_inv hu₁, ← exp_abs_log_add_inv hu₂]
  change r₁ + r₁⁻¹ < r₂ + r₂⁻¹ ↔ |Real.log u₁| < |Real.log u₂|
  rw [← sub_pos, hfact]
  conv_rhs => rw [← Real.exp_lt_exp]
  change 0 < (r₂ - r₁) * (1 - (r₁ * r₂)⁻¹) ↔ r₁ < r₂
  constructor
  · intro hprod
    have hprod_ge : 1 ≤ r₁ * r₂ := by nlinarith
    have hfac2_nn : 0 ≤ 1 - (r₁ * r₂)⁻¹ := by
      rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ hprod_ge
    by_contra hle
    push Not at hle
    have hsub_le : r₂ - r₁ ≤ 0 := sub_nonpos.mpr hle
    nlinarith
  · intro hlt
    have hprod_gt : 1 < r₁ * r₂ := by nlinarith
    have hfac2_pos : 0 < 1 - (r₁ * r₂)⁻¹ := by
      rw [sub_pos]
      exact inv_lt_one_of_one_lt₀ hprod_gt
    exact mul_pos (sub_pos.mpr hlt) hfac2_pos

private lemma add_inv_eq_iff_abs_log_eq {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    u₁ + u₁⁻¹ = u₂ + u₂⁻¹ ↔ |Real.log u₁| = |Real.log u₂| := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt ((add_inv_lt_iff_abs_log_lt hu₁ hu₂).mpr hlt) heq
    · exact ne_of_gt ((add_inv_lt_iff_abs_log_lt hu₂ hu₁).mpr hgt) heq
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt ((add_inv_lt_iff_abs_log_lt hu₁ hu₂).mp hlt) heq
    · exact ne_of_gt ((add_inv_lt_iff_abs_log_lt hu₂ hu₁).mp hgt) heq

private lemma two_sqrt_mul_div_add_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt (a * b) / (a + b) = 2 / Real.sqrt (a / b + b / a + 2) := by
  have h1_nn : 0 ≤ 2 * Real.sqrt (a * b) / (a + b) := by positivity
  have h2_nn : 0 ≤ 2 / Real.sqrt (a / b + b / a + 2) := by positivity
  refine (sq_eq_sq₀ h1_nn h2_nn).mp ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

private lemma sqHellingerDist_gaussianReal_zero_mean_lt_iff {vp₁ vq₁ vp₂ vq₂ : ℝ≥0}
    (hvp₁ : vp₁ ≠ 0) (hvq₁ : vq₁ ≠ 0) (hvp₂ : vp₂ ≠ 0) (hvq₂ : vq₂ ≠ 0) :
    sqHellingerDist (gaussianReal 0 vp₁) (gaussianReal 0 vq₁) <
      sqHellingerDist (gaussianReal 0 vp₂) (gaussianReal 0 vq₂) ↔
    |Real.log ((vq₁ : ℝ) / (vp₁ : ℝ))| < |Real.log ((vq₂ : ℝ) / (vp₂ : ℝ))| := by
  have ha₁ : (0 : ℝ) < vp₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvp₁)
  have hb₁ : (0 : ℝ) < vq₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvq₁)
  have ha₂ : (0 : ℝ) < vp₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvp₂)
  have hb₂ : (0 : ℝ) < vq₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvq₂)
  rw [sqHellingerDist_gaussianReal_zero_mean hvp₁ hvq₁,
    sqHellingerDist_gaussianReal_zero_mean hvp₂ hvq₂,
    two_sqrt_mul_div_add_eq ha₁ hb₁, two_sqrt_mul_div_add_eq ha₂ hb₂]
  have h_inv_ratio : ∀ (a b : ℝ), 0 < a → 0 < b →
      |Real.log (b / a)| = |Real.log (a / b)| := fun a b ha hb ↦ by
    rw [← inv_div a b, Real.log_inv, abs_neg]
  rw [h_inv_ratio vp₁ vq₁ ha₁ hb₁, h_inv_ratio vp₂ vq₂ ha₂ hb₂]
  have h_iff :
      1 - Real.sqrt (2 / Real.sqrt ((vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2)) <
        1 - Real.sqrt (2 / Real.sqrt ((vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2)) ↔
      (vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ < (vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ := by
    constructor
    · intro hlt
      have hsq : Real.sqrt (2 / Real.sqrt ((vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2)) <
          Real.sqrt (2 / Real.sqrt ((vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2)) := by linarith
      have hdiv : 2 / Real.sqrt ((vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2) <
          2 / Real.sqrt ((vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2) :=
        (Real.sqrt_lt_sqrt_iff (by positivity)).mp hsq
      have hden : Real.sqrt ((vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2) <
          Real.sqrt ((vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2) :=
        (div_lt_div_iff_of_pos_left (by positivity) (by positivity) (by positivity)).mp hdiv
      have hsum : (vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2 <
          (vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2 :=
        (Real.sqrt_lt_sqrt_iff (by positivity)).mp hden
      linarith
    · intro hlt
      have hsum : (vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2 <
          (vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2 := by linarith
      have hden : Real.sqrt ((vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2) <
          Real.sqrt ((vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2) :=
        Real.sqrt_lt_sqrt (by positivity) hsum
      have hdiv : 2 / Real.sqrt ((vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2) <
          2 / Real.sqrt ((vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hden
      have hsq : Real.sqrt (2 / Real.sqrt ((vp₂ : ℝ) / vq₂ + (vq₂ : ℝ) / vp₂ + 2)) <
          Real.sqrt (2 / Real.sqrt ((vp₁ : ℝ) / vq₁ + (vq₁ : ℝ) / vp₁ + 2)) :=
        Real.sqrt_lt_sqrt (by positivity) hdiv
      linarith
  rw [h_iff, show (vq₁ : ℝ) / (vp₁ : ℝ) = ((vp₁ : ℝ) / (vq₁ : ℝ))⁻¹ by field_simp,
    show (vq₂ : ℝ) / (vp₂ : ℝ) = ((vp₂ : ℝ) / (vq₂ : ℝ))⁻¹ by field_simp]
  exact add_inv_lt_iff_abs_log_lt (div_pos ha₁ hb₁) (div_pos ha₂ hb₂)

/-- Lemma 5: for zero-mean univariate normal distributions
$p_1, q_1, p_2, q_2$ with positive variances $\sigma_{p_1}^2, \sigma_{q_1}^2, \sigma_{p_2}^2,
\sigma_{q_2}^2$, we have $H(p_1, q_1) < H(p_2, q_2)$ if and only if
$|\log(\sigma_{q_1}^2 / \sigma_{p_1}^2)| < |\log(\sigma_{q_2}^2 / \sigma_{p_2}^2)|$. -/
theorem hellinger_lt_iff_abs_log_ratio_lt {vp₁ vq₁ vp₂ vq₂ : ℝ≥0}
    (hvp₁ : vp₁ ≠ 0) (hvq₁ : vq₁ ≠ 0) (hvp₂ : vp₂ ≠ 0) (hvq₂ : vq₂ ≠ 0) :
    Real.sqrt (sqHellingerDist (gaussianReal 0 vp₁) (gaussianReal 0 vq₁)) <
      Real.sqrt (sqHellingerDist (gaussianReal 0 vp₂) (gaussianReal 0 vq₂)) ↔
    |Real.log ((vq₁ : ℝ) / (vp₁ : ℝ))| < |Real.log ((vq₂ : ℝ) / (vp₂ : ℝ))| := by
  rw [Real.sqrt_lt_sqrt_iff (sqHellingerDist_nonneg _ _)]
  exact sqHellingerDist_gaussianReal_zero_mean_lt_iff hvp₁ hvq₁ hvp₂ hvq₂

/-- Equality companion to Lemma 5: for zero-mean univariate normal
distributions with positive variances, $H(p_2, q_2) = H(p_1, q_1)$ if and only if
$|\log(\sigma_{q_2}^2 / \sigma_{p_2}^2)| = |\log(\sigma_{q_1}^2 / \sigma_{p_1}^2)|$. -/
theorem hellinger_eq_iff_abs_log_ratio_eq {vp₁ vq₁ vp₂ vq₂ : ℝ≥0}
    (hvp₁ : vp₁ ≠ 0) (hvq₁ : vq₁ ≠ 0) (hvp₂ : vp₂ ≠ 0) (hvq₂ : vq₂ ≠ 0) :
    Real.sqrt (sqHellingerDist (gaussianReal 0 vp₂) (gaussianReal 0 vq₂)) =
      Real.sqrt (sqHellingerDist (gaussianReal 0 vp₁) (gaussianReal 0 vq₁)) ↔
    |Real.log ((vq₂ : ℝ) / (vp₂ : ℝ))| = |Real.log ((vq₁ : ℝ) / (vp₁ : ℝ))| := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt ((hellinger_lt_iff_abs_log_ratio_lt hvp₂ hvq₂ hvp₁ hvq₁).mpr hlt) heq
    · exact ne_of_gt ((hellinger_lt_iff_abs_log_ratio_lt hvp₁ hvq₁ hvp₂ hvq₂).mpr hgt) heq
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt ((hellinger_lt_iff_abs_log_ratio_lt hvp₂ hvq₂ hvp₁ hvq₁).mp hlt) heq
    · exact ne_of_gt ((hellinger_lt_iff_abs_log_ratio_lt hvp₁ hvq₁ hvp₂ hvq₂).mp hgt) heq

/-- Reduction of $H_2 > H_1$ under zero mean shift ($\mu_1 = \mu_2 = 0$) to the absolute
logarithmic variance-ratio inequality $|\log(c_2^2 / o_2^2)| > |\log(c_1^2 / o_1^2)|$. -/
theorem bivariateMinorSensitivity_gt_principal_iff_abs_log_ratio {ρ a₁₁ a₁₂ a₂₂ : ℝ}
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (ha₁₁ : 0 < a₁₁) (ha₂₂ : 0 < a₂₂)
    (h1 : -1 < a₁₂ * ρ) (h2 : a₁₂ * ρ < 1) :
    bivariatePrincipalSensitivity ρ 0 0 a₁₁ a₁₂ a₂₂ <
      bivariateMinorSensitivity ρ 0 0 a₁₁ a₁₂ a₂₂ ↔
    |Real.log (((1 / 2) * a₁₁ ^ 2 + (1 / 2) * a₂₂ ^ 2 + a₁₁ * a₂₂ * a₁₂ * |ρ|) /
        (1 + |ρ|))| <
      |Real.log (((1 / 2) * a₁₁ ^ 2 + (1 / 2) * a₂₂ ^ 2 - a₁₁ * a₂₂ * a₁₂ * |ρ|) /
        (1 - |ρ|))| := by
  have hv₁_ne : bivariatePrincipalEigvec ρ ≠ 0 := by
    intro h0
    have hn := norm_bivariatePrincipalEigvec ρ
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hv₂_ne : bivariateMinorEigvec ρ ≠ 0 := by
    intro h0
    have hn := norm_bivariateMinorEigvec ρ
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have ho₁_pos : 0 < ⟪bivariatePrincipalEigvec ρ,
      (bivariatePreCov ρ).toEuclideanLin (bivariatePrincipalEigvec ρ)⟫ :=
    quadraticForm_pos (posDef_bivariatePreCov hρ₁ hρ₂) hv₁_ne
  have ho₂_pos : 0 < ⟪bivariateMinorEigvec ρ,
      (bivariatePreCov ρ).toEuclideanLin (bivariateMinorEigvec ρ)⟫ :=
    quadraticForm_pos (posDef_bivariatePreCov hρ₁ hρ₂) hv₂_ne
  have hc₁_pos : 0 < ⟪bivariatePrincipalEigvec ρ,
      (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).toEuclideanLin (bivariatePrincipalEigvec ρ)⟫ :=
    quadraticForm_pos (posDef_bivariatePostCov ha₁₁ ha₂₂ h1 h2) hv₁_ne
  have hc₂_pos : 0 < ⟪bivariateMinorEigvec ρ,
      (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).toEuclideanLin (bivariateMinorEigvec ρ)⟫ :=
    quadraticForm_pos (posDef_bivariatePostCov ha₁₁ ha₂₂ h1 h2) hv₂_ne
  rw [bivariatePrincipalSensitivity_def, bivariateMinorSensitivity_def,
    projectionSensitivity_def, projectionSensitivity_def,
    projectionSensitivitySq_def, projectionSensitivitySq_def,
    projectionMarginal_def, projectionMarginal_def, projectionMarginal_def, projectionMarginal_def,
    inner_zero_right, inner_zero_right]
  have hmean0 : bivariatePostMean 0 0 = 0 := by
    ext i
    simp [bivariatePostMean_apply]
  rw [hmean0, inner_zero_right, inner_zero_right,
    hellinger_lt_iff_abs_log_ratio_lt
      (Real.toNNReal_pos.mpr ho₁_pos).ne' (Real.toNNReal_pos.mpr hc₁_pos).ne'
      (Real.toNNReal_pos.mpr ho₂_pos).ne' (Real.toNNReal_pos.mpr hc₂_pos).ne',
    Real.coe_toNNReal _ ho₁_pos.le, Real.coe_toNNReal _ hc₁_pos.le,
    Real.coe_toNNReal _ ho₂_pos.le, Real.coe_toNNReal _ hc₂_pos.le,
    inner_principalEigvec_preCov, inner_minorEigvec_preCov,
    inner_principalEigvec_postCov, inner_minorEigvec_postCov]

/-- Reduction of $H_2 = H_1$ under zero mean shift ($\mu_1 = \mu_2 = 0$) to equality of
absolute logarithmic variance ratios $|\log(c_2^2 / o_2^2)| = |\log(c_1^2 / o_1^2)|$. -/
theorem bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio {ρ a₁₁ a₁₂ a₂₂ : ℝ}
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (ha₁₁ : 0 < a₁₁) (ha₂₂ : 0 < a₂₂)
    (h1 : -1 < a₁₂ * ρ) (h2 : a₁₂ * ρ < 1) :
    bivariateMinorSensitivity ρ 0 0 a₁₁ a₁₂ a₂₂ =
      bivariatePrincipalSensitivity ρ 0 0 a₁₁ a₁₂ a₂₂ ↔
    |Real.log (((1 / 2) * a₁₁ ^ 2 + (1 / 2) * a₂₂ ^ 2 - a₁₁ * a₂₂ * a₁₂ * |ρ|) /
        (1 - |ρ|))| =
      |Real.log (((1 / 2) * a₁₁ ^ 2 + (1 / 2) * a₂₂ ^ 2 + a₁₁ * a₂₂ * a₁₂ * |ρ|) /
        (1 + |ρ|))| := by
  have hv₁_ne : bivariatePrincipalEigvec ρ ≠ 0 := by
    intro h0
    have hn := norm_bivariatePrincipalEigvec ρ
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hv₂_ne : bivariateMinorEigvec ρ ≠ 0 := by
    intro h0
    have hn := norm_bivariateMinorEigvec ρ
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have ho₁_pos : 0 < ⟪bivariatePrincipalEigvec ρ,
      (bivariatePreCov ρ).toEuclideanLin (bivariatePrincipalEigvec ρ)⟫ :=
    quadraticForm_pos (posDef_bivariatePreCov hρ₁ hρ₂) hv₁_ne
  have ho₂_pos : 0 < ⟪bivariateMinorEigvec ρ,
      (bivariatePreCov ρ).toEuclideanLin (bivariateMinorEigvec ρ)⟫ :=
    quadraticForm_pos (posDef_bivariatePreCov hρ₁ hρ₂) hv₂_ne
  have hc₁_pos : 0 < ⟪bivariatePrincipalEigvec ρ,
      (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).toEuclideanLin (bivariatePrincipalEigvec ρ)⟫ :=
    quadraticForm_pos (posDef_bivariatePostCov ha₁₁ ha₂₂ h1 h2) hv₁_ne
  have hc₂_pos : 0 < ⟪bivariateMinorEigvec ρ,
      (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).toEuclideanLin (bivariateMinorEigvec ρ)⟫ :=
    quadraticForm_pos (posDef_bivariatePostCov ha₁₁ ha₂₂ h1 h2) hv₂_ne
  rw [bivariatePrincipalSensitivity_def, bivariateMinorSensitivity_def,
    projectionSensitivity_def, projectionSensitivity_def,
    projectionSensitivitySq_def, projectionSensitivitySq_def,
    projectionMarginal_def, projectionMarginal_def, projectionMarginal_def, projectionMarginal_def,
    inner_zero_right, inner_zero_right]
  have hmean0 : bivariatePostMean 0 0 = 0 := by
    ext i
    simp [bivariatePostMean_apply]
  rw [hmean0, inner_zero_right, inner_zero_right,
    hellinger_eq_iff_abs_log_ratio_eq
      (Real.toNNReal_pos.mpr ho₁_pos).ne' (Real.toNNReal_pos.mpr hc₁_pos).ne'
      (Real.toNNReal_pos.mpr ho₂_pos).ne' (Real.toNNReal_pos.mpr hc₂_pos).ne',
    Real.coe_toNNReal _ ho₁_pos.le, Real.coe_toNNReal _ hc₁_pos.le,
    Real.coe_toNNReal _ ho₂_pos.le, Real.coe_toNNReal _ hc₂_pos.le,
    inner_principalEigvec_preCov, inner_minorEigvec_preCov,
    inner_principalEigvec_postCov, inner_minorEigvec_postCov]

end Papers.arxiv_1905_06318
