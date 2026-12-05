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

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Boundary Blow-Up at Unit Correlation and Finite-$n$ Counterexamples

This module establishes the left boundary divergence $\lim_{\rho \to 1^-} H_n'(\rho, c) = +\infty$
for every fixed $n \ge 2$ and threshold $c \in \mathbb{R}$, along with its finite-sample
consequences on $[0, 1]$ and an explicit $n = 2, \rho = 1/4, c = 0$ counterexample refuting the
printed second-derivative formula in Nabaneet Das and Subir K. Bhandari, *Bound on FWER for
correlated normal distribution* (`main.tex`, `arXiv:1908.02193v2`).

## Main declarations

- `Papers.arxiv_1908_02193.tendsto_deriv_equicorrelatedAcceptanceProb_nhdsLT_one`: divergence
  $H_n'(\rho, c) \to +\infty$ as $\rho \to 1^-$ for every fixed $n \ge 2$ and $c \in \mathbb{R}$.
- `Papers.arxiv_1908_02193.exists_deriv2_equicorrelatedAcceptanceProb_pos`,
  `Papers.arxiv_1908_02193.exists_gt_fwerChordLine_Ioo`,
  `Papers.arxiv_1908_02193.not_concaveOn_equicorrelatedAcceptanceProb_Icc`,
  `Papers.arxiv_1908_02193.not_convexOn_equicorrelatedFWER_Icc`: finite-sample counterexamples
  showing that at any fixed $n \ge 2$, $H_n''(\rho, c)$ takes strictly positive values near
  $\rho = 1$, $\mathrm{FWER}_n(\rho, c)$ strictly exceeds the chord line
  $\mathscr{L}_n(\rho, Q(c))$ near $\rho = 1$, and $H_n(\cdot, c)$ is not concave on $[0, 1]$.
- `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb_two_zero`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_two_one_fourth_zero`,
  `Papers.arxiv_1908_02193.not_deriv2_eq_printed_secondDeriv_two_one_fourth_zero`: Sheppard's
  exact first derivative $H_2'(\rho, 0) = (2\pi\sqrt{1 - \rho^2})^{-1}$, the exact second
  derivative $H_2''(1 / 4, 0) = 8 / (15\sqrt{15}\,\pi)$, and refutation of the printed $H''(\rho)$
  formula (`lines 128, 131, 138, 140`).

## Source correspondence

`main.tex` (`arXiv:1908.02193v2`):
- Section 3 (`\label{theorem 1}`, `lines 75–93`) and Section 5 (`lines 247–251`), finite-$n$
  boundary behavior on $[0, 1]$:
  `Papers.arxiv_1908_02193.tendsto_deriv_equicorrelatedAcceptanceProb_nhdsLT_one`,
  `Papers.arxiv_1908_02193.exists_deriv2_equicorrelatedAcceptanceProb_pos`,
  `Papers.arxiv_1908_02193.exists_gt_fwerChordLine_Ioo`,
  `Papers.arxiv_1908_02193.not_concaveOn_equicorrelatedAcceptanceProb_Icc`,
  `Papers.arxiv_1908_02193.not_convexOn_equicorrelatedFWER_Icc`.
- Section 3.1 (`lines 128, 131, 138, 140`), exact $n = 2$ evaluation and counterexample:
  `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb_two_zero`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_two_one_fourth_zero`,
  `Papers.arxiv_1908_02193.not_deriv2_eq_printed_secondDeriv_two_one_fourth_zero`.

## Formalization notes

- **Second-derivative prefactor and sign in $a_n(d)$ (`lines 128, 131, 138, 140`)**: At
  $n = 2, \rho = 1/4, c = 0$, the exact second derivative equals $8 / (15\sqrt{15}\,\pi)$
  (`Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_two_one_fourth_zero`), whereas the
  printed formula in `lines 128, 131, 138, 140` (prefactor $n / 2$ and
  $a = (n - 1)\phi(d) - d\Phi(-d)$) evaluates to at least $32 / (15\sqrt{15}\,\pi)$
  (`Papers.arxiv_1908_02193.not_deriv2_eq_printed_secondDeriv_two_one_fourth_zero`).
- **Boundary blow-up at $\rho = 1$ for fixed finite $n \ge 2$ (`lines 77–79, 90–92, 247–251`)**:
  For any fixed $n \ge 2$ and threshold $c \in \mathbb{R}$, the slope $H_n'(\rho, c)$ diverges to
  $+\infty$ as $\rho \to 1^-$
  (`Papers.arxiv_1908_02193.tendsto_deriv_equicorrelatedAcceptanceProb_nhdsLT_one`). Consequently,
  at every finite $n \ge 2$, $H_n''(\rho, c)$ takes strictly positive values on $(0, 1)$
  (`Papers.arxiv_1908_02193.exists_deriv2_equicorrelatedAcceptanceProb_pos`),
  $\mathrm{FWER}_n(\rho, c)$ strictly exceeds the chord line $\mathscr{L}_n(\rho, Q(c))$ near
  $\rho = 1$ (`Papers.arxiv_1908_02193.exists_gt_fwerChordLine_Ioo`), and $H_n(\cdot, c)$ is not
  concave on $[0, 1]$ (`Papers.arxiv_1908_02193.not_concaveOn_equicorrelatedAcceptanceProb_Icc`).
-/

public section

noncomputable section

open ProbabilityTheory MeasureTheory Filter Set Real
open scoped Topology NNReal

namespace Papers.arxiv_1908_02193

private lemma pdf_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans
    (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])))

private lemma integrable_mul_pdf_std {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun z ↦ f z * gaussianPDFReal 0 1 z) :=
  ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mp hf).congr (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma integrable_plackett_integrand' (n : ℕ) (ρ c : ℝ) :
    Integrable (fun z ↦
      cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) ^ 2 *
        gaussianPDFReal 0 1 z) := by
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : WithTop ℕ∞)) 0 1).continuous
  have hd_cont : Continuous (equicorrelatedThresholdShift ρ c) := by
    rw [funext (equicorrelatedThresholdShift_def ρ c)]; fun_prop
  have hcont : Continuous (fun z ↦
      cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) ^ 2) :=
    ((hcdf_cont.comp hd_cont).pow (n - 2)).mul ((hpdf_cont.comp hd_cont).pow 2)
  refine integrable_mul_pdf_std ((integrable_const (1 : ℝ)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (gaussianPDFReal 0 1 _)),
    abs_of_nonneg (pow_nonneg (cdf_nonneg (gaussianReal 0 1) _) _)]
  exact (mul_le_of_le_one_right (pow_nonneg (cdf_nonneg (gaussianReal 0 1) _) _)
    (pow_le_one₀ (gaussianPDFReal_nonneg 0 1 _) (pdf_zero_one_le_one _))).trans
    (pow_le_one₀ (cdf_nonneg (gaussianReal 0 1) _) (cdf_le_one (gaussianReal 0 1) _))

/-- Left boundary blow-up of the first derivative at unit correlation: for every fixed $n \ge 2$ and
threshold $c \in \mathbb{R}$, $H_n'(\rho, c) \to +\infty$ as $\rho \to 1^-$. -/
theorem tendsto_deriv_equicorrelatedAcceptanceProb_nhdsLT_one {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    Tendsto (fun ρ ↦ deriv (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ) (𝓝[<] 1) atTop := by
  let M : ℝ := 2 * (1 + |c|)
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  let m₀ : ℝ := (1 / 2 : ℝ) ^ (n - 2) * gaussianPDFReal 0 1 1 ^ 2 * gaussianPDFReal 0 1 M
  have hm₀_pos : 0 < m₀ := by
    dsimp only [m₀]
    have hφ1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
    have hφM := gaussianPDFReal_pos 0 1 M one_ne_zero
    positivity
  let K : ℝ := (n : ℝ) * ((n : ℝ) - 1) * m₀ / 2
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hnum : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    positivity
  have hsqrt_tendsto : Tendsto (fun ρ : ℝ ↦ √(1 - ρ)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun ρ : ℝ ↦ √(1 - ρ)) := by fun_prop
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < 1)
      exact Real.sqrt_pos.mpr (sub_pos.mpr hρ)
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_
    (hsqrt_tendsto.inv_tendsto_nhdsGT_zero.const_mul_atTop' hK_pos)
  have hmem : Set.Ioo (1 / 4 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin
  filter_upwards [hmem] with ρ hρ
  have hρ_ioo : ρ ∈ Set.Ioo 0 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsρ_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ_ioo.1
  have hsρ_gt : 1 / 2 < √ρ := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hρ.1
  have hsρ_lt : √ρ < 1 := by simpa using Real.sqrt_lt_sqrt hρ_ioo.1.le hρ.2
  have hs1ρ_pos : 0 < √(1 - ρ) := Real.sqrt_pos.mpr h1ρ
  have hs1ρ_lt : √(1 - ρ) < 1 := by
    simpa using Real.sqrt_lt_sqrt h1ρ.le (by linarith [hρ_ioo.1] : 1 - ρ < 1)
  set a_ρ : ℝ := -c / √ρ
  set b_ρ : ℝ := (-c + √(1 - ρ)) / √ρ
  have hab : a_ρ ≤ b_ρ := div_le_div_of_nonneg_right (by linarith) hsρ_pos.le
  let g : ℝ → ℝ := fun z ↦
    cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) ^ 2 * gaussianPDFReal 0 1 z
  have hg_nonneg (z : ℝ) : 0 ≤ g z := by
    dsimp only [g]
    have hcdf := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z)
    have hφ1 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift ρ c z)
    have hφ2 := gaussianPDFReal_nonneg 0 1 z
    positivity
  have hg_lb : ∀ z ∈ Set.Icc a_ρ b_ρ, m₀ ≤ g z := by
    intro z hz
    have hcz_lo : 0 ≤ c + √ρ * z := by linarith [(div_le_iff₀' hsρ_pos).mp hz.1]
    have hcz_hi : c + √ρ * z ≤ √(1 - ρ) := by linarith [(le_div_iff₀' hsρ_pos).mp hz.2]
    set d : ℝ := equicorrelatedThresholdShift ρ c z
    have hd0 : 0 ≤ d := by
      rw [show d = (c + √ρ * z) / √(1 - ρ) from equicorrelatedThresholdShift_def ρ c z]
      exact div_nonneg hcz_lo hs1ρ_pos.le
    have hd1 : d ≤ 1 := by
      rw [show d = (c + √ρ * z) / √(1 - ρ) from equicorrelatedThresholdShift_def ρ c z]
      exact (div_le_one hs1ρ_pos).mpr hcz_hi
    have hcdf_ge : 1 / 2 ≤ cdf (gaussianReal 0 1) d :=
      (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le
        ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hd0)
    have hφd_ge : gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 d :=
      TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 hd0 zero_le_one hd1
    have hz_abs : |z| ≤ M := by
      have hrz : √ρ * |z| ≤ 1 + |c| := by
        calc
          √ρ * |z| = |√ρ * z| := by rw [abs_mul, abs_of_pos hsρ_pos]
          _ = |(c + √ρ * z) - c| := by ring_nf
          _ ≤ |c + √ρ * z| + |c| := abs_sub _ _
          _ = (c + √ρ * z) + |c| := by rw [abs_of_nonneg hcz_lo]
          _ ≤ 1 + |c| := by linarith [hcz_hi, hs1ρ_lt]
      dsimp only [M]
      linarith [mul_le_mul_of_nonneg_right hsρ_gt.le (abs_nonneg z)]
    have hφz_ge : gaussianPDFReal 0 1 M ≤ gaussianPDFReal 0 1 z := by
      have heven : gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 |z| := by
        rcases abs_choice z with h | h <;> rw [h]
        exact (TauCeti.Probability.gaussianPDFReal_zero_neg 1 z).symm
      rw [heven]
      exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 (abs_nonneg z) hM_nonneg hz_abs
    dsimp only [m₀, g]
    exact mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hcdf_ge (n - 2))
        (pow_le_pow_left₀ (gaussianPDFReal_nonneg 0 1 1) hφd_ge 2) (by positivity) (by positivity))
      hφz_ge (gaussianPDFReal_nonneg 0 1 M) (by positivity)
  have hint_g := integrable_plackett_integrand' n ρ c
  have hlen : √(1 - ρ) ≤ b_ρ - a_ρ := by
    rw [show b_ρ - a_ρ = √(1 - ρ) / √ρ by dsimp only [a_ρ, b_ρ]; ring, le_div_iff₀ hsρ_pos]
    exact mul_le_of_le_one_right hs1ρ_pos.le hsρ_lt.le
  have hint_lb : m₀ * √(1 - ρ) ≤ ∫ z, g z :=
    (mul_le_mul_of_nonneg_left hlen hm₀_pos.le).trans
      ((by rw [Real.volume_real_Icc_of_le hab] : m₀ * (b_ρ - a_ρ) =
          m₀ * volume.real (Set.Icc a_ρ b_ρ)).trans_le
        ((setIntegral_ge_of_const_le_real measurableSet_Icc measure_Icc_lt_top.ne hg_lb
          hint_g.integrableOn).trans (setIntegral_le_integral hint_g (ae_of_all _ hg_nonneg))))
  rw [deriv_equicorrelatedAcceptanceProb_eq_plackett hn hρ_ioo c]
  have hpre_nonneg : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (1 - ρ)) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hnum : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  calc
    K * (√(1 - ρ))⁻¹ = ((n : ℝ) * ((n : ℝ) - 1) / (2 * (1 - ρ))) * (m₀ * √(1 - ρ)) := by
      have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
      have hs1ρ_ne : √(1 - ρ) ≠ 0 := hs1ρ_pos.ne'
      dsimp only [K]; field_simp; rw [Real.sq_sqrt h1ρ.le]
    _ ≤ ((n : ℝ) * ((n : ℝ) - 1) / (2 * (1 - ρ))) * ∫ z, g z :=
      mul_le_mul_of_nonneg_left hint_lb hpre_nonneg

/-! ### Sharp finite-sample counterexamples on $[0, 1]$ -/

/-- For every finite $n \ge 2$ and threshold $c \in \mathbb{R}$, there exists an interior
correlation $\rho \in (0, 1)$ at which the second derivative $H_n''(\rho, c)$ is strictly
positive. -/
theorem exists_deriv2_equicorrelatedAcceptanceProb_pos {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    ∃ ρ ∈ Set.Ioo 0 1, 0 < deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ := by
  let D : ℝ → ℝ := deriv (fun r ↦ equicorrelatedAcceptanceProb n r c)
  have hgt : ∀ᶠ r in 𝓝[<] (1 : ℝ), D (1 / 2) < D r :=
    (tendsto_deriv_equicorrelatedAcceptanceProb_nhdsLT_one hn c).eventually_gt_atTop (D (1 / 2))
  have hmem : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin
  obtain ⟨ρ₁, hρ₁_gt, hρ₁_mem⟩ := (hgt.and hmem).exists
  have hsub : Set.Icc (1 / 2 : ℝ) ρ₁ ⊆ Set.Ioo 0 1 := fun r hr ↦
    ⟨by linarith [hr.1], hr.2.trans_lt hρ₁_mem.2⟩
  have hdiff_on := (differentiableOn_deriv_equicorrelatedAcceptanceProb n c).mono hsub
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := exists_deriv_eq_slope D hρ₁_mem.1 hdiff_on.continuousOn
    ((differentiableOn_deriv_equicorrelatedAcceptanceProb n c).mono
      (Set.Ioo_subset_Icc_self.trans hsub))
  refine ⟨ρ, hsub (Set.Ioo_subset_Icc_self hρ_mem), ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one]
  change 0 < deriv D ρ
  rw [hρ_eq]
  exact div_pos (sub_pos.mpr hρ₁_gt) (sub_pos.mpr hρ₁_mem.1)

/-- For every finite $n \ge 2$ and threshold $c \in \mathbb{R}$, there exists $\rho \in (0, 1)$ at
which the family-wise error rate strictly exceeds the chord line
$\mathscr{L}_n(\rho, Q(c))$. -/
theorem exists_gt_fwerChordLine_Ioo {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    ∃ ρ ∈ Set.Ioo 0 1, fwerChordLine n ρ (gaussianQ c) < equicorrelatedFWER n ρ c := by
  let H : ℝ → ℝ := fun r ↦ equicorrelatedAcceptanceProb n r c
  let a : ℝ := gaussianQ c
  let S : ℝ := (1 - a) - (1 - a) ^ n
  have hgt : ∀ᶠ r in 𝓝[<] (1 : ℝ), S + 1 < deriv H r :=
    (tendsto_deriv_equicorrelatedAcceptanceProb_nhdsLT_one hn c).eventually_gt_atTop (S + 1)
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_all⟩ :
      ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioo ρ₀ 1, S + 1 < deriv H r := by
    rw [eventually_nhdsWithin_iff] at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hgt
    let ρ₀ : ℝ := max (1 / 2) (1 - δ / 2)
    refine ⟨ρ₀, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩, fun r hr ↦ hδ (y := r) ?_ hr.2⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
    linarith [hr.1, le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hcont_on : ContinuousOn H (Set.Icc ρ₀ 1) :=
    (continuousOn_equicorrelatedAcceptanceProb (by omega : 0 < n) c).mono
      (fun r hr ↦ ⟨hρ₀_mem.1.le.trans hr.1, hr.2⟩)
  have hdiff_on : DifferentiableOn ℝ H (Set.Ioo ρ₀ 1) :=
    (differentiableOn_equicorrelatedAcceptanceProb n c).mono
      (fun r hr ↦ ⟨hρ₀_mem.1.trans hr.1, hr.2⟩)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope H hρ₀_mem.2 hcont_on hdiff_on
  have hslope_gt : S + 1 < (H 1 - H ρ₀) / (1 - ρ₀) := hξ_eq ▸ hρ₀_all ξ hξ_mem
  have hdiff_gt : (1 - ρ₀) * S + (1 - ρ₀) < H 1 - H ρ₀ := by
    linarith [(lt_div_iff₀ (sub_pos.mpr hρ₀_mem.2)).mp hslope_gt,
      show (S + 1) * (1 - ρ₀) = (1 - ρ₀) * S + (1 - ρ₀) by ring]
  have hH1 : H 1 = 1 - a := equicorrelatedAcceptanceProb_one (by omega : 0 < n) c
  refine ⟨ρ₀, hρ₀_mem, ?_⟩
  rw [fwerChordLine_def, equicorrelatedFWER_eq_one_sub_acceptanceProb]
  dsimp only [H, a, S] at hdiff_gt hH1
  linarith [sub_pos.mpr hρ₀_mem.2]

/-- For every finite $n \ge 2$ and threshold $c \in \mathbb{R}$, the family-wise error rate
$\rho \mapsto \mathrm{FWER}_n(\rho, c)$ is not convex on the closed interval $[0, 1]$. -/
theorem not_convexOn_equicorrelatedFWER_Icc {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    ¬ ConvexOn ℝ (Set.Icc 0 1) (fun ρ ↦ equicorrelatedFWER n ρ c) := by
  intro hconv
  obtain ⟨ρ, hρ, hgt⟩ := exists_gt_fwerChordLine_Ioo hn c
  have hjensen := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (sub_nonneg.mpr hρ.2.le) hρ.1.le (sub_add_cancel 1 ρ)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one,
    equicorrelatedFWER_zero, equicorrelatedFWER_one (by omega : 0 < n),
    ← fwerChordLine_eq_affine_comb] at hjensen
  linarith

/-- For every finite $n \ge 2$ and threshold $c \in \mathbb{R}$, the simultaneous acceptance
probability $\rho \mapsto H_n(\rho, c)$ is not concave on the closed interval $[0, 1]$. -/
theorem not_concaveOn_equicorrelatedAcceptanceProb_Icc {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun ρ ↦ equicorrelatedAcceptanceProb n ρ c) := by
  intro hconc
  apply not_convexOn_equicorrelatedFWER_Icc hn c
  have heq : (fun ρ ↦ equicorrelatedFWER n ρ c) =
      fun ρ ↦ -equicorrelatedAcceptanceProb n ρ c + 1 :=
    funext fun ρ ↦ by linarith [equicorrelatedAcceptanceProb_add_fwer n ρ c]
  rw [heq]
  exact hconc.neg.add_const 1

private lemma gaussianPDFReal_shift_sq_mul_pdf_zero {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (z : ℝ) :
    gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ 0 z) ^ 2 * gaussianPDFReal 0 1 z =
      (2 * π)⁻¹ * √((1 - ρ) / (1 + ρ)) *
        gaussianPDFReal 0 ⟨(1 - ρ) / (1 + ρ), by
          have h1 : 0 < 1 - ρ := sub_pos.mpr hρ.2
          have h2 : 0 < 1 + ρ := by linarith [hρ.1]
          positivity⟩ z := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h1p : 0 < 1 + ρ := by linarith [hρ.1]
  have hv : (0 : ℝ) < (1 - ρ) / (1 + ρ) := div_pos h1ρ h1p
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0
      ⟨(1 - ρ) / (1 + ρ), div_nonneg h1ρ.le h1p.le⟩ z,
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  simp only [sub_zero]
  rw [mul_pow, inv_pow, Real.sq_sqrt h2pi.le, ← Real.exp_nat_mul, mul_assoc, mul_assoc]
  change (2 * π)⁻¹ * (Real.exp (((2 : ℕ) : ℝ) * -(equicorrelatedThresholdShift ρ 0 z ^ 2 / 2)) *
      ((√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)))) =
    (2 * π)⁻¹ * (√((1 - ρ) / (1 + ρ)) *
      ((√(2 * π))⁻¹ * Real.exp (-((z / √((1 - ρ) / (1 + ρ))) ^ 2 / 2)) /
        √((1 - ρ) / (1 + ρ))))
  rw [mul_left_comm (Real.exp (((2 : ℕ) : ℝ) * _)) (√(2 * π))⁻¹, ← Real.exp_add]
  have hconst : (√(2 * π))⁻¹ =
      √((1 - ρ) / (1 + ρ)) * ((√(2 * π))⁻¹ / √((1 - ρ) / (1 + ρ))) :=
    (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hv).ne').symm
  have hexp :
      ((2 : ℕ) : ℝ) * -((equicorrelatedThresholdShift ρ 0 z) ^ 2 / 2) + -(z ^ 2 / 2) =
        -((z / √((1 - ρ) / (1 + ρ))) ^ 2 / 2) := by
    rw [equicorrelatedThresholdShift_def, zero_add, div_pow, mul_pow, div_pow,
      Real.sq_sqrt hρ.1.le, Real.sq_sqrt h1ρ.le, Real.sq_sqrt hv.le]
    have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
    have h1p_ne : 1 + ρ ≠ 0 := h1p.ne'
    norm_num
    field_simp
    ring
  rw [hconst, hexp]
  have hsv_ne : √((1 - ρ) / (1 + ρ)) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp

/-- For $n = 2$ and threshold $c = 0$, Sheppard's formula gives
$H_2'(\rho, 0) = (2\pi\sqrt{1 - \rho^2})^{-1}$ on $(0, 1)$. -/
theorem deriv_equicorrelatedAcceptanceProb_two_zero {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    deriv (fun r ↦ equicorrelatedAcceptanceProb 2 r 0) ρ = (2 * π * √(1 - ρ ^ 2))⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h1p : 0 < 1 + ρ := by linarith [hρ.1]
  let v : ℝ≥0 := ⟨(1 - ρ) / (1 + ρ), div_nonneg h1ρ.le h1p.le⟩
  have hv_ne : v ≠ 0 := fun h ↦ (div_pos h1ρ h1p).ne' (congrArg NNReal.toReal h)
  rw [deriv_equicorrelatedAcceptanceProb_eq_plackett (by norm_num : 2 ≤ 2) hρ 0]
  simp only [Nat.sub_self, pow_zero, one_mul, gaussianPDFReal_shift_sq_mul_pdf_zero hρ]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  have hint1 : ∫ z, gaussianPDFReal 0 v z = 1 := by
    have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := v)
      (f := fun _ : ℝ ↦ (1 : ℝ)) hv_ne
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    exact h.symm
  rw [hint1, mul_one, Real.sqrt_div h1ρ.le]
  have hsq : √(1 - ρ ^ 2) = √(1 - ρ) * √(1 + ρ) := by
    rw [← Real.sqrt_mul h1ρ.le]
    congr 1
    ring
  rw [hsq]
  have h1ρ_sq : 1 - ρ = √(1 - ρ) ^ 2 := (Real.sq_sqrt h1ρ.le).symm
  have hs1ρ : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
  have hs1p : √(1 + ρ) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [h1ρ_sq]
  field_simp
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  norm_num

/-- At $n = 2$, $\rho = 1 / 4$, and $c = 0$, the exact second derivative equals
$H_2''(1 / 4, 0) = 8 / (15\sqrt{15}\,\pi)$. -/
theorem deriv2_equicorrelatedAcceptanceProb_two_one_fourth_zero :
    deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb 2 r 0) (1 / 4) =
      8 / (15 * √15 * π) := by
  have hρ : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hev : deriv (fun r ↦ equicorrelatedAcceptanceProb 2 r 0) =ᶠ[𝓝 (1 / 4 : ℝ)]
      fun r ↦ (2 * π * √(1 - r ^ 2))⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with r hr
    exact deriv_equicorrelatedAcceptanceProb_two_zero hr
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * (1 / 4 : ℝ)) (1 / 4) := by
    have hsub : ((fun _ : ℝ ↦ (1 : ℝ)) - id ^ 2) = fun r : ℝ ↦ 1 - r ^ 2 := funext fun _ ↦ rfl
    rw [← hsub]
    simpa using (hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (1 / 4 : ℝ)).pow 2)
  have hne1 : 1 - (1 / 4 : ℝ) ^ 2 ≠ 0 := by norm_num
  have h2 := (h1.sqrt hne1).const_mul (2 * π)
  have hne2 : 2 * π * √(1 - (1 / 4 : ℝ) ^ 2) ≠ 0 := by
    have : 0 < 1 - (1 / 4 : ℝ) ^ 2 := by norm_num
    positivity
  have h3 := h2.inv hne2
  rw [Function.iterate_succ_apply', Function.iterate_one, hev.deriv_eq]
  exact h3.deriv.trans (by
    have hsqrt : √(1 - (1 / 4 : ℝ) ^ 2) = √15 / 4 := by
      rw [show (1 - (1 / 4 : ℝ) ^ 2) = 15 / 16 by norm_num, Real.sqrt_div (by norm_num),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hs15 : √15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num)

/-- Counterexample refuting the printed second-derivative formula in `main.tex` (`lines 128, 131,
138, 140`, which writes prefactor $n / 2$ and $a = (n - 1)\phi(d) - d\Phi(-d)$): at $n = 2$,
$\rho = 1 / 4$, and $c = 0$, the printed integral evaluates to at least $32 / (15\sqrt{15}\,\pi)$,
strictly exceeding the true value $H_2''(1 / 4, 0) = 8 / (15\sqrt{15}\,\pi)$. -/
theorem not_deriv2_eq_printed_secondDeriv_two_one_fourth_zero :
    deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb 2 r 0) (1 / 4) ≠
      ∫ z, ((2 : ℝ) / 2) *
          cdf (gaussianReal 0 1) (equicorrelatedThresholdShift (1 / 4) 0 z) ^ (2 - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift (1 / 4) 0 z) *
          (((2 - 1 : ℝ) * gaussianPDFReal 0 1 (equicorrelatedThresholdShift (1 / 4) 0 z) -
            equicorrelatedThresholdShift (1 / 4) 0 z *
              cdf (gaussianReal 0 1) (-equicorrelatedThresholdShift (1 / 4) 0 z)) *
            equicorrelatedShiftDeriv (1 / 4) 0 z ^ 2 +
          equicorrelatedSecondCoeffB (1 / 4) (equicorrelatedThresholdShift (1 / 4) 0 z) *
            equicorrelatedShiftDeriv (1 / 4) 0 z +
          equicorrelatedSecondCoeffC (1 / 4) 0 (equicorrelatedThresholdShift (1 / 4) 0 z)) *
          gaussianPDFReal 0 1 z := by
  have hρ : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : WithTop ℕ∞)) 0 1).continuous
  let d : ℝ → ℝ := fun z ↦ equicorrelatedThresholdShift (1 / 4) 0 z
  let G : ℝ → ℝ := fun z ↦ equicorrelatedShiftDeriv (1 / 4) 0 z
  let f0 : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 (d z) ^ 2 * G z ^ 2 * gaussianPDFReal 0 1 z
  let gOdd : ℝ → ℝ := fun z ↦
    (1 / 2 : ℝ) * (gaussianPDFReal 0 1 (d z) * d z * G z ^ 2 * gaussianPDFReal 0 1 z)
  let gPos : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 (d z) * (d z * (cdf (gaussianReal 0 1) (d z) - 1 / 2)) *
      G z ^ 2 * gaussianPDFReal 0 1 z
  have hd_eq (z : ℝ) : d z = z / √3 := by
    have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 : √(1 - (1 / 4 : ℝ)) = √3 / 2 := by
      rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [d]
    rw [equicorrelatedThresholdShift_def, h4, h3]
    field_simp
    ring
  have hG_eq (z : ℝ) : G z = (8 / (3 * √3)) * z := by
    have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 : √(1 - (1 / 4 : ℝ)) = √3 / 2 := by
      rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [G]
    rw [equicorrelatedShiftDeriv_def, h4, h3]
    field_simp
    ring
  have hcont_d_lin : Continuous (fun z : ℝ ↦ z / √3) := continuous_id.div_const √3
  have hcont_G_lin : Continuous (fun z : ℝ ↦ (8 / (3 * √3)) * z) :=
    continuous_const.mul continuous_id
  have hf0_int : Integrable f0 := by
    have hsq : Integrable (fun z : ℝ ↦ ((8 / (3 * √3)) * |z|) ^ 2) (gaussianReal 0 1) := by
      have hm := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2
        ENNReal.ofNat_ne_top).integrable_sq
      have heq : (fun z : ℝ ↦ ((8 / (3 * √3)) * |z|) ^ 2) =
          fun z ↦ (8 / (3 * √3)) ^ 2 * z ^ 2 := funext fun z ↦ by
        linear_combination (8 / (3 * √3)) ^ 2 * sq_abs z
      rw [heq]
      exact hm.const_mul _
    have hmeas : AEStronglyMeasurable
        (fun z ↦ gaussianPDFReal 0 1 (d z) ^ 2 * G z ^ 2) (gaussianReal 0 1) := by
      have hcont : Continuous (fun z ↦ gaussianPDFReal 0 1 (d z) ^ 2 * G z ^ 2) := by
        simp_rw [hd_eq, hG_eq]
        exact ((hpdf_cont.comp hcont_d_lin).pow 2).mul (hcont_G_lin.pow 2)
      exact hcont.aestronglyMeasurable
    refine integrable_mul_pdf_std (hsq.mono' hmeas (ae_of_all _ fun z ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      hG_eq z, mul_pow, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (gaussianPDFReal_nonneg 0 1 _) (pdf_zero_one_le_one _))
  have hgOdd_int : Integrable gOdd := by
    have hcube : Integrable (fun z : ℝ ↦ |z| ^ 3) (gaussianReal 0 1) := by
      have hm := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 3
        ENNReal.ofNat_ne_top).norm.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
      simpa [Real.norm_eq_abs, Real.rpow_natCast] using hm
    have hmeas : AEStronglyMeasurable
        (fun z ↦ (1 / 2 : ℝ) * (gaussianPDFReal 0 1 (d z) * d z * G z ^ 2))
        (gaussianReal 0 1) := by
      have hcont : Continuous
          (fun z ↦ (1 / 2 : ℝ) * (gaussianPDFReal 0 1 (d z) * d z * G z ^ 2)) := by
        simp_rw [hd_eq, hG_eq]
        exact continuous_const.mul
          (((hpdf_cont.comp hcont_d_lin).mul hcont_d_lin).mul (hcont_G_lin.pow 2))
      exact hcont.aestronglyMeasurable
    refine (integrable_mul_pdf_std ((hcube.const_mul
      ((1 / 2 : ℝ) * ((1 / √3) * (8 / (3 * √3)) ^ 2))).mono' hmeas
      (ae_of_all _ fun z ↦ ?_))).congr (ae_of_all _ fun z ↦ by dsimp only [gOdd]; ring)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
      hd_eq z, hG_eq z, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
      abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / (3 * √3))]
    calc
      (1 / 2 : ℝ) * (gaussianPDFReal 0 1 (z / √3) * (|z| / √3) *
          ((8 / (3 * √3)) * |z|) ^ 2) ≤
        (1 / 2 : ℝ) * (1 * (|z| / √3) * ((8 / (3 * √3)) * |z|) ^ 2) := by
        gcongr
        exact pdf_zero_one_le_one _
      _ = (1 / 2 : ℝ) * ((1 / √3) * (8 / (3 * √3)) ^ 2) * |z| ^ 3 := by ring
  have hgPos_int : Integrable gPos := by
    have hcube : Integrable (fun z : ℝ ↦ |z| ^ 3) (gaussianReal 0 1) := by
      have hm := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 3
        ENNReal.ofNat_ne_top).norm.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
      simpa [Real.norm_eq_abs, Real.rpow_natCast] using hm
    have hmeas : AEStronglyMeasurable
        (fun z ↦ gaussianPDFReal 0 1 (d z) *
          (d z * (cdf (gaussianReal 0 1) (d z) - 1 / 2)) * G z ^ 2)
        (gaussianReal 0 1) := by
      have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
        continuous_iff_continuousAt.mpr fun x ↦
          (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
      have hcont : Continuous
          (fun z ↦ gaussianPDFReal 0 1 (d z) *
            (d z * (cdf (gaussianReal 0 1) (d z) - 1 / 2)) * G z ^ 2) := by
        simp_rw [hd_eq, hG_eq]
        exact ((hpdf_cont.comp hcont_d_lin).mul
          (hcont_d_lin.mul ((hcdf_cont.comp hcont_d_lin).sub continuous_const))).mul
          (hcont_G_lin.pow 2)
      exact hcont.aestronglyMeasurable
    refine integrable_mul_pdf_std ((hcube.const_mul
      ((1 / √3) * (8 / (3 * √3)) ^ 2)).mono' hmeas (ae_of_all _ fun z ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
      hd_eq z, hG_eq z, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
      abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / (3 * √3))]
    have hcdf_sub : |cdf (gaussianReal 0 1) (z / √3) - 1 / 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [cdf_nonneg (gaussianReal 0 1) (z / √3)],
        by linarith [cdf_le_one (gaussianReal 0 1) (z / √3)]⟩
    calc
      gaussianPDFReal 0 1 (z / √3) * ((|z| / √3) *
          |cdf (gaussianReal 0 1) (z / √3) - 1 / 2|) * ((8 / (3 * √3)) * |z|) ^ 2 ≤
        1 * ((|z| / √3) * 1) * ((8 / (3 * √3)) * |z|) ^ 2 := by
        gcongr
        exact pdf_zero_one_le_one _
      _ = (1 / √3) * (8 / (3 * √3)) ^ 2 * |z| ^ 3 := by ring
  have hgOdd_zero : ∫ z, gOdd z = 0 := by
    have hneg : ∀ z : ℝ, gOdd (-z) = -gOdd z := fun z ↦ by
      dsimp only [gOdd]
      rw [hd_eq (-z), hd_eq z, hG_eq (-z), hG_eq z,
        TauCeti.Probability.gaussianPDFReal_zero_neg 1 z,
        show -z / √3 = -(z / √3) by ring,
        TauCeti.Probability.gaussianPDFReal_zero_neg 1 (z / √3)]
      ring
    have hcomp := integral_neg_eq_self gOdd volume
    simp_rw [hneg, integral_neg] at hcomp
    linarith
  have hgPos_nonneg : 0 ≤ ∫ z, gPos z := by
    refine integral_nonneg fun z ↦ ?_
    dsimp only [gPos]
    have hφ1 := gaussianPDFReal_nonneg 0 1 (d z)
    have hφ2 := gaussianPDFReal_nonneg 0 1 z
    have hG2 := sq_nonneg (G z)
    have hquad : 0 ≤ d z * (cdf (gaussianReal 0 1) (d z) - 1 / 2) := by
      rcases le_or_gt 0 (d z) with h0 | h0
      · have hcdf : 1 / 2 ≤ cdf (gaussianReal 0 1) (d z) :=
          (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le
            ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone h0)
        exact mul_nonneg h0 (by linarith)
      · have hcdf : cdf (gaussianReal 0 1) (d z) ≤ 1 / 2 :=
          ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone h0.le).trans_eq
            (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero)
        exact mul_nonneg_of_nonpos_of_nonpos h0.le (by linarith)
    positivity
  have hf0_val : ∫ z, f0 z = 32 / (15 * √15 * π) := by
    let v : ℝ≥0 := ⟨(1 - (1 / 4 : ℝ)) / (1 + (1 / 4 : ℝ)), by norm_num⟩
    have hv_ne : v ≠ 0 := fun h ↦
      (by norm_num : ((1 - (1 / 4 : ℝ)) / (1 + (1 / 4 : ℝ))) ≠ 0) (congrArg NNReal.toReal h)
    have hpt : ∀ z : ℝ, f0 z =
        ((2 * π)⁻¹ * √((1 - (1 / 4 : ℝ)) / (1 + (1 / 4 : ℝ))) * (8 / (3 * √3)) ^ 2) *
          (z ^ 2 * gaussianPDFReal 0 v z) := fun z ↦ by
      dsimp only [f0, d]
      rw [mul_right_comm _ (G z ^ 2), gaussianPDFReal_shift_sq_mul_pdf_zero hρ z, hG_eq z]
      dsimp only [v]
      ring
    simp_rw [hpt]
    rw [integral_const_mul]
    have hint_sq : ∫ z, z ^ 2 * gaussianPDFReal 0 v z = (v : ℝ) := by
      have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := v)
        (f := fun z : ℝ ↦ z ^ 2) hv_ne
      rw [TauCeti.Probability.integral_sq_gaussianReal 0 v] at h
      simp only [smul_eq_mul, mul_comm] at h
      linear_combination -h
    rw [hint_sq]
    have hv_val : (v : ℝ) = 3 / 5 := by
      change (1 - (1 / 4 : ℝ)) / (1 + (1 / 4 : ℝ)) = 3 / 5
      norm_num
    have hsqrt : √((1 - (1 / 4 : ℝ)) / (1 + (1 / 4 : ℝ))) = √15 / 5 := by
      rw [show (1 - (1 / 4 : ℝ)) / (1 + (1 / 4 : ℝ)) = 15 / 25 by norm_num,
        Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hv_val, hsqrt]
    have hs3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs15 : √15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [hsq3, hsq15]
  have hsub_int : Integrable (fun z ↦ f0 z - gOdd z) := hf0_int.sub hgOdd_int
  have hsplit :
      (∫ z, ((2 : ℝ) / 2) *
          cdf (gaussianReal 0 1) (equicorrelatedThresholdShift (1 / 4) 0 z) ^ (2 - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift (1 / 4) 0 z) *
          (((2 - 1 : ℝ) * gaussianPDFReal 0 1 (equicorrelatedThresholdShift (1 / 4) 0 z) -
            equicorrelatedThresholdShift (1 / 4) 0 z *
              cdf (gaussianReal 0 1) (-equicorrelatedThresholdShift (1 / 4) 0 z)) *
            equicorrelatedShiftDeriv (1 / 4) 0 z ^ 2 +
          equicorrelatedSecondCoeffB (1 / 4) (equicorrelatedThresholdShift (1 / 4) 0 z) *
            equicorrelatedShiftDeriv (1 / 4) 0 z +
          equicorrelatedSecondCoeffC (1 / 4) 0 (equicorrelatedThresholdShift (1 / 4) 0 z)) *
          gaussianPDFReal 0 1 z) =
        (∫ z, f0 z) - (∫ z, gOdd z) + (∫ z, gPos z) := by
    rw [← integral_sub hf0_int hgOdd_int, ← integral_add hsub_int hgPos_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [f0, gOdd, gPos]
    rw [equicorrelatedSecondCoeffB_one_fourth, equicorrelatedSecondCoeffC_def]
    have hcdf_neg : cdf (gaussianReal 0 1) (-d z) = 1 - cdf (gaussianReal 0 1) (d z) := by
      have h1 := gaussianQ_eq_one_sub_cdf (d z)
      have h2 := gaussianQ_eq_cdf_neg (d z)
      linarith
    change ((2 : ℝ) / 2) * cdf (gaussianReal 0 1) (d z) ^ (2 - 2) *
        gaussianPDFReal 0 1 (d z) *
        (((2 - 1 : ℝ) * gaussianPDFReal 0 1 (d z) -
          d z * cdf (gaussianReal 0 1) (-d z)) * G z ^ 2 +
        0 * G z + 0 * cdf (gaussianReal 0 1) (d z) / (4 * (1 / 4) * ((1 - 1 / 4) * √(1 - 1 / 4)))) *
        gaussianPDFReal 0 1 z = _
    rw [hcdf_neg]
    norm_num
    ring
  rw [deriv2_equicorrelatedAcceptanceProb_two_one_fourth_zero, hsplit, hf0_val, hgOdd_zero]
  have hlt : 8 / (15 * √15 * π) < 32 / (15 * √15 * π) :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

end Papers.arxiv_1908_02193
