module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "Bounds to the Normal
   Approximation for Linear Recursions with Two Effects", arXiv:1911.06444v1,
   https://arxiv.org/abs/1911.06444. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.ZeroBias.Wasserstein
public import Mathlib.Probability.CDF
public import Papers.arxiv_1911_06444.Defs

import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Zero-Bias Cubic Perturbation, Independent Linear Combination, and Wasserstein–CDF Bridge

Core analytic and Stein-method tools for `arXiv:1911.06444v1`:
1. `wassersteinEDist_one_zeroBiasMeasure_cubic_perturbation`: `1`-Wasserstein stability of the
   zero-bias distance `W₁(ℒ(W), ℒ(W*))` under cubic perturbation `E|W - V| + (1/2) E|W^3 - V^3|`.
2. `wassersteinEDist_one_linear_comb_zeroBiasMeasure_le`: `1`-Wasserstein zero-bias contraction
   `W₁(ℒ(∑ c_i ξ_i), ℒ((∑ c_i ξ_i)*)) ≤ ∑ |c_i|^3 W₁(ℒ(ξ_i), ℒ(ξ_i*))` for independent centered
   unit-variance summands with `∑ c_i^2 = 1`.
3. `integrable_abs_cdf_sub_of_wassersteinEDist_one_le` and
   `integral_abs_cdf_sub_le_of_wassersteinEDist_one_le`: passage from `W₁(μ, ν)` bounds to
   `L¹(ℝ)` distance `∫ |F_μ(t) - F_ν(t)| dt`.
4. `geometric_recurrence_bound`: geometric decay `d_n ≤ C γ^n` from `d_{n+1} ≤ ρ d_n + C₀ α^n`.
5. `lambdaSq_pos_of_hasLinearLimit`, `phiCoeff_lt_one_of_hasLinearLimit`, and
   `tendsto_phiCoeff_of_hasLinearLimit`: positivity, strict contraction `φ_a < 1`, and convergence
   of the cubic coefficient functional along `HasLinearLimit a aLim`.

## Main declarations

* `Papers.arxiv_1911_06444.wassersteinEDist_one_zeroBiasMeasure_cubic_perturbation`
* `Papers.arxiv_1911_06444.wassersteinEDist_one_linear_comb_zeroBiasMeasure_le`
* `Papers.arxiv_1911_06444.integrable_abs_cdf_sub_of_wassersteinEDist_one_le`
* `Papers.arxiv_1911_06444.integral_abs_cdf_sub_le_of_wassersteinEDist_one_le`
* `Papers.arxiv_1911_06444.geometric_recurrence_bound`
* `Papers.arxiv_1911_06444.lambdaSq_pos_of_hasLinearLimit`
* `Papers.arxiv_1911_06444.phiCoeff_lt_one_of_hasLinearLimit`
* `Papers.arxiv_1911_06444.tendsto_phiCoeff_of_hasLinearLimit`

## Source correspondence

* Section 1 (`arXiv:1911.06444v1`): `φ_a < 1` when `a` has at least two nonzero coordinates;
  conversion between `1`-Wasserstein and `L¹` CDF distance (Equation (3.1)).
* Section 2 (`arXiv:1911.06444v1`): zero-bias inequality for independent normalized sums
  (Lemma 2.2).
* Section 3 (`arXiv:1911.06444v1`): Stein equation `h(w) = f'(w) - w f(w)`, cubic perturbation
  bound Equation (3.2), and geometric recurrence iteration.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_06444

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section SteinCubicPerturbation

private lemma integrable_abs_cube_of_memLp_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW3 : MemLp W 3 P) : Integrable (fun ω ↦ |W ω| ^ 3) P := by
  have h := hW3.integrable_norm_rpow (by simp) (by simp)
  simpa [Real.norm_eq_abs] using h

private lemma integrable_cube_of_memLp_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW3 : MemLp W 3 P) : Integrable (fun ω ↦ W ω ^ 3) P := by
  refine (integrable_abs_cube_of_memLp_three hW3).mono'
    (hW3.aestronglyMeasurable.pow 3) (ae_of_all _ fun ω ↦ ?_)
  simp [Real.norm_eq_abs]

private lemma hasFiniteMoment_one_of_integrable_abs {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (fun x : ℝ ↦ |x|) μ) : TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
    measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm (by fun_prop) measurable_edist_right.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [eDist_eq_eNorm_sub])).mp (memLp_one_iff_integrable.mpr h)

private lemma abs_deriv_le_one_of_lipschitzWith_one {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (w : ℝ) : |deriv f w| ≤ 1 := by
  by_cases hd : DifferentiableAt ℝ f w
  · have hslope : Tendsto (fun t ↦ (t - w)⁻¹ • (f t - f w)) (𝓝[≠] w) (𝓝 (deriv f w)) :=
      hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    have hnorm : Tendsto (fun t ↦ ‖(t - w)⁻¹ • (f t - f w)‖) (𝓝[≠] w) (𝓝 ‖deriv f w‖) :=
      (continuous_norm.tendsto _).comp hslope
    have hle : ∀ᶠ t in 𝓝[≠] w, ‖(t - w)⁻¹ • (f t - f w)‖ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t - w ≠ 0 := sub_ne_zero.mpr ht
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
      have hdist := hf.dist_le_mul t w
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hdist
      calc |t - w|⁻¹ * |f t - f w| ≤ |t - w|⁻¹ * |t - w| := by gcongr
        _ = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hne)
    simpa [Real.norm_eq_abs] using le_of_tendsto hnorm hle
  · simp [deriv_zero_of_not_differentiableAt hd]

private lemma abs_primitive_le_half_sq {g₀ : ℝ → ℝ} (hg₀_cont : Continuous g₀)
    (hg₀_bound : ∀ t, |g₀ t| ≤ |t|) (w : ℝ) : |∫ t in (0 : ℝ)..w, g₀ t| ≤ w ^ 2 / 2 := by
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g₀ t
  have hF_deriv : ∀ x, HasDerivAt F (g₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg₀_cont.intervalIntegrable 0 x)
      (hg₀_cont.stronglyMeasurableAtFilter _ _) hg₀_cont.continuousAt
  let φ₁ : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - F x
  let φ₂ : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + F x
  have hφ₁ : ∀ x, HasDerivAt φ₁ (x - g₀ x) x := fun x ↦ by
    convert ((hasDerivAt_pow 2 x).div_const 2).sub (hF_deriv x) using 1; ring
  have hφ₂ : ∀ x, HasDerivAt φ₂ (x + g₀ x) x := fun x ↦ by
    convert ((hasDerivAt_pow 2 x).div_const 2).add (hF_deriv x) using 1; ring
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  rcases le_or_gt 0 w with hw | hw
  · have hm₁ : MonotoneOn φ₁ (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ ↦ (hφ₁ x).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hφ₁ x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici, mem_Ioi] at hx
          have hb := hg₀_bound x; rw [abs_of_nonneg hx.le, abs_le] at hb; linarith)
    have hm₂ : MonotoneOn φ₂ (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ ↦ (hφ₂ x).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hφ₂ x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici, mem_Ioi] at hx
          have hb := hg₀_bound x; rw [abs_of_nonneg hx.le, abs_le] at hb; linarith)
    have h1 := hm₁ (le_refl (0 : ℝ)) hw hw
    have h2 := hm₂ (le_refl (0 : ℝ)) hw hw
    simp only [φ₁, φ₂, F, hF0] at h1 h2
    rw [abs_le]; constructor <;> linarith
  · have ha₁ : AntitoneOn φ₁ (Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun x _ ↦ (hφ₁ x).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hφ₁ x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Iic, mem_Iio] at hx
          have hb := hg₀_bound x; rw [abs_of_nonpos hx.le, abs_le] at hb; linarith)
    have ha₂ : AntitoneOn φ₂ (Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun x _ ↦ (hφ₂ x).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hφ₂ x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Iic, mem_Iio] at hx
          have hb := hg₀_bound x; rw [abs_of_nonpos hx.le, abs_le] at hb; linarith)
    have h1 := ha₁ hw.le (le_refl (0 : ℝ)) hw.le
    have h2 := ha₂ hw.le (le_refl (0 : ℝ)) hw.le
    simp only [φ₁, φ₂, F, hF0] at h1 h2
    rw [abs_le]; constructor <;> linarith

private lemma stein_func_cubic_lip {g₀ : ℝ → ℝ}
    (hg₀_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₀)
    (hg₀_bound : ∀ t, |g₀ t| ≤ |t|) (hg₀_deriv : ∀ t, |deriv g₀ t| ≤ 1) (w u : ℝ) :
    let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g₀ t
    let H : ℝ → ℝ := fun x ↦ g₀ x - x * F x
    |H w - H u| ≤ |w - u| + (1 / 2 : ℝ) * |w ^ 3 - u ^ 3| := by
  intro F H
  have hg₀_cont : Continuous g₀ := hg₀_smooth.continuous
  have hg₀_c1 : ContDiff ℝ 1 g₀ := hg₀_smooth.of_le (by decide)
  have hF_deriv : ∀ x, HasDerivAt F (g₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg₀_cont.intervalIntegrable 0 x)
      (hg₀_cont.stronglyMeasurableAtFilter _ _) hg₀_cont.continuousAt
  have hH_deriv : ∀ x, HasDerivAt H (deriv g₀ x - x * g₀ x - F x) x := fun x ↦ by
    have hH_eq : H = g₀ - id * F := rfl
    rw [hH_eq]
    have h1 := (hg₀_c1.differentiable_one.differentiableAt (x := x)).hasDerivAt.sub
      ((hasDerivAt_id x).mul (hF_deriv x))
    convert h1 using 1
    simp only [id_eq]; ring
  have hH_bound : ∀ x, |deriv g₀ x - x * g₀ x - F x| ≤ 1 + (3 / 2 : ℝ) * x ^ 2 := fun x ↦ by
    have h1 := hg₀_deriv x
    have h2 := hg₀_bound x
    have h3 := abs_primitive_le_half_sq hg₀_cont hg₀_bound x
    calc |deriv g₀ x - x * g₀ x - F x|
        ≤ |deriv g₀ x - x * g₀ x| + |F x| := abs_sub _ _
      _ ≤ |deriv g₀ x| + |x * g₀ x| + |F x| := by linarith [abs_sub (deriv g₀ x) (x * g₀ x)]
      _ = |deriv g₀ x| + |x| * |g₀ x| + |F x| := by rw [abs_mul]
      _ ≤ 1 + |x| * |x| + x ^ 2 / 2 := by nlinarith [abs_nonneg x]
      _ = 1 + (3 / 2 : ℝ) * x ^ 2 := by rw [← sq_abs]; ring
  let G : ℝ → ℝ := fun x ↦ x + (1 / 2 : ℝ) * x ^ 3
  have hG_deriv : ∀ x, HasDerivAt G (1 + (3 / 2 : ℝ) * x ^ 2) x := fun x ↦ by
    have hG_eq : G = id + fun y ↦ (1 / 2 : ℝ) * y ^ 3 := rfl
    rw [hG_eq]
    have h1 := (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).const_mul (1 / 2 : ℝ))
    convert h1 using 1
    norm_num; ring
  have hm_sub : Monotone (fun x ↦ G x - H x) :=
    monotoneOn_univ.mp <| monotoneOn_of_hasDerivWithinAt_nonneg convex_univ
      (fun x _ ↦ ((hG_deriv x).sub (hH_deriv x)).continuousAt.continuousWithinAt)
      (fun x _ ↦ ((hG_deriv x).sub (hH_deriv x)).hasDerivWithinAt)
      (fun x _ ↦ by have hb := (abs_le.mp (hH_bound x)).2; linarith)
  have hm_add : Monotone (fun x ↦ G x + H x) :=
    monotoneOn_univ.mp <| monotoneOn_of_hasDerivWithinAt_nonneg convex_univ
      (fun x _ ↦ ((hG_deriv x).add (hH_deriv x)).continuousAt.continuousWithinAt)
      (fun x _ ↦ ((hG_deriv x).add (hH_deriv x)).hasDerivWithinAt)
      (fun x _ ↦ by have hb := (abs_le.mp (hH_bound x)).1; linarith)
  have hordered : ∀ a b : ℝ, a ≤ b → |H b - H a| ≤ |b - a| + (1 / 2 : ℝ) * |b ^ 3 - a ^ 3| := by
    intro a b hab
    have h1 : G a - H a ≤ G b - H b := hm_sub hab
    have h2 : G a + H a ≤ G b + H b := hm_add hab
    have hcube : a ^ 3 ≤ b ^ 3 := Odd.strictMono_pow (by decide : Odd 3) |>.monotone hab
    rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcube)]
    dsimp only [G] at h1 h2
    rw [abs_le]; constructor <;> linarith
  rcases le_total u w with huw | hwu
  · exact hordered u w huw
  · rw [abs_sub_comm (H w) (H u), abs_sub_comm w u, abs_sub_comm (w ^ 3) (u ^ 3)]
    exact hordered w u hwu

private lemma integral_mul_primitive_eq_zeroBias {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ3 : MemLp id 3 μ) (hμm : ∫ x, x ∂μ = 0) (hμv : ∫ x, x ^ 2 ∂μ = 1)
    {g₀ : ℝ → ℝ} (hg₀_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₀)
    (hg₀_bound : ∀ t, |g₀ t| ≤ |t|) :
    ∫ x, x * (∫ t in (0 : ℝ)..x, g₀ t) ∂μ = ∫ y, g₀ y ∂(zeroBiasMeasure μ) := by
  have hμ2 : MemLp id 2 μ := hμ3.mono_exponent (by norm_num)
  have hμ3_abs : Integrable (fun x : ℝ ↦ |x| ^ 3) μ := integrable_abs_cube_of_memLp_three hμ3
  have hv_pos : 0 < ∫ x, x ^ 2 ∂μ := by rw [hμv]; positivity
  have _ : IsProbabilityMeasure (zeroBiasMeasure μ) :=
    isProbabilityMeasure_zeroBiasMeasure hμ2 hμm hv_pos
  have hzb :=
    (isZeroBiasMeasure_iff.mp (isZeroBiasMeasure_zeroBiasMeasure hμ2 hμm hv_pos)).2.2.2.2.2
  have hzb1 : Integrable (fun y : ℝ ↦ |y|) (zeroBiasMeasure μ) := by
    simpa using integrable_abs_pow_zeroBiasMeasure (m := 1) hμ3_abs
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g₀ t
  have hg₀_cont : Continuous g₀ := hg₀_smooth.continuous
  have hF_deriv : ∀ x, HasDerivAt F (g₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg₀_cont.intervalIntegrable 0 x)
      (hg₀_cont.stronglyMeasurableAtFilter _ _) hg₀_cont.continuousAt
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hF_deriv x).differentiableAt,
      by convert hg₀_cont; ext x; exact (hF_deriv x).deriv⟩
  have hF_cont : Continuous F := hF_c1.continuous
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφ_c1 : ContDiff ℝ 1 φ := φ.contDiff
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
    (hφ_c1.continuous_deriv le_rfl).continuousOn
  let Cφ : ℝ := max 0 M
  have hCφ_bound : ∀ u : ℝ, |deriv φ u| ≤ Cφ := fun u ↦ by
    by_cases hu : u ∈ Metric.closedBall (0 : ℝ) 2
    · simpa [Cφ, Real.norm_eq_abs] using (hM u hu).trans (le_max_right 0 M)
    · have hzero : φ =ᶠ[𝓝 u] 0 := by
        rw [Metric.mem_closedBall, not_le] at hu
        filter_upwards [isOpen_lt continuous_const (continuous_id.dist continuous_const)
          |>.mem_nhds hu] with y hy
        exact φ.zero_of_le_dist hy.le
      rw [hzero.deriv_eq]
      change |deriv (fun _ : ℝ ↦ (0 : ℝ)) u| ≤ Cφ
      rw [deriv_const', abs_zero]
      exact le_max_left 0 M
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
  let ψ : ℕ → ℝ → ℝ := fun n x ↦ φ (x / r n)
  let Fn : ℕ → ℝ → ℝ := fun n x ↦ F x * ψ n x
  let Dn : ℕ → ℝ → ℝ := fun n x ↦ g₀ x * ψ n x + F x * (deriv φ (x / r n) * (r n)⁻¹)
  have hFn_deriv : ∀ n x, HasDerivAt (Fn n) (Dn n x) x := fun n x ↦ by
    have hψ : HasDerivAt (ψ n) (deriv φ (x / r n) * (r n)⁻¹) x := by
      simpa [ψ, Function.comp_def] using
        (hφ_c1.differentiable_one.differentiableAt (x := x / r n)).hasDerivAt.comp x
          ((hasDerivAt_id x).div_const (r n))
    convert (hF_deriv x).mul hψ using 1
  have hDn_bound : ∀ n x, |Dn n x| ≤ (1 + Cφ) * |x| := fun n x ↦ by
    rcases le_or_gt |x| (2 * r n) with hx | hx
    · have hψ1 : |ψ n x| ≤ 1 := abs_of_nonneg φ.nonneg |>.trans_le φ.le_one
      have h1 : |g₀ x * ψ n x| ≤ |x| := by
        rw [abs_mul]
        calc |g₀ x| * |ψ n x| ≤ |x| * 1 :=
              mul_le_mul (hg₀_bound x) hψ1 (abs_nonneg _) (abs_nonneg _)
          _ = |x| := mul_one _
      have h2 : |F x * (deriv φ (x / r n) * (r n)⁻¹)| ≤ Cφ * |x| := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos (hr_pos n)]
        have hF_b := abs_primitive_le_half_sq hg₀_cont hg₀_bound x
        have hd_b := hCφ_bound (x / r n)
        have hdiv_le : |x| * (r n)⁻¹ ≤ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (hr_pos n)]; exact hx
        calc |F x| * (|deriv φ (x / r n)| * (r n)⁻¹)
            ≤ (x ^ 2 / 2) * (Cφ * (r n)⁻¹) :=
              mul_le_mul hF_b (mul_le_mul_of_nonneg_right hd_b (inv_nonneg.mpr (hr_pos n).le))
                (by positivity) (by positivity)
          _ = (Cφ / 2) * |x| * (|x| * (r n)⁻¹) := by rw [← sq_abs]; ring
          _ ≤ (Cφ / 2) * |x| * 2 := by gcongr
          _ = Cφ * |x| := by ring
      calc |Dn n x| ≤ |g₀ x * ψ n x| + |F x * (deriv φ (x / r n) * (r n)⁻¹)| := abs_add_le _ _
        _ ≤ |x| + Cφ * |x| := add_le_add h1 h2
        _ = (1 + Cφ) * |x| := by ring
    · have hzero : ψ n =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen {y : ℝ | 2 * r n < |y|} :=
          isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hx] with y hy
        have hdist : (2 : ℝ) ≤ dist (y / r n) 0 := by
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hr_pos n), le_div_iff₀ (hr_pos n)]
          exact hy.le
        exact φ.zero_of_le_dist hdist
      have hψx : ψ n x = 0 := hzero.eq_of_nhds
      have hdx : deriv φ (x / r n) * (r n)⁻¹ = 0 := by
        have hψd : HasDerivAt (ψ n) (deriv φ (x / r n) * (r n)⁻¹) x := by
          simpa [ψ, Function.comp_def] using
            (hφ_c1.differentiable_one.differentiableAt (x := x / r n)).hasDerivAt.comp x
              ((hasDerivAt_id x).div_const (r n))
        have h0d : HasDerivAt (ψ n) 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero
        exact hψd.unique h0d
      simp only [Dn, hψx, hdx, mul_zero, add_zero, abs_zero]
      positivity
  have hstep_eq : ∀ n : ℕ, ∫ x, x * Fn n x ∂μ = ∫ y, Dn n y ∂(zeroBiasMeasure μ) := fun n ↦ by
    have hFn_c1 : ContDiff ℝ 1 (Fn n) := contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hFn_deriv n x).differentiableAt, by
        have heq : deriv (Fn n) = Dn n := funext fun x ↦ (hFn_deriv n x).deriv
        rw [heq]
        exact (hg₀_cont.mul (φ.continuous.comp (continuous_id.div_const (r n)))).add
          (hF_cont.mul (((hφ_c1.continuous_deriv le_rfl).comp
            (continuous_id.div_const (r n))).mul continuous_const))⟩
    have hFn_bdd : ∃ B, ∀ x, |deriv (Fn n) x| ≤ B := by
      refine ⟨(1 + Cφ) * (2 * r n), fun x ↦ ?_⟩
      rw [(hFn_deriv n x).deriv]
      rcases le_or_gt |x| (2 * r n) with hx | hx
      · exact (hDn_bound n x).trans (by gcongr)
      · have hzero : ψ n =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
          refine φ.zero_of_le_dist ?_
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hr_pos n), le_div_iff₀ (hr_pos n)]
          exact hy.le
        have hψx : ψ n x = 0 := hzero.eq_of_nhds
        have hdx : deriv φ (x / r n) * (r n)⁻¹ = 0 := by
          have hψd : HasDerivAt (ψ n) (deriv φ (x / r n) * (r n)⁻¹) x := by
            simpa [ψ, Function.comp_def] using
              (hφ_c1.differentiable_one.differentiableAt (x := x / r n)).hasDerivAt.comp x
                ((hasDerivAt_id x).div_const (r n))
          exact hψd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero)
        simp only [Dn, hψx, hdx, mul_zero, add_zero, abs_zero]; positivity
    have hzb_n := hzb (Fn n) hFn_c1 hFn_bdd
    rw [hμv, one_mul] at hzb_n
    simpa only [funext fun x ↦ (hFn_deriv n x).deriv] using hzb_n
  have hlhs_tendsto : Tendsto (fun n ↦ ∫ x, x * Fn n x ∂μ) atTop (𝓝 (∫ x, x * F x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (1 / 2 : ℝ) * |x| ^ 3)
      (fun n ↦ (continuous_id.mul (hF_cont.mul
        (φ.continuous.comp (continuous_id.div_const (r n))))).aestronglyMeasurable)
      (hμ3_abs.const_mul (1 / 2 : ℝ))
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      dsimp only [Fn]
      rw [abs_mul, abs_mul]
      have hψ1 : |ψ n x| ≤ 1 := (abs_of_nonneg φ.nonneg).trans_le φ.le_one
      calc |x| * (|F x| * |ψ n x|)
          ≤ |x| * ((x ^ 2 / 2) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (abs_primitive_le_half_sq hg₀_cont hg₀_bound x)
              hψ1 (abs_nonneg _) (by positivity)) (abs_nonneg x)
        _ = (1 / 2 : ℝ) * |x| ^ 3 := by rw [← sq_abs]; ring
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
      have hle : |x| ≤ r n := by
        calc |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
          _ ≤ (n : ℝ) + 1 := by linarith
      have hball : x / r n ∈ Metric.closedBall (0 : ℝ) φ.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos (hr_pos n),
          div_le_iff₀ (hr_pos n), one_mul]
        exact hle
      simp [Fn, ψ, φ.one_of_mem_closedBall hball]
  have hrhs_tendsto :
      Tendsto (fun n ↦ ∫ y, Dn n y ∂(zeroBiasMeasure μ)) atTop
        (𝓝 (∫ y, g₀ y ∂(zeroBiasMeasure μ))) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ (1 + Cφ) * |y|)
      (fun n ↦ ((hg₀_cont.mul (φ.continuous.comp (continuous_id.div_const (r n)))).add
        (hF_cont.mul (((hφ_c1.continuous_deriv le_rfl).comp
          (continuous_id.div_const (r n))).mul continuous_const))).aestronglyMeasurable)
      (hzb1.const_mul (1 + Cφ))
      (fun n ↦ ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hDn_bound n y)
      (ae_of_all _ fun y ↦ ?_)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop ⌈|y|⌉₊] with n hn
    have hlt : |y| < r n := by
      calc |y| ≤ (⌈|y|⌉₊ : ℝ) := Nat.le_ceil |y|
        _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
        _ < (n : ℝ) + 1 := by linarith
    have hball : y / r n ∈ Metric.ball (0 : ℝ) φ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos (hr_pos n),
        div_lt_iff₀ (hr_pos n), one_mul]
      exact hlt
    have hev : φ =ᶠ[𝓝 (y / r n)] 1 := φ.eventuallyEq_one_of_mem_ball hball
    have hφ1 : φ (y / r n) = 1 := hev.eq_of_nhds
    have hd0 : deriv φ (y / r n) = 0 := by
      rw [hev.deriv_eq]
      change deriv (fun _ : ℝ ↦ (1 : ℝ)) (y / r n) = 0
      rw [deriv_const']
    simp [Dn, ψ, hφ1, hd0]
  simp_rw [hstep_eq] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

/-- **Zero-Bias Cubic Perturbation Stability (`arXiv:1911.06444v1`, Section 3)**: for centered
unit-variance random variables `W, V ∈ L³(P)`,
`W₁(ℒ(W), ℒ(W*)) ≤ W₁(ℒ(V), ℒ(V*)) + E|W - V| + (1/2) E|W³ - V³|`. -/
theorem wassersteinEDist_one_zeroBiasMeasure_cubic_perturbation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W V : Ω → ℝ} (hW3 : MemLp W 3 P) (hV3 : MemLp V 3 P)
    (hWm : ∫ ω, W ω ∂P = 0) (hWv : ∫ ω, W ω ^ 2 ∂P = 1)
    (hVm : ∫ ω, V ω ∂P = 0) (hVv : ∫ ω, V ω ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map W) (zeroBiasMeasure (P.map W)) ≤
      TauCeti.wassersteinEDist 1 (P.map V) (zeroBiasMeasure (P.map V)) +
        ENNReal.ofReal ((∫ ω, |W ω - V ω| ∂P) + (1 / 2 : ℝ) * ∫ ω, |W ω ^ 3 - V ω ^ 3| ∂P) := by
  let μW : Measure ℝ := P.map W
  let μV : Measure ℝ := P.map V
  have _ : IsProbabilityMeasure μW :=
    ⟨by
      dsimp only [μW]
      rw [Measure.map_apply_of_aemeasurable hW3.aemeasurable MeasurableSet.univ]
      simp⟩
  have _ : IsProbabilityMeasure μV :=
    ⟨by
      dsimp only [μV]
      rw [Measure.map_apply_of_aemeasurable hV3.aemeasurable MeasurableSet.univ]
      simp⟩
  have hμW3 : MemLp id 3 μW :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW3.aemeasurable).mpr hW3
  have hμV3 : MemLp id 3 μV :=
    (memLp_map_measure_iff aestronglyMeasurable_id hV3.aemeasurable).mpr hV3
  have hμW2 : MemLp id 2 μW := hμW3.mono_exponent (by norm_num)
  have hμV2 : MemLp id 2 μV := hμV3.mono_exponent (by norm_num)
  have hμWm : ∫ x, x ∂μW = 0 := by
    dsimp only [μW]; rw [integral_map hW3.aemeasurable (by fun_prop)]; exact hWm
  have hμVm : ∫ x, x ∂μV = 0 := by
    dsimp only [μV]; rw [integral_map hV3.aemeasurable (by fun_prop)]; exact hVm
  have hμWv : ∫ x, x ^ 2 ∂μW = 1 := by
    dsimp only [μW]; rw [integral_map hW3.aemeasurable (by fun_prop)]; exact hWv
  have hμVv : ∫ x, x ^ 2 ∂μV = 1 := by
    dsimp only [μV]; rw [integral_map hV3.aemeasurable (by fun_prop)]; exact hVv
  have _ : IsProbabilityMeasure (zeroBiasMeasure μW) :=
    isProbabilityMeasure_zeroBiasMeasure hμW2 hμWm (by rw [hμWv]; positivity)
  have _ : IsProbabilityMeasure (zeroBiasMeasure μV) :=
    isProbabilityMeasure_zeroBiasMeasure hμV2 hμVm (by rw [hμVv]; positivity)
  have hμW1 : TauCeti.HasFiniteMoment 1 μW :=
    hasFiniteMoment_one_of_integrable_abs (hμW2.integrable one_le_two).norm
  have hμV1 : TauCeti.HasFiniteMoment 1 μV :=
    hasFiniteMoment_one_of_integrable_abs (hμV2.integrable one_le_two).norm
  have hzbW_abs : Integrable (fun y : ℝ ↦ |y|) (zeroBiasMeasure μW) := by
    simpa using
      integrable_abs_pow_zeroBiasMeasure (m := 1) (integrable_abs_cube_of_memLp_three hμW3)
  have hzbV_abs : Integrable (fun y : ℝ ↦ |y|) (zeroBiasMeasure μV) := by
    simpa using
      integrable_abs_pow_zeroBiasMeasure (m := 1) (integrable_abs_cube_of_memLp_three hμV3)
  have hzbW1 : TauCeti.HasFiniteMoment 1 (zeroBiasMeasure μW) :=
    hasFiniteMoment_one_of_integrable_abs hzbW_abs
  have hzbV1 : TauCeti.HasFiniteMoment 1 (zeroBiasMeasure μV) :=
    hasFiniteMoment_one_of_integrable_abs hzbV_abs
  have hW1 : Integrable (fun ω ↦ |W ω|) P := (hW3.integrable (by norm_num)).norm
  have hV1 : Integrable (fun ω ↦ |V ω|) P := (hV3.integrable (by norm_num)).norm
  have hW_cube : Integrable (fun ω ↦ |W ω| ^ 3) P := integrable_abs_cube_of_memLp_three hW3
  have hV_cube : Integrable (fun ω ↦ |V ω| ^ 3) P := integrable_abs_cube_of_memLp_three hV3
  have hdiff1 : Integrable (fun ω ↦ |W ω - V ω|) P :=
    ((hW3.integrable (by norm_num)).sub (hV3.integrable (by norm_num))).norm
  have hdiff3 : Integrable (fun ω ↦ |W ω ^ 3 - V ω ^ 3|) P :=
    ((integrable_cube_of_memLp_three hW3).sub (integrable_cube_of_memLp_three hV3)).norm
  set err : ℝ := (∫ ω, |W ω - V ω| ∂P) + (1 / 2 : ℝ) * ∫ ω, |W ω ^ 3 - V ω ^ 3| ∂P
  have herr_nn : 0 ≤ err := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))
  change TauCeti.wassersteinEDist 1 μW (zeroBiasMeasure μW) ≤
    TauCeti.wassersteinEDist 1 μV (zeroBiasMeasure μV) + ENNReal.ofReal err
  rw [TauCeti.wassersteinEDist_one_eq_iSup hμW1 hzbW1]
  refine iSup₂_le fun g hg ↦ ?_
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (∫ x, g x ∂μW - ∫ y, g y ∂(zeroBiasMeasure μW)) ≤
        TauCeti.wassersteinEDist 1 μV (zeroBiasMeasure μV) + ENNReal.ofReal (err + 2 * ε) := by
    intro ε hε
    obtain ⟨gε, hgε_smooth, hgε_lip, hgε_dist⟩ := hg.exists_contDiff_lipschitzWith_dist_lt hε
    let g₀ : ℝ → ℝ := fun t ↦ gε t - gε 0
    have hg₀_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₀ := hgε_smooth.sub contDiff_const
    have hg₀_lip : LipschitzWith 1 g₀ := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [g₀, Real.dist_eq] using hgε_lip.dist_le_mul x y
    have hg₀_bound : ∀ t, |g₀ t| ≤ |t| := fun t ↦ by
      have hd := hg₀_lip.dist_le_mul t 0
      simpa [g₀, Real.dist_eq] using hd
    have hg₀_deriv : ∀ t, |deriv g₀ t| ≤ 1 := abs_deriv_le_one_of_lipschitzWith_one hg₀_lip
    have hg₀_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        Integrable (fun x : ℝ ↦ |x|) ρ → Integrable g₀ ρ := fun ρ _ hρ1 ↦
      hρ1.mono' hg₀_smooth.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg₀_bound x)
    have hg_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        Integrable (fun x : ℝ ↦ |x|) ρ → Integrable g ρ := fun ρ _ hρ1 ↦
      (hρ1.add (integrable_const |g 0|)).mono' hg.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          simp only [Real.norm_eq_abs, Pi.add_apply]
          have hd := hg.dist_le_mul x 0
          simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at hd
          linarith [abs_sub_abs_le_abs_sub (g x) (g 0)])
    have happrox_err :
        (∫ x, g x ∂μW - ∫ y, g y ∂(zeroBiasMeasure μW)) ≤
          (∫ x, g₀ x ∂μW - ∫ y, g₀ y ∂(zeroBiasMeasure μW)) + 2 * ε := by
      have hd1 : Integrable (fun x ↦ g x - gε x) μW :=
        Integrable.of_bound ((hg.continuous.sub hgε_smooth.continuous).aestronglyMeasurable) ε
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]; exact (hgε_dist x).le)
      have hd2 : Integrable (fun y ↦ g y - gε y) (zeroBiasMeasure μW) :=
        Integrable.of_bound ((hg.continuous.sub hgε_smooth.continuous).aestronglyMeasurable) ε
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]; exact (hgε_dist y).le)
      have heq1 : ∫ x, g x ∂μW - ∫ x, g₀ x ∂μW = (∫ x, (g x - gε x) ∂μW) + gε 0 := by
        rw [← integral_sub (hg_int μW (hμW2.integrable one_le_two).norm)
          (hg₀_int μW (hμW2.integrable one_le_two).norm)]
        have hfun : (fun x ↦ g x - g₀ x) = fun x ↦ (g x - gε x) + gε 0 := by ext x; dsimp [g₀]; ring
        rw [hfun, integral_add hd1 (integrable_const _), integral_const, probReal_univ, one_smul]
      have heq2 : ∫ y, g y ∂(zeroBiasMeasure μW) - ∫ y, g₀ y ∂(zeroBiasMeasure μW) =
          (∫ y, (g y - gε y) ∂(zeroBiasMeasure μW)) + gε 0 := by
        rw [← integral_sub (hg_int (zeroBiasMeasure μW) hzbW_abs)
          (hg₀_int (zeroBiasMeasure μW) hzbW_abs)]
        have hfun : (fun y ↦ g y - g₀ y) = fun y ↦ (g y - gε y) + gε 0 := by ext y; dsimp [g₀]; ring
        rw [hfun, integral_add hd2 (integrable_const _), integral_const, probReal_univ, one_smul]
      have hb1 : ∫ x, (g x - gε x) ∂μW ≤ ε := by
        calc ∫ x, (g x - gε x) ∂μW ≤ ∫ x, |g x - gε x| ∂μW :=
              integral_mono hd1 hd1.norm fun _ ↦ le_abs_self _
          _ ≤ ∫ _, ε ∂μW := integral_mono hd1.norm (integrable_const ε) fun x ↦ by
              rw [← Real.dist_eq, dist_comm]; exact (hgε_dist x).le
          _ = ε := by simp
      have hb2 : -ε ≤ ∫ y, (g y - gε y) ∂(zeroBiasMeasure μW) := by
        have hd2_neg : Integrable (fun y ↦ gε y - g y) (zeroBiasMeasure μW) :=
          hd2.neg.congr (ae_of_all _ fun _ ↦ by simp)
        have hneg : ∫ y, (gε y - g y) ∂(zeroBiasMeasure μW) ≤ ε := by
          calc ∫ y, (gε y - g y) ∂(zeroBiasMeasure μW) ≤ ∫ y, |gε y - g y| ∂(zeroBiasMeasure μW) :=
                integral_mono hd2_neg hd2_neg.norm fun _ ↦ le_abs_self _
            _ ≤ ∫ _, ε ∂(zeroBiasMeasure μW) :=
                integral_mono hd2_neg.norm (integrable_const ε) fun y ↦ by
                  rw [← Real.dist_eq]; exact (hgε_dist y).le
            _ = ε := by simp
        have hneg_eq : ∫ y, (gε y - g y) ∂(zeroBiasMeasure μW) =
            -(∫ y, (g y - gε y) ∂(zeroBiasMeasure μW)) := by
          rw [← integral_neg]; congr 1; ext y; ring
        linarith
      linarith
    let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g₀ t
    let H : ℝ → ℝ := fun x ↦ g₀ x - x * F x
    have hH_lip : ∀ w u : ℝ, |H w - H u| ≤ |w - u| + (1 / 2 : ℝ) * |w ^ 3 - u ^ 3| :=
      stein_func_cubic_lip hg₀_smooth hg₀_bound hg₀_deriv
    have hH0 : H 0 = 0 := by simp [H, F, g₀]
    have hF_deriv : ∀ x, HasDerivAt F (g₀ x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hg₀_smooth.continuous.intervalIntegrable 0 x)
        (hg₀_smooth.continuous.stronglyMeasurableAtFilter _ _) hg₀_smooth.continuous.continuousAt
    have hF_cont : Continuous F :=
      (contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hF_deriv x).differentiableAt,
        by convert hg₀_smooth.continuous; ext x; exact (hF_deriv x).deriv⟩).continuous
    have hH_cont : Continuous H := hg₀_smooth.continuous.sub (continuous_id.mul hF_cont)
    have hHW_int : Integrable (fun ω ↦ H (W ω)) P := by
      refine (hW1.add (hW_cube.const_mul (1 / 2 : ℝ))).mono'
        (hH_cont.measurable.comp_aemeasurable hW3.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; simpa [hH0] using hH_lip (W ω) 0
    have hHV_int : Integrable (fun ω ↦ H (V ω)) P := by
      refine (hV1.add (hV_cube.const_mul (1 / 2 : ℝ))).mono'
        (hH_cont.measurable.comp_aemeasurable hV3.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; simpa [hH0] using hH_lip (V ω) 0
    have hSteinW : ∫ x, g₀ x ∂μW - ∫ y, g₀ y ∂(zeroBiasMeasure μW) = ∫ ω, H (W ω) ∂P := by
      rw [← integral_mul_primitive_eq_zeroBias hμW3 hμWm hμWv hg₀_smooth hg₀_bound]
      have hmulW : Integrable (fun x ↦ x * F x) μW := by
        refine ((hμW3.integrable_norm_rpow (by simp) (by simp)).const_mul (1 / 2 : ℝ)).mono'
          (continuous_id.mul hF_cont).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        calc |x| * |F x| ≤ |x| * (x ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left
                (abs_primitive_le_half_sq hg₀_smooth.continuous hg₀_bound x) (abs_nonneg x)
          _ = (1 / 2 : ℝ) * |x| ^ (3 : ℝ) := by
              rw [← sq_abs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [← integral_sub (hg₀_int μW (hμW2.integrable one_le_two).norm) hmulW]
      dsimp only [μW]; rw [integral_map hW3.aemeasurable hH_cont.aestronglyMeasurable]
    have hSteinV : ∫ x, g₀ x ∂μV - ∫ y, g₀ y ∂(zeroBiasMeasure μV) = ∫ ω, H (V ω) ∂P := by
      rw [← integral_mul_primitive_eq_zeroBias hμV3 hμVm hμVv hg₀_smooth hg₀_bound]
      have hmulV : Integrable (fun x ↦ x * F x) μV := by
        refine ((hμV3.integrable_norm_rpow (by simp) (by simp)).const_mul (1 / 2 : ℝ)).mono'
          (continuous_id.mul hF_cont).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        calc |x| * |F x| ≤ |x| * (x ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left
                (abs_primitive_le_half_sq hg₀_smooth.continuous hg₀_bound x) (abs_nonneg x)
          _ = (1 / 2 : ℝ) * |x| ^ (3 : ℝ) := by
              rw [← sq_abs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [← integral_sub (hg₀_int μV (hμV2.integrable one_le_two).norm) hmulV]
      dsimp only [μV]; rw [integral_map hV3.aemeasurable hH_cont.aestronglyMeasurable]
    have hdiff_bound : ∫ ω, |H (W ω) - H (V ω)| ∂P ≤ err := by
      calc ∫ ω, |H (W ω) - H (V ω)| ∂P
          ≤ ∫ ω, (|W ω - V ω| + (1 / 2 : ℝ) * |W ω ^ 3 - V ω ^ 3|) ∂P :=
            integral_mono (hHW_int.sub hHV_int).norm (hdiff1.add (hdiff3.const_mul _)) fun ω ↦
              hH_lip (W ω) (V ω)
        _ = err := by
            rw [integral_add hdiff1 (hdiff3.const_mul _), integral_const_mul]
    have hV_kr : ENNReal.ofReal |∫ x, g₀ x ∂μV - ∫ y, g₀ y ∂(zeroBiasMeasure μV)| ≤
        TauCeti.wassersteinEDist 1 μV (zeroBiasMeasure μV) := by
      rcases le_total 0 (∫ x, g₀ x ∂μV - ∫ y, g₀ y ∂(zeroBiasMeasure μV)) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg₀_lip
          (hg₀_int μV (hμV2.integrable one_le_two).norm) (hg₀_int (zeroBiasMeasure μV) hzbV_abs)
      · rw [abs_of_nonpos hneg]
        have heq : -(∫ x, g₀ x ∂μV - ∫ y, g₀ y ∂(zeroBiasMeasure μV)) =
            ∫ x, (-g₀ x) ∂μV - ∫ y, (-g₀ y) ∂(zeroBiasMeasure μV) := by
          rw [integral_neg, integral_neg]; ring
        rw [heq]
        exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg₀_lip.neg
          (hg₀_int μV (hμV2.integrable one_le_two).norm).neg
          (hg₀_int (zeroBiasMeasure μV) hzbV_abs).neg
    have hmain_real : ∫ x, g x ∂μW - ∫ y, g y ∂(zeroBiasMeasure μW) ≤
        |∫ x, g₀ x ∂μV - ∫ y, g₀ y ∂(zeroBiasMeasure μV)| + (err + 2 * ε) := by
      have h1 : ∫ ω, H (W ω) ∂P - ∫ ω, H (V ω) ∂P ≤ ∫ ω, |H (W ω) - H (V ω)| ∂P := by
        rw [← integral_sub hHW_int hHV_int]
        exact integral_mono (hHW_int.sub hHV_int) (hHW_int.sub hHV_int).norm fun _ ↦ le_abs_self _
      linarith [le_abs_self (∫ x, g₀ x ∂μV - ∫ y, g₀ y ∂(zeroBiasMeasure μV))]
    calc ENNReal.ofReal (∫ x, g x ∂μW - ∫ y, g y ∂(zeroBiasMeasure μW))
        ≤ ENNReal.ofReal (|∫ x, g₀ x ∂μV - ∫ y, g₀ y ∂(zeroBiasMeasure μV)| + (err + 2 * ε)) :=
          ENNReal.ofReal_le_ofReal hmain_real
      _ = ENNReal.ofReal |∫ x, g₀ x ∂μV - ∫ y, g₀ y ∂(zeroBiasMeasure μV)| +
            ENNReal.ofReal (err + 2 * ε) :=
          ENNReal.ofReal_add (abs_nonneg _) (by positivity)
      _ ≤ TauCeti.wassersteinEDist 1 μV (zeroBiasMeasure μV) + ENNReal.ofReal (err + 2 * ε) := by
          gcongr
  have htend : Tendsto
      (fun ε : ℝ ↦
        TauCeti.wassersteinEDist 1 μV (zeroBiasMeasure μV) + ENNReal.ofReal (err + 2 * ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (TauCeti.wassersteinEDist 1 μV (zeroBiasMeasure μV) + ENNReal.ofReal err)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ err + 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 err) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by
          simpa using
            tendsto_const_nhds.add (tendsto_const_nhds.mul (continuous_id.tendsto (0 : ℝ))))
    exact tendsto_const_nhds.add (ENNReal.tendsto_ofReal h1)
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)

end SteinCubicPerturbation

section IndependentLinearComb

private lemma memLp_two_piConv {ι : Type*} [Finite ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i)) :
    MemLp id 2 (Measure.piConv μ) := by
  cases nonempty_fintype ι
  rw [Measure.piConv_def, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (memLp_finsetSum' Finset.univ fun i _ ↦
    (h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)).congr_norm
    (by fun_prop) (ae_of_all _ fun x ↦ by simp)

private lemma integral_id_piConv_eq_zero {ι : Type*} [Finite ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i))
    (hm : ∀ i, ∫ x, x ∂μ i = 0) : ∫ s, s ∂Measure.piConv μ = 0 := by
  cases nonempty_fintype ι
  have hcoord : ∀ i, Integrable (fun x : ι → ℝ ↦ x i) (Measure.pi μ) := fun i ↦
    ((h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)).integrable one_le_two
  rw [Measure.piConv_def, integral_map (by fun_prop) (by fun_prop),
    integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; have hi := hm i
  rwa [← (MeasureTheory.measurePreserving_eval μ i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)] at hi

private lemma integral_sq_piConv {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i))
    (hm : ∀ i, ∫ x, x ∂μ i = 0) : ∫ s, s ^ 2 ∂Measure.piConv μ = ∑ i, ∫ x, x ^ 2 ∂μ i := by
  have hvarS : variance id (Measure.piConv μ) = ∫ s, s ^ 2 ∂Measure.piConv μ := by
    rw [variance_eq_sub (memLp_two_piConv h2)]; simp [integral_id_piConv_eq_zero h2 hm]
  rw [← hvarS, Measure.piConv_def, variance_id_map (by fun_prop)]
  have hindep := iIndepFun_pi (μ := μ) (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hcoord : ∀ i, MemLp (fun x : ι → ℝ ↦ x i) 2 (Measure.pi μ) := fun i ↦
    (h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)
  have heq : (fun x : ι → ℝ ↦ ∑ i, x i) = ∑ i : ι, (fun x : ι → ℝ ↦ x i) := by ext x; simp
  rw [heq, IndepFun.variance_sum (fun i _ ↦ hcoord i) (fun i _ j _ hij ↦ hindep.indepFun hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvari : variance id (μ i) = ∫ x, x ^ 2 ∂μ i := by rw [variance_eq_sub (h2 i)]; simp [hm i]
  rw [← hvari, ← (MeasureTheory.measurePreserving_eval μ i).map_eq,
    variance_id_map (measurable_pi_apply i).aemeasurable]

private lemma wassersteinEDist_one_map_const_mul {c : ℝ} (hc : c ≠ 0) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 (μ.map (fun x ↦ c * x)) (ν.map (fun x ↦ c * x)) =
      ENNReal.ofReal |c| * TauCeti.wassersteinEDist 1 μ ν := by
  have hlip : ∀ a : ℝ, LipschitzWith (Real.toNNReal |a|) (fun x : ℝ ↦ a * x) := fun a ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_toNNReal _ (abs_nonneg a)]
  have h1 := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist (by fun_prop) (hlip c)
    μ ν
  have h2 := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist (by fun_prop) (hlip c⁻¹)
    (μ.map (fun x ↦ c * x)) (ν.map (fun x ↦ c * x))
  have hinv_map : ∀ ρ : Measure ℝ, (ρ.map (fun x ↦ c * x)).map (fun y ↦ c⁻¹ * y) = ρ := fun ρ ↦ by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (fun y ↦ c⁻¹ * y) ∘ (fun x ↦ c * x) = id from funext fun x ↦ by
        simp [Function.comp_apply, inv_mul_cancel_left₀ hc], Measure.map_id]
  rw [hinv_map μ, hinv_map ν, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (abs_nonneg c⁻¹), abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc)] at h2
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (abs_nonneg c)] at h1
  refine le_antisymm h1 ?_
  calc ENNReal.ofReal |c| * TauCeti.wassersteinEDist 1 μ ν
      ≤ ENNReal.ofReal |c| * ((ENNReal.ofReal |c|)⁻¹ *
          TauCeti.wassersteinEDist 1 (μ.map (fun x ↦ c * x)) (ν.map (fun x ↦ c * x))) := by gcongr
    _ = TauCeti.wassersteinEDist 1 (μ.map (fun x ↦ c * x)) (ν.map (fun x ↦ c * x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
          ENNReal.ofReal_ne_top, one_mul]

/-- **Zero-Bias `W₁` Bound for Normalized Independent Linear Combinations (`arXiv:1911.06444v1`,
Lemma 2.2)**: for mutually independent centered unit-variance random variables `ξ_i ∈ L³(P)` and
coefficients `c_i` with `∑ i, c_i^2 = 1`,
`W₁(ℒ(∑ c_i ξ_i), ℒ((∑ c_i ξ_i)*)) ≤ ∑ |c_i|^3 W₁(ℒ(ξ_i), ℒ(ξ_i*))`. -/
theorem wassersteinEDist_one_linear_comb_zeroBiasMeasure_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P) (h3 : ∀ i, MemLp (ξ i) 3 P)
    (hm : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hv : ∀ i, ∫ ω, ξ i ω ^ 2 ∂P = 1)
    {c : ι → ℝ} (hc : ∑ i, c i ^ 2 = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, c i * ξ i ω))
        (zeroBiasMeasure (P.map (fun ω ↦ ∑ i, c i * ξ i ω))) ≤
      ∑ i : ι, ENNReal.ofReal (|c i| ^ 3) *
        TauCeti.wassersteinEDist 1 (P.map (ξ i)) (zeroBiasMeasure (P.map (ξ i))) := by
  let μ : ι → Measure ℝ := fun i ↦ P.map (fun ω ↦ c i * ξ i ω)
  have hmeas : ∀ i, AEMeasurable (fun ω ↦ c i * ξ i ω) P := fun i ↦
    (h3 i).aemeasurable.const_mul (c i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by dsimp only [μ]; rw [Measure.map_apply_of_aemeasurable (hmeas i) MeasurableSet.univ]; simp⟩
  have hindep_c : iIndepFun (fun i ω ↦ c i * ξ i ω) P :=
    hindep.comp (fun i x ↦ c i * x) fun i ↦ measurable_const_mul (c i)
  have hpi : P.map (fun ω i ↦ c i * ξ i ω) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hindep_c
  have hsum_law : P.map (fun ω ↦ ∑ i, c i * ξ i ω) = Measure.piConv μ := by
    rw [Measure.piConv_def, ← hpi,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (aemeasurable_pi_iff.mpr hmeas)]; rfl
  have hμ2 : ∀ i, MemLp id 2 (μ i) := fun i ↦ by
    dsimp only [μ]
    rw [memLp_map_measure_iff aestronglyMeasurable_id (hmeas i)]
    exact ((h3 i).mono_exponent (by norm_num)).const_mul (c i)
  have hμm : ∀ i, ∫ x, x ∂μ i = 0 := fun i ↦ by
    dsimp only [μ]; rw [integral_map (hmeas i) (by fun_prop), integral_const_mul, hm i,
      mul_zero]
  have hμv : ∀ i, ∫ x, x ^ 2 ∂μ i = c i ^ 2 := fun i ↦ by
    dsimp only [μ]; rw [integral_map (hmeas i) (by fun_prop)]
    simp_rw [mul_pow]; rw [integral_const_mul, hv i, mul_one]
  have hSvar : ∫ s, s ^ 2 ∂Measure.piConv μ = 1 := by
    rw [integral_sq_piConv hμ2 hμm]; simp_rw [hμv]; exact hc
  let a : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (c i ^ 2)
  let η : ι → Measure ℝ := fun i ↦ Measure.piConv (fun j : {j : ι // j ≠ i} ↦ μ j)
  have hsum_a : ∑ i : ι, a i = 1 := by
    dsimp only [a]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg (c i), hc, ENNReal.ofReal_one]
  have hdecomp_S : Measure.piConv μ = ∑ i : ι, a i • (μ i ∗ η i) := by
    have hsplit : ∀ i : ι, μ i ∗ η i = Measure.piConv μ := fun i ↦
      (Measure.piConv_eq_conv_compl μ i).symm
    simp_rw [hsplit]; ext s _
    simp only [sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_mul, hsum_a, one_mul]
  have hdecomp_zb : zeroBiasMeasure (Measure.piConv μ) =
      ∑ i : ι, a i • (zeroBiasMeasure (μ i) ∗ η i) := by
    have hv_pos : 0 < ∑ i, ∫ x, x ^ 2 ∂μ i := by simp_rw [hμv]; rw [hc]; positivity
    rw [zeroBiasMeasure_piConv μ hμ2 hμm hv_pos]
    simp_rw [hμv, hc, div_one]; rfl
  rw [hsum_law]
  nth_rw 1 [hdecomp_S]; rw [hdecomp_zb]
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (X := ℝ) (p := 1) (a := a)
    measurable_edist one_ne_zero ENNReal.one_ne_top Finset.univ (fun i _ ↦ ENNReal.ofReal_ne_top)
    (fun i ↦ μ i ∗ η i) (fun i ↦ zeroBiasMeasure (μ i) ∗ η i)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hmix
  refine hmix.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hconv : a i * TauCeti.wassersteinEDist 1 (μ i ∗ η i) (zeroBiasMeasure (μ i) ∗ η i) ≤
      a i * TauCeti.wassersteinEDist 1 (μ i) (zeroBiasMeasure (μ i)) :=
    mul_le_mul_right
      (TauCeti.wassersteinEDist_conv_right_le (G := ℝ) (p := 1) measurable_edist
        (μ i) (zeroBiasMeasure (μ i)) (η i)) (a i)
  refine hconv.trans_eq ?_
  by_cases hci : c i = 0
  · simp [a, hci]
  · have _ : IsProbabilityMeasure (P.map (ξ i)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (h3 i).aemeasurable MeasurableSet.univ]; simp⟩
    have hξ2 : MemLp id 2 (P.map (ξ i)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id (h3 i).aemeasurable).mpr
        ((h3 i).mono_exponent (by norm_num))
    have hξm : ∫ x, x ∂(P.map (ξ i)) = 0 := by
      rw [integral_map (h3 i).aemeasurable (by fun_prop)]; exact hm i
    have hξv : 0 < ∫ x, x ^ 2 ∂(P.map (ξ i)) := by
      rw [integral_map (h3 i).aemeasurable (by fun_prop), hv i]; positivity
    have _ : IsProbabilityMeasure (zeroBiasMeasure (P.map (ξ i))) :=
      isProbabilityMeasure_zeroBiasMeasure hξ2 hξm hξv
    have hμi_eq : μ i = (P.map (ξ i)).map (fun x ↦ c i * x) := by
      dsimp only [μ]
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (h3 i).aemeasurable]; rfl
    rw [hμi_eq, zeroBiasMeasure_map_const_mul (P.map (ξ i)) hci,
      wassersteinEDist_one_map_const_mul hci]
    dsimp only [a]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg (c i))]
    congr 2; rw [← sq_abs]; ring

end IndependentLinearComb

section WassersteinCDFBridge

/-- **Integrability of CDF Difference from `W₁` Bound**: if `W₁(μ, ν) ≤ ENNReal.ofReal B` for
Borel probability measures `μ, ν` on `ℝ`, then `t ↦ |cdf μ t - cdf ν t|` is Lebesgue integrable. -/
theorem integrable_abs_cdf_sub_of_wassersteinEDist_one_le
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal B) :
    Integrable (fun t ↦ |cdf μ t - cdf ν t|) volume := by
  have haesm : AEStronglyMeasurable (fun t ↦ |cdf μ t - cdf ν t|) volume :=
    (continuous_abs.measurable.comp
      ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable)).aestronglyMeasurable
  have hfin : (∫⁻ t, ‖|cdf μ t - cdf ν t|‖ₑ) < ⊤ := by
    have heq : (∫⁻ t, ‖|cdf μ t - cdf ν t|‖ₑ) = TauCeti.wassersteinEDist 1 μ ν := by
      rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
      congr 1; ext t; simp [Real.eNorm_eq_ofReal_abs]
    rw [heq]
    exact lt_of_le_of_lt hW ENNReal.ofReal_lt_top
  exact ⟨haesm, hfin⟩

/-- **`L¹` CDF Bound from `W₁` Bound (`arXiv:1911.06444v1`, Equation (3.1))**: if `0 ≤ B`
and `W₁(μ, ν) ≤ ENNReal.ofReal B` for Borel probability measures `μ, ν` on `ℝ`, then
`∫ t, |cdf μ t - cdf ν t| ≤ B`. -/
theorem integral_abs_cdf_sub_le_of_wassersteinEDist_one_le
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B) (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal B) :
    ∫ t, |cdf μ t - cdf ν t| ≤ B := by
  have hint := integrable_abs_cdf_sub_of_wassersteinEDist_one_le hW
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
  calc ∫⁻ t, ENNReal.ofReal |cdf μ t - cdf ν t|
      = ∫⁻ t, ‖cdf μ t - cdf ν t‖ₑ := by
        congr 1; ext t; exact (Real.eNorm_eq_ofReal_abs _).symm
    _ = TauCeti.wassersteinEDist 1 μ ν :=
        (TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν).symm
    _ ≤ ENNReal.ofReal B := hW

end WassersteinCDFBridge

section GeometricRecurrence

/-- **Geometric Recurrence Decay (`arXiv:1911.06444v1`, Section 3)**: if `0 ≤ d_n` satisfies
`d_{n+1} ≤ ρ d_n + C₀ α^n` for all `n ≥ N₀` with `0 ≤ ρ, α < 1` and `0 ≤ C₀`, then there exist
`C > 0` and `γ ∈ (0, 1)` such that `d_n ≤ C γ^n` for all `n : ℕ`. -/
theorem geometric_recurrence_bound {d : ℕ → ℝ} (hd_nonneg : ∀ n, 0 ≤ d n)
    {N₀ : ℕ} {ρ α C₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hC₀ : 0 ≤ C₀)
    (hstep : ∀ n ≥ N₀, d (n + 1) ≤ ρ * d n + C₀ * α ^ n) :
    ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ n, d n ≤ C * γ ^ n := by
  let γ : ℝ := max ((max ρ α + 1) / 2) (1 / 2)
  have hγ_half : (1 / 2 : ℝ) ≤ γ := le_max_right _ _
  have hγ_pos : 0 < γ := by linarith
  have hγ_lt_one : γ < 1 := by
    have hmax1 : max ρ α < 1 := max_lt hρ1 hα1
    exact max_lt (by linarith) (by norm_num)
  have hρ_lt_γ : ρ < γ := by
    calc ρ ≤ max ρ α := le_max_left ρ α
      _ < (max ρ α + 1) / 2 := by linarith [max_lt hρ1 hα1]
      _ ≤ γ := le_max_left _ _
  have hα_le_γ : α ≤ γ := by
    calc α ≤ max ρ α := le_max_right ρ α
      _ ≤ (max ρ α + 1) / 2 := by linarith [max_lt hρ1 hα1]
      _ ≤ γ := le_max_left _ _
  have hγ_sub_pos : 0 < γ - ρ := sub_pos.mpr hρ_lt_γ
  let K : ℝ := max (d N₀ / γ ^ N₀) (C₀ / (γ * (γ - ρ))) + 1
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ d N₀ / γ ^ N₀ := div_nonneg (hd_nonneg N₀) (pow_nonneg hγ_pos.le N₀)
    linarith [le_max_left (d N₀ / γ ^ N₀) (C₀ / (γ * (γ - ρ)))]
  have htail : ∀ m : ℕ, d (N₀ + m) ≤ K * γ ^ (N₀ + m) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero]
      have h1 : d N₀ / γ ^ N₀ ≤ K := by
        linarith [le_max_left (d N₀ / γ ^ N₀) (C₀ / (γ * (γ - ρ)))]
      exact (div_le_iff₀ (pow_pos hγ_pos N₀)).mp h1
    | succ m ih =>
      have h2 : C₀ / (γ * (γ - ρ)) ≤ K := by
        linarith [le_max_right (d N₀ / γ ^ N₀) (C₀ / (γ * (γ - ρ)))]
      have hC₀_le : C₀ ≤ K * (γ * (γ - ρ)) :=
        (div_le_iff₀ (mul_pos hγ_pos hγ_sub_pos)).mp h2
      have hα_pow : α ^ (N₀ + m) ≤ γ ^ (N₀ + m) := pow_le_pow_left₀ hα0 hα_le_γ _
      calc d (N₀ + (m + 1)) = d ((N₀ + m) + 1) := by ring_nf
        _ ≤ ρ * d (N₀ + m) + C₀ * α ^ (N₀ + m) := hstep (N₀ + m) (Nat.le_add_right N₀ m)
        _ ≤ ρ * (K * γ ^ (N₀ + m)) + C₀ * γ ^ (N₀ + m) := by gcongr
        _ = (ρ * K + C₀) * γ ^ (N₀ + m) := by ring
        _ ≤ (ρ * K + K * (γ * (γ - ρ))) * γ ^ (N₀ + m) := by gcongr
        _ ≤ (K * γ) * γ ^ (N₀ + m) := by
            have hγ_le_one : γ ≤ 1 := hγ_lt_one.le
            have hquad : ρ * K + K * (γ * (γ - ρ)) ≤ K * γ := by
              nlinarith [mul_nonneg hK_pos.le hρ0]
            exact mul_le_mul_of_nonneg_right hquad (pow_nonneg hγ_pos.le _)
        _ = K * γ ^ (N₀ + (m + 1)) := by
            rw [show N₀ + (m + 1) = (N₀ + m) + 1 by ring, pow_succ']; exact mul_assoc K γ _
  let s : Finset ℕ := Finset.range (N₀ + 1)
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
  let C : ℝ := max K (s.sup' hs_ne fun n ↦ d n / γ ^ n) + 1
  refine ⟨C, by linarith [le_max_left K (s.sup' hs_ne fun n ↦ d n / γ ^ n)],
    γ, ⟨hγ_pos, hγ_lt_one⟩, fun n ↦ ?_⟩
  rcases le_or_gt N₀ n with hge | hlt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hKC : K ≤ C := by linarith [le_max_left K (s.sup' hs_ne fun n ↦ d n / γ ^ n)]
    exact (htail m).trans (mul_le_mul_of_nonneg_right hKC (pow_nonneg hγ_pos.le _))
  · have hmem : n ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt)
    have hle : d n / γ ^ n ≤ C := by
      calc d n / γ ^ n ≤ s.sup' hs_ne (fun j ↦ d j / γ ^ j) :=
            Finset.le_sup' (fun j ↦ d j / γ ^ j) hmem
        _ ≤ max K (s.sup' hs_ne fun j ↦ d j / γ ^ j) := le_max_right _ _
        _ ≤ C := by linarith
    exact (div_le_iff₀ (pow_pos hγ_pos n)).mp hle

end GeometricRecurrence

section LimitVectorNorms

private lemma tendsto_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Positivity of `λ_{aLim}^2` when `a` has a linear limit `aLim` with at least two nonzero
coordinates (`arXiv:1911.06444v1`, Section 1). -/
theorem lambdaSq_pos_of_hasLinearLimit {k : ℕ} {a : ℕ → Fin k → ℝ} {aLim : Fin k → ℝ}
    (h : HasLinearLimit a aLim) : 0 < lambdaSq aLim := by
  obtain ⟨_, i, _, _, hi, _⟩ := hasLinearLimit_iff.mp h
  rw [lambdaSq_def]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun m _ ↦ sq_nonneg (aLim m)) (Finset.mem_univ i))

/-- Strict contraction `φ_{aLim} < 1` when `aLim` has at least two nonzero coordinates
(`arXiv:1911.06444v1`, Section 1). -/
theorem phiCoeff_lt_one_of_hasLinearLimit {k : ℕ} {a : ℕ → Fin k → ℝ} {aLim : Fin k → ℝ}
    (h : HasLinearLimit a aLim) : phiCoeff aLim < 1 := by
  obtain ⟨_, i, j, hij, hi, hj⟩ := hasLinearLimit_iff.mp h
  have hsq_pos : 0 < lambdaSq aLim := lambdaSq_pos_of_hasLinearLimit h
  let L : ℝ := lambda aLim
  have hL_pos : 0 < L := by dsimp only [L]; rw [lambda_def]; exact sqrt_pos.mpr hsq_pos
  have hL_sq : L ^ 2 = ∑ m : Fin k, aLim m ^ 2 := by
    dsimp only [L]; rw [lambda_sq, lambdaSq_def]
  have h_le_L : ∀ m : Fin k, |aLim m| ≤ L := fun m ↦ by
    have h1 : |aLim m| ^ 2 ≤ L ^ 2 := by
      rw [sq_abs, hL_sq]
      exact Finset.single_le_sum (fun r _ ↦ sq_nonneg (aLim r)) (Finset.mem_univ m)
    nlinarith [abs_nonneg (aLim m), hL_pos]
  have hi_lt_L : |aLim i| < L := by
    have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_ij : aLim i ^ 2 + aLim j ^ 2 ≤ L ^ 2 := by
      rw [hL_sq]
      simpa [Finset.sum_pair hij] using
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ sq_nonneg (aLim r)
    have h1 : |aLim i| ^ 2 < L ^ 2 := by
      rw [sq_abs]; linarith [sq_pos_of_ne_zero hj]
    nlinarith [abs_nonneg (aLim i), hL_pos]
  have hcube_lt : ∑ m : Fin k, |aLim m| ^ 3 < L ^ 3 := by
    calc ∑ m : Fin k, |aLim m| ^ 3
        < ∑ m : Fin k, L * aLim m ^ 2 := by
          refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · calc |aLim m| ^ 3 = |aLim m| * aLim m ^ 2 := by rw [← sq_abs]; ring
              _ ≤ L * aLim m ^ 2 := mul_le_mul_of_nonneg_right (h_le_L m) (sq_nonneg _)
          · calc |aLim i| ^ 3 = |aLim i| * aLim i ^ 2 := by rw [← sq_abs]; ring
              _ < L * aLim i ^ 2 := mul_lt_mul_of_pos_right hi_lt_L (sq_pos_of_ne_zero hi)
      _ = L * ∑ m : Fin k, aLim m ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = L ^ 3 := by rw [← hL_sq]; ring
  rw [phiCoeff_def, ← Finset.sum_div, div_lt_one (pow_pos hL_pos 3)]
  exact hcube_lt

/-- Convergence `φ_{a_n} → φ_{aLim}` as `n → ∞` under `HasLinearLimit a aLim`
(`arXiv:1911.06444v1`, Section 1). -/
theorem tendsto_phiCoeff_of_hasLinearLimit {k : ℕ} {a : ℕ → Fin k → ℝ} {aLim : Fin k → ℝ}
    (h : HasLinearLimit a aLim) : Tendsto (fun n ↦ phiCoeff (a n)) atTop (𝓝 (phiCoeff aLim)) := by
  have hcoord : ∀ i : Fin k, Tendsto (fun n ↦ a n i) atTop (𝓝 (aLim i)) :=
    (hasLinearLimit_iff.mp h).1
  have hsq_tendsto : Tendsto (fun n ↦ lambdaSq (a n)) atTop (𝓝 (lambdaSq aLim)) := by
    simp_rw [lambdaSq_def]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ (hcoord i).pow 2
  have hlam_tendsto : Tendsto (fun n ↦ lambda (a n)) atTop (𝓝 (lambda aLim)) := by
    simp_rw [lambda_def]
    exact (continuous_sqrt.tendsto _).comp hsq_tendsto
  have hlam_ne : lambda aLim ^ 3 ≠ 0 := by
    have hpos : 0 < lambda aLim := by
      rw [lambda_def]; exact sqrt_pos.mpr (lambdaSq_pos_of_hasLinearLimit h)
    exact (pow_pos hpos 3).ne'
  simp_rw [phiCoeff_def]
  exact tendsto_finsetSum Finset.univ fun i _ ↦
    (((continuous_abs.tendsto _).comp (hcoord i)).pow 3).div (hlam_tendsto.pow 3) hlam_ne

end LimitVectorNorms

end Papers.arxiv_1911_06444
