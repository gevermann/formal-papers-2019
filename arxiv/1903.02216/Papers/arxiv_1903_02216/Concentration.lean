module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, Nguyen Ngoc Tu, "Error bounds
   in normal approximation for the squared-length of total spin in the mean field classical
   $N$-vector models", arXiv:1903.02216, https://arxiv.org/abs/1903.02216, DOI:
   https://doi.org/10.1214/19-ECP218. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.RatioDerivative
public import Papers.arxiv_1903_02216.SpinModel
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix Estimates and Two-Site Perturbation Bounds

This module formalizes the technical lemmas in Appendix A and the two-site cavity perturbation
estimates in Section 2 of Lê Văn Thành and Nguyen Ngoc Tu (`arXiv:1903.02216`):

* **Lemma A.2**: sharp derivative bounds for $f(x) = I_{N/2}(x)/I_{N/2-1}(x)$,
  $(x f(x))''$, and $(f(x)/x)'$ for $x > 0$ and $N \ge 2$, together with global Lipschitz bounds on
  $[0, \infty)$.
* **Lemma A.3**: exact formula
  $\tilde{V}_i = \|\sigma^{(1,2)}\|^2 \bigl(1 - (N - 1) f(b_{12}) / b_{12}\bigr)$ for the
  two-site conditional von Mises–Fisher second moment, plus the $O(n^{-1})$ decoupling estimate
  between the Gibbs conditional law of $(\sigma_i, \sigma_j)$ given $\sigma^{(i,j)}$ and the
  factorized law $\mathrm{vMF}_N(\frac{\beta}{n}\sigma^{(i,j)})^{\otimes 2}$.
* **Lemma A.1**: mean-square concentration of the empirical magnetization
  $\mathbb{E}_{P_{n,\beta}}[(\beta \|S_n\| / n - b)^2] \le C / n$ in the supercritical regime
  $\beta > N$.

## Source correspondence

* Appendix, Lemma A.2: `besselRatio_deriv_bounds`,
  `abs_deriv_deriv_mul_besselRatio_lt_six`, `besselRatio_div_deriv_bounds`.
* Section 2 & Appendix, Lemma A.3: `twoSiteConditionalSecondMoment`,
  `twoSiteConditionalSecondMoment_eq`, `twoSite_gibbs_exchange_bound`.
* Appendix, Lemma A.1: `expectation_sq_sub_spontaneousMag_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1903_02216

/-! ### Lemma A.2: Derivative Bounds for the Modified Bessel Ratio -/

section BesselDerivatives

/-- **Lemma A.2 (i)**: for $N \ge 2$ and $x > 0$,
$$0 < f'(x) < \frac{1}{N - 1} \le 1.$$ -/
theorem besselRatio_deriv_bounds {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    0 < deriv (besselRatio N) x ∧ deriv (besselRatio N) x < ((N : ℝ) - 1)⁻¹ ∧
      ((N : ℝ) - 1)⁻¹ ≤ 1 := by
  have hν : 0 ≤ besselOrder N := besselOrder_nonneg hN
  have hν2 : -1 / 2 ≤ besselOrder N := by linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hord : 2 * besselOrder N + 1 = (N : ℝ) - 1 := by
    rw [besselOrder_def]
    ring
  refine ⟨Real.deriv_besselIRatio_pos hν2 x, ?_, inv_le_one_of_one_le₀ (by linarith)⟩
  rcases eq_or_lt_of_le hν with hν0 | hν_pos
  · have hN2 : (N : ℝ) = 2 := by
      rw [besselOrder_def] at hν0
      linarith
    have hlt1 : deriv (besselRatio N) x < 1 := Real.deriv_besselIRatio_lt_one hν x
    rw [hN2]
    norm_num
    exact hlt1
  · have h := Real.deriv_besselIRatio_lt_two_mul_add_one_inv hν_pos hx
    rwa [hord] at h

/-- **Lemma A.2 (ii)**: for $N \ge 2$ and $x > 0$,
$$\left|(x f(x))''\right| < 6.$$ -/
theorem abs_deriv_deriv_mul_besselRatio_lt_six {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    |deriv (deriv (fun t : ℝ ↦ t * besselRatio N t)) x| < 6 :=
  Real.abs_deriv_deriv_mul_besselIRatio_lt_six (besselOrder_nonneg hN) hx

/-- **Lemma A.2 (iii)**: for $N \ge 2$ and $x > 0$,
$$-5 \le \frac{-5}{N - 1} < \left(\frac{f(x)}{x}\right)' < 0.$$ -/
theorem besselRatio_div_deriv_bounds {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 < x) :
    (-5 : ℝ) ≤ -5 / ((N : ℝ) - 1) ∧
      -5 / ((N : ℝ) - 1) < deriv (fun t : ℝ ↦ besselRatio N t / t) x ∧
      deriv (fun t : ℝ ↦ besselRatio N t / t) x < 0 := by
  have hν : 0 ≤ besselOrder N := besselOrder_nonneg hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hord : 2 * besselOrder N + 1 = (N : ℝ) - 1 := by
    rw [besselOrder_def]
    ring
  have heq : (fun t : ℝ ↦ besselRatio N t / t) =ᶠ[𝓝 x] Real.besselIRatioDiv (besselOrder N) := by
    filter_upwards [eventually_ne_nhds hx.ne'] with t ht
    exact (Real.besselIRatioDiv_eq_div (besselOrder N) ht).symm
  rw [heq.deriv_eq]
  refine ⟨?_, ?_, Real.deriv_besselIRatioDiv_neg hν hx⟩
  · rw [le_div_iff₀ hN1_pos]
    nlinarith
  · have h := Real.neg_five_div_lt_deriv_besselIRatioDiv hν hx
    rwa [hord] at h

/-- Global $1$-Lipschitz bound $|f(x) - f(y)| \le |x - y|$ for $x, y \ge 0$ and $N \ge 2$. -/
theorem abs_besselRatio_sub_le {N : ℕ} (hN : 2 ≤ N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |besselRatio N x - besselRatio N y| ≤ |x - y| := by
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hdiff : Differentiable ℝ (besselRatio N) := fun t ↦
    (Real.analyticAt_besselIRatio hν1 t).differentiableAt
  have hbound : ∀ t ∈ convexHull ℝ ({x, y} : Set ℝ), ‖deriv (besselRatio N) t‖ ≤ 1 := by
    intro t ht
    have ht_nn : 0 ≤ t := by
      rw [convexHull_pair] at ht
      rcases ht with ⟨a, b, ha, hb, _, rfl⟩
      positivity
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
    · have h0 : deriv (besselRatio N) 0 = (2 * (besselOrder N + 1))⁻¹ := by
        have h1 := (Real.hasDerivAt_besselIRatio_zero hν1).deriv
        change deriv (Real.besselIRatio (besselOrder N)) 0 = _
        rw [h1]
      have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hord : 2 * (besselOrder N + 1) = (N : ℝ) := by
        rw [besselOrder_def]
        ring
      rw [h0, hord, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith)
    · obtain ⟨hpos, hlt, hle1⟩ := besselRatio_deriv_bounds hN ht_pos
      rw [abs_of_pos hpos]
      exact hlt.le.trans hle1
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff t) hbound
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))

/-- Global $5$-Lipschitz bound
$|\mathrm{besselIRatioDiv}(\nu_N, x) - \mathrm{besselIRatioDiv}(\nu_N, y)| \le 5 |x - y|$ for
$x, y \ge 0$ and $N \ge 2$. -/
theorem abs_besselIRatioDiv_sub_le {N : ℕ} (hN : 2 ≤ N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.besselIRatioDiv (besselOrder N) x - Real.besselIRatioDiv (besselOrder N) y| ≤
      5 * |x - y| := by
  have hν : 0 ≤ besselOrder N := besselOrder_nonneg hN
  have hν1 : -1 < besselOrder N := by linarith
  have hdiff : Differentiable ℝ (Real.besselIRatioDiv (besselOrder N)) := fun t ↦
    (Real.analyticAt_besselIRatioDiv hν1 t).differentiableAt
  have hbound : ∀ t ∈ convexHull ℝ ({x, y} : Set ℝ),
      ‖deriv (Real.besselIRatioDiv (besselOrder N)) t‖ ≤ 5 := by
    intro t ht
    have ht_nn : 0 ≤ t := by
      rw [convexHull_pair] at ht
      rcases ht with ⟨a, b, ha, hb, _, rfl⟩
      positivity
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
    · rw [Real.deriv_besselIRatioDiv_zero hν1, abs_zero]
      norm_num
    · have hneg := Real.deriv_besselIRatioDiv_neg hν ht_pos
      have hgt := Real.neg_five_div_lt_deriv_besselIRatioDiv hν ht_pos
      have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hord : 2 * besselOrder N + 1 = (N : ℝ) - 1 := by
        rw [besselOrder_def]
        ring
      rw [hord] at hgt
      have hge5 : (-5 : ℝ) ≤ -5 / ((N : ℝ) - 1) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      rw [abs_of_neg hneg]
      linarith
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff t) hbound
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))

end BesselDerivatives

/-! ### Lemma A.3 & Two-Site Conditional $\mathrm{vMF}$ Perturbation -/

section TwoSitePerturbation

/-- Two-site conditional von Mises–Fisher second moment
$\tilde{V}_i(\sigma) = \int_{\mathbb{S}^{N-1}} \langle x, \sigma^{(i,j)}\rangle^2
\, d\mathrm{vMF}_N(\frac{\beta}{n}\sigma^{(i,j)})(x)$. -/
@[expose] def twoSiteConditionalSecondMoment {N n : ℕ} (β : ℝ) (σ : SpinConfig N n)
    (i j : Fin n) : ℝ :=
  ∫ x : SpherePoint N, ⟪(x : VecN N), twoCavitySpin σ i j⟫_ℝ ^ 2
    ∂vmfMeasure N ((β / (n : ℝ)) • twoCavitySpin σ i j)

/-- **Lemma A.3**: for $N \ge 2$, $\beta > 0$, $n \ge 1$, and distinct
$i \ne j$, letting $b_{ij} = \beta \|\sigma^{(i,j)}\| / n$,
$$\tilde{V}_i(\sigma) = \|\sigma^{(i,j)}\|^2 \left(1 - (N - 1)\,
  \mathrm{besselIRatioDiv}\left(\frac{N}{2} - 1,\, b_{ij}\right)\right).$$ -/
theorem twoSiteConditionalSecondMoment_eq {N n : ℕ} (hN : 2 ≤ N) [NeZero n]
    {β : ℝ} (hβ : 0 < β) (σ : SpinConfig N n) (i j : Fin n) :
    twoSiteConditionalSecondMoment β σ i j =
      ‖twoCavitySpin σ i j‖ ^ 2 *
        (1 - ((N : ℝ) - 1) *
          Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖twoCavitySpin σ i j‖)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hc_pos : 0 < β / (n : ℝ) := div_pos hβ hn_pos
  set w := twoCavitySpin σ i j
  set v := (β / (n : ℝ)) • w
  have hv_norm : ‖v‖ = (β / (n : ℝ)) * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hmom := integral_vmfMeasure_inner_self_sq hN v
  have hinner_v : ∀ x : SpherePoint N,
      ⟪(x : VecN N), v⟫_ℝ ^ 2 = (β / (n : ℝ)) ^ 2 * ⟪(x : VecN N), w⟫_ℝ ^ 2 := by
    intro x
    dsimp only [v]
    rw [inner_smul_right]
    ring
  simp_rw [hinner_v] at hmom
  rw [integral_const_mul, hv_norm] at hmom
  unfold twoSiteConditionalSecondMoment
  change ∫ x : SpherePoint N, ⟪(x : VecN N), w⟫_ℝ ^ 2 ∂vmfMeasure N v = _
  have hc_sq_ne : (β / (n : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
  calc ∫ x : SpherePoint N, ⟪(x : VecN N), w⟫_ℝ ^ 2 ∂vmfMeasure N v
      = ((β / (n : ℝ)) ^ 2)⁻¹ *
          ((β / (n : ℝ)) ^ 2 *
            ∫ x : SpherePoint N, ⟪(x : VecN N), w⟫_ℝ ^ 2 ∂vmfMeasure N v) := by
        field_simp [hc_sq_ne]
    _ = ((β / (n : ℝ)) ^ 2)⁻¹ *
          (((β / (n : ℝ)) * ‖w‖) ^ 2 *
            (1 - ((N : ℝ) - 1) *
              Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖w‖))) := by
        rw [hmom]
    _ = ‖w‖ ^ 2 *
          (1 - ((N : ℝ) - 1) *
            Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖w‖)) := by
        field_simp [hc_sq_ne]

private lemma continuous_vmfTwoAvg {N : ℕ} [NeZero N] (c : ℝ)
    {g : SpherePoint N → SpherePoint N → VecN N → ℝ}
    (hg : Continuous fun p : (SpherePoint N × SpherePoint N) × VecN N ↦ g p.1.1 p.1.2 p.2)
    {M : ℝ} (hM : ∀ x y z, |g x y z| ≤ M) :
    Continuous fun z : VecN N ↦
      ∫ x : SpherePoint N, ∫ y : SpherePoint N, g x y z
        ∂vmfMeasure N (c • z) ∂vmfMeasure N (c • z) := by
  have hjoint : Continuous fun q : VecN N × (SpherePoint N × SpherePoint N) ↦
      (Real.exp ⟪(q.2.1 : VecN N), c • q.1⟫_ℝ * Real.exp ⟪(q.2.2 : VecN N), c • q.1⟫_ℝ) *
        g q.2.1 q.2.2 q.1 := by
    have hi1 : Continuous fun q : VecN N × (SpherePoint N × SpherePoint N) ↦
        ⟪(q.2.1 : VecN N), c • q.1⟫_ℝ :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inner
        (Continuous.const_smul continuous_fst c)
    have hi2 : Continuous fun q : VecN N × (SpherePoint N × SpherePoint N) ↦
        ⟪(q.2.2 : VecN N), c • q.1⟫_ℝ :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).inner
        (Continuous.const_smul continuous_fst c)
    exact ((Real.continuous_exp.comp hi1).mul (Real.continuous_exp.comp hi2)).mul
      (hg.comp (continuous_snd.prodMk continuous_fst))
  let μ₂ : Measure (SpherePoint N × SpherePoint N) :=
    (sphereUniformMeasure N).prod (sphereUniformMeasure N)
  have : IsProbabilityMeasure μ₂ := inferInstance
  have heq : (fun z : VecN N ↦
      ∫ x : SpherePoint N, ∫ y : SpherePoint N, g x y z
        ∂vmfMeasure N (c • z) ∂vmfMeasure N (c • z)) = fun z : VecN N ↦
      (∫ xy : SpherePoint N × SpherePoint N,
        (Real.exp ⟪(xy.1 : VecN N), c • z⟫_ℝ * Real.exp ⟪(xy.2 : VecN N), c • z⟫_ℝ) *
          g xy.1 xy.2 z ∂μ₂) /
      (vmfPartition N (c • z)) ^ 2 := by
    funext z
    set v := c • z
    have hinner : ∀ x : SpherePoint N,
        (∫ y : SpherePoint N, g x y z ∂vmfMeasure N v) =
        (∫ y : SpherePoint N, Real.exp ⟪(y : VecN N), v⟫_ℝ * g x y z
          ∂sphereUniformMeasure N) / vmfPartition N v := fun x ↦
      integral_vmfMeasure v _
    simp_rw [hinner, integral_div]
    rw [integral_vmfMeasure v _, div_div, sq]
    congr 1
    have hprod_int : Integrable (fun xy : SpherePoint N × SpherePoint N ↦
        (Real.exp ⟪(xy.1 : VecN N), v⟫_ℝ * Real.exp ⟪(xy.2 : VecN N), v⟫_ℝ) *
          g xy.1 xy.2 z) μ₂ :=
      (hjoint.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hcongr : (fun y : SpherePoint N ↦
        (Real.exp ⟪(x : VecN N), v⟫_ℝ * Real.exp ⟪(y : VecN N), v⟫_ℝ) * g x y z) =
        fun y : SpherePoint N ↦
          Real.exp ⟪(x : VecN N), v⟫_ℝ * (Real.exp ⟪(y : VecN N), v⟫_ℝ * g x y z) := by
      funext y; ring
    rw [hcongr, integral_const_mul]
  rw [heq]
  refine Continuous.div ?_
    (((continuous_vmfPartition N).comp (Continuous.const_smul continuous_id c)).pow 2)
    fun z ↦ pow_ne_zero 2 (vmfPartition_pos N _).ne'
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  set B : ℝ := Real.exp (2 * |c| * (‖z₀‖ + 1)) * M
  refine continuousAt_of_dominated (μ := μ₂) (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
  · filter_upwards with z
    exact (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    refine Eventually.of_forall fun xy ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    have h1 : ⟪(xy.1 : VecN N), c • z⟫_ℝ ≤ |c| * (‖z₀‖ + 1) := by
      calc ⟪(xy.1 : VecN N), c • z⟫_ℝ ≤ ‖(xy.1 : VecN N)‖ * ‖c • z‖ := real_inner_le_norm _ _
        _ = |c| * ‖z‖ := by rw [norm_eq_of_mem_sphere xy.1, one_mul, norm_smul, Real.norm_eq_abs]
        _ ≤ |c| * (‖z₀‖ + 1) := mul_le_mul_of_nonneg_left hz_le (abs_nonneg _)
    have h2 : ⟪(xy.2 : VecN N), c • z⟫_ℝ ≤ |c| * (‖z₀‖ + 1) := by
      calc ⟪(xy.2 : VecN N), c • z⟫_ℝ ≤ ‖(xy.2 : VecN N)‖ * ‖c • z‖ := real_inner_le_norm _ _
        _ = |c| * ‖z‖ := by rw [norm_eq_of_mem_sphere xy.2, one_mul, norm_smul, Real.norm_eq_abs]
        _ ≤ |c| * (‖z₀‖ + 1) := mul_le_mul_of_nonneg_left hz_le (abs_nonneg _)
    have hexp : Real.exp ⟪(xy.1 : VecN N), c • z⟫_ℝ * Real.exp ⟪(xy.2 : VecN N), c • z⟫_ℝ ≤
        Real.exp (2 * |c| * (‖z₀‖ + 1)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    exact mul_le_mul hexp (hM xy.1 xy.2 z) (abs_nonneg _) (Real.exp_pos _).le
  · refine Eventually.of_forall fun xy ↦ ?_
    exact (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- **Two-site Gibbs decoupling bound**:
for $N \ge 2$, $\beta > 0$, $n \ge 2$, distinct sites $i \ne j$, and any continuous test function
$g : \mathbb{S}^{N-1} \times \mathbb{S}^{N-1} \times \mathrm{VecN}\ N \to \mathbb{R}$ bounded by
$|g(x, y, z)| \le M$, replacing the true Gibbs conditional law of $(\sigma_i, \sigma_j)$ given
$\sigma^{(i,j)}$ by two independent draws from $\mathrm{vMF}_N(\frac{\beta}{n}\sigma^{(i,j)})$
incurs an $O(n^{-1})$ error:
$$\left|\int_{\Omega_n} g(\sigma_i, \sigma_j, \sigma^{(i,j)})\,dP_{n,\beta}(\sigma) -
  \int_{\Omega_n} \left(\iint g(x, y, \sigma^{(i,j)})
    \,d\mu_{ij}(\sigma)(x)\,d\mu_{ij}(\sigma)(y)\right) dP_{n,\beta}(\sigma)\right|
  \le \frac{4\beta e^{2\beta} M}{n},$$
where $\mu_{ij}(\sigma) = \mathrm{vMF}_N(\frac{\beta}{n}\sigma^{(i,j)})$. -/
theorem twoSite_gibbs_exchange_bound {N n : ℕ} [NeZero N] (hn : 2 ≤ n)
    {β : ℝ} (hβ : 0 < β)
    {i j : Fin n} (hij : i ≠ j)
    {g : SpherePoint N → SpherePoint N → VecN N → ℝ} (hg : Continuous fun p :
      (SpherePoint N × SpherePoint N) × VecN N ↦ g p.1.1 p.1.2 p.2)
    {M : ℝ} (hM : ∀ x y z, |g x y z| ≤ M) :
    |∫ σ : SpinConfig N n, g (σ i) (σ j) (twoCavitySpin σ i j) ∂gibbsMeasure N n β -
      ∫ σ : SpinConfig N n,
        (∫ x : SpherePoint N, ∫ y : SpherePoint N, g x y (twoCavitySpin σ i j)
          ∂vmfMeasure N ((β / (n : ℝ)) • twoCavitySpin σ i j)
          ∂vmfMeasure N ((β / (n : ℝ)) • twoCavitySpin σ i j))
        ∂gibbsMeasure N n β| ≤
      4 * β * Real.exp (2 * β) * M / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let u₀ : SpherePoint N := ⟨EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM u₀ u₀ 0)
  -- Split `Fin n` at `i`, then at `j' : {k // k ≠ i}` corresponding to `j`.
  let j' : {k : Fin n // k ≠ i} := ⟨j, hij.symm⟩
  let e₁ := Equiv.piSplitAt i (fun _ : Fin n ↦ SpherePoint N)
  let e₂ := Equiv.piSplitAt j' (fun _ : {k : Fin n // k ≠ i} ↦ SpherePoint N)
  let Rest := {m : {k : Fin n // k ≠ i} // m ≠ j'} → SpherePoint N
  let μ_rest : Measure Rest := Measure.pi fun _ ↦ sphereUniformMeasure N
  have : IsProbabilityMeasure μ_rest := inferInstance
  let combine : SpherePoint N → SpherePoint N → Rest → SpinConfig N n :=
    fun x y τ ↦ e₁.symm (x, e₂.symm (y, τ))
  have hcomb_cont : Continuous fun p : (SpherePoint N × SpherePoint N) × Rest ↦
      combine p.1.1 p.1.2 p.2 := by
    have h1 : Continuous e₁.symm :=
      (Homeomorph.piSplitAt (Y := fun _ : Fin n ↦ SpherePoint N) (i := i)).symm.continuous
    have h2 : Continuous e₂.symm :=
      (Homeomorph.piSplitAt (Y := fun _ : {k : Fin n // k ≠ i} ↦ SpherePoint N)
        (i := j')).symm.continuous
    exact h1.comp (continuous_fst.fst.prodMk (h2.comp (continuous_fst.snd.prodMk continuous_snd)))
  have hcomb_i : ∀ x y τ, combine x y τ i = x := fun x y τ ↦ by
    simp [combine, e₁, Equiv.piSplitAt_symm_apply]
  have hcomb_j : ∀ x y τ, combine x y τ j = y := fun x y τ ↦ by
    dsimp only [combine]
    have hij' : j ≠ i := hij.symm
    have hstep1 : e₁.symm (x, e₂.symm (y, τ)) j = e₂.symm (y, τ) j' := by
      simp only [e₁, Equiv.piSplitAt_symm_apply, hij', ↓reduceDIte]
      rfl
    rw [hstep1]
    simp only [e₂, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
  have hcomb_other : ∀ x y τ (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j),
      combine x y τ k = τ ⟨⟨k, hki⟩, fun h ↦ hkj (congrArg Subtype.val h)⟩ := by
    intro x y τ k hki hkj
    dsimp only [combine]
    have h1 : e₁.symm (x, e₂.symm (y, τ)) k = e₂.symm (y, τ) ⟨k, hki⟩ := by
      simp [e₁, Equiv.piSplitAt_symm_apply, hki]
    have hne : (⟨k, hki⟩ : {k : Fin n // k ≠ i}) ≠ j' := fun h ↦ hkj (congrArg Subtype.val h)
    rw [h1]
    simp [e₂, Equiv.piSplitAt_symm_apply, hne]
  -- `twoCavitySpin (combine x y τ) i j` depends only on `τ`.
  let restSum : Rest → VecN N := fun τ ↦
    ∑ m : {m : {k : Fin n // k ≠ i} // m ≠ j'}, (τ m : VecN N)
  have hrest_cont : Continuous restSum := by
    unfold restSum
    have hterm : ∀ m, Continuous fun τ : Rest ↦ (τ m : VecN N) :=
      fun m ↦ continuous_subtype_val.comp (continuous_apply m)
    have hsum_s : ∀ s : Finset {m : {k : Fin n // k ≠ i} // m ≠ j'},
        Continuous fun τ : Rest ↦ ∑ m ∈ s, (τ m : VecN N) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun τ : Rest ↦ ∑ m ∈ insert a s, (τ m : VecN N)) =
            fun τ ↦ (τ a : VecN N) + ∑ m ∈ s, (τ m : VecN N) := by
          funext τ; exact Finset.sum_insert ha
        rw [heq]; exact (hterm a).add ih
    exact hsum_s Finset.univ
  have htwoCav_comb : ∀ x y τ, twoCavitySpin (combine x y τ) i j = restSum τ := by
    intro x y τ
    have htotal : totalSpin (combine x y τ) =
        (x : VecN N) + (y : VecN N) + restSum τ := by
      rw [totalSpin_def]
      have hsplit_i : ∑ k : Fin n, (combine x y τ k : VecN N) =
          (combine x y τ i : VecN N) +
            ∑ k : {k : Fin n // k ≠ i}, (combine x y τ k : VecN N) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        exact Finset.sum_subtype (Finset.univ.erase i)
          (fun k ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ k)))
          (fun k ↦ (combine x y τ k : VecN N))
      have hsplit_j : ∑ k : {k : Fin n // k ≠ i}, (combine x y τ k : VecN N) =
          (combine x y τ j' : VecN N) +
            ∑ m : {m : {k : Fin n // k ≠ i} // m ≠ j'}, (combine x y τ m.1.1 : VecN N) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j')]
        congr 1
        exact Finset.sum_subtype (Finset.univ.erase j')
          (fun k ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ k)))
          (fun k : {k : Fin n // k ≠ i} ↦ (combine x y τ k.1 : VecN N))
      rw [hsplit_i, hsplit_j, hcomb_i, hcomb_j]
      have hsum_m : ∑ m : {m : {k : Fin n // k ≠ i} // m ≠ j'}, (combine x y τ m.1.1 : VecN N) =
          restSum τ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hki : m.1.1 ≠ i := m.1.2
        have hkj : m.1.1 ≠ j := fun h ↦ m.2 (Subtype.ext h)
        rw [hcomb_other x y τ m.1.1 hki hkj]
      rw [hsum_m]
      abel
    rw [twoCavitySpin_def, htotal, hcomb_i, hcomb_j]
    abel
  -- Boltzmann decomposition.
  have hboltz : ∀ x y τ,
      Real.exp (-β * hamiltonian (combine x y τ)) =
        Real.exp ((β / (2 * (n : ℝ))) * ‖restSum τ‖ ^ 2) *
          (Real.exp ⟪(x : VecN N), (β / (n : ℝ)) • restSum τ⟫_ℝ *
            Real.exp ⟪(y : VecN N), (β / (n : ℝ)) • restSum τ⟫_ℝ) *
          Real.exp ((β / (2 * (n : ℝ))) * ‖(x : VecN N) + (y : VecN N)‖ ^ 2) := by
    intro x y τ
    rw [neg_mul_hamiltonian_eq (by omega : 1 ≤ n)]
    have htotal : totalSpin (combine x y τ) = ((x : VecN N) + (y : VecN N)) + restSum τ := by
      have h1 := htwoCav_comb x y τ
      rw [twoCavitySpin_def] at h1
      calc totalSpin (combine x y τ)
          = (combine x y τ i : VecN N) + (combine x y τ j : VecN N) +
              (totalSpin (combine x y τ) - (combine x y τ i : VecN N) -
                (combine x y τ j : VecN N)) := by abel
        _ = ((x : VecN N) + (y : VecN N)) + restSum τ := by
              rw [h1, hcomb_i, hcomb_j]
    rw [htotal, norm_add_sq_real]
    have hexp_arg : (β / (2 * (n : ℝ))) *
        (‖(x : VecN N) + (y : VecN N)‖ ^ 2 +
          2 * ⟪(x : VecN N) + (y : VecN N), restSum τ⟫_ℝ + ‖restSum τ‖ ^ 2) =
        (β / (2 * (n : ℝ))) * ‖restSum τ‖ ^ 2 +
          (⟪(x : VecN N), (β / (n : ℝ)) • restSum τ⟫_ℝ +
            ⟪(y : VecN N), (β / (n : ℝ)) • restSum τ⟫_ℝ) +
          (β / (2 * (n : ℝ))) * ‖(x : VecN N) + (y : VecN N)‖ ^ 2 := by
      rw [inner_add_left, inner_smul_right, inner_smul_right]
      field_simp [hn_pos.ne']
      ring
    rw [hexp_arg, Real.exp_add, Real.exp_add, Real.exp_add]
  -- Measure-preserving Fubini disintegration of `uniformSpinMeasure N n` via `combine`.
  have hmp1 := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ sphereUniformMeasure N) i
  have hmp2 := TauCeti.measurePreserving_piSplitAt
    (fun _ : {k : Fin n // k ≠ i} ↦ sphereUniformMeasure N) j'
  have he1_meas : Measurable e₁.symm :=
    (Homeomorph.piSplitAt (Y := fun _ : Fin n ↦ SpherePoint N)
      (i := i)).symm.continuous.measurable
  have he2_meas : Measurable e₂.symm :=
    (Homeomorph.piSplitAt (Y := fun _ : {k : Fin n // k ≠ i} ↦ SpherePoint N)
      (i := j')).symm.continuous.measurable
  have hmap_comb :
      Measure.map (fun p : (SpherePoint N × SpherePoint N) × Rest ↦ combine p.1.1 p.1.2 p.2)
        (((sphereUniformMeasure N).prod (sphereUniformMeasure N)).prod μ_rest) =
      uniformSpinMeasure N n := by
    have he1_symm : Measure.map e₁.symm
        ((sphereUniformMeasure N).prod (Measure.pi fun _ : {k : Fin n // k ≠ i} ↦
          sphereUniformMeasure N)) = uniformSpinMeasure N n := by
      rw [← hmp1.map_eq, Measure.map_map he1_meas hmp1.measurable,
        Equiv.symm_comp_self, Measure.map_id, uniformSpinMeasure_def]
    have he2_symm : Measure.map e₂.symm ((sphereUniformMeasure N).prod μ_rest) =
        Measure.pi fun _ : {k : Fin n // k ≠ i} ↦ sphereUniformMeasure N := by
      rw [← hmp2.map_eq, Measure.map_map he2_meas hmp2.measurable,
        Equiv.symm_comp_self, Measure.map_id]
    let assoc : (SpherePoint N × SpherePoint N) × Rest →
        SpherePoint N × (SpherePoint N × Rest) := fun p ↦ (p.1.1, (p.1.2, p.2))
    have hassoc_mp : MeasurePreserving assoc
        (((sphereUniformMeasure N).prod (sphereUniformMeasure N)).prod μ_rest)
        ((sphereUniformMeasure N).prod ((sphereUniformMeasure N).prod μ_rest)) :=
      MeasureTheory.measurePreserving_prodAssoc _ _ _
    let mid : SpherePoint N × (SpherePoint N × Rest) →
        SpherePoint N × ({k : Fin n // k ≠ i} → SpherePoint N) :=
      fun q ↦ (q.1, e₂.symm q.2)
    have hmid_meas : Measurable mid := measurable_fst.prodMk (he2_meas.comp measurable_snd)
    have hstep1 : Measure.map mid
        ((sphereUniformMeasure N).prod ((sphereUniformMeasure N).prod μ_rest)) =
        (sphereUniformMeasure N).prod
          (Measure.pi fun _ : {k : Fin n // k ≠ i} ↦ sphereUniformMeasure N) := by
      have hprod_map := Measure.map_prod_map (sphereUniformMeasure N)
        ((sphereUniformMeasure N).prod μ_rest) measurable_id he2_meas
      rw [Measure.map_id, he2_symm] at hprod_map
      exact hprod_map.symm
    have hcomp_eq : (fun p : (SpherePoint N × SpherePoint N) × Rest ↦ combine p.1.1 p.1.2 p.2) =
        e₁.symm ∘ (mid ∘ assoc) := rfl
    rw [hcomp_eq, ← Measure.map_map he1_meas (hmid_meas.comp hassoc_mp.measurable),
      ← Measure.map_map hmid_meas hassoc_mp.measurable,
      hassoc_mp.map_eq, hstep1, he1_symm]
  -- Rewrite both Gibbs expectations as iterated integrals over `τ : Rest` and `(x, y)`.
  let g₁ : SpinConfig N n → ℝ := fun σ ↦ g (σ i) (σ j) (twoCavitySpin σ i j)
  let g₂ : SpinConfig N n → ℝ := fun σ ↦
    ∫ x : SpherePoint N, ∫ y : SpherePoint N, g x y (twoCavitySpin σ i j)
      ∂vmfMeasure N ((β / (n : ℝ)) • twoCavitySpin σ i j)
      ∂vmfMeasure N ((β / (n : ℝ)) • twoCavitySpin σ i j)
  have hg₁_cont : Continuous g₁ := by
    have h1 : Continuous fun σ : SpinConfig N n ↦
        ((σ i, σ j), twoCavitySpin σ i j) :=
      ((continuous_apply i).prodMk (continuous_apply j)).prodMk
        (((@continuous_totalSpin N n).sub
          (continuous_subtype_val.comp (continuous_apply i))).sub
          (continuous_subtype_val.comp (continuous_apply j)))
    exact hg.comp h1
  let vmfTwoAvg : VecN N → ℝ := fun z ↦
    ∫ x : SpherePoint N, ∫ y : SpherePoint N, g x y z
      ∂vmfMeasure N ((β / (n : ℝ)) • z) ∂vmfMeasure N ((β / (n : ℝ)) • z)
  have hvmfTwoAvg_eq : ∀ z : VecN N,
      vmfTwoAvg z =
        (∫ x : SpherePoint N, ∫ y : SpherePoint N,
          (Real.exp ⟪(x : VecN N), (β / (n : ℝ)) • z⟫_ℝ *
            Real.exp ⟪(y : VecN N), (β / (n : ℝ)) • z⟫_ℝ) * g x y z
          ∂sphereUniformMeasure N ∂sphereUniformMeasure N) /
        (vmfPartition N ((β / (n : ℝ)) • z)) ^ 2 := by
    intro z
    dsimp only [vmfTwoAvg]
    set v := (β / (n : ℝ)) • z
    have hinner : ∀ x : SpherePoint N,
        (∫ y : SpherePoint N, g x y z ∂vmfMeasure N v) =
        (∫ y : SpherePoint N, Real.exp ⟪(y : VecN N), v⟫_ℝ * g x y z
          ∂sphereUniformMeasure N) / vmfPartition N v := fun x ↦
      integral_vmfMeasure v _
    simp_rw [hinner, integral_div]
    rw [integral_vmfMeasure v _, div_div, sq]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hcongr : (fun y : SpherePoint N ↦
        (Real.exp ⟪(x : VecN N), v⟫_ℝ * Real.exp ⟪(y : VecN N), v⟫_ℝ) * g x y z) =
        fun y : SpherePoint N ↦
          Real.exp ⟪(x : VecN N), v⟫_ℝ * (Real.exp ⟪(y : VecN N), v⟫_ℝ * g x y z) := by
      funext y; ring
    rw [hcongr, integral_const_mul]
  have hvmfTwoAvg_cont : Continuous vmfTwoAvg := continuous_vmfTwoAvg (β / (n : ℝ)) hg hM
  have hg₂_cont : Continuous g₂ :=
    hvmfTwoAvg_cont.comp
      (((@continuous_totalSpin N n).sub (continuous_subtype_val.comp (continuous_apply i))).sub
        (continuous_subtype_val.comp (continuous_apply j)))
  -- Rewrite the difference of Gibbs expectations using `integral_gibbsMeasure` and `hmap_comb`.
  rw [integral_gibbsMeasure, integral_gibbsMeasure, ← sub_div, abs_div,
    abs_of_pos (partitionFunction_pos N n β)]
  have hdiff_int :
      (∫ σ : SpinConfig N n, Real.exp (-β * hamiltonian σ) * g₁ σ ∂uniformSpinMeasure N n) -
      (∫ σ : SpinConfig N n, Real.exp (-β * hamiltonian σ) * g₂ σ ∂uniformSpinMeasure N n) =
      ∫ σ : SpinConfig N n, Real.exp (-β * hamiltonian σ) * (g₁ σ - g₂ σ)
        ∂uniformSpinMeasure N n := by
    have hi1 : Integrable (fun σ : SpinConfig N n ↦ Real.exp (-β * hamiltonian σ) * g₁ σ)
        (uniformSpinMeasure N n) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_hamiltonian)).mul
        hg₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun σ : SpinConfig N n ↦ Real.exp (-β * hamiltonian σ) * g₂ σ)
        (uniformSpinMeasure N n) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_hamiltonian)).mul
        hg₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
    ring
  rw [hdiff_int]
  -- Pull back along `combine` and integrate over `(x, y)` first for fixed `τ : Rest`.
  let Φ : (SpherePoint N × SpherePoint N) × Rest → ℝ := fun p ↦
    Real.exp (-β * hamiltonian (combine p.1.1 p.1.2 p.2)) *
      (g p.1.1 p.1.2 (restSum p.2) - vmfTwoAvg (restSum p.2))
  have hΦ_cont : Continuous Φ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_hamiltonian)).comp hcomb_cont).mul
      ((hg.comp ((continuous_fst.fst.prodMk continuous_fst.snd).prodMk
        (hrest_cont.comp continuous_snd))).sub
          (hvmfTwoAvg_cont.comp (hrest_cont.comp continuous_snd)))
  have hpull :
      (∫ σ : SpinConfig N n, Real.exp (-β * hamiltonian σ) * (g₁ σ - g₂ σ)
        ∂uniformSpinMeasure N n) =
      ∫ τ : Rest, ∫ xy : SpherePoint N × SpherePoint N, Φ (xy, τ)
        ∂((sphereUniformMeasure N).prod (sphereUniformMeasure N)) ∂μ_rest := by
    have hcongr : (fun p : (SpherePoint N × SpherePoint N) × Rest ↦
        Real.exp (-β * hamiltonian (combine p.1.1 p.1.2 p.2)) *
          (g₁ (combine p.1.1 p.1.2 p.2) - g₂ (combine p.1.1 p.1.2 p.2))) = Φ := by
      funext ⟨⟨x, y⟩, τ⟩
      dsimp only [Φ, g₁, g₂, vmfTwoAvg]
      rw [hcomb_i, hcomb_j, htwoCav_comb]
    rw [← hmap_comb, integral_map hcomb_cont.aemeasurable
      (((Real.continuous_exp.comp (continuous_const.mul continuous_hamiltonian)).mul
        (hg₁_cont.sub hg₂_cont)).aestronglyMeasurable)
        (f := fun σ : SpinConfig N n ↦ Real.exp (-β * hamiltonian σ) * (g₁ σ - g₂ σ)),
      hcongr,
      integral_prod_symm _ (hΦ_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  -- Also express `partitionFunction N n β` as an integral over `τ` and `xy`.
  let Ψ : (SpherePoint N × SpherePoint N) × Rest → ℝ := fun p ↦
    Real.exp (-β * hamiltonian (combine p.1.1 p.1.2 p.2))
  have hΨ_cont : Continuous Ψ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_hamiltonian)).comp hcomb_cont
  have hZ_pull : partitionFunction N n β =
      ∫ τ : Rest, ∫ xy : SpherePoint N × SpherePoint N, Ψ (xy, τ)
        ∂((sphereUniformMeasure N).prod (sphereUniformMeasure N)) ∂μ_rest := by
    rw [partitionFunction_def, ← hmap_comb, integral_map hcomb_cont.aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_hamiltonian)).aestronglyMeasurable
      (f := fun σ : SpinConfig N n ↦ Real.exp (-β * hamiltonian σ)),
      integral_prod_symm _ (hΨ_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  -- Pointwise bound in `τ`: `|∫ xy, Φ (xy, τ)| ≤ (4 * β * exp (2 * β) * M / n) * ∫ xy, Ψ (xy, τ)`.
  let ε : ℝ := 4 * β * Real.exp (2 * β) * M / (n : ℝ)
  have hτ_bound : ∀ τ : Rest,
      |∫ xy : SpherePoint N × SpherePoint N, Φ (xy, τ)
        ∂((sphereUniformMeasure N).prod (sphereUniformMeasure N))| ≤
      ε * ∫ xy : SpherePoint N × SpherePoint N, Ψ (xy, τ)
        ∂((sphereUniformMeasure N).prod (sphereUniformMeasure N)) := by
    intro τ
    let z := restSum τ
    let c₀ := Real.exp ((β / (2 * (n : ℝ))) * ‖z‖ ^ 2)
    let w : SpherePoint N × SpherePoint N → ℝ := fun xy ↦
      Real.exp ((β / (2 * (n : ℝ))) * ‖(xy.1 : VecN N) + (xy.2 : VecN N)‖ ^ 2)
    let d : SpherePoint N × SpherePoint N → ℝ := fun xy ↦
      Real.exp ⟪(xy.1 : VecN N), (β / (n : ℝ)) • z⟫_ℝ *
        Real.exp ⟪(xy.2 : VecN N), (β / (n : ℝ)) • z⟫_ℝ
    have hw_bounds : ∀ xy : SpherePoint N × SpherePoint N,
        1 ≤ w xy ∧ w xy ≤ Real.exp (2 * β / (n : ℝ)) := by
      intro xy
      dsimp only [w]
      have hnorm : ‖(xy.1 : VecN N) + (xy.2 : VecN N)‖ ^ 2 ≤ 4 := by
        have htri : ‖(xy.1 : VecN N) + (xy.2 : VecN N)‖ ≤ 2 := by
          calc ‖(xy.1 : VecN N) + (xy.2 : VecN N)‖
              ≤ ‖(xy.1 : VecN N)‖ + ‖(xy.2 : VecN N)‖ := norm_add_le _ _
            _ = 1 + 1 := by rw [norm_eq_of_mem_sphere xy.1, norm_eq_of_mem_sphere xy.2]
            _ = 2 := by norm_num
        nlinarith [norm_nonneg ((xy.1 : VecN N) + (xy.2 : VecN N))]
      refine ⟨Real.one_le_exp (by positivity), Real.exp_le_exp.mpr ?_⟩
      calc (β / (2 * (n : ℝ))) * ‖(xy.1 : VecN N) + (xy.2 : VecN N)‖ ^ 2
          ≤ (β / (2 * (n : ℝ))) * 4 :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = 2 * β / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    have hw_sub : ∀ xy : SpherePoint N × SpherePoint N,
        0 ≤ w xy - 1 ∧ w xy - 1 ≤ 4 * β * Real.exp (2 * β) / (n : ℝ) := by
      intro xy
      obtain ⟨h1, h2⟩ := hw_bounds xy
      refine ⟨by linarith, ?_⟩
      have hexp_le : Real.exp (2 * β / (n : ℝ)) - 1 ≤
          2 * β / (n : ℝ) * Real.exp (2 * β / (n : ℝ)) := by
        have h := Real.add_one_le_exp (-(2 * β / (n : ℝ)))
        have hpos : 0 < Real.exp (2 * β / (n : ℝ)) := Real.exp_pos _
        rw [Real.exp_neg] at h
        have hmul : (-(2 * β / (n : ℝ)) + 1) * Real.exp (2 * β / (n : ℝ)) ≤ 1 := by
          calc (-(2 * β / (n : ℝ)) + 1) * Real.exp (2 * β / (n : ℝ))
              ≤ (Real.exp (2 * β / (n : ℝ)))⁻¹ * Real.exp (2 * β / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right h hpos.le
            _ = 1 := inv_mul_cancel₀ hpos.ne'
        linarith
      have h2n_le : 2 * β / (n : ℝ) ≤ 2 * β :=
        div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ n))
      have hexp_mono : Real.exp (2 * β / (n : ℝ)) ≤ Real.exp (2 * β) := Real.exp_le_exp.mpr h2n_le
      calc w xy - 1 ≤ Real.exp (2 * β / (n : ℝ)) - 1 := by linarith
        _ ≤ 2 * β / (n : ℝ) * Real.exp (2 * β / (n : ℝ)) := hexp_le
        _ ≤ 2 * β / (n : ℝ) * Real.exp (2 * β) :=
              mul_le_mul_of_nonneg_left hexp_mono (by positivity)
        _ ≤ 4 * β * Real.exp (2 * β) / (n : ℝ) := by
              have hnn : 0 ≤ β * Real.exp (2 * β) / (n : ℝ) := by positivity
              calc 2 * β / (n : ℝ) * Real.exp (2 * β)
                  = 2 * (β * Real.exp (2 * β) / (n : ℝ)) := by ring
                _ ≤ 4 * (β * Real.exp (2 * β) / (n : ℝ)) := by linarith
                _ = 4 * β * Real.exp (2 * β) / (n : ℝ) := by ring
    let μ₂ := (sphereUniformMeasure N).prod (sphereUniformMeasure N)
    have hd_cont : Continuous d :=
      ((Real.continuous_exp.comp
          (continuous_subtype_val.inner continuous_const)).comp continuous_fst).mul
        ((Real.continuous_exp.comp
          (continuous_subtype_val.inner continuous_const)).comp continuous_snd)
    -- Centering: `∫ xy, d xy * (g xy.1 xy.2 z - vmfTwoAvg z) ∂μ₂ = 0`.
    have hcenter :
        (∫ xy : SpherePoint N × SpherePoint N,
          d xy * (g xy.1 xy.2 z - vmfTwoAvg z) ∂μ₂) = 0 := by
      have hint_d : Integrable d μ₂ :=
        hd_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_dg :
          Integrable (fun xy : SpherePoint N × SpherePoint N ↦ d xy * g xy.1 xy.2 z) μ₂ :=
        (hd_cont.mul (hg.comp ((continuous_fst.prodMk continuous_snd).prodMk
          continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hcongr : (fun xy : SpherePoint N × SpherePoint N ↦
          d xy * (g xy.1 xy.2 z - vmfTwoAvg z)) =
          fun xy ↦ d xy * g xy.1 xy.2 z - vmfTwoAvg z * d xy := by
        funext xy; ring
      rw [hcongr, integral_sub hint_dg (hint_d.const_mul _), integral_const_mul]
      rw [integral_prod _ hint_dg, integral_prod _ hint_d]
      have hd_prod :
          (∫ x : SpherePoint N, ∫ y : SpherePoint N, d (x, y)
            ∂sphereUniformMeasure N ∂sphereUniformMeasure N) =
          (vmfPartition N ((β / (n : ℝ)) • z)) ^ 2 := by
        dsimp only [d]
        simp_rw [integral_const_mul, ← vmfPartition_def]
        rw [integral_mul_const, ← vmfPartition_def, sq]
      rw [hd_prod, hvmfTwoAvg_eq z, div_mul_cancel₀ _ (pow_ne_zero 2 (vmfPartition_pos N _).ne'),
        sub_self]
    -- Rewrite `Φ (xy, τ) = c₀ * (d xy * (g xy.1 xy.2 z - vmfTwoAvg z)) +
    --   c₀ * (w xy - 1) * d xy * (g xy.1 xy.2 z - vmfTwoAvg z)`.
    have hΦ_eq : (fun xy : SpherePoint N × SpherePoint N ↦ Φ (xy, τ)) =
        fun xy ↦ c₀ * (d xy * (g xy.1 xy.2 z - vmfTwoAvg z)) +
          c₀ * ((w xy - 1) * d xy * (g xy.1 xy.2 z - vmfTwoAvg z)) := by
      funext xy
      dsimp only [Φ, c₀, d, w, z]
      rw [hboltz]
      ring
    have hΨ_ge : (∫ xy : SpherePoint N × SpherePoint N, c₀ * d xy ∂μ₂) ≤
        ∫ xy : SpherePoint N × SpherePoint N, Ψ (xy, τ) ∂μ₂ := by
      have hΨ_eq : (fun xy : SpherePoint N × SpherePoint N ↦ Ψ (xy, τ)) =
          fun xy ↦ c₀ * d xy * w xy := by
        funext xy; dsimp only [Ψ, c₀, d, w, z]; rw [hboltz]
      have hΨ_int : Integrable (fun xy : SpherePoint N × SpherePoint N ↦ c₀ * d xy * w xy) μ₂ := by
        rw [← hΨ_eq]
        exact (hΨ_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hΨ_eq]
      refine integral_mono_of_nonneg (Eventually.of_forall fun xy ↦ by
        dsimp only [c₀, d]; positivity) hΨ_int (Eventually.of_forall fun xy ↦ ?_)
      have h1 : 1 ≤ w xy := (hw_bounds xy).1
      have hpos : 0 ≤ c₀ * d xy := by dsimp only [c₀, d]; positivity
      nlinarith
    have havg_bound : |vmfTwoAvg z| ≤ M := by
      dsimp only [vmfTwoAvg]
      calc |∫ x : SpherePoint N, ∫ y : SpherePoint N, g x y z
            ∂vmfMeasure N ((β / (n : ℝ)) • z) ∂vmfMeasure N ((β / (n : ℝ)) • z)|
          ≤ ∫ x : SpherePoint N, |∫ y : SpherePoint N, g x y z
              ∂vmfMeasure N ((β / (n : ℝ)) • z)|
              ∂vmfMeasure N ((β / (n : ℝ)) • z) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : SpherePoint N, M ∂vmfMeasure N ((β / (n : ℝ)) • z) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
              calc |∫ y : SpherePoint N, g x y z ∂vmfMeasure N ((β / (n : ℝ)) • z)|
                  ≤ ∫ y : SpherePoint N, |g x y z| ∂vmfMeasure N ((β / (n : ℝ)) • z) :=
                    abs_integral_le_integral_abs
                _ ≤ ∫ _ : SpherePoint N, M ∂vmfMeasure N ((β / (n : ℝ)) • z) :=
                    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                      (integrable_const _) (Eventually.of_forall fun y ↦ hM x y z)
                _ = M := by simp
        _ = M := by simp
    have hi_term1 : Integrable (fun xy : SpherePoint N × SpherePoint N ↦
        c₀ * (d xy * (g xy.1 xy.2 z - vmfTwoAvg z))) μ₂ := by
      have hc : Continuous fun xy : SpherePoint N × SpherePoint N ↦
          c₀ * (d xy * (g xy.1 xy.2 z - vmfTwoAvg z)) :=
        continuous_const.mul (hd_cont.mul ((hg.comp ((continuous_fst.prodMk continuous_snd).prodMk
          continuous_const)).sub continuous_const))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_term2 : Integrable (fun xy : SpherePoint N × SpherePoint N ↦
        c₀ * ((w xy - 1) * d xy * (g xy.1 xy.2 z - vmfTwoAvg z))) μ₂ := by
      have hc : Continuous fun xy : SpherePoint N × SpherePoint N ↦
          c₀ * ((w xy - 1) * d xy * (g xy.1 xy.2 z - vmfTwoAvg z)) := by
        have hw_cont : Continuous w :=
          Real.continuous_exp.comp (continuous_const.mul
            (((continuous_subtype_val.comp continuous_fst).add
              (continuous_subtype_val.comp continuous_snd)).norm.pow 2))
        exact continuous_const.mul (((hw_cont.sub continuous_const).mul hd_cont).mul
          ((hg.comp ((continuous_fst.prodMk continuous_snd).prodMk
            continuous_const)).sub continuous_const))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hΦ_eq, integral_add hi_term1 hi_term2, integral_const_mul, hcenter, mul_zero, zero_add]
    calc |∫ xy : SpherePoint N × SpherePoint N,
          c₀ * ((w xy - 1) * d xy * (g xy.1 xy.2 z - vmfTwoAvg z)) ∂μ₂|
        ≤ ∫ xy : SpherePoint N × SpherePoint N,
            |c₀ * ((w xy - 1) * d xy * (g xy.1 xy.2 z - vmfTwoAvg z))| ∂μ₂ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ xy : SpherePoint N × SpherePoint N,
            (4 * β * Real.exp (2 * β) * M / (n : ℝ)) * (c₀ * d xy) ∂μ₂ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (((continuous_const.mul hd_cont).const_mul _).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall fun xy ↦ ?_)
          dsimp only
          obtain ⟨hw1, _⟩ := hw_sub xy
          have hc₀_pos : 0 < c₀ := Real.exp_pos _
          have hd_pos : 0 < d xy := by dsimp only [d]; positivity
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc₀_pos, abs_of_nonneg hw1, abs_of_pos hd_pos]
          have hg_diff : |g xy.1 xy.2 z - vmfTwoAvg z| ≤ 2 * M := by
            calc |g xy.1 xy.2 z - vmfTwoAvg z|
                ≤ |g xy.1 xy.2 z| + |vmfTwoAvg z| := abs_sub _ _
              _ ≤ M + M := add_le_add (hM xy.1 xy.2 z) havg_bound
              _ = 2 * M := by ring
          have hw2' : w xy - 1 ≤ 2 * β * Real.exp (2 * β) / (n : ℝ) := by
            obtain ⟨_, _⟩ := hw_bounds xy
            have hexp_le : Real.exp (2 * β / (n : ℝ)) - 1 ≤
                2 * β / (n : ℝ) * Real.exp (2 * β / (n : ℝ)) := by
              have h := Real.add_one_le_exp (-(2 * β / (n : ℝ)))
              have hpos : 0 < Real.exp (2 * β / (n : ℝ)) := Real.exp_pos _
              rw [Real.exp_neg] at h
              have hmul : (-(2 * β / (n : ℝ)) + 1) * Real.exp (2 * β / (n : ℝ)) ≤ 1 := by
                calc (-(2 * β / (n : ℝ)) + 1) * Real.exp (2 * β / (n : ℝ))
                    ≤ (Real.exp (2 * β / (n : ℝ)))⁻¹ * Real.exp (2 * β / (n : ℝ)) :=
                      mul_le_mul_of_nonneg_right h hpos.le
                  _ = 1 := inv_mul_cancel₀ hpos.ne'
              linarith
            have h2n_le : 2 * β / (n : ℝ) ≤ 2 * β :=
              div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ n))
            calc w xy - 1 ≤ Real.exp (2 * β / (n : ℝ)) - 1 := by linarith
              _ ≤ 2 * β / (n : ℝ) * Real.exp (2 * β / (n : ℝ)) := hexp_le
              _ ≤ 2 * β / (n : ℝ) * Real.exp (2 * β) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2n_le) (by positivity)
              _ = 2 * β * Real.exp (2 * β) / (n : ℝ) := by ring
          have hprod' : (w xy - 1) * |g xy.1 xy.2 z - vmfTwoAvg z| ≤
              4 * β * Real.exp (2 * β) * M / (n : ℝ) := by
            calc (w xy - 1) * |g xy.1 xy.2 z - vmfTwoAvg z|
                ≤ (2 * β * Real.exp (2 * β) / (n : ℝ)) * (2 * M) :=
                  mul_le_mul hw2' hg_diff (abs_nonneg _) (by positivity)
              _ = 4 * β * Real.exp (2 * β) * M / (n : ℝ) := by ring
          calc c₀ * ((w xy - 1) * d xy * |g xy.1 xy.2 z - vmfTwoAvg z|)
              = ((w xy - 1) * |g xy.1 xy.2 z - vmfTwoAvg z|) * (c₀ * d xy) := by ring
            _ ≤ (4 * β * Real.exp (2 * β) * M / (n : ℝ)) * (c₀ * d xy) :=
                  mul_le_mul_of_nonneg_right hprod' (by positivity)
      _ = ε * ∫ xy : SpherePoint N × SpherePoint N, c₀ * d xy ∂μ₂ := integral_const_mul _ _
      _ ≤ ε * ∫ xy : SpherePoint N × SpherePoint N, Ψ (xy, τ) ∂μ₂ :=
            mul_le_mul_of_nonneg_left hΨ_ge (by dsimp only [ε]; positivity)
  rw [div_le_iff₀ (partitionFunction_pos N n β), hpull, hZ_pull]
  calc |∫ τ : Rest, ∫ xy : SpherePoint N × SpherePoint N, Φ (xy, τ)
        ∂((sphereUniformMeasure N).prod (sphereUniformMeasure N)) ∂μ_rest|
      ≤ ∫ τ : Rest, |∫ xy : SpherePoint N × SpherePoint N, Φ (xy, τ)
          ∂((sphereUniformMeasure N).prod (sphereUniformMeasure N))| ∂μ_rest :=
        abs_integral_le_integral_abs
    _ ≤ ∫ τ : Rest, ε * ∫ xy : SpherePoint N × SpherePoint N, Ψ (xy, τ)
          ∂((sphereUniformMeasure N).prod (sphereUniformMeasure N)) ∂μ_rest := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (((hΨ_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integral_prod_right).const_mul ε)
          (Eventually.of_forall hτ_bound)
    _ = ε * ∫ τ : Rest, ∫ xy : SpherePoint N × SpherePoint N, Ψ (xy, τ)
          ∂((sphereUniformMeasure N).prod (sphereUniformMeasure N)) ∂μ_rest :=
        integral_const_mul _ _

end TwoSitePerturbation

end Papers.arxiv_1903_02216
