module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari, "Bound on
   FWER for correlated normal distribution", arXiv:1908.02193v2, https://arxiv.org/abs/1908.02193,
   DOI: https://doi.org/10.1016/j.spl.2020.108943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Gaussian Tail Quantile Scaling and Critical Latent Asymptotics

This module develops the asymptotic scaling theory of standard Gaussian upper-tail critical values,
Bonferroni thresholds, unit-rate and rescaled tail quantiles, and the critical latent stationary
point appearing in the equicorrelated normal family-wise error rate analysis of Nabaneet Das and
Subir K. Bhandari (`arXiv:1908.02193v2`).

Given any threshold sequence $c_n$ whose upper-tail probabilities satisfy
$n\,Q(c_n) \to \alpha > 0$, we establish $Q(c_n) \to 0$, $c_n \to +\infty$,
$n\,\phi(c_n) / c_n \to \alpha$, $c_n^2 / \log n \to 2$, and $c_n^2 = \Theta(\log n)$. Comparing
$c_n$ against the unit-rate threshold $d_0(n) = Q^{-1}(1 / n)$, we prove $c_n / d_0(n) \to 1$,
$c_n^2 - d_0(n)^2 \to 2\log(1 / \alpha)$, and $c_n - d_0(n) \to 0$, together with eventual strict
dominance $d_0(n) < c_n$ whenever $\alpha \in (0, 1)$.

For the latent conditioning variable $z_0 = (\sqrt{1 - \rho}\,d_0(n) - c_n) / \sqrt{\rho}$ at
which $Q((c_n + \sqrt{\rho}\,z_0) / \sqrt{1 - \rho}) = 1 / n$, we identify the sharp linear shift
slope $T(\rho) = \sqrt{\rho} / (1 + \sqrt{1 - \rho})$ such that $z_0 + c_n\,T(\rho) \to 0$, prove
super-polynomial decay $c_n^k\,\phi(z_0) \to 0$ along arbitrary convergent correlation sequences in
$(0, 1)$, and derive both pointwise limits and a uniform two-regime integrable Gaussian dominating
bound for the rescaled quantiles $d_n(u) = Q^{-1}(u / n)$ over compact correlation intervals
$[a, b] \subset (0, 1)$ and $u \in (0, n)$.

## Main declarations

- **Asymptotic $\Theta$-notation**:
  - `Papers.arxiv_1908_02193.IsAsymptoticTheta`,
    `Papers.arxiv_1908_02193.isAsymptoticTheta_iff`,
    `Papers.arxiv_1908_02193.IsAsymptoticTheta.symm`,
    `Papers.arxiv_1908_02193.IsAsymptoticTheta.of_tendsto_div_pos`,
    `Papers.arxiv_1908_02193.IsAsymptoticTheta.isTheta`.
- **Standard normal upper-tail critical values & Bonferroni thresholds**:
  - `Papers.arxiv_1908_02193.gaussianCriticalValue`,
    `Papers.arxiv_1908_02193.gaussianCriticalValue_def`,
    `Papers.arxiv_1908_02193.gaussianQ_gaussianCriticalValue`,
    `Papers.arxiv_1908_02193.gaussianCriticalValue_gaussianQ`,
    `Papers.arxiv_1908_02193.strictAntiOn_gaussianCriticalValue`,
    `Papers.arxiv_1908_02193.continuousOn_gaussianCriticalValue`,
    `Papers.arxiv_1908_02193.tendsto_gaussianCriticalValue_nhdsGT_zero`.
  - `Papers.arxiv_1908_02193.bonferroniThreshold`,
    `Papers.arxiv_1908_02193.bonferroniThreshold_def`,
    `Papers.arxiv_1908_02193.gaussianQ_bonferroniThreshold`,
    `Papers.arxiv_1908_02193.tendsto_mul_gaussianQ_bonferroniThreshold`,
    `Papers.arxiv_1908_02193.eventually_mem_Ioo_of_tendsto_mul`,
    `Papers.arxiv_1908_02193.tendsto_mul_gaussianQ_gaussianCriticalValue`.
- **Threshold scaling $c_n \to \infty$ and $c_n^2 = \Theta(\log n)$**:
  - `Papers.arxiv_1908_02193.tendsto_gaussianQ_threshold_zero`,
    `Papers.arxiv_1908_02193.tendsto_threshold_atTop`,
    `Papers.arxiv_1908_02193.tendsto_mul_gaussianPDFReal_div_threshold`,
    `Papers.arxiv_1908_02193.tendsto_sq_threshold_div_log`,
    `Papers.arxiv_1908_02193.isAsymptoticTheta_sq_threshold_log`,
    `Papers.arxiv_1908_02193.isTheta_sq_threshold_log`.
- **Unit tail threshold $d_0(n)$, shift slope $T(\rho)$, and critical latent point $z_0$**:
  - `Papers.arxiv_1908_02193.unitTailThreshold`,
    `Papers.arxiv_1908_02193.unitTailThreshold_def`,
    `Papers.arxiv_1908_02193.gaussianQ_unitTailThreshold`,
    `Papers.arxiv_1908_02193.tendsto_mul_gaussianQ_unitTailThreshold`,
    `Papers.arxiv_1908_02193.tendsto_unitTailThreshold_atTop`,
    `Papers.arxiv_1908_02193.tendsto_sq_unitTailThreshold_div_log`,
    `Papers.arxiv_1908_02193.tendsto_threshold_div_unitTailThreshold`,
    `Papers.arxiv_1908_02193.tendsto_sq_sub_sq_unitTailThreshold`,
    `Papers.arxiv_1908_02193.eventually_unitTailThreshold_lt_threshold`,
    `Papers.arxiv_1908_02193.tendsto_sub_unitTailThreshold`.
  - `Papers.arxiv_1908_02193.equicorrelatedShiftSlope`,
    `Papers.arxiv_1908_02193.equicorrelatedShiftSlope_def`,
    `Papers.arxiv_1908_02193.one_sub_sqrt_one_sub_div_sqrt_eq`,
    `Papers.arxiv_1908_02193.equicorrelatedShiftSlope_pos`.
  - `Papers.arxiv_1908_02193.criticalLatentPoint`,
    `Papers.arxiv_1908_02193.criticalLatentPoint_def`,
    `Papers.arxiv_1908_02193.shift_criticalLatentPoint`,
    `Papers.arxiv_1908_02193.gaussianQ_shift_criticalLatentPoint`,
    `Papers.arxiv_1908_02193.tendsto_criticalLatentPoint_add_mul_shiftSlope`,
    `Papers.arxiv_1908_02193.tendsto_criticalLatentPoint_add_printed_atTop`,
    `Papers.arxiv_1908_02193.not_tendsto_criticalLatentPoint_add_printed_zero`,
    `Papers.arxiv_1908_02193.tendsto_pow_mul_gaussianPDFReal_criticalLatentPoint`.
- **Rescaled tail quantile $d_n(u)$ and uniform two-regime Gaussian dominating bound**:
  - `Papers.arxiv_1908_02193.scaledTailThreshold`,
    `Papers.arxiv_1908_02193.scaledTailThreshold_def`,
    `Papers.arxiv_1908_02193.gaussianQ_scaledTailThreshold`,
    `Papers.arxiv_1908_02193.scaledTailThreshold_one`,
    `Papers.arxiv_1908_02193.scaledTailThreshold_le_unitTailThreshold`,
    `Papers.arxiv_1908_02193.unitTailThreshold_lt_scaledTailThreshold`,
    `Papers.arxiv_1908_02193.tendsto_scaledTailThreshold_atTop`,
    `Papers.arxiv_1908_02193.tendsto_scaledTailThreshold_div_unitTailThreshold`,
    `Papers.arxiv_1908_02193.tendsto_sq_scaledTailThreshold_sub_sq_unitTailThreshold`,
    `Papers.arxiv_1908_02193.tendsto_mul_scaledTailThreshold_sub_unitTailThreshold`,
    `Papers.arxiv_1908_02193.tendsto_scaledTailThreshold_sub_unitTailThreshold`,
    `Papers.arxiv_1908_02193.tendsto_gaussianPDFReal_latent_div_critical`,
    `Papers.arxiv_1908_02193.gaussianPDFReal_latent_div_critical_le`.

## Source correspondence

`main.tex` (`arXiv:1908.02193v2`):
- Section 4, asymptotic $\Theta$-notation (line 154): `Papers.arxiv_1908_02193.IsAsymptoticTheta`,
  `Papers.arxiv_1908_02193.isAsymptoticTheta_iff`,
  `Papers.arxiv_1908_02193.IsAsymptoticTheta.symm`,
  `Papers.arxiv_1908_02193.IsAsymptoticTheta.of_tendsto_div_pos`.
- Section 4 (line 156) and Section 5 (line 256), critical values and Bonferroni threshold:
  `Papers.arxiv_1908_02193.gaussianCriticalValue`,
  `Papers.arxiv_1908_02193.bonferroniThreshold`,
  `Papers.arxiv_1908_02193.tendsto_mul_gaussianQ_bonferroniThreshold`,
  `Papers.arxiv_1908_02193.eventually_mem_Ioo_of_tendsto_mul`,
  `Papers.arxiv_1908_02193.tendsto_mul_gaussianQ_gaussianCriticalValue`.
- Section 4 (lines 158–162), threshold divergence and logarithmic growth:
  `Papers.arxiv_1908_02193.tendsto_gaussianQ_threshold_zero`,
  `Papers.arxiv_1908_02193.tendsto_threshold_atTop`,
  `Papers.arxiv_1908_02193.tendsto_mul_gaussianPDFReal_div_threshold`,
  `Papers.arxiv_1908_02193.tendsto_sq_threshold_div_log`,
  `Papers.arxiv_1908_02193.isAsymptoticTheta_sq_threshold_log`.
- Section 4.1 (`\label{theorem 1}` proof, lines 173–195) and Section 6 (Lemma 6.1 / Lemma 6.2,
  `\label{Lemma I }`, `\label{Lemma II}`, lines 274–336), unit-rate quantile $d(z_0)$, critical
  latent point $z_0$, and rescaled tail quantiles:
  `Papers.arxiv_1908_02193.unitTailThreshold`,
  `Papers.arxiv_1908_02193.tendsto_sq_sub_sq_unitTailThreshold`,
  `Papers.arxiv_1908_02193.eventually_unitTailThreshold_lt_threshold`,
  `Papers.arxiv_1908_02193.tendsto_sub_unitTailThreshold`,
  `Papers.arxiv_1908_02193.equicorrelatedShiftSlope`,
  `Papers.arxiv_1908_02193.criticalLatentPoint`,
  `Papers.arxiv_1908_02193.tendsto_criticalLatentPoint_add_mul_shiftSlope`,
  `Papers.arxiv_1908_02193.tendsto_pow_mul_gaussianPDFReal_criticalLatentPoint`,
  `Papers.arxiv_1908_02193.scaledTailThreshold`,
  `Papers.arxiv_1908_02193.tendsto_mul_scaledTailThreshold_sub_unitTailThreshold`,
  `Papers.arxiv_1908_02193.gaussianPDFReal_latent_div_critical_le`.

## Formalization notes

In `main.tex` (`arXiv:1908.02193v2`), Section 4.1, line 190 states
that $z_0 + c\,T(\rho) \to 0$ as $n \to \infty$ with $T(\rho) = 1 / (1 + \sqrt{1 - \rho})$.
Rationalizing $(1 - \sqrt{1 - \rho}) / \sqrt{\rho}$ retains a factor of $\sqrt{\rho}$ in the
numerator (`Papers.arxiv_1908_02193.one_sub_sqrt_one_sub_div_sqrt_eq`), giving the shift
coefficient
$T(\rho) = \sqrt{\rho} / (1 + \sqrt{1 - \rho})$
(`Papers.arxiv_1908_02193.equicorrelatedShiftSlope`),
for which $z_0 + c_n\,T(\rho) \to 0$ holds
(`Papers.arxiv_1908_02193.tendsto_criticalLatentPoint_add_mul_shiftSlope`). For every
$\rho \in (0, 1)$,
the printed combination $z_0 + c_n / (1 + \sqrt{1 - \rho})$ diverges to $+\infty$ and hence does
not converge to $0$ (`Papers.arxiv_1908_02193.tendsto_criticalLatentPoint_add_printed_atTop`,
`Papers.arxiv_1908_02193.not_tendsto_criticalLatentPoint_add_printed_zero`). Because $T(\rho)$
remains
strictly positive on $(0, 1]$, the downstream Gaussian tail decay used in Section 4.1 and the
Appendix holds unchanged with the repaired slope.
-/

public section

noncomputable section

open ProbabilityTheory Filter MeasureTheory Real Set
open scoped Topology NNReal

namespace Papers.arxiv_1908_02193

/-! ### Asymptotic $\Theta$-notation -/

/-- Two real sequences `x` and `y` satisfy $x_n = \Theta(y_n)$ when there exist positive constants
$c_1, c_2 > 0$ and a threshold index $M \in \mathbb{N}$ such that $c_1 y_n \le x_n \le c_2 y_n$ for
all $n \ge M$. -/
def IsAsymptoticTheta (x y : ℕ → ℝ) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∃ M : ℕ, ∀ n ≥ M, c₁ * y n ≤ x n ∧ x n ≤ c₂ * y n

@[simp, grind =]
theorem isAsymptoticTheta_iff {x y : ℕ → ℝ} :
    IsAsymptoticTheta x y ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ M : ℕ, ∀ n ≥ M, c₁ * y n ≤ x n ∧ x n ≤ c₂ * y n := by
  rfl

/-- Symmetry of asymptotic $\Theta$-equivalence on real sequences. -/
theorem IsAsymptoticTheta.symm {x y : ℕ → ℝ} (h : IsAsymptoticTheta x y) :
    IsAsymptoticTheta y x := by
  rcases h with ⟨c₁, hc₁, c₂, hc₂, M, hM⟩
  refine ⟨c₂⁻¹, inv_pos.mpr hc₂, c₁⁻¹, inv_pos.mpr hc₁, M, fun n hn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hM n hn
  exact ⟨(inv_mul_le_iff₀ hc₂).mpr hhi, (le_inv_mul_iff₀ hc₁).mpr hlo⟩

/-- If $x_n / y_n \to L > 0$ and $y_n \ge 0$ eventually, then $x_n = \Theta(y_n)$. -/
theorem IsAsymptoticTheta.of_tendsto_div_pos {x y : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun n ↦ x n / y n) atTop (nhds L)) (hL : 0 < L)
    (hy : ∀ᶠ n in atTop, 0 ≤ y n) :
    IsAsymptoticTheta x y := by
  have hIoo : Set.Ioo (L / 2) (2 * L) ∈ nhds L := Ioo_mem_nhds (by linarith) (by linarith)
  have hev : ∀ᶠ n in atTop, (L / 2) * y n ≤ x n ∧ x n ≤ (2 * L) * y n := by
    filter_upwards [hlim.eventually hIoo, hy] with n hn hyn
    have hy_ne : y n ≠ 0 := by
      intro hy0
      have hdiv0 : x n / y n = 0 := by simp [hy0]
      linarith [hn.1]
    have hy_pos : 0 < y n := lt_of_le_of_ne hyn hy_ne.symm
    exact ⟨((lt_div_iff₀ hy_pos).mp hn.1).le, ((div_lt_iff₀ hy_pos).mp hn.2).le⟩
  rcases eventually_atTop.mp hev with ⟨M, hM⟩
  exact ⟨L / 2, by positivity, 2 * L, by positivity, M, hM⟩

/-- On eventually nonnegative sequences, `IsAsymptoticTheta` implies Mathlib's
`Asymptotics.IsTheta atTop`. -/
theorem IsAsymptoticTheta.isTheta {x y : ℕ → ℝ} (h : IsAsymptoticTheta x y)
    (hy : ∀ᶠ n in atTop, 0 ≤ y n) :
    Asymptotics.IsTheta atTop x y := by
  rcases h with ⟨c₁, hc₁, c₂, hc₂, M, hM⟩
  refine Asymptotics.IsBigO.antisymm (Asymptotics.IsBigO.of_bound c₂ ?_)
    (Asymptotics.IsBigO.of_bound c₁⁻¹ ?_)
  · filter_upwards [eventually_ge_atTop M, hy] with n hn hyn
    obtain ⟨hlo, hhi⟩ := hM n hn
    have hxn : 0 ≤ x n := (mul_nonneg hc₁.le hyn).trans hlo
    rw [Real.norm_of_nonneg hxn, Real.norm_of_nonneg hyn]
    exact hhi
  · filter_upwards [eventually_ge_atTop M, hy] with n hn hyn
    obtain ⟨hlo, _⟩ := hM n hn
    have hxn : 0 ≤ x n := (mul_nonneg hc₁.le hyn).trans hlo
    rw [Real.norm_of_nonneg hyn, Real.norm_of_nonneg hxn]
    exact (le_inv_mul_iff₀ hc₁).mpr hlo

/-! ### Standard normal upper-tail critical value and Bonferroni threshold -/

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

private lemma strictMono_cdf_gaussianReal_zero_one : StrictMono (cdf (gaussianReal 0 1)) :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal upper-tail critical value $z_u = -\Phi^{-1}(u)$, defined as minus the
lower quantile of `gaussianReal 0 1` at level $u$. For $u \in (0, 1)$, it is the unique threshold
satisfying $Q(z_u) = u$. -/
def gaussianCriticalValue (u : ℝ) : ℝ :=
  -(gaussianReal 0 1).quantile u

/-- Defining formula for `Papers.arxiv_1908_02193.gaussianCriticalValue` in terms of
`MeasureTheory.Measure.quantile`. -/
theorem gaussianCriticalValue_def (u : ℝ) :
    gaussianCriticalValue u = -(gaussianReal 0 1).quantile u := by
  rfl

/-- Right-inverse identity $Q(z_u) = u$ for `Papers.arxiv_1908_02193.gaussianCriticalValue` on the
open
unit interval $(0, 1)$. -/
@[simp, grind =]
theorem gaussianQ_gaussianCriticalValue {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    gaussianQ (gaussianCriticalValue u) = u := by
  rw [gaussianCriticalValue_def, gaussianQ_eq_cdf_neg, neg_neg]
  exact Measure.cdf_quantile (gaussianReal 0 1) continuous_cdf_gaussianReal_zero_one hu.1 hu.2

/-- Left-inverse identity recovering any real threshold $x$ from its upper-tail probability
$Q(x)$. -/
@[simp, grind =]
theorem gaussianCriticalValue_gaussianQ (x : ℝ) :
    gaussianCriticalValue (gaussianQ x) = x := by
  have hmem : cdf (gaussianReal 0 1) (-x) ∈ Set.Ioo 0 1 := by
    rw [← gaussianQ_eq_cdf_neg]
    exact ⟨gaussianQ_pos x, gaussianQ_lt_one x⟩
  rw [gaussianCriticalValue_def, gaussianQ_eq_cdf_neg,
    Measure.quantile_cdf (gaussianReal 0 1)
      (strictMono_cdf_gaussianReal_zero_one.strictMonoOn _) hmem,
    neg_neg]

/-- The standard normal upper-tail critical value is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_gaussianCriticalValue :
    StrictAntiOn gaussianCriticalValue (Set.Ioo 0 1) := by
  rw [funext gaussianCriticalValue_def]
  exact (Measure.strictMonoOn_quantile (gaussianReal 0 1) continuous_cdf_gaussianReal_zero_one).neg

/-- The standard normal upper-tail critical value is continuous on $(0, 1)$. -/
theorem continuousOn_gaussianCriticalValue :
    ContinuousOn gaussianCriticalValue (Set.Ioo 0 1) := by
  rw [funext gaussianCriticalValue_def]
  exact (Measure.continuousOn_quantile (gaussianReal 0 1)
    (strictMono_cdf_gaussianReal_zero_one.strictMonoOn _)).neg

/-- As the upper-tail level $u \to 0^+$, the critical value $z_u$ diverges to $+\infty$. -/
theorem tendsto_gaussianCriticalValue_nhdsGT_zero :
    Tendsto gaussianCriticalValue (𝓝[>] 0) atTop := by
  have hq := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
  simp only [one_ne_zero, ↓reduceIte] at hq
  have hbot : Tendsto (gaussianReal 0 1).quantile (𝓝[>] 0) atBot :=
    EReal.tendsto_coe_nhds_bot_iff.mp hq
  rw [funext gaussianCriticalValue_def]
  exact tendsto_neg_atBot_atTop.comp hbot

/-- The Bonferroni one-sided normal critical threshold $z_{\alpha / n}$ for $n$ hypotheses at target
family-wise significance level $\alpha$. -/
def bonferroniThreshold (α : ℝ) (n : ℕ) : ℝ :=
  gaussianCriticalValue (α / (n : ℝ))

/-- Defining formula for `Papers.arxiv_1908_02193.bonferroniThreshold`. -/
theorem bonferroniThreshold_def (α : ℝ) (n : ℕ) :
    bonferroniThreshold α n = gaussianCriticalValue (α / (n : ℝ)) := by
  rfl

/-- Exact upper-tail probability $Q(z_{\alpha / n}) = \alpha / n$ whenever $0 < \alpha < n$. -/
theorem gaussianQ_bonferroniThreshold {α : ℝ} {n : ℕ} (hα : 0 < α) (hn : α < (n : ℝ)) :
    gaussianQ (bonferroniThreshold α n) = α / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα.trans hn
  rw [bonferroniThreshold_def]
  exact gaussianQ_gaussianCriticalValue ⟨div_pos hα hn_pos, (div_lt_one hn_pos).mpr hn⟩

/-- Under Bonferroni scaling, $n\,Q(z_{\alpha / n}) \to \alpha$ as $n \to \infty$ for every
$\alpha > 0$. -/
theorem tendsto_mul_gaussianQ_bonferroniThreshold {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (bonferroniThreshold α n)) atTop (nhds α) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop α)]
    with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (hα.trans hn).ne'
  rw [gaussianQ_bonferroniThreshold hα hn, mul_div_cancel₀ α hn_ne]

/-- Any sequence $\alpha_n$ satisfying $n\,\alpha_n \to \alpha > 0$ eventually lies strictly inside
the open unit interval $(0, 1)$. -/
theorem eventually_mem_Ioo_of_tendsto_mul {αSeq : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α)) :
    ∀ᶠ n in atTop, αSeq n ∈ Set.Ioo 0 1 := by
  have hIoo : Set.Ioo (α / 2) (2 * α) ∈ nhds α := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hlim.eventually hIoo,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2 * α))] with n hn hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := (by positivity : 0 < 2 * α).trans hnat
  have hpos : 0 < αSeq n := pos_of_mul_pos_right ((half_pos hα).trans hn.1) hn_pos.le
  have hlt1 : αSeq n < 1 := by
    have hmul : (n : ℝ) * αSeq n < (n : ℝ) * 1 := by linarith [hn.2]
    exact lt_of_mul_lt_mul_left hmul hn_pos.le
  exact ⟨hpos, hlt1⟩

/-- If $n\,\alpha_n \to \alpha > 0$, the associated upper-tail critical values
$c_n = z_{\alpha_n}$ satisfy $n\,Q(c_n) \to \alpha$. -/
theorem tendsto_mul_gaussianQ_gaussianCriticalValue {αSeq : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (gaussianCriticalValue (αSeq n))) atTop (nhds α) := by
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_Ioo_of_tendsto_mul hα hlim] with n hn
  rw [gaussianQ_gaussianCriticalValue hn]

/-! ### Threshold scaling $c_n \to \infty$ and $c_n^2 = \Theta(\log n)$ -/

private lemma gaussianPDFReal_zero_one_apply (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]

private lemma gaussianPDFReal_div_gaussianPDFReal (x y : ℝ) :
    gaussianPDFReal 0 1 x / gaussianPDFReal 0 1 y = Real.exp ((y ^ 2 - x ^ 2) / 2) := by
  have hsp : (√(2 * π))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gaussianPDFReal_zero_one_apply, gaussianPDFReal_zero_one_apply,
    mul_div_mul_left _ _ hsp, ← Real.exp_sub]
  congr 1
  ring

private lemma tendsto_log_div_sq_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) atTop (nhds 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (sq_nonneg x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    calc
      Real.log x / x ^ 2 ≤ x / x ^ 2 := div_le_div_of_nonneg_right hlog (sq_nonneg x)
      _ = 1 / x := by rw [sq, div_mul_eq_div_div, div_self hx_pos.ne']

/-- If $n\,Q(c_n) \to \alpha$, then the individual upper-tail probability $Q(c_n)$ tends to $0$. -/
theorem tendsto_gaussianQ_threshold_zero {c : ℕ → ℝ} {α : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n ↦ gaussianQ (c n)) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod := hinv.mul hc
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact inv_mul_cancel_left₀ hn_ne (gaussianQ (c n))

/-- If $n\,Q(c_n) \to \alpha$, then the threshold sequence $c_n$ diverges to $+\infty$. -/
theorem tendsto_threshold_atTop {c : ℕ → ℝ} {α : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto c atTop atTop := by
  have hQ0 := tendsto_gaussianQ_threshold_zero hc
  refine tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [hQ0.eventually (eventually_lt_nhds (gaussianQ_pos B))] with n hn
  exact (strictAnti_gaussianQ.lt_iff_gt.mp hn).le

/-- Mills' ratio asymptotic equivalence along a diverging threshold sequence: if
$n\,Q(c_n) \to \alpha$, then $n\,\phi(c_n) / c_n \to \alpha$. -/
theorem tendsto_mul_gaussianPDFReal_div_threshold {c : ℕ → ℝ} {α : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianPDFReal 0 1 (c n) / c n) atTop (nhds α) := by
  have hc_top := tendsto_threshold_atTop hc
  have hR := tendsto_mul_millsRatio_atTop.comp hc_top
  have hdiv := hc.div hR one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hcn
  have hR_ne : millsRatio (c n) ≠ 0 := millsRatio_ne_zero (c n)
  change (n : ℝ) * gaussianQ (c n) / (c n * millsRatio (c n)) =
    (n : ℝ) * gaussianPDFReal 0 1 (c n) / c n
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal (c n)]
  field_simp [hcn.ne', hR_ne]

/-- Sharp logarithmic scaling $c_n^2 / \log n \to 2$ for any threshold sequence satisfying
$n\,Q(c_n) \to \alpha > 0$. -/
theorem tendsto_sq_threshold_div_log {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ c n ^ 2 / Real.log (n : ℝ)) atTop (nhds 2) := by
  have hc_top := tendsto_threshold_atTop hc
  have hsq_top : Tendsto (fun n : ℕ ↦ c n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hc_top
  have hpdf := tendsto_mul_gaussianPDFReal_div_threshold hc
  have hlog_pdf :
      Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n))
        atTop (nhds (Real.log α)) :=
    (Real.continuousAt_log hα.ne').tendsto.comp hpdf
  have hterm1 : Tendsto (fun n : ℕ ↦ Real.log (c n) / c n ^ 2) atTop (nhds 0) :=
    tendsto_log_div_sq_atTop.comp hc_top
  have hterm2 :
      Tendsto (fun n : ℕ ↦
          (Real.log (√(2 * π)) + Real.log ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n)) / c n ^ 2)
        atTop (nhds 0) :=
    (tendsto_const_nhds.add hlog_pdf).div_atTop hsq_top
  have hrec : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / c n ^ 2) atTop (nhds (1 / 2)) := by
    have hsum := (tendsto_const_nhds (x := (1 / 2 : ℝ)).add hterm1).add hterm2
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hc_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hn hcn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsp_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    have hexp_pos : 0 < Real.exp (-c n ^ 2 / 2) := Real.exp_pos _
    have hlog_eq :
        Real.log ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n) =
          Real.log (n : ℝ) - Real.log (√(2 * π)) - c n ^ 2 / 2 - Real.log (c n) := by
      rw [gaussianPDFReal_zero_one_apply,
        Real.log_div (by positivity) hcn.ne',
        Real.log_mul hn_pos.ne' (by positivity),
        Real.log_mul (inv_ne_zero hsp_pos.ne') hexp_pos.ne',
        Real.log_inv, Real.log_exp]
      ring
    have hcsq_ne : c n ^ 2 ≠ 0 := pow_ne_zero 2 hcn.ne'
    rw [hlog_eq]
    field_simp [hcsq_ne]
    ring
  have hinv := hrec.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  norm_num at hinv
  exact hinv

/-- Asymptotic $\Theta$-growth $c_n^2 = \Theta(\log n)$ for any threshold sequence satisfying
$n\,Q(c_n) \to \alpha > 0$. -/
theorem isAsymptoticTheta_sq_threshold_log {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    IsAsymptoticTheta (fun n ↦ c n ^ 2) (fun n ↦ Real.log (n : ℝ)) := by
  refine IsAsymptoticTheta.of_tendsto_div_pos (tendsto_sq_threshold_div_log hα hc) two_pos ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Real.log_nonneg (Nat.one_le_cast.mpr hn)

/-- Mathlib `Asymptotics.IsTheta` formulation of $c_n^2 = \Theta(\log n)$ for any threshold
sequence satisfying $n\,Q(c_n) \to \alpha > 0$. -/
theorem isTheta_sq_threshold_log {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Asymptotics.IsTheta atTop (fun n ↦ c n ^ 2) (fun n ↦ Real.log (n : ℝ)) := by
  refine (isAsymptoticTheta_sq_threshold_log hα hc).isTheta ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Real.log_nonneg (Nat.one_le_cast.mpr hn)

/-! ### Unit tail threshold $d_0(n)$, shift slope $T(\rho)$, and critical latent point $z_0$ -/

/-- The unit-rate Gaussian upper-tail quantile $d_0(n) = z_{1 / n}$, satisfying
$Q(d_0(n)) = 1 / n$ for $n \ge 2$. -/
def unitTailThreshold (n : ℕ) : ℝ :=
  gaussianCriticalValue (1 / (n : ℝ))

/-- Defining formula for `Papers.arxiv_1908_02193.unitTailThreshold`. -/
theorem unitTailThreshold_def (n : ℕ) :
    unitTailThreshold n = gaussianCriticalValue (1 / (n : ℝ)) := by
  rfl

/-- For every $n \ge 2$, the unit-rate threshold satisfies $Q(d_0(n)) = 1 / n$. -/
theorem gaussianQ_unitTailThreshold {n : ℕ} (hn : 2 ≤ n) :
    gaussianQ (unitTailThreshold n) = 1 / (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact gaussianQ_bonferroniThreshold one_pos hn1

/-- Scaled tail convergence $n\,Q(d_0(n)) \to 1$ as $n \to \infty$. -/
theorem tendsto_mul_gaussianQ_unitTailThreshold :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (unitTailThreshold n)) atTop (nhds 1) :=
  tendsto_mul_gaussianQ_bonferroniThreshold one_pos

/-- The unit-rate threshold $d_0(n)$ diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_unitTailThreshold_atTop :
    Tendsto unitTailThreshold atTop atTop :=
  tendsto_threshold_atTop tendsto_mul_gaussianQ_unitTailThreshold

/-- Logarithmic scaling $d_0(n)^2 / \log n \to 2$ of the unit-rate threshold. -/
theorem tendsto_sq_unitTailThreshold_div_log :
    Tendsto (fun n : ℕ ↦ unitTailThreshold n ^ 2 / Real.log (n : ℝ)) atTop (nhds 2) :=
  tendsto_sq_threshold_div_log one_pos tendsto_mul_gaussianQ_unitTailThreshold

private lemma tendsto_div_unitTailThreshold_of_pos {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n ↦ c n / unitTailThreshold n) atTop (nhds 1) := by
  have hc_top := tendsto_threshold_atTop hc
  have hd_top := tendsto_unitTailThreshold_atTop
  have hsq_quot :
      Tendsto (fun n : ℕ ↦ (c n ^ 2 / Real.log (n : ℝ)) /
          (unitTailThreshold n ^ 2 / Real.log (n : ℝ))) atTop (nhds (2 / 2)) :=
    (tendsto_sq_threshold_div_log hα hc).div tendsto_sq_unitTailThreshold_div_log two_ne_zero
  rw [div_self two_ne_zero] at hsq_quot
  have hsq : Tendsto (fun n : ℕ ↦ (c n / unitTailThreshold n) ^ 2) atTop (nhds 1) := by
    refine hsq_quot.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hd_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hn hdn
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [div_pow, div_div_div_cancel_right₀ hlog_pos.ne']
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
    hd_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hcn hdn
  exact Real.sqrt_sq (div_nonneg hcn.le hdn.le)

private lemma tendsto_sq_sub_sq_unitTailThreshold_of_pos {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n ↦ c n ^ 2 - unitTailThreshold n ^ 2) atTop (nhds (2 * Real.log (1 / α))) := by
  have hc_top := tendsto_threshold_atTop hc
  have hd_top := tendsto_unitTailThreshold_atTop
  have hpdf_c := tendsto_mul_gaussianPDFReal_div_threshold hc
  have hpdf_d := tendsto_mul_gaussianPDFReal_div_threshold tendsto_mul_gaussianQ_unitTailThreshold
  have hquot :
      Tendsto (fun n : ℕ ↦
          ((n : ℝ) * gaussianPDFReal 0 1 (unitTailThreshold n) / unitTailThreshold n) /
            ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n)) atTop (nhds (1 / α)) :=
    hpdf_d.div hpdf_c hα.ne'
  have hlog_quot :
      Tendsto (fun n : ℕ ↦ Real.log (
          ((n : ℝ) * gaussianPDFReal 0 1 (unitTailThreshold n) / unitTailThreshold n) /
            ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n)))
        atTop (nhds (Real.log (1 / α))) :=
    (Real.continuousAt_log (div_pos one_pos hα).ne').tendsto.comp hquot
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.log (c n / unitTailThreshold n)) atTop (nhds 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
      (tendsto_div_unitTailThreshold_of_pos hα hc)
    rwa [Real.log_one] at h
  have hdiff := (hlog_quot.sub hlog_ratio).const_mul 2
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
    hd_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hcn hdn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsp_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hexp_eq :
      ((n : ℝ) * gaussianPDFReal 0 1 (unitTailThreshold n) / unitTailThreshold n) /
        ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n) =
        (c n / unitTailThreshold n) *
          Real.exp ((c n ^ 2 - unitTailThreshold n ^ 2) / 2) := by
    rw [gaussianPDFReal_zero_one_apply, gaussianPDFReal_zero_one_apply,
      show (c n ^ 2 - unitTailThreshold n ^ 2) / 2 =
        -unitTailThreshold n ^ 2 / 2 - (-c n ^ 2 / 2) by ring,
      Real.exp_sub]
    have hexpc : Real.exp (-c n ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hn_pos.ne', hsp_pos.ne', hcn.ne', hdn.ne', hexpc]
  change 2 * (Real.log (((n : ℝ) * gaussianPDFReal 0 1 (unitTailThreshold n) /
      unitTailThreshold n) / ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n)) -
    Real.log (c n / unitTailThreshold n)) = c n ^ 2 - unitTailThreshold n ^ 2
  rw [hexp_eq, Real.log_mul (div_pos hcn hdn).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma tendsto_sub_unitTailThreshold_of_pos {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n ↦ c n - unitTailThreshold n) atTop (nhds 0) := by
  have hsum_top : Tendsto (fun n ↦ c n + unitTailThreshold n) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [(tendsto_threshold_atTop hc).eventually (eventually_ge_atTop B),
      tendsto_unitTailThreshold_atTop.eventually (eventually_ge_atTop 0)] with n hcB hd0
    linarith
  have hquot := (tendsto_sq_sub_sq_unitTailThreshold_of_pos hα hc).div_atTop hsum_top
  refine hquot.congr' ?_
  filter_upwards [(tendsto_threshold_atTop hc).eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_unitTailThreshold_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hcn hdn
  have hpos : c n + unitTailThreshold n ≠ 0 := by linarith
  change (c n ^ 2 - unitTailThreshold n ^ 2) / (c n + unitTailThreshold n) =
    c n - unitTailThreshold n
  rw [show c n ^ 2 - unitTailThreshold n ^ 2 =
      (c n - unitTailThreshold n) * (c n + unitTailThreshold n) by ring,
    mul_div_cancel_right₀ _ hpos]

/-- Asymptotic equivalence $c_n / d_0(n) \to 1$ between any threshold sequence with
$n\,Q(c_n) \to \alpha \in (0, 1)$ and the unit-rate threshold $d_0(n)$. -/
theorem tendsto_threshold_div_unitTailThreshold {c : ℕ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n ↦ c n / unitTailThreshold n) atTop (nhds 1) :=
  tendsto_div_unitTailThreshold_of_pos hα.1 hc

/-- Squared-threshold difference limit $c_n^2 - d_0(n)^2 \to 2\log(1 / \alpha)$ for
$n\,Q(c_n) \to \alpha \in (0, 1)$. -/
theorem tendsto_sq_sub_sq_unitTailThreshold {c : ℕ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n ↦ c n ^ 2 - unitTailThreshold n ^ 2) atTop (nhds (2 * Real.log (1 / α))) :=
  tendsto_sq_sub_sq_unitTailThreshold_of_pos hα.1 hc

/-- When $n\,Q(c_n) \to \alpha \in (0, 1)$, the threshold $c_n$ eventually strictly exceeds the
unit-rate threshold $d_0(n)$. -/
theorem eventually_unitTailThreshold_lt_threshold {c : ℕ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    ∀ᶠ n in atTop, unitTailThreshold n < c n := by
  filter_upwards [eventually_ge_atTop 2, hc.eventually (eventually_lt_nhds hα.2)] with n hn hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hQ : gaussianQ (c n) < gaussianQ (unitTailThreshold n) := by
    rw [gaussianQ_unitTailThreshold hn, lt_div_iff₀ hn_pos, mul_comm]
    exact hlt
  exact strictAnti_gaussianQ.lt_iff_gt.mp hQ

/-- Linear-threshold difference limit $c_n - d_0(n) \to 0$ for
$n\,Q(c_n) \to \alpha \in (0, 1)$. -/
theorem tendsto_sub_unitTailThreshold {c : ℕ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n ↦ c n - unitTailThreshold n) atTop (nhds 0) :=
  tendsto_sub_unitTailThreshold_of_pos hα.1 hc

/-- The sharp linear shift coefficient $T(\rho) = \sqrt{\rho} / (1 + \sqrt{1 - \rho})$ governing
the asymptotic location $z_0 \sim -T(\rho)\,c_n$ of the critical latent conditioning point under
equicorrelation $\rho$. -/
def equicorrelatedShiftSlope (ρ : ℝ) : ℝ :=
  √ρ / (1 + √(1 - ρ))

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedShiftSlope`. -/
theorem equicorrelatedShiftSlope_def (ρ : ℝ) :
    equicorrelatedShiftSlope ρ = √ρ / (1 + √(1 - ρ)) := by
  rfl

/-- Rationalization identity $(1 - \sqrt{1 - \rho}) / \sqrt{\rho} =
\sqrt{\rho} / (1 + \sqrt{1 - \rho})$ on $(0, 1]$. -/
theorem one_sub_sqrt_one_sub_div_sqrt_eq {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (1 - √(1 - ρ)) / √ρ = equicorrelatedShiftSlope ρ := by
  have hsρ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ₀).ne'
  have hden : 1 + √(1 - ρ) ≠ 0 := by positivity
  rw [equicorrelatedShiftSlope_def, div_eq_div_iff hsρ hden]
  linear_combination -Real.sq_sqrt hρ₀.le - Real.sq_sqrt (sub_nonneg.mpr hρ₁)

/-- Strict positivity of `Papers.arxiv_1908_02193.equicorrelatedShiftSlope` on $(0, 1]$. -/
theorem equicorrelatedShiftSlope_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    0 < equicorrelatedShiftSlope ρ := by
  rw [← one_sub_sqrt_one_sub_div_sqrt_eq hρ₀ hρ₁]
  have hs_lt : √(1 - ρ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  exact div_pos (sub_pos.mpr hs_lt) (Real.sqrt_pos.mpr hρ₀)

/-- The critical latent conditioning value $z_0 = (\sqrt{1 - \rho}\,d_0(n) - c) / \sqrt{\rho}$ at
which the conditional upper-tail probability equals $1 / n$. -/
def criticalLatentPoint (ρ c : ℝ) (n : ℕ) : ℝ :=
  (√(1 - ρ) * unitTailThreshold n - c) / √ρ

/-- Defining formula for `Papers.arxiv_1908_02193.criticalLatentPoint`. -/
theorem criticalLatentPoint_def (ρ c : ℝ) (n : ℕ) :
    criticalLatentPoint ρ c n = (√(1 - ρ) * unitTailThreshold n - c) / √ρ := by
  rfl

/-- Affine standardization at `Papers.arxiv_1908_02193.criticalLatentPoint` recovers
`Papers.arxiv_1908_02193.unitTailThreshold` for every $\rho \in (0, 1)$. -/
theorem shift_criticalLatentPoint {ρ c : ℝ} {n : ℕ} (hρ : ρ ∈ Set.Ioo 0 1) :
    (c + √ρ * criticalLatentPoint ρ c n) / √(1 - ρ) = unitTailThreshold n := by
  have hsρ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ.1).ne'
  have hs1ρ : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hρ.2)).ne'
  rw [criticalLatentPoint_def, mul_div_cancel₀ _ hsρ]
  field_simp [hs1ρ]
  ring

/-- At `Papers.arxiv_1908_02193.criticalLatentPoint`, the standardized Gaussian upper-tail
probability is
exact: $Q((c + \sqrt{\rho}\,z_0) / \sqrt{1 - \rho}) = 1 / n$ for $\rho \in (0, 1)$ and $n \ge 2$. -/
theorem gaussianQ_shift_criticalLatentPoint {ρ c : ℝ} {n : ℕ} (hρ : ρ ∈ Set.Ioo 0 1)
    (hn : 2 ≤ n) :
    gaussianQ ((c + √ρ * criticalLatentPoint ρ c n) / √(1 - ρ)) = 1 / (n : ℝ) := by
  rw [shift_criticalLatentPoint hρ]
  exact gaussianQ_unitTailThreshold hn

/-- Sharp linear asymptotic $z_0 + c_n\,T(\rho) \to 0$ as $n \to \infty$ for every
$\rho \in (0, 1)$ and every threshold sequence with $n\,Q(c_n) \to \alpha \in (0, 1)$. -/
theorem tendsto_criticalLatentPoint_add_mul_shiftSlope {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ criticalLatentPoint ρ (c n) n + c n * equicorrelatedShiftSlope ρ)
      atTop (nhds 0) := by
  have hsub := (tendsto_sub_unitTailThreshold hα hc).const_mul (-(√(1 - ρ) / √ρ))
  rw [mul_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  have hsρ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ.1).ne'
  rw [criticalLatentPoint_def, ← one_sub_sqrt_one_sub_div_sqrt_eq hρ.1 hρ.2.le]
  field_simp [hsρ]
  ring

/-- With the un-rationalized coefficient $1 / (1 + \sqrt{1 - \rho})$ in place of
`Papers.arxiv_1908_02193.equicorrelatedShiftSlope`, the combination
$z_0 + c_n / (1 + \sqrt{1 - \rho})$ diverges to $+\infty$ for every $\rho \in (0, 1)$. -/
theorem tendsto_criticalLatentPoint_add_printed_atTop {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ criticalLatentPoint ρ (c n) n + c n * (1 / (1 + √(1 - ρ))))
      atTop atTop := by
  have hzero := tendsto_criticalLatentPoint_add_mul_shiftSlope hα hc hρ
  have hδ_pos : 0 < (1 - √ρ) / (1 + √(1 - ρ)) := by
    have hs_lt : √ρ < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith [hρ.2]
    exact div_pos (sub_pos.mpr hs_lt) (by positivity)
  have hdrift : Tendsto (fun n ↦ c n * ((1 - √ρ) / (1 + √(1 - ρ)))) atTop atTop :=
    (tendsto_threshold_atTop hc).atTop_mul_const hδ_pos
  refine (hzero.add_atTop hdrift).congr fun n ↦ ?_
  rw [equicorrelatedShiftSlope_def]
  have hden : 1 + √(1 - ρ) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- For every $\rho \in (0, 1)$, the combination $z_0 + c_n / (1 + \sqrt{1 - \rho})$ does not
converge to $0$ as $n \to \infty$. -/
theorem not_tendsto_criticalLatentPoint_add_printed_zero {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) :
    ¬ Tendsto (fun n ↦ criticalLatentPoint ρ (c n) n + c n * (1 / (1 + √(1 - ρ))))
      atTop (nhds 0) :=
  not_tendsto_nhds_of_tendsto_atTop (tendsto_criticalLatentPoint_add_printed_atTop hα hc hρ) 0

private lemma tendsto_pow_mul_exp_neg_const_mul_sq_atTop (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-β * x ^ 2)) atTop (nhds 0) := by
  have hlin : Tendsto (fun x : ℝ ↦ β⁻¹ ^ k * ((β * x) ^ k * Real.exp (-(β * x))))
      atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hβ)
    have h2 := h1.const_mul (β⁻¹ ^ k)
    rwa [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ hlin
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (pow_nonneg hx k) (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 ≤ x := zero_le_one.trans hx
    have hx_sq : x ≤ x ^ 2 := by nlinarith
    have hexp : Real.exp (-β * x ^ 2) ≤ Real.exp (-(β * x)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : β * x ≤ β * x ^ 2 := mul_le_mul_of_nonneg_left hx_sq hβ.le
      linarith
    have hβx : x ^ k = β⁻¹ ^ k * (β * x) ^ k := by
      rw [← mul_pow, inv_mul_cancel_left₀ hβ.ne']
    calc
      x ^ k * Real.exp (-β * x ^ 2) ≤ x ^ k * Real.exp (-(β * x)) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg hx_pos k)
      _ = β⁻¹ ^ k * ((β * x) ^ k * Real.exp (-(β * x))) := by
        rw [hβx, mul_assoc]

/-- Super-polynomial Gaussian density decay $c_{n_m}^k\,\phi(z_0(\rho_m, c_{n_m}, n_m)) \to 0$
along any index sequence $n_m \to \infty$ and correlation sequence
$\rho_m \to \rho_0 \in (0, 1)$. -/
theorem tendsto_pow_mul_gaussianPDFReal_criticalLatentPoint {c : ℕ → ℝ} {α : ℝ}
    {nSeq : ℕ → ℕ} {ρSeq : ℕ → ℝ} {ρ₀ : ℝ}
    (hnSeq : Tendsto nSeq atTop atTop) (hρSeq : Tendsto ρSeq atTop (nhds ρ₀))
    (hρ₀ : ρ₀ ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) (k : ℕ) :
    Tendsto (fun m ↦
        c (nSeq m) ^ k * gaussianPDFReal 0 1 (criticalLatentPoint (ρSeq m) (c (nSeq m)) (nSeq m)))
      atTop (nhds 0) := by
  have hc_sub : Tendsto (fun m ↦ c (nSeq m)) atTop atTop :=
    (tendsto_threshold_atTop hc).comp hnSeq
  have hd_div_c : Tendsto (fun m ↦ unitTailThreshold (nSeq m) / c (nSeq m)) atTop (nhds 1) := by
    have h := ((tendsto_threshold_div_unitTailThreshold hα hc).comp hnSeq).inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun m ↦ inv_div (c (nSeq m)) (unitTailThreshold (nSeq m))
  have hsρ : Tendsto (fun m ↦ √(ρSeq m)) atTop (nhds (√ρ₀)) :=
    (Real.continuous_sqrt.tendsto ρ₀).comp hρSeq
  have hs1ρ : Tendsto (fun m ↦ √(1 - ρSeq m)) atTop (nhds (√(1 - ρ₀))) :=
    (Real.continuous_sqrt.tendsto (1 - ρ₀)).comp (tendsto_const_nhds.sub hρSeq)
  have hslope_lim :
      Tendsto (fun m ↦ (√(1 - ρSeq m) * (unitTailThreshold (nSeq m) / c (nSeq m)) - 1) /
          √(ρSeq m))
        atTop (nhds (-equicorrelatedShiftSlope ρ₀)) := by
    have h := ((hs1ρ.mul hd_div_c).sub (tendsto_const_nhds (x := (1 : ℝ)))).div hsρ
      (Real.sqrt_pos.mpr hρ₀.1).ne'
    have hlim_eq : (√(1 - ρ₀) * 1 - 1) / √ρ₀ = -equicorrelatedShiftSlope ρ₀ := by
      rw [mul_one, ← one_sub_sqrt_one_sub_div_sqrt_eq hρ₀.1 hρ₀.2.le]
      ring
    rwa [hlim_eq] at h
  have hslope_pos : 0 < equicorrelatedShiftSlope ρ₀ :=
    equicorrelatedShiftSlope_pos hρ₀.1 hρ₀.2.le
  set τ : ℝ := equicorrelatedShiftSlope ρ₀ / 2
  have hτ_pos : 0 < τ := half_pos hslope_pos
  have hneg_lt : -equicorrelatedShiftSlope ρ₀ < -τ := by
    change -equicorrelatedShiftSlope ρ₀ < -(equicorrelatedShiftSlope ρ₀ / 2)
    linarith
  have hmaj :
      Tendsto (fun m ↦ (√(2 * π))⁻¹ *
          (c (nSeq m) ^ k * Real.exp (-(τ ^ 2 / 2) * c (nSeq m) ^ 2)))
        atTop (nhds 0) := by
    have h := ((tendsto_pow_mul_exp_neg_const_mul_sq_atTop k (by positivity : 0 < τ ^ 2 / 2)).comp
      hc_sub).const_mul (√(2 * π))⁻¹
    rwa [mul_zero] at h
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [hc_sub.eventually (eventually_gt_atTop (0 : ℝ))] with m hcm
    exact mul_nonneg (pow_nonneg hcm.le k) (gaussianPDFReal_nonneg 0 1 _)
  · filter_upwards [hc_sub.eventually (eventually_gt_atTop (0 : ℝ)),
      hslope_lim.eventually (eventually_lt_nhds hneg_lt)] with m hcm hzm
    set zm := criticalLatentPoint (ρSeq m) (c (nSeq m)) (nSeq m)
    have hzm_div : zm / c (nSeq m) =
        (√(1 - ρSeq m) * (unitTailThreshold (nSeq m) / c (nSeq m)) - 1) / √(ρSeq m) := by
      dsimp only [zm]
      rw [criticalLatentPoint_def, div_right_comm, sub_div, mul_div_assoc, div_self hcm.ne']
    rw [← hzm_div] at hzm
    have hzm_le : zm ≤ -τ * c (nSeq m) := ((div_lt_iff₀ hcm).mp hzm).le
    have hsq_ge : τ ^ 2 * c (nSeq m) ^ 2 ≤ zm ^ 2 := by
      have hneg_pos : 0 < τ * c (nSeq m) := mul_pos hτ_pos hcm
      nlinarith
    have hexp_le : Real.exp (-zm ^ 2 / 2) ≤ Real.exp (-(τ ^ 2 / 2) * c (nSeq m) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [gaussianPDFReal_zero_one_apply]
    calc
      c (nSeq m) ^ k * ((√(2 * π))⁻¹ * Real.exp (-zm ^ 2 / 2)) =
          (√(2 * π))⁻¹ * (c (nSeq m) ^ k * Real.exp (-zm ^ 2 / 2)) := by ring
      _ ≤ (√(2 * π))⁻¹ * (c (nSeq m) ^ k * Real.exp (-(τ ^ 2 / 2) * c (nSeq m) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hcm.le k))
            (by positivity)

/-! ### Rescaled tail quantile $d_n(u)$ and uniform two-regime Gaussian dominating bound -/

/-- The rescaled upper-tail Gaussian quantile $d_n(u) = z_{u / n}$, satisfying
$Q(d_n(u)) = u / n$ whenever $0 < u < n$. -/
def scaledTailThreshold (n : ℕ) (u : ℝ) : ℝ :=
  gaussianCriticalValue (u / (n : ℝ))

/-- Defining formula for `Papers.arxiv_1908_02193.scaledTailThreshold`. -/
theorem scaledTailThreshold_def (n : ℕ) (u : ℝ) :
    scaledTailThreshold n u = gaussianCriticalValue (u / (n : ℝ)) := by
  rfl

/-- Exact upper-tail probability $Q(d_n(u)) = u / n$ for $0 < u < n$. -/
theorem gaussianQ_scaledTailThreshold {n : ℕ} {u : ℝ} (hu₀ : 0 < u) (hun : u < (n : ℝ)) :
    gaussianQ (scaledTailThreshold n u) = u / (n : ℝ) :=
  gaussianQ_bonferroniThreshold hu₀ hun

@[simp, grind =]
theorem scaledTailThreshold_one (n : ℕ) :
    scaledTailThreshold n 1 = unitTailThreshold n := by
  rfl

/-- For $1 \le u < n$, the rescaled quantile satisfies $d_n(u) \le d_0(n)$. -/
theorem scaledTailThreshold_le_unitTailThreshold {n : ℕ} {u : ℝ} (hu₁ : 1 ≤ u)
    (hun : u < (n : ℝ)) :
    scaledTailThreshold n u ≤ unitTailThreshold n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := (zero_lt_one.trans_le hu₁).trans hun
  have h1_mem : 1 / (n : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos one_pos hn_pos, (div_lt_one hn_pos).mpr (hu₁.trans_lt hun)⟩
  have hu_mem : u / (n : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos (zero_lt_one.trans_le hu₁) hn_pos, (div_lt_one hn_pos).mpr hun⟩
  exact strictAntiOn_gaussianCriticalValue.antitoneOn h1_mem hu_mem
    (div_le_div_of_nonneg_right hu₁ hn_pos.le)

/-- For $0 < u < 1$ and $n \ge 2$, the rescaled quantile strictly exceeds the unit-rate threshold:
$d_0(n) < d_n(u)$. -/
theorem unitTailThreshold_lt_scaledTailThreshold {n : ℕ} {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1)
    (hn : 2 ≤ n) :
    unitTailThreshold n < scaledTailThreshold n u := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  have hu_mem : u / (n : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hu₀ hn_pos, (div_lt_one hn_pos).mpr (hu₁.trans hn1)⟩
  have h1_mem : 1 / (n : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos one_pos hn_pos, (div_lt_one hn_pos).mpr hn1⟩
  exact strictAntiOn_gaussianCriticalValue hu_mem h1_mem (div_lt_div_of_pos_right hu₁ hn_pos)

/-- For every fixed $u > 0$, the rescaled quantile $d_n(u)$ diverges to $+\infty$ as
$n \to \infty$. -/
theorem tendsto_scaledTailThreshold_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n ↦ scaledTailThreshold n u) atTop atTop :=
  tendsto_threshold_atTop (tendsto_mul_gaussianQ_bonferroniThreshold hu)

/-- For every fixed $u > 0$, $d_n(u) / d_0(n) \to 1$ as $n \to \infty$. -/
theorem tendsto_scaledTailThreshold_div_unitTailThreshold {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n ↦ scaledTailThreshold n u / unitTailThreshold n) atTop (nhds 1) :=
  tendsto_div_unitTailThreshold_of_pos hu (tendsto_mul_gaussianQ_bonferroniThreshold hu)

/-- Squared-quantile difference limit $d_n(u)^2 - d_0(n)^2 \to -2\log u$ for fixed $u > 0$. -/
theorem tendsto_sq_scaledTailThreshold_sub_sq_unitTailThreshold {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦ scaledTailThreshold n u ^ 2 - unitTailThreshold n ^ 2)
      atTop (nhds (-2 * Real.log u)) := by
  have h := tendsto_sq_sub_sq_unitTailThreshold_of_pos hu
    (tendsto_mul_gaussianQ_bonferroniThreshold hu)
  rwa [one_div, Real.log_inv, show 2 * -Real.log u = -2 * Real.log u by ring] at h

/-- Scaled linear difference limit $d_0(n)\,(d_n(u) - d_0(n)) \to -\log u$ for fixed $u > 0$. -/
theorem tendsto_mul_scaledTailThreshold_sub_unitTailThreshold {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦ unitTailThreshold n * (scaledTailThreshold n u - unitTailThreshold n))
      atTop (nhds (-Real.log u)) := by
  have hsq := tendsto_sq_scaledTailThreshold_sub_sq_unitTailThreshold hu
  have hden : Tendsto (fun n : ℕ ↦ scaledTailThreshold n u / unitTailThreshold n + 1)
      atTop (nhds (1 + 1)) :=
    (tendsto_scaledTailThreshold_div_unitTailThreshold hu).add tendsto_const_nhds
  have hquot :
      Tendsto (fun n : ℕ ↦ (scaledTailThreshold n u ^ 2 - unitTailThreshold n ^ 2) /
          (scaledTailThreshold n u / unitTailThreshold n + 1))
        atTop (nhds (-Real.log u)) := by
    have h := hsq.div hden (by norm_num : (1 : ℝ) + 1 ≠ 0)
    rwa [show (-2 * Real.log u) / (1 + 1) = -Real.log u by ring] at h
  refine hquot.congr' ?_
  filter_upwards [(tendsto_scaledTailThreshold_atTop hu).eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_unitTailThreshold_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hsn hdn
  have hsum_ne : scaledTailThreshold n u + unitTailThreshold n ≠ 0 := by linarith
  change (scaledTailThreshold n u ^ 2 - unitTailThreshold n ^ 2) /
      (scaledTailThreshold n u / unitTailThreshold n + 1) =
    unitTailThreshold n * (scaledTailThreshold n u - unitTailThreshold n)
  field_simp [hdn.ne', hsum_ne]
  ring

/-- Linear difference limit $d_n(u) - d_0(n) \to 0$ for fixed $u > 0$. -/
theorem tendsto_scaledTailThreshold_sub_unitTailThreshold {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦ scaledTailThreshold n u - unitTailThreshold n) atTop (nhds 0) :=
  tendsto_sub_unitTailThreshold_of_pos hu (tendsto_mul_gaussianQ_bonferroniThreshold hu)

private lemma latent_sq_diff_eq {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c d d₀ : ℝ) :
    (((√(1 - ρ) * d₀ - c) / √ρ) ^ 2 - ((√(1 - ρ) * d - c) / √ρ) ^ 2) / 2 =
      (√(1 - ρ) / (1 + √(1 - ρ))) * ((d ^ 2 - d₀ ^ 2) / 2) -
        (√(1 - ρ) / (2 * ρ)) * (d - d₀) ^ 2 +
        (√(1 - ρ) / ρ) * (c - d₀) * (d - d₀) := by
  set s : ℝ := √(1 - ρ)
  have hρ_ne : ρ ≠ 0 := hρ.1.ne'
  have hsρ_sq : (√ρ) ^ 2 = ρ := Real.sq_sqrt hρ.1.le
  have hs_sq : s ^ 2 = 1 - ρ := Real.sq_sqrt (sub_nonneg.mpr hρ.2.le)
  have hρ_eq : ρ = 1 - s ^ 2 := by linarith [hs_sq]
  have h1s : 1 + s ≠ 0 := by positivity
  have h1ms2 : 1 - s ^ 2 ≠ 0 := by rwa [← hρ_eq]
  rw [div_pow, div_pow, hsρ_sq, hρ_eq]
  field_simp [h1s, h1ms2]
  ring

/-- Pointwise limit of the latent Gaussian density ratio
$\phi((\sqrt{1 - \rho}\,d_n(u) - c_n) / \sqrt{\rho}) / \phi(z_0) \to
u^{-\sqrt{1 - \rho} / (1 + \sqrt{1 - \rho})}$ for fixed $\rho \in (0, 1)$ and $u > 0$. -/
theorem tendsto_gaussianPDFReal_latent_div_critical {c : ℕ → ℝ} {α ρ u : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦
        gaussianPDFReal 0 1 ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) /
          gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n))
      atTop (nhds (u ^ (-√(1 - ρ) / (1 + √(1 - ρ))))) := by
  set γ : ℝ := √(1 - ρ) / (1 + √(1 - ρ))
  have hterm1 : Tendsto (fun n : ℕ ↦ γ * ((scaledTailThreshold n u ^ 2 -
      unitTailThreshold n ^ 2) / 2)) atTop (nhds (γ * (-Real.log u))) := by
    have h := (tendsto_sq_scaledTailThreshold_sub_sq_unitTailThreshold hu).div_const 2
    rw [show -2 * Real.log u / 2 = -Real.log u by ring] at h
    exact h.const_mul γ
  have hΔ : Tendsto (fun n : ℕ ↦ scaledTailThreshold n u - unitTailThreshold n)
      atTop (nhds 0) :=
    tendsto_scaledTailThreshold_sub_unitTailThreshold hu
  have hterm2 : Tendsto (fun n : ℕ ↦ (√(1 - ρ) / (2 * ρ)) *
      (scaledTailThreshold n u - unitTailThreshold n) ^ 2) atTop (nhds 0) := by
    simpa using (hΔ.pow 2).const_mul (√(1 - ρ) / (2 * ρ))
  have hterm3 : Tendsto (fun n : ℕ ↦ (√(1 - ρ) / ρ) * (c n - unitTailThreshold n) *
      (scaledTailThreshold n u - unitTailThreshold n)) atTop (nhds 0) := by
    simpa using (((tendsto_sub_unitTailThreshold hα hc).const_mul (√(1 - ρ) / ρ)).mul hΔ)
  have hexp_arg : Tendsto (fun n : ℕ ↦
      γ * ((scaledTailThreshold n u ^ 2 - unitTailThreshold n ^ 2) / 2) -
        (√(1 - ρ) / (2 * ρ)) * (scaledTailThreshold n u - unitTailThreshold n) ^ 2 +
        (√(1 - ρ) / ρ) * (c n - unitTailThreshold n) *
          (scaledTailThreshold n u - unitTailThreshold n))
      atTop (nhds (γ * (-Real.log u))) := by
    simpa using (hterm1.sub hterm2).add hterm3
  have hexp := (Real.continuous_exp.tendsto (γ * (-Real.log u))).comp hexp_arg
  have hlim_eq : Real.exp (γ * (-Real.log u)) = u ^ (-√(1 - ρ) / (1 + √(1 - ρ))) := by
    rw [Real.rpow_def_of_pos hu]
    congr 1
    dsimp only [γ]
    ring
  rw [hlim_eq] at hexp
  refine hexp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, γ]
  rw [gaussianPDFReal_div_gaussianPDFReal, criticalLatentPoint_def, latent_sq_diff_eq hρ]

private lemma latent_exp_bound_regime_ge_one {b ρ c d d₀ κ : ℝ}
    (hb : b < 1) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ b)
    (hd₀_pos : 0 < d₀) (hd₀_lt_c : d₀ < c) (hd_le : d ≤ d₀)
    (hκ : κ ≤ (1 - b) / (2 * b)) :
    Real.exp ((((√(1 - ρ) * d₀ - c) / √ρ) ^ 2 - ((√(1 - ρ) * d - c) / √ρ) ^ 2) / 2) ≤
      Real.exp (-κ * (d - d₀) ^ 2) := by
  have hρ_lt1 : ρ < 1 := hρ_le.trans_lt hb
  have h1ρ_nonneg : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_lt1.le
  have hs1_lt : √(1 - ρ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  set z₀ := (√(1 - ρ) * d₀ - c) / √ρ
  set w := (√(1 - ρ) / √ρ) * (d - d₀)
  have hz₀_neg : z₀ < 0 := by
    dsimp only [z₀]
    refine div_neg_of_neg_of_pos ?_ (Real.sqrt_pos.mpr hρ_pos)
    have hsd₀ : √(1 - ρ) * d₀ < 1 * d₀ := mul_lt_mul_of_pos_right hs1_lt hd₀_pos
    linarith
  have hw_nonpos : w ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hd_le)
  have hz_eq : (√(1 - ρ) * d - c) / √ρ = z₀ + w := by
    dsimp only [z₀, w]
    ring
  have hw_sq : w ^ 2 = ((1 - ρ) / ρ) * (d - d₀) ^ 2 := by
    dsimp only [w]
    rw [mul_pow, div_pow, Real.sq_sqrt h1ρ_nonneg, Real.sq_sqrt hρ_pos.le]
  have hprod_nonneg : 0 ≤ z₀ * w := mul_nonneg_of_nonpos_of_nonpos hz₀_neg.le hw_nonpos
  have hexpand : (z₀ ^ 2 - (z₀ + w) ^ 2) / 2 = -(z₀ * w) - w ^ 2 / 2 := by ring
  have hκ_le_ρ : κ ≤ (1 - ρ) / (2 * ρ) := by
    refine hκ.trans ?_
    exact div_le_div₀ h1ρ_nonneg (by linarith) (mul_pos two_pos hρ_pos) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  rw [hz_eq, hexpand]
  have hw_half : -((1 - ρ) / (2 * ρ)) * (d - d₀) ^ 2 = -(w ^ 2 / 2) := by
    rw [hw_sq]
    ring
  have hmon : -((1 - ρ) / (2 * ρ)) * (d - d₀) ^ 2 ≤ -κ * (d - d₀) ^ 2 := by
    nlinarith [sq_nonneg (d - d₀)]
  linarith

private lemma latent_exp_bound_regime_lt_one {a b ρ c d d₀ κ κ₂ : ℝ}
    (ha : 0 < a) (hb : b < 1) (hρa : a ≤ ρ) (hρb : ρ ≤ b)
    (hd_gt : d₀ < d) (hd₀_pos : 0 < d₀)
    (hκ₂_def : κ₂ = √(1 - b) / (4 * b)) (hκ : κ ≤ κ₂) :
    Real.exp ((((√(1 - ρ) * d₀ - c) / √ρ) ^ 2 - ((√(1 - ρ) * d - c) / √ρ) ^ 2) / 2) ≤
      Real.exp ((d ^ 2 - d₀ ^ 2) / 4) *
        Real.exp ((c - d₀) ^ 2 / (4 * a ^ 2 * κ₂)) *
        Real.exp (-κ * (d - d₀) ^ 2) := by
  have hρ_pos : 0 < ρ := ha.trans_le hρa
  have hρ_lt1 : ρ < 1 := hρb.trans_lt hb
  have hb_pos : 0 < b := hρ_pos.trans_le hρb
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb
  have hκ₂_pos : 0 < κ₂ := by rw [hκ₂_def]; positivity
  set s : ℝ := √(1 - ρ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hρ_lt1)
  have hs_lt1 : s < 1 := by
    dsimp only [s]
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hγ_le : s / (1 + s) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hsq_diff_pos : 0 < (d ^ 2 - d₀ ^ 2) / 2 := by nlinarith
  have hfirst : (s / (1 + s)) * ((d ^ 2 - d₀ ^ 2) / 2) ≤ (d ^ 2 - d₀ ^ 2) / 4 := by
    nlinarith
  have hs_ge : √(1 - b) ≤ s := Real.sqrt_le_sqrt (by linarith)
  have h2κ₂_le : 2 * κ₂ ≤ s / (2 * ρ) := by
    rw [hκ₂_def, show 2 * (√(1 - b) / (4 * b)) = √(1 - b) / (2 * b) by ring]
    exact div_le_div₀ hs_pos.le hs_ge (mul_pos two_pos hρ_pos) (by linarith)
  have hs_div_ρ_le : s / ρ ≤ 1 / a := div_le_div₀ zero_le_one hs_lt1.le ha hρa
  set Δ := d - d₀
  have hcs :
      -κ₂ * Δ ^ 2 + (s / ρ) * (c - d₀) * Δ ≤
        (s / ρ) ^ 2 * (c - d₀) ^ 2 / (4 * κ₂) := by
    have hsq0 : 0 ≤ (2 * κ₂ * Δ - (s / ρ) * (c - d₀)) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ (by positivity : 0 < 4 * κ₂)]
    nlinarith
  have hcoef_le :
      (s / ρ) ^ 2 * (c - d₀) ^ 2 / (4 * κ₂) ≤ (c - d₀) ^ 2 / (4 * a ^ 2 * κ₂) := by
    have hsρ_nonneg : 0 ≤ s / ρ := div_nonneg hs_pos.le hρ_pos.le
    have hsq_le : (s / ρ) ^ 2 ≤ a⁻¹ ^ 2 := by
      rw [one_div] at hs_div_ρ_le
      exact pow_le_pow_left₀ hsρ_nonneg hs_div_ρ_le 2
    have hmul_le : (s / ρ) ^ 2 * (c - d₀) ^ 2 ≤ a⁻¹ ^ 2 * (c - d₀) ^ 2 :=
      mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    have hrhs_eq : a⁻¹ ^ 2 * (c - d₀) ^ 2 / (4 * κ₂) = (c - d₀) ^ 2 / (4 * a ^ 2 * κ₂) := by
      field_simp [ha.ne', hκ₂_pos.ne']
    rw [← hrhs_eq]
    exact div_le_div_of_nonneg_right hmul_le (by positivity)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [latent_sq_diff_eq ⟨hρ_pos, hρ_lt1⟩ c d d₀]
  change (s / (1 + s)) * ((d ^ 2 - d₀ ^ 2) / 2) - (s / (2 * ρ)) * Δ ^ 2 +
      (s / ρ) * (c - d₀) * Δ ≤
    (d ^ 2 - d₀ ^ 2) / 4 + (c - d₀) ^ 2 / (4 * a ^ 2 * κ₂) + -κ * Δ ^ 2
  nlinarith [sq_nonneg Δ]

private lemma exp_quarter_sq_diff_scaledTailThreshold_le {n : ℕ} {u : ℝ}
    (hn2 : 2 ≤ n) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hd₀_pos : 0 < unitTailThreshold n) :
    Real.exp ((scaledTailThreshold n u ^ 2 - unitTailThreshold n ^ 2) / 4) ≤
      √(1 + 1 / unitTailThreshold n ^ 2) * u ^ (-(1 : ℝ) / 2) := by
  set d := scaledTailThreshold n u
  set d₀ := unitTailThreshold n
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  have hd₀_lt_d : d₀ < d := unitTailThreshold_lt_scaledTailThreshold hu₀ hu₁ hn2
  have hd_pos : 0 < d := hd₀_pos.trans hd₀_lt_d
  have hQd₀ : gaussianQ d₀ = 1 / (n : ℝ) := gaussianQ_unitTailThreshold hn2
  have hQd : gaussianQ d = u / (n : ℝ) := gaussianQ_scaledTailThreshold hu₀ (hu₁.trans hn1)
  have hφd₀_pos : 0 < gaussianPDFReal 0 1 d₀ := gaussianPDFReal_pos 0 1 d₀ one_ne_zero
  have hφd_lb : d * (u / (n : ℝ)) < gaussianPDFReal 0 1 d := by
    rw [← hQd]
    exact mul_gaussianQ_lt_gaussianPDFReal d
  have hφd₀_ub : gaussianPDFReal 0 1 d₀ < ((d₀ ^ 2 + 1) / d₀) * (1 / (n : ℝ)) := by
    have hm := div_add_one_lt_millsRatio d₀
    rw [millsRatio_def, hQd₀, div_lt_div_iff₀ (by positivity) hφd₀_pos] at hm
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd₀_pos]
    linarith
  have hφ_ratio :
      gaussianPDFReal 0 1 d₀ / gaussianPDFReal 0 1 d ≤ (1 + 1 / d₀ ^ 2) * u⁻¹ := by
    calc
      gaussianPDFReal 0 1 d₀ / gaussianPDFReal 0 1 d ≤
          (((d₀ ^ 2 + 1) / d₀) * (1 / (n : ℝ))) / (d * (u / (n : ℝ))) :=
        div_le_div₀ (by positivity) hφd₀_ub.le (by positivity) hφd_lb.le
      _ = (d₀ / d) * ((d₀ ^ 2 + 1) / d₀ ^ 2) * u⁻¹ := by
        field_simp [hd₀_pos.ne', hd_pos.ne', hu₀.ne', hn_pos.ne']
      _ ≤ 1 * (1 + 1 / d₀ ^ 2) * u⁻¹ := by
        have hd₀_div_d : d₀ / d ≤ 1 := (div_le_one hd_pos).mpr hd₀_lt_d.le
        have h1d₀ : (d₀ ^ 2 + 1) / d₀ ^ 2 = 1 + 1 / d₀ ^ 2 := by
          field_simp [hd₀_pos.ne']
        rw [h1d₀]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hd₀_div_d (by positivity)) (by positivity)
      _ = (1 + 1 / d₀ ^ 2) * u⁻¹ := by ring
  have hsqrt_exp : Real.exp ((d ^ 2 - d₀ ^ 2) / 4) =
      √(gaussianPDFReal 0 1 d₀ / gaussianPDFReal 0 1 d) := by
    rw [gaussianPDFReal_div_gaussianPDFReal,
      ← Real.sqrt_sq (Real.exp_nonneg ((d ^ 2 - d₀ ^ 2) / 4)),
      ← Real.exp_nat_mul]
    congr 2
    ring
  have hu_rpow : √(u⁻¹) = u ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hu₀.le, ← Real.rpow_neg hu₀.le]
    ring_nf
  rw [hsqrt_exp, ← hu_rpow, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hφ_ratio

/-- Uniform two-regime Gaussian density ratio bound over any compact correlation interval
$[a, b] \subset (0, 1)$ and rescaled tail coordinate $u \in (0, n)$: for $n \ge N$,
$\phi((\sqrt{1 - \rho}\,d_n(u) - c_n) / \sqrt{\rho}) / \phi(z_0) \le
\sqrt{2}\,\max(u^{-1/2}, 1)\,\exp(-\kappa\,(d_n(u) - d_0(n))^2)$. -/
theorem gaussianPDFReal_latent_div_critical_le {a b : ℝ} {c : ℕ → ℝ} {α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    ∃ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ρ ∈ Set.Icc a b, ∀ u ∈ Set.Ioo 0 (n : ℝ),
      gaussianPDFReal 0 1 ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) /
          gaussianPDFReal 0 1 (criticalLatentPoint ρ (c n) n) ≤
        √2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
          Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) := by
  by_cases hab : a ≤ b
  · have hb_pos : 0 < b := ha.trans_le hab
    have h1b_pos : 0 < 1 - b := sub_pos.mpr hb
    set κ₁ : ℝ := (1 - b) / (2 * b)
    set κ₂ : ℝ := √(1 - b) / (4 * b)
    set κ : ℝ := min κ₁ κ₂
    have hκ₁_pos : 0 < κ₁ := by positivity
    have hκ₂_pos : 0 < κ₂ := by positivity
    have hκ_pos : 0 < κ := lt_min hκ₁_pos hκ₂_pos
    have hA_lim :
        Tendsto (fun n : ℕ ↦ √(1 + 1 / unitTailThreshold n ^ 2) *
            Real.exp ((c n - unitTailThreshold n) ^ 2 / (4 * a ^ 2 * κ₂)))
          atTop (nhds 1) := by
      have hd_sq_top : Tendsto (fun n : ℕ ↦ unitTailThreshold n ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_unitTailThreshold_atTop
      have h1 : Tendsto (fun n : ℕ ↦ √(1 + 1 / unitTailThreshold n ^ 2)) atTop (nhds 1) := by
        have h := (Real.continuous_sqrt.tendsto (1 + 0)).comp
          ((tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd_sq_top))
        rwa [add_zero, Real.sqrt_one] at h
      have h2 : Tendsto (fun n : ℕ ↦
          Real.exp ((c n - unitTailThreshold n) ^ 2 / (4 * a ^ 2 * κ₂))) atTop (nhds 1) := by
        have h := (Real.continuous_exp.tendsto (0 ^ 2 / (4 * a ^ 2 * κ₂))).comp
          (((tendsto_sub_unitTailThreshold hα hc).pow 2).div_const (4 * a ^ 2 * κ₂))
        norm_num at h
        exact h
      simpa using h1.mul h2
    have h1_lt_sqrt2 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have hev : ∀ᶠ n : ℕ in atTop,
        2 ≤ n ∧ 0 < unitTailThreshold n ∧ unitTailThreshold n < c n ∧
          √(1 + 1 / unitTailThreshold n ^ 2) *
            Real.exp ((c n - unitTailThreshold n) ^ 2 / (4 * a ^ 2 * κ₂)) ≤ √2 := by
      filter_upwards [eventually_ge_atTop 2,
        tendsto_unitTailThreshold_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
        eventually_unitTailThreshold_lt_threshold hα hc,
        hA_lim.eventually (eventually_lt_nhds h1_lt_sqrt2)] with n hn hdn hlt hA
      exact ⟨hn, hdn, hlt, hA.le⟩
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨κ, hκ_pos, N, fun n hn ρ hρ u hu ↦ ?_⟩
    obtain ⟨hn2, hd₀_pos, hd₀_lt_c, hA_le⟩ := hN n hn
    rw [gaussianPDFReal_div_gaussianPDFReal, criticalLatentPoint_def]
    rcases le_or_gt 1 u with hu1 | hu1
    · have hexp_le := latent_exp_bound_regime_ge_one hb (ha.trans_le hρ.1) hρ.2
        hd₀_pos hd₀_lt_c (scaledTailThreshold_le_unitTailThreshold hu1 hu.2) (min_le_left κ₁ κ₂)
      have h1_le_max : (1 : ℝ) ≤ √2 * max (u ^ (-(1 : ℝ) / 2)) 1 := by
        have hmax : (1 : ℝ) ≤ max (u ^ (-(1 : ℝ) / 2)) 1 := le_max_right _ _
        nlinarith [h1_lt_sqrt2]
      calc
        Real.exp ((((√(1 - ρ) * unitTailThreshold n - c n) / √ρ) ^ 2 -
            ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) ^ 2) / 2) ≤
            1 * Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) := by
          rwa [one_mul]
        _ ≤ √2 * max (u ^ (-(1 : ℝ) / 2)) 1 *
            Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) :=
          mul_le_mul_of_nonneg_right h1_le_max (Real.exp_nonneg _)
    · have hexp_split := latent_exp_bound_regime_lt_one (c := c n) ha hb hρ.1 hρ.2
        (unitTailThreshold_lt_scaledTailThreshold hu.1 hu1 hn2) hd₀_pos rfl (min_le_right κ₁ κ₂)
      have hexp_q := exp_quarter_sq_diff_scaledTailThreshold_le hn2 hu.1 hu1 hd₀_pos
      have hu_le_max : u ^ (-(1 : ℝ) / 2) ≤ max (u ^ (-(1 : ℝ) / 2)) 1 := le_max_left _ _
      calc
        Real.exp ((((√(1 - ρ) * unitTailThreshold n - c n) / √ρ) ^ 2 -
            ((√(1 - ρ) * scaledTailThreshold n u - c n) / √ρ) ^ 2) / 2) ≤
            Real.exp ((scaledTailThreshold n u ^ 2 - unitTailThreshold n ^ 2) / 4) *
              Real.exp ((c n - unitTailThreshold n) ^ 2 / (4 * a ^ 2 * κ₂)) *
              Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) := hexp_split
        _ ≤ (√(1 + 1 / unitTailThreshold n ^ 2) * u ^ (-(1 : ℝ) / 2)) *
              Real.exp ((c n - unitTailThreshold n) ^ 2 / (4 * a ^ 2 * κ₂)) *
              Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp_q (Real.exp_nonneg _))
            (Real.exp_nonneg _)
        _ = (√(1 + 1 / unitTailThreshold n ^ 2) *
              Real.exp ((c n - unitTailThreshold n) ^ 2 / (4 * a ^ 2 * κ₂))) *
              u ^ (-(1 : ℝ) / 2) *
              Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) := by ring
        _ ≤ (√2 * max (u ^ (-(1 : ℝ) / 2)) 1) *
              Real.exp (-κ * (scaledTailThreshold n u - unitTailThreshold n) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hA_le hu_le_max (Real.rpow_nonneg hu.1.le _) (by positivity))
            (Real.exp_nonneg _)
  · refine ⟨1, one_pos, 0, fun _ _ ρ hρ _ _ ↦ ?_⟩
    exact False.elim (hab (hρ.1.trans hρ.2))

end Papers.arxiv_1908_02193
