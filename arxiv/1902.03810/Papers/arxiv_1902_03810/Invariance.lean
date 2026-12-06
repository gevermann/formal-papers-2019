module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina Jordanova, "Tails and
   probabilities for p-outside values", arXiv:1902.03810, https://arxiv.org/abs/1902.03810.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_03810.Defs
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Truncation

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.OrderStatistic.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Invariance, Monotone Transforms, Extremes, and Truncation (Theorem 2(a)–(k))

This module proves parts (a)–(k) of Theorem 2 from Section 2 of Pavlina Jordanova,
*Tails and probabilities for $p$-outside values* (`arXiv:1902.03810`):

1. **Theorem 2(a)** (`leftOutsideProb_mem_Icc`, `rightOutsideProb_mem_Icc`): bounds in $[0, p]$.
2. **Theorem 2(b)–(d)**: translation invariance, positive scale invariance, and negative scale
   reversal.
3. **Theorem 2(e)–(f)**: general continuous strictly increasing and strictly decreasing transforms
   (Eqs. (4)–(5), Eqs. (8)–(9)) and equivalence comparisons (Eqs. (6)–(7), Eqs. (10)–(11)).
4. **Theorem 2(g)–(h)**: sample maximum $X_{(n, n)}$ and sample minimum $X_{(1, n)}$.
5. **Theorem 2(i)**: exceedance shift invariance $p_{\bullet, p}(X - t \mid X > t) =
   p_{\bullet, p}(X \mid X > t)$.
6. **Theorem 2(k)**: right-, left-, and double-truncated distributions $X_{RT}, X_{LT}, X_{DT}$,
   with clamping at $0$ when a fence leaves the truncation interval (repaired from the unclamped
   source formulas; see `README.md`, `## Formalization Notes`).

Logarithm, power, and exponential transforms (Theorem 2(l)–(n)), Remark 1, the Corollaries of
(e)–(f), and Theorem 3 live in `Papers.arxiv_1902_03810.InvariancePower`.
-/

public section

namespace Papers.arxiv_1902_03810

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

section BoundsAndAffine

variable {μ : Measure ℝ}

/-- Theorem 2(a), left bound: for any probability measure `μ` and `p ∈ (0, 1/2]`,
`leftOutsideProb μ p ∈ [0, p]`. -/
theorem leftOutsideProb_mem_Icc [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb μ p ∈ Icc 0 p := by
  rw [leftOutsideProb_def]
  refine ⟨measureReal_nonneg, ?_⟩
  have hle : leftFence μ p ≤ μ.quantile p := leftFence_le_quantile μ hp0 hp1
  exact (measureReal_mono (Iio_subset_Iio hle)).trans (Measure.measureReal_Iio_quantile_le μ hp0)

/-- Theorem 2(a), right bound: for any probability measure `μ` and `p ∈ (0, 1/2]`,
`rightOutsideProb μ p ∈ [0, p]`. -/
theorem rightOutsideProb_mem_Icc [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb μ p ∈ Icc 0 p := by
  rw [rightOutsideProb_def]
  refine ⟨measureReal_nonneg, ?_⟩
  rw [← rightOutsideProb_def, rightOutsideProb_eq_one_sub_cdf]
  have hle : μ.quantile (1 - p) ≤ rightFence μ p := quantile_le_rightFence μ hp0 hp1
  have hcdf : 1 - p ≤ cdf μ (rightFence μ p) :=
    (Measure.le_cdf_quantile μ (by linarith)).trans (monotone_cdf μ hle)
  linarith

/-- Translation equivariance of the theoretical $p$-left fence:
`leftFence (μ.map (· + c)) p = leftFence μ p + c`. -/
theorem leftFence_map_add_const [IsProbabilityMeasure μ] (c : ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftFence (μ.map (· + c)) p = leftFence μ p + c := by
  have heq : (fun x : ℝ ↦ x + c) = fun x ↦ c + 1 * x := by ext x; ring
  rw [leftFence_def, leftFence_def, heq,
    TauCeti.Probability.quantile_map_affine_pos zero_lt_one hp0 (by linarith),
    TauCeti.Probability.quantile_map_affine_pos zero_lt_one (by linarith) (by linarith)]
  field_simp [hp0.ne']
  ring

/-- Translation equivariance of the theoretical $p$-right fence:
`rightFence (μ.map (· + c)) p = rightFence μ p + c`. -/
theorem rightFence_map_add_const [IsProbabilityMeasure μ] (c : ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightFence (μ.map (· + c)) p = rightFence μ p + c := by
  have heq : (fun x : ℝ ↦ x + c) = fun x ↦ c + 1 * x := by ext x; ring
  rw [rightFence_def, rightFence_def, heq,
    TauCeti.Probability.quantile_map_affine_pos zero_lt_one hp0 (by linarith),
    TauCeti.Probability.quantile_map_affine_pos zero_lt_one (by linarith) (by linarith)]
  field_simp [hp0.ne']
  ring

/-- Theorem 2(b), left: translation invariance `p_{L,p}(X + c) = p_{L,p}(X)`. -/
theorem leftOutsideProb_map_add_const [IsProbabilityMeasure μ] (c : ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (· + c)) p = leftOutsideProb μ p := by
  rw [leftOutsideProb_def, leftOutsideProb_def, leftFence_map_add_const c hp0 hp1,
    map_measureReal_apply (measurable_add_const c) measurableSet_Iio]
  congr 1
  ext x
  simp

/-- Theorem 2(b), right: translation invariance `p_{R,p}(X + c) = p_{R,p}(X)`. -/
theorem rightOutsideProb_map_add_const [IsProbabilityMeasure μ] (c : ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (μ.map (· + c)) p = rightOutsideProb μ p := by
  rw [rightOutsideProb_def, rightOutsideProb_def, rightFence_map_add_const c hp0 hp1,
    map_measureReal_apply (measurable_add_const c) measurableSet_Ioi]
  congr 1
  ext x
  simp

/-- Positive scale equivariance of the theoretical $p$-left fence:
`leftFence (μ.map (c * ·)) p = c * leftFence μ p` for `c > 0`. -/
theorem leftFence_map_const_mul_pos [IsProbabilityMeasure μ] {c p : ℝ} (hc : 0 < c)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftFence (μ.map (c * ·)) p = c * leftFence μ p := by
  rw [leftFence_def, leftFence_def,
    Measure.quantile_map_const_mul hc.le hp0 (by linarith),
    Measure.quantile_map_const_mul hc.le (by linarith) (by linarith)]
  ring

/-- Positive scale equivariance of the theoretical $p$-right fence:
`rightFence (μ.map (c * ·)) p = c * rightFence μ p` for `c > 0`. -/
theorem rightFence_map_const_mul_pos [IsProbabilityMeasure μ] {c p : ℝ} (hc : 0 < c)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightFence (μ.map (c * ·)) p = c * rightFence μ p := by
  rw [rightFence_def, rightFence_def,
    Measure.quantile_map_const_mul hc.le hp0 (by linarith),
    Measure.quantile_map_const_mul hc.le (by linarith) (by linarith)]
  ring

/-- Theorem 2(c), left: positive scale invariance `p_{L,p}(c X) = p_{L,p}(X)` for `c > 0`. -/
theorem leftOutsideProb_map_const_mul_pos [IsProbabilityMeasure μ] {c p : ℝ} (hc : 0 < c)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (c * ·)) p = leftOutsideProb μ p := by
  rw [leftOutsideProb_def, leftOutsideProb_def, leftFence_map_const_mul_pos hc hp0 hp1,
    map_measureReal_apply (measurable_const_mul c) measurableSet_Iio]
  congr 1
  ext x
  simp [mul_lt_mul_iff_right₀ hc]

/-- Theorem 2(c), right: positive scale invariance `p_{R,p}(c X) = p_{R,p}(X)` for `c > 0`. -/
theorem rightOutsideProb_map_const_mul_pos [IsProbabilityMeasure μ] {c p : ℝ} (hc : 0 < c)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (μ.map (c * ·)) p = rightOutsideProb μ p := by
  rw [rightOutsideProb_def, rightOutsideProb_def, rightFence_map_const_mul_pos hc hp0 hp1,
    map_measureReal_apply (measurable_const_mul c) measurableSet_Ioi]
  congr 1
  ext x
  simp [mul_lt_mul_iff_right₀ hc]

/-- Combined increasing affine invariance for `leftOutsideProb`: `a + b * X` with `b > 0`. -/
theorem leftOutsideProb_map_affine_pos [IsProbabilityMeasure μ] (a : ℝ) {b p : ℝ} (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (μ.map (fun x ↦ a + b * x)) p = leftOutsideProb μ p := by
  have hcomp : μ.map (fun x ↦ a + b * x) = (μ.map (b * ·)).map (· + a) := by
    rw [Measure.map_map (measurable_add_const a) (measurable_const_mul b)]
    congr 1; ext x; simp [add_comm]
  have : IsProbabilityMeasure (μ.map (b * ·)) := inferInstance
  rw [hcomp, leftOutsideProb_map_add_const a hp0 hp1, leftOutsideProb_map_const_mul_pos hb hp0 hp1]

/-- Combined increasing affine invariance for `rightOutsideProb`: `a + b * X` with `b > 0`. -/
theorem rightOutsideProb_map_affine_pos [IsProbabilityMeasure μ] (a : ℝ) {b p : ℝ} (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (μ.map (fun x ↦ a + b * x)) p = rightOutsideProb μ p := by
  have hcomp : μ.map (fun x ↦ a + b * x) = (μ.map (b * ·)).map (· + a) := by
    rw [Measure.map_map (measurable_add_const a) (measurable_const_mul b)]
    congr 1; ext x; simp [add_comm]
  have : IsProbabilityMeasure (μ.map (b * ·)) := inferInstance
  rw [hcomp, rightOutsideProb_map_add_const a hp0 hp1,
    rightOutsideProb_map_const_mul_pos hb hp0 hp1]

/-- Negative scale reversal of fences when `μ.upperQuantile = μ.quantile` at `p` and `1 - p`:
`leftFence (μ.map (c * ·)) p = c * rightFence μ p` for `c < 0`. -/
theorem leftFence_map_const_mul_neg [IsProbabilityMeasure μ] {c p : ℝ} (hc : c < 0)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftFence (μ.map (c * ·)) p = c * rightFence μ p := by
  have heq : (fun x : ℝ ↦ c * x) = fun x ↦ 0 + c * x := by ext x; ring
  rw [leftFence_def, rightFence_def, heq,
    TauCeti.Probability.quantile_map_affine_neg hc hp0 (by linarith),
    TauCeti.Probability.quantile_map_affine_neg hc (by linarith) (by linarith)]
  simp only [sub_sub_cancel, zero_add, huq1, huq2]
  ring

/-- Negative scale reversal of fences:
`rightFence (μ.map (c * ·)) p = c * leftFence μ p` for `c < 0`. -/
theorem rightFence_map_const_mul_neg [IsProbabilityMeasure μ] {c p : ℝ} (hc : c < 0)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    rightFence (μ.map (c * ·)) p = c * leftFence μ p := by
  have heq : (fun x : ℝ ↦ c * x) = fun x ↦ 0 + c * x := by ext x; ring
  rw [rightFence_def, leftFence_def, heq,
    TauCeti.Probability.quantile_map_affine_neg hc hp0 (by linarith),
    TauCeti.Probability.quantile_map_affine_neg hc (by linarith) (by linarith)]
  simp only [sub_sub_cancel, zero_add, huq1, huq2]
  ring

/-- Theorem 2(d), left: negative scale reversal `p_{L,p}(c X) = p_{R,p}(X)` for `c < 0`
(whenever `μ.upperQuantile` agrees with `μ.quantile` at `p` and `1 - p`, e.g. strictly increasing
CDF). -/
theorem leftOutsideProb_map_const_mul_neg [IsProbabilityMeasure μ] {c p : ℝ} (hc : c < 0)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftOutsideProb (μ.map (c * ·)) p = rightOutsideProb μ p := by
  rw [leftOutsideProb_def, rightOutsideProb_def,
    leftFence_map_const_mul_neg hc hp0 hp1 huq1 huq2,
    map_measureReal_apply (measurable_const_mul c) measurableSet_Iio]
  congr 1
  ext x
  simp [mul_lt_mul_left_of_neg hc]

/-- Theorem 2(d), right: negative scale reversal `p_{R,p}(c X) = p_{L,p}(X)` for `c < 0`. -/
theorem rightOutsideProb_map_const_mul_neg [IsProbabilityMeasure μ] {c p : ℝ} (hc : c < 0)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    rightOutsideProb (μ.map (c * ·)) p = leftOutsideProb μ p := by
  rw [rightOutsideProb_def, leftOutsideProb_def,
    rightFence_map_const_mul_neg hc hp0 hp1 huq1 huq2,
    map_measureReal_apply (measurable_const_mul c) measurableSet_Ioi]
  congr 1
  ext x
  simp [mul_lt_mul_left_of_neg hc]

/-- Negation symmetry: `p_{L,p}(-X) = p_{R,p}(X)`. -/
theorem leftOutsideProb_map_neg [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftOutsideProb (μ.map Neg.neg) p = rightOutsideProb μ p := by
  have hneg : (Neg.neg : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * x := by ext x; ring
  rw [hneg]
  exact leftOutsideProb_map_const_mul_neg (by norm_num) hp0 hp1 huq1 huq2

/-- Negation symmetry: `p_{R,p}(-X) = p_{L,p}(X)`. -/
theorem rightOutsideProb_map_neg [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    rightOutsideProb (μ.map Neg.neg) p = leftOutsideProb μ p := by
  have hneg : (Neg.neg : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * x := by ext x; ring
  rw [hneg]
  exact rightOutsideProb_map_const_mul_neg (by norm_num) hp0 hp1 huq1 huq2

end BoundsAndAffine

section MonotoneTransforms

variable {μ : Measure ℝ} {s : Set ℝ} {g ginv : ℝ → ℝ}

/-- Helper: strict monotonicity of `cdf μ` on `{x | cdf μ x ∈ Ioo 0 1}` implies
`μ.upperQuantile u = μ.quantile u` for all `u ∈ (0, 1)`. -/
theorem upperQuantile_eq_quantile_of_strictMonoOn_cdf
    (hstrict : StrictMonoOn (cdf μ) {x | cdf μ x ∈ Ioo 0 1}) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    μ.upperQuantile u = μ.quantile u := by
  have hcont : ContinuousOn μ.quantile (Ioo 0 1) := Measure.continuousOn_quantile μ hstrict
  have hcw : ContinuousWithinAt μ.quantile (Ioi u) u := by
    have hnhds : ContinuousAt μ.quantile u :=
      (hcont u ⟨hu0, hu1⟩).continuousAt (Ioo_mem_nhds hu0 hu1)
    exact hnhds.continuousWithinAt
  exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ hcw

/-- Theorem 2(e), left fence of a continuous nondecreasing transform on a full-measure interval
`s`: `leftFence (μ.map g) p = (1/p) g(F^←(p)) - ((1-p)/p) g(F^←(1-p))`. -/
theorem leftFence_map_of_monotoneOn [IsProbabilityMeasure μ] (hs : s.OrdConnected)
    (hμs : ∀ᵐ x ∂μ, x ∈ s) (hg : MonotoneOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftFence (μ.map g) p =
      (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)) := by
  rw [leftFence_def,
    Measure.quantile_map_of_monotoneOn hs hμs hg hgc hp0 (by linarith),
    Measure.quantile_map_of_monotoneOn hs hμs hg hgc (by linarith) (by linarith)]

/-- Theorem 2(e), right fence of a continuous nondecreasing transform on a full-measure interval
`s`. -/
theorem rightFence_map_of_monotoneOn [IsProbabilityMeasure μ] (hs : s.OrdConnected)
    (hμs : ∀ᵐ x ∂μ, x ∈ s) (hg : MonotoneOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightFence (μ.map g) p =
      (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p) := by
  rw [rightFence_def,
    Measure.quantile_map_of_monotoneOn hs hμs hg hgc hp0 (by linarith),
    Measure.quantile_map_of_monotoneOn hs hμs hg hgc (by linarith) (by linarith)]

/-- Theorem 2(e), equation Eq. (4): for continuous strictly increasing `g` on a full-measure
interval `s` with inverse `ginv` at the left fence, `p_{L,p}(g(X)) = F(ginv y)` (when `cdf μ` is
continuous). -/
theorem leftOutsideProb_map_strictMonoOn [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hg : StrictMonoOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hmem : ginv ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))) ∈ s)
    (hinv : g (ginv ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)))) =
      (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))) :
    leftOutsideProb (μ.map g) p =
      cdf μ (ginv ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)))) := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_monotoneOn hs.measurableSet hg.monotoneOn
  set y := ginv ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)))
  rw [leftOutsideProb_def, leftFence_map_of_monotoneOn hs hμs hg.monotoneOn hgc hp0 hp1,
    map_measureReal_apply_of_aemeasurable hgm measurableSet_Iio]
  have hae :
      (g ⁻¹' Iio ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))))
        =ᵐ[μ] Iio y := by
    filter_upwards [hμs] with x hx
    simp only [mem_preimage, mem_Iio, ← hinv]
    exact hg.lt_iff_lt hx hmem
  rw [measureReal_congr hae]
  have hsing : μ {y} = 0 := (Measure.continuousAt_cdf_iff μ y).mp hcont.continuousAt
  rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]

/-- Theorem 2(e), equation Eq. (5): for continuous strictly increasing `g` on a full-measure
interval `s` with inverse `ginv` at the right fence,
`p_{R,p}(g(X)) = 1 - F(ginv ((1/p) g(F^←(1-p)) - ((1-p)/p) g(F^←(p))))`. -/
theorem rightOutsideProb_map_strictMonoOn [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hg : StrictMonoOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hmem : ginv ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)) ∈ s)
    (hinv : g (ginv ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p))) =
      (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)) :
    rightOutsideProb (μ.map g) p =
      1 - cdf μ (ginv ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p))) := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_monotoneOn hs.measurableSet hg.monotoneOn
  set y := ginv ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p))
  rw [rightOutsideProb_def, rightFence_map_of_monotoneOn hs hμs hg.monotoneOn hgc hp0 hp1,
    map_measureReal_apply_of_aemeasurable hgm measurableSet_Ioi]
  have hae :
      (g ⁻¹' Ioi ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)))
        =ᵐ[μ] Ioi y := by
    filter_upwards [hμs] with x hx
    simp only [mem_preimage, mem_Ioi, ← hinv]
    exact hg.lt_iff_lt hmem hx
  rw [measureReal_congr hae, μ.measureReal_Ioi_eq_one_sub_cdf y]

/-- Theorem 2(e), forward direction of Eq. (6): if
`g(R(X, p)) ≤ (1/p) g(F^←(1-p)) - ((1-p)/p) g(F^←(p))`, then `p_{R,p}(g(X)) ≤ p_{R,p}(X)`. -/
theorem rightOutsideProb_map_strictMonoOn_le [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hg : StrictMonoOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hR : rightFence μ p ∈ s)
    (hineq : g (rightFence μ p) ≤
      (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)) :
    rightOutsideProb (μ.map g) p ≤ rightOutsideProb μ p := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_monotoneOn hs.measurableSet hg.monotoneOn
  rw [rightOutsideProb_def, rightOutsideProb_def,
    rightFence_map_of_monotoneOn hs hμs hg.monotoneOn hgc hp0 hp1,
    map_measureReal_apply_of_aemeasurable hgm measurableSet_Ioi]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hμs] with x hx hgx
  exact (hg.lt_iff_lt hR hx).mp (hineq.trans_lt hgx)

/-- Theorem 2(e), equivalence Eq. (6) when `cdf μ` is strictly increasing on `s`. -/
theorem rightOutsideProb_map_strictMonoOn_le_iff [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hstrictF : StrictMonoOn (cdf μ) s)
    (hg : StrictMonoOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hR : rightFence μ p ∈ s)
    {y : ℝ} (hy : y ∈ s)
    (hgy : g y = (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)) :
    g (rightFence μ p) ≤ (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p) ↔
      rightOutsideProb (μ.map g) p ≤ rightOutsideProb μ p := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_monotoneOn hs.measurableSet hg.monotoneOn
  have hrp : rightOutsideProb (μ.map g) p = 1 - cdf μ y := by
    rw [rightOutsideProb_def, rightFence_map_of_monotoneOn hs hμs hg.monotoneOn hgc hp0 hp1,
      map_measureReal_apply_of_aemeasurable hgm measurableSet_Ioi]
    have hae :
        (g ⁻¹' Ioi ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)))
          =ᵐ[μ] Ioi y := by
      filter_upwards [hμs] with x hx
      simp only [mem_preimage, mem_Ioi, ← hgy]
      exact hg.lt_iff_lt hy hx
    rw [measureReal_congr hae, μ.measureReal_Ioi_eq_one_sub_cdf y]
  rw [hrp, rightOutsideProb_eq_one_sub_cdf, ← hgy, hg.le_iff_le hR hy]
  constructor
  · intro h; linarith [hstrictF.monotoneOn hR hy h]
  · intro h
    by_contra hlt
    exact absurd (hstrictF hy hR (not_le.mp hlt)) (not_lt.mpr (by linarith))

/-- Theorem 2(e), forward direction of Eq. (7): if
`g(L(X, p)) ≤ (1/p) g(F^←(p)) - ((1-p)/p) g(F^←(1-p))`, then `p_{L,p}(X) ≤ p_{L,p}(g(X))`. -/
theorem leftOutsideProb_le_map_strictMonoOn [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hg : StrictMonoOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hL : leftFence μ p ∈ s)
    (hineq : g (leftFence μ p) ≤
      (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))) :
    leftOutsideProb μ p ≤ leftOutsideProb (μ.map g) p := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_monotoneOn hs.measurableSet hg.monotoneOn
  rw [leftOutsideProb_def, leftOutsideProb_def,
    leftFence_map_of_monotoneOn hs hμs hg.monotoneOn hgc hp0 hp1,
    map_measureReal_apply_of_aemeasurable hgm measurableSet_Iio]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hμs] with x hx hxl
  exact (hg hx hL hxl).trans_le hineq

/-- Theorem 2(e), equivalence Eq. (7) when `cdf μ` is continuous and strictly increasing
on `s`. -/
theorem leftOutsideProb_le_map_strictMonoOn_iff [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hstrictF : StrictMonoOn (cdf μ) s)
    (hg : StrictMonoOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hL : leftFence μ p ∈ s)
    {y : ℝ} (hy : y ∈ s)
    (hgy : g y = (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))) :
    g (leftFence μ p) ≤ (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)) ↔
      leftOutsideProb μ p ≤ leftOutsideProb (μ.map g) p := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_monotoneOn hs.measurableSet hg.monotoneOn
  have hlp : leftOutsideProb (μ.map g) p = cdf μ y := by
    rw [leftOutsideProb_def, leftFence_map_of_monotoneOn hs hμs hg.monotoneOn hgc hp0 hp1,
      map_measureReal_apply_of_aemeasurable hgm measurableSet_Iio]
    have hae :
        (g ⁻¹' Iio ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))))
          =ᵐ[μ] Iio y := by
      filter_upwards [hμs] with x hx
      simp only [mem_preimage, mem_Iio, ← hgy]
      exact hg.lt_iff_lt hx hy
    rw [measureReal_congr hae]
    have hsing : μ {y} = 0 := (Measure.continuousAt_cdf_iff μ y).mp hcont.continuousAt
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]
  rw [hlp, leftOutsideProb_eq_cdf_of_continuous_cdf μ hcont, ← hgy, hg.le_iff_le hL hy]
  exact ⟨fun h ↦ hstrictF.monotoneOn hL hy h, fun h ↦ by
    by_contra hlt
    exact (hstrictF hy hL (not_le.mp hlt)).not_ge h⟩

/-- Theorem 2(f), left fence of a continuous nonincreasing transform on a full-measure interval
`s` (assuming `upperQuantile = quantile` at `p` and `1 - p`). -/
theorem leftFence_map_of_antitoneOn [IsProbabilityMeasure μ] (hs : s.OrdConnected)
    (hμs : ∀ᵐ x ∂μ, x ∈ s) (hg : AntitoneOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    leftFence (μ.map g) p =
      (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p) := by
  rw [leftFence_def,
    Measure.quantile_map_of_antitoneOn hs hμs hg hgc hp0 (by linarith),
    Measure.quantile_map_of_antitoneOn hs hμs hg hgc (by linarith) (by linarith)]
  simp only [sub_sub_cancel, huq1, huq2]

/-- Theorem 2(f), right fence of a continuous nonincreasing transform on a full-measure interval
`s`. -/
theorem rightFence_map_of_antitoneOn [IsProbabilityMeasure μ] (hs : s.OrdConnected)
    (hμs : ∀ᵐ x ∂μ, x ∈ s) (hg : AntitoneOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p)) :
    rightFence (μ.map g) p =
      (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)) := by
  rw [rightFence_def,
    Measure.quantile_map_of_antitoneOn hs hμs hg hgc hp0 (by linarith),
    Measure.quantile_map_of_antitoneOn hs hμs hg hgc (by linarith) (by linarith)]
  simp only [sub_sub_cancel, huq1, huq2]

/-- Theorem 2(f), equation Eq. (8): for continuous strictly decreasing `g` on a full-measure
interval `s` with inverse `ginv` at the left fence,
`p_{L,p}(g(X)) = 1 - F(ginv ((1/p) g(F^←(1-p)) - ((1-p)/p) g(F^←(p))))`. -/
theorem leftOutsideProb_map_strictAntiOn [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hg : StrictAntiOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p))
    (hmem : ginv ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)) ∈ s)
    (hinv : g (ginv ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p))) =
      (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)) :
    leftOutsideProb (μ.map g) p =
      1 - cdf μ (ginv ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p))) := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_antitoneOn hs.measurableSet hg.antitoneOn
  set y := ginv ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p))
  rw [leftOutsideProb_def,
    leftFence_map_of_antitoneOn hs hμs hg.antitoneOn hgc hp0 hp1 huq1 huq2,
    map_measureReal_apply_of_aemeasurable hgm measurableSet_Iio]
  have hae :
      (g ⁻¹' Iio ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)))
        =ᵐ[μ] Ioi y := by
    filter_upwards [hμs] with x hx
    simp only [mem_preimage, mem_Iio, mem_Ioi, ← hinv]
    exact hg.lt_iff_gt hx hmem
  rw [measureReal_congr hae, μ.measureReal_Ioi_eq_one_sub_cdf y]

/-- Theorem 2(f), equation Eq. (9): for continuous strictly decreasing `g` on a full-measure
interval `s` with inverse `ginv` at the right fence,
`p_{R,p}(g(X)) = F(ginv ((1/p) g(F^←(p)) - ((1-p)/p) g(F^←(1-p))))` (when `cdf μ` is continuous).
-/
theorem rightOutsideProb_map_strictAntiOn [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hg : StrictAntiOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p))
    (hmem : ginv ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))) ∈ s)
    (hinv : g (ginv ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)))) =
      (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))) :
    rightOutsideProb (μ.map g) p =
      cdf μ (ginv ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)))) := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_antitoneOn hs.measurableSet hg.antitoneOn
  set y := ginv ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)))
  rw [rightOutsideProb_def,
    rightFence_map_of_antitoneOn hs hμs hg.antitoneOn hgc hp0 hp1 huq1 huq2,
    map_measureReal_apply_of_aemeasurable hgm measurableSet_Ioi]
  have hae :
      (g ⁻¹' Ioi ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))))
        =ᵐ[μ] Iio y := by
    filter_upwards [hμs] with x hx
    simp only [mem_preimage, mem_Ioi, mem_Iio, ← hinv]
    exact hg.lt_iff_gt hmem hx
  rw [measureReal_congr hae]
  have hsing : μ {y} = 0 := (Measure.continuousAt_cdf_iff μ y).mp hcont.continuousAt
  rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]

/-- Theorem 2(f), forward direction of Eq. (10): for strictly decreasing `g` on `s`, if
`(1/p) g(F^←(p)) - ((1-p)/p) g(F^←(1-p)) ≤ g(L(X, p))`, then `p_{L,p}(X) ≤ p_{R,p}(g(X))`. -/
theorem leftOutsideProb_le_rightOutsideProb_map_strictAntiOn [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hg : StrictAntiOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p))
    (hL : leftFence μ p ∈ s)
    (hineq : (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)) ≤
      g (leftFence μ p)) :
    leftOutsideProb μ p ≤ rightOutsideProb (μ.map g) p := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_antitoneOn hs.measurableSet hg.antitoneOn
  rw [leftOutsideProb_def, rightOutsideProb_def,
    rightFence_map_of_antitoneOn hs hμs hg.antitoneOn hgc hp0 hp1 huq1 huq2,
    map_measureReal_apply_of_aemeasurable hgm measurableSet_Ioi]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hμs] with x hx hxl
  exact hineq.trans_lt (hg hx hL hxl)

/-- Theorem 2(f), equivalence Eq. (10) when `cdf μ` is continuous and strictly increasing
on `s`. -/
theorem leftOutsideProb_le_rightOutsideProb_map_strictAntiOn_iff [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ))
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hstrictF : StrictMonoOn (cdf μ) s)
    (hg : StrictAntiOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p))
    (hL : leftFence μ p ∈ s)
    {y : ℝ} (hy : y ∈ s)
    (hgy : g y = (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))) :
    (1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p)) ≤ g (leftFence μ p) ↔
      leftOutsideProb μ p ≤ rightOutsideProb (μ.map g) p := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_antitoneOn hs.measurableSet hg.antitoneOn
  have hrp : rightOutsideProb (μ.map g) p = cdf μ y := by
    rw [rightOutsideProb_def,
      rightFence_map_of_antitoneOn hs hμs hg.antitoneOn hgc hp0 hp1 huq1 huq2,
      map_measureReal_apply_of_aemeasurable hgm measurableSet_Ioi]
    have hae :
        (g ⁻¹' Ioi ((1 / p) * g (μ.quantile p) - ((1 - p) / p) * g (μ.quantile (1 - p))))
          =ᵐ[μ] Iio y := by
      filter_upwards [hμs] with x hx
      simp only [mem_preimage, mem_Ioi, mem_Iio, ← hgy]
      exact hg.lt_iff_gt hy hx
    rw [measureReal_congr hae]
    have hsing : μ {y} = 0 := (Measure.continuousAt_cdf_iff μ y).mp hcont.continuousAt
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]
  rw [hrp, leftOutsideProb_eq_cdf_of_continuous_cdf μ hcont, ← hgy, hg.le_iff_ge hy hL]
  exact ⟨fun h ↦ hstrictF.monotoneOn hL hy h, fun h ↦ by
    by_contra hlt
    exact (hstrictF hy hL (not_le.mp hlt)).not_ge h⟩

/-- Theorem 2(f), forward direction of Eq. (11): for strictly decreasing `g` on `s`, if
`(1/p) g(F^←(1-p)) - ((1-p)/p) g(F^←(p)) ≤ g(R(X, p))`, then `p_{L,p}(g(X)) ≤ p_{R,p}(X)`. -/
theorem leftOutsideProb_map_strictAntiOn_le_rightOutsideProb [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hg : StrictAntiOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p))
    (hR : rightFence μ p ∈ s)
    (hineq : (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p) ≤
      g (rightFence μ p)) :
    leftOutsideProb (μ.map g) p ≤ rightOutsideProb μ p := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_antitoneOn hs.measurableSet hg.antitoneOn
  rw [leftOutsideProb_def, rightOutsideProb_def,
    leftFence_map_of_antitoneOn hs hμs hg.antitoneOn hgc hp0 hp1 huq1 huq2,
    map_measureReal_apply_of_aemeasurable hgm measurableSet_Iio]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hμs] with x hx hgx
  exact (hg.lt_iff_gt hx hR).mp (hgx.trans_le hineq)

/-- Theorem 2(f), equivalence Eq. (11) when `cdf μ` is strictly increasing on `s`. -/
theorem leftOutsideProb_map_strictAntiOn_le_rightOutsideProb_iff [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hstrictF : StrictMonoOn (cdf μ) s)
    (hg : StrictAntiOn g s) (hgc : ContinuousOn g s)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (huq1 : μ.upperQuantile p = μ.quantile p)
    (huq2 : μ.upperQuantile (1 - p) = μ.quantile (1 - p))
    (hR : rightFence μ p ∈ s)
    {y : ℝ} (hy : y ∈ s)
    (hgy : g y = (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)) :
    (1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p) ≤ g (rightFence μ p) ↔
      leftOutsideProb (μ.map g) p ≤ rightOutsideProb μ p := by
  have hgm : AEMeasurable g μ :=
    Measure.restrict_eq_self_of_ae_mem hμs ▸
      aemeasurable_restrict_of_antitoneOn hs.measurableSet hg.antitoneOn
  have hlp : leftOutsideProb (μ.map g) p = 1 - cdf μ y := by
    rw [leftOutsideProb_def,
      leftFence_map_of_antitoneOn hs hμs hg.antitoneOn hgc hp0 hp1 huq1 huq2,
      map_measureReal_apply_of_aemeasurable hgm measurableSet_Iio]
    have hae :
        (g ⁻¹' Iio ((1 / p) * g (μ.quantile (1 - p)) - ((1 - p) / p) * g (μ.quantile p)))
          =ᵐ[μ] Ioi y := by
      filter_upwards [hμs] with x hx
      simp only [mem_preimage, mem_Iio, mem_Ioi, ← hgy]
      exact hg.lt_iff_gt hx hy
    rw [measureReal_congr hae, μ.measureReal_Ioi_eq_one_sub_cdf y]
  rw [hlp, rightOutsideProb_eq_one_sub_cdf, ← hgy, hg.le_iff_ge hy hR]
  constructor
  · intro h; linarith [hstrictF.monotoneOn hR hy h]
  · intro h
    by_contra hlt
    linarith [hstrictF hy hR (not_le.mp hlt)]

end MonotoneTransforms

section ExtremesAndTruncation

variable {μ : Measure ℝ}

/-- CDF of the sample maximum $X_{(n,n)}$ of `n` i.i.d. copies of `μ` (`n ≥ 1`):
`cdf ((Measure.pi (fun _ : Fin n ↦ μ)).map (orderStatistic ⟨n - 1, _⟩)) x = (cdf μ x) ^ n`. -/
theorem cdf_map_max_iid [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (x : ℝ) :
    cdf ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) x = (cdf μ x) ^ n := by
  rw [TauCeti.Probability.cdf_map_orderStatistic_pi]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simp [hsub]

/-- CDF of the sample minimum $X_{(1,n)}$ of `n` i.i.d. copies of `μ` (`n ≥ 1`):
`cdf ((Measure.pi (fun _ : Fin n ↦ μ)).map (orderStatistic ⟨0, hn⟩)) x = 1 - (1 - cdf μ x) ^ n`. -/
theorem cdf_map_min_iid [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (x : ℝ) :
    cdf ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨0, hn⟩)) x =
      1 - (1 - cdf μ x) ^ n := by
  rw [TauCeti.Probability.cdf_map_orderStatistic_pi]
  have hbinom :
      (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (cdf μ x) ^ j * (1 - cdf μ x) ^ (n - j)) =
        1 := by
    have h := add_pow (cdf μ x) (1 - cdf μ x) n
    rw [add_sub_cancel, one_pow] at h
    calc
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * cdf μ x ^ j * (1 - cdf μ x) ^ (n - j)
          = ∑ m ∈ Finset.range (n + 1), cdf μ x ^ m * (1 - cdf μ x) ^ (n - m) * n.choose m :=
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 1 := h.symm
  have hsplit :
      (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (cdf μ x) ^ j * (1 - cdf μ x) ^ (n - j)) =
        (1 - cdf μ x) ^ n +
        ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (cdf μ x) ^ j * (1 - cdf μ x) ^ (n - j) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext j; simp
    rw [hIco]
    simp
  simp only [zero_add]
  linarith

/-- Quantile of the sample maximum $X_{(n,n)}$ of `n ≥ 1` i.i.d. observations:
`F_{X_{(n,n)}}^←(u) = F^←(u ^ (1/n))`. -/
theorem quantile_map_max_iid [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu0 : 0 < u) :
    ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)).quantile u =
      μ.quantile (u ^ (1 / (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  rw [cdf_map_max_iid hn x]
  have hnn : 0 ≤ cdf μ x := cdf_nonneg μ x
  constructor
  · intro h
    calc u ^ (1 / (n : ℝ)) ≤ ((cdf μ x) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hu0.le h (by positivity)
      _ = cdf μ x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_one_div_cancel hnR.ne', Real.rpow_one]
  · intro h
    calc u = (u ^ (1 / (n : ℝ))) ^ n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le,
            one_div_mul_cancel hnR.ne', Real.rpow_one]
      _ ≤ (cdf μ x) ^ n := pow_le_pow_left₀ (by positivity) h n

/-- Quantile of the sample minimum $X_{(1,n)}$ of `n ≥ 1` i.i.d. observations:
`F_{X_{(1,n)}}^←(u) = F^←(1 - (1 - u) ^ (1/n))`. -/
theorem quantile_map_min_iid [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu1 : u < 1) :
    ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨0, hn⟩)).quantile u =
      μ.quantile (1 - (1 - u) ^ (1 / (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  rw [cdf_map_min_iid hn x]
  have hnn : 0 ≤ 1 - cdf μ x := sub_nonneg.mpr (cdf_le_one μ x)
  constructor
  · intro h
    have h1 : (1 - cdf μ x) ^ n ≤ 1 - u := by linarith
    have h2 : 1 - cdf μ x ≤ (1 - u) ^ (1 / (n : ℝ)) := by
      calc 1 - cdf μ x = ((1 - cdf μ x) ^ n) ^ (1 / (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_one_div_cancel hnR.ne', Real.rpow_one]
        _ ≤ (1 - u) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    linarith
  · intro h
    have h1 : 1 - cdf μ x ≤ (1 - u) ^ (1 / (n : ℝ)) := by linarith
    have h2 : (1 - cdf μ x) ^ n ≤ 1 - u := by
      calc (1 - cdf μ x) ^ n ≤ ((1 - u) ^ (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ hnn h1 n
        _ = 1 - u := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h1u.le, one_div_mul_cancel hnR.ne',
              Real.rpow_one]
    linarith

/-- Theorem 2(g), right: for `n ≥ 1` i.i.d. observations with law `μ`,
$p_{R,p}(X_{(n,n)}) = 1 - F((1/p) F^\leftarrow((1-p)^{1/n}) - ((1-p)/p) F^\leftarrow(p^{1/n}))^n$.
-/
theorem rightOutsideProb_max_iid [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) p =
      1 - (cdf μ ((1 / p) * μ.quantile ((1 - p) ^ (1 / (n : ℝ))) -
        ((1 - p) / p) * μ.quantile (p ^ (1 / (n : ℝ))))) ^ n := by
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :=
    (Measure.isProbabilityMeasure_map_iff (TauCeti.measurable_orderStatistic _).aemeasurable).2
      inferInstance
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_map_max_iid hn, rightFence_def,
    quantile_map_max_iid hn (by linarith),
    quantile_map_max_iid hn hp0]

/-- Theorem 2(g), left: for `n ≥ 1` i.i.d. observations with continuous CDF `cdf μ`,
$p_{L,p}(X_{(n,n)}) = F((1/p) F^\leftarrow(p^{1/n}) - ((1-p)/p) F^\leftarrow((1-p)^{1/n}))^n$.
-/
theorem leftOutsideProb_max_iid [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) p =
      (cdf μ ((1 / p) * μ.quantile (p ^ (1 / (n : ℝ))) -
        ((1 - p) / p) * μ.quantile ((1 - p) ^ (1 / (n : ℝ))))) ^ n := by
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) :=
    (Measure.isProbabilityMeasure_map_iff (TauCeti.measurable_orderStatistic _).aemeasurable).2
      inferInstance
  have hcontMax : Continuous (cdf ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))) := by
    have : (cdf ((Measure.pi fun _ : Fin n ↦ μ).map
        (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) : ℝ → ℝ) =
        fun x ↦ (cdf μ x) ^ n := funext (cdf_map_max_iid hn)
    rw [this]; exact hcont.pow n
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ hcontMax, cdf_map_max_iid hn, leftFence_def,
    quantile_map_max_iid hn hp0,
    quantile_map_max_iid hn (by linarith)]

/-- Theorem 2(h), right: for `n ≥ 1` i.i.d. observations with law `μ`,
`p_{R,p}(X_{(1,n)}) = (1 - F((1/p) F^←(1 - p^{1/n}) - ((1-p)/p) F^←(1 - (1-p)^{1/n})))^n`. -/
theorem rightOutsideProb_min_iid [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨0, hn⟩)) p =
      (1 - cdf μ ((1 / p) * μ.quantile (1 - p ^ (1 / (n : ℝ))) -
        ((1 - p) / p) * μ.quantile (1 - (1 - p) ^ (1 / (n : ℝ))))) ^ n := by
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨0, hn⟩)) :=
    (Measure.isProbabilityMeasure_map_iff (TauCeti.measurable_orderStatistic _).aemeasurable).2
      inferInstance
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_map_min_iid hn, rightFence_def,
    quantile_map_min_iid hn (by linarith),
    quantile_map_min_iid hn (by linarith)]
  simp only [sub_sub_cancel]

/-- Theorem 2(h), left: for `n ≥ 1` i.i.d. observations with continuous CDF `cdf μ`,
`p_{L,p}(X_{(1,n)}) = 1 - (1 - F((1/p) F^←(1 - (1-p)^{1/n}) - ((1-p)/p) F^←(1 - p^{1/n})))^n`. -/
theorem leftOutsideProb_min_iid [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨0, hn⟩)) p =
      1 - (1 - cdf μ ((1 / p) * μ.quantile (1 - (1 - p) ^ (1 / (n : ℝ))) -
        ((1 - p) / p) * μ.quantile (1 - p ^ (1 / (n : ℝ))))) ^ n := by
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨0, hn⟩)) :=
    (Measure.isProbabilityMeasure_map_iff (TauCeti.measurable_orderStatistic _).aemeasurable).2
      inferInstance
  have hcontMin : Continuous (cdf ((Measure.pi fun _ : Fin n ↦ μ).map
      (TauCeti.orderStatistic ⟨0, hn⟩))) := by
    have : (cdf ((Measure.pi fun _ : Fin n ↦ μ).map
        (TauCeti.orderStatistic ⟨0, hn⟩)) : ℝ → ℝ) =
        fun x ↦ 1 - (1 - cdf μ x) ^ n := funext (cdf_map_min_iid hn)
    rw [this]; exact continuous_const.sub ((continuous_const.sub hcont).pow n)
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ hcontMin, cdf_map_min_iid hn, leftFence_def,
    quantile_map_min_iid hn (by linarith),
    quantile_map_min_iid hn (by linarith)]
  simp only [sub_sub_cancel]

/-- Theorem 2(i), right: exceedance shift invariance
`p_{R,p}(X - t | X > t) = p_{R,p}(X | X > t)` whenever `μ(Ioi t) ≠ 0`. -/
theorem rightOutsideProb_exceedance_eq [IsProbabilityMeasure μ] {t p : ℝ}
    (ht : μ (Ioi t) ≠ 0) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb ((cond μ (Ioi t)).map (· - t)) p = rightOutsideProb (cond μ (Ioi t)) p := by
  have : IsProbabilityMeasure (cond μ (Ioi t)) := cond_isProbabilityMeasure ht
  have hsub : (fun x : ℝ ↦ x - t) = fun x ↦ x + (-t) := by ext x; ring
  rw [hsub]
  exact rightOutsideProb_map_add_const (-t) hp0 hp1

/-- Theorem 2(i), left: exceedance shift invariance
`p_{L,p}(X - t | X > t) = p_{L,p}(X | X > t)` whenever `μ(Ioi t) ≠ 0`. -/
theorem leftOutsideProb_exceedance_eq [IsProbabilityMeasure μ] {t p : ℝ}
    (ht : μ (Ioi t) ≠ 0) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb ((cond μ (Ioi t)).map (· - t)) p = leftOutsideProb (cond μ (Ioi t)) p := by
  have : IsProbabilityMeasure (cond μ (Ioi t)) := cond_isProbabilityMeasure ht
  have hsub : (fun x : ℝ ↦ x - t) = fun x ↦ x + (-t) := by ext x; ring
  rw [hsub]
  exact leftOutsideProb_map_add_const (-t) hp0 hp1

/-- Helper: CDF of right-truncated law `cond μ (Iio u)` when `cdf μ` is continuous and
`0 < cdf μ u`. -/
private lemma cdf_cond_Iio_of_continuous [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {u : ℝ} (hu : 0 < cdf μ u) (x : ℝ) :
    cdf (cond μ (Iio u)) x = min (cdf μ u) (cdf μ x) / cdf μ u := by
  have hsing : μ {u} = 0 := (Measure.continuousAt_cdf_iff μ u).mp hcont.continuousAt
  have hreal_u : μ.real (Iio u) = cdf μ u := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]
  have h := Measure.cdf_cond_sdiff μ isLowerSet_empty (IsLowerSet.Iio u)
    (by simp only [measureReal_empty, hreal_u]; exact hu) x
  simp only [sdiff_empty, measureReal_empty, hreal_u, max_eq_right (cdf_nonneg μ x), sub_zero] at h
  exact h

/-- Helper: quantile of right-truncated law `cond μ (Iio u)` when `cdf μ` is continuous. -/
private lemma quantile_cond_Iio_of_continuous [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {u q : ℝ} (hu : 0 < cdf μ u) (hq : q ∈ Ioo (0 : ℝ) 1) :
    (cond μ (Iio u)).quantile q = μ.quantile (q * cdf μ u) := by
  have hsing : μ {u} = 0 := (Measure.continuousAt_cdf_iff μ u).mp hcont.continuousAt
  have hreal_u : μ.real (Iio u) = cdf μ u := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]
  have h := Measure.quantile_cond_sdiff μ isLowerSet_empty (IsLowerSet.Iio u)
    (by simp only [measureReal_empty, hreal_u]; exact hu) hq
  simp only [sdiff_empty, measureReal_empty, hreal_u, zero_add, sub_zero] at h
  exact h

/-- Helper: CDF of left-truncated law `cond μ (Ioi l)` when `cdf μ l < 1`. -/
private lemma cdf_cond_Ioi [IsProbabilityMeasure μ] {l : ℝ} (hl : cdf μ l < 1) (x : ℝ) :
    cdf (cond μ (Ioi l)) x = (max (cdf μ l) (cdf μ x) - cdf μ l) / (1 - cdf μ l) := by
  have hreal_l : μ.real (Iic l) = cdf μ l := (cdf_eq_real μ l).symm
  have h := Measure.cdf_cond_sdiff μ (IsLowerSet.Iic l) isLowerSet_univ
    (by simp only [probReal_univ, hreal_l]; exact hl) x
  have hset : (univ \ Iic l : Set ℝ) = Ioi l := by ext y; simp
  rw [hset, hreal_l, probReal_univ] at h
  rw [h, min_eq_right (max_le hl.le (cdf_le_one μ x))]

/-- Helper: quantile of left-truncated law `cond μ (Ioi l)` when `cdf μ l < 1`. -/
private lemma quantile_cond_Ioi [IsProbabilityMeasure μ] {l q : ℝ} (hl : cdf μ l < 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    (cond μ (Ioi l)).quantile q = μ.quantile (q + (1 - q) * cdf μ l) := by
  have hreal_l : μ.real (Iic l) = cdf μ l := (cdf_eq_real μ l).symm
  have h := Measure.quantile_cond_sdiff μ (IsLowerSet.Iic l) isLowerSet_univ
    (by simp only [probReal_univ, hreal_l]; exact hl) hq
  have hset : (univ \ Iic l : Set ℝ) = Ioi l := by ext y; simp
  rw [hset, hreal_l, probReal_univ] at h
  rw [h]; congr 1; ring

/-- Theorem 2(k), right-truncated left outside probability:
`p_{L,p}(X | X < u) = min(F(u), F(L_{RT})) / F(u)`. -/
theorem leftOutsideProb_cond_Iio [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {u p : ℝ} (hu : 0 < cdf μ u) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (cond μ (Iio u)) p =
      min (cdf μ u) (cdf μ ((1 / p) * μ.quantile (p * cdf μ u) -
        ((1 - p) / p) * μ.quantile ((1 - p) * cdf μ u))) / cdf μ u := by
  have hsing : μ {u} = 0 := (Measure.continuousAt_cdf_iff μ u).mp hcont.continuousAt
  have hne : μ (Iio u) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, measureReal_congr (Iio_ae_eq_Iic' hsing), ← cdf_eq_real]
    exact hu.ne'
  have : IsProbabilityMeasure (cond μ (Iio u)) := cond_isProbabilityMeasure hne
  have hcontC : Continuous (cdf (cond μ (Iio u))) := by
    have : (cdf (cond μ (Iio u)) : ℝ → ℝ) = fun x ↦ min (cdf μ u) (cdf μ x) / cdf μ u :=
      funext (cdf_cond_Iio_of_continuous hcont hu)
    rw [this]
    exact (continuous_const.min hcont).div_const _
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ hcontC, cdf_cond_Iio_of_continuous hcont hu,
    leftFence_def,
    quantile_cond_Iio_of_continuous hcont hu ⟨hp0, by linarith⟩,
    quantile_cond_Iio_of_continuous hcont hu ⟨by linarith, by linarith⟩]

/-- Theorem 2(k), right-truncated right outside probability (clamped at `0` when the right fence
exceeds `u`, repairing the unclamped source expression; see `README.md`, `## Formalization Notes`):
`p_{R,p}(X | X < u) = 1 - min(F(u), F(R_{RT})) / F(u)`. -/
theorem rightOutsideProb_cond_Iio [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {u p : ℝ} (hu : 0 < cdf μ u) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (cond μ (Iio u)) p =
      1 - min (cdf μ u) (cdf μ ((1 / p) * μ.quantile ((1 - p) * cdf μ u) -
        ((1 - p) / p) * μ.quantile (p * cdf μ u))) / cdf μ u := by
  have hsing : μ {u} = 0 := (Measure.continuousAt_cdf_iff μ u).mp hcont.continuousAt
  have hne : μ (Iio u) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, measureReal_congr (Iio_ae_eq_Iic' hsing), ← cdf_eq_real]
    exact hu.ne'
  have : IsProbabilityMeasure (cond μ (Iio u)) := cond_isProbabilityMeasure hne
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_cond_Iio_of_continuous hcont hu, rightFence_def,
    quantile_cond_Iio_of_continuous hcont hu ⟨hp0, by linarith⟩,
    quantile_cond_Iio_of_continuous hcont hu ⟨by linarith, by linarith⟩]

/-- Theorem 2(k), left-truncated left outside probability (clamped at `0` when the left fence falls
below `l`, repairing the unclamped source expression; see `README.md`, `## Formalization Notes`):
`p_{L,p}(X | X > l) = (max(F(l), F(L_{LT})) - F(l)) / (1 - F(l))`. -/
theorem leftOutsideProb_cond_Ioi [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {l p : ℝ} (hl : cdf μ l < 1) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (cond μ (Ioi l)) p =
      (max (cdf μ l) (cdf μ ((1 / p) * μ.quantile (p + (1 - p) * cdf μ l) -
        ((1 - p) / p) * μ.quantile (1 - p + p * cdf μ l))) - cdf μ l) / (1 - cdf μ l) := by
  have hne : μ (Ioi l) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, μ.measureReal_Ioi_eq_one_sub_cdf]
    exact (sub_pos.mpr hl).ne'
  have : IsProbabilityMeasure (cond μ (Ioi l)) := cond_isProbabilityMeasure hne
  have hcontC : Continuous (cdf (cond μ (Ioi l))) := by
    have : (cdf (cond μ (Ioi l)) : ℝ → ℝ) =
        fun x ↦ (max (cdf μ l) (cdf μ x) - cdf μ l) / (1 - cdf μ l) :=
      funext (cdf_cond_Ioi hl)
    rw [this]
    exact ((continuous_const.max hcont).sub continuous_const).div_const _
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ hcontC, cdf_cond_Ioi hl, leftFence_def,
    quantile_cond_Ioi hl ⟨hp0, by linarith⟩,
    quantile_cond_Ioi hl ⟨by linarith, by linarith⟩]
  simp only [sub_sub_cancel]

/-- Theorem 2(k), left-truncated right outside probability:
`p_{R,p}(X | X > l) = (1 - max(F(l), F(R_{LT}))) / (1 - F(l))`. -/
theorem rightOutsideProb_cond_Ioi [IsProbabilityMeasure μ]
    {l p : ℝ} (hl : cdf μ l < 1) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (cond μ (Ioi l)) p =
      (1 - max (cdf μ l) (cdf μ ((1 / p) * μ.quantile (1 - p + p * cdf μ l) -
        ((1 - p) / p) * μ.quantile (p + (1 - p) * cdf μ l)))) / (1 - cdf μ l) := by
  have hne : μ (Ioi l) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, μ.measureReal_Ioi_eq_one_sub_cdf]
    exact (sub_pos.mpr hl).ne'
  have : IsProbabilityMeasure (cond μ (Ioi l)) := cond_isProbabilityMeasure hne
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_cond_Ioi hl, rightFence_def,
    quantile_cond_Ioi hl ⟨hp0, by linarith⟩,
    quantile_cond_Ioi hl ⟨by linarith, by linarith⟩]
  simp only [sub_sub_cancel]
  have hd : (1 - cdf μ l) ≠ 0 := (sub_pos.mpr hl).ne'
  field_simp [hd]
  ring

/-- Theorem 2(k), double-truncated left outside probability (clamped to `[F(l), F(u)]`, repairing
the unclamped source expression; see `README.md`, `## Formalization Notes`). -/
theorem leftOutsideProb_cond_Ioo [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {l u p : ℝ} (hlu : cdf μ l < cdf μ u) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (cond μ (Ioo l u)) p =
      (min (cdf μ u) (max (cdf μ l) (cdf μ
        ((1 / p) * μ.quantile (p * cdf μ u + (1 - p) * cdf μ l) -
          ((1 - p) / p) * μ.quantile ((1 - p) * cdf μ u + p * cdf μ l)))) - cdf μ l) /
        (cdf μ u - cdf μ l) := by
  have hsing : μ {u} = 0 := (Measure.continuousAt_cdf_iff μ u).mp hcont.continuousAt
  have hreal_u : μ.real (Iio u) = cdf μ u := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]
  have hLR : cdf μ l < μ.real (Iio u) := hreal_u.symm ▸ hlu
  have hne : μ (Ioo l u) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← Iio_sdiff_Iic,
      μ.measureReal_sdiff_of_isLowerSet (IsLowerSet.Iio u) (IsLowerSet.Iic l) measurableSet_Iic,
      hreal_u, ← cdf_eq_real, max_eq_left (sub_nonneg.mpr hlu.le)]
    exact (sub_pos.mpr hlu).ne'
  have : IsProbabilityMeasure (cond μ (Ioo l u)) := cond_isProbabilityMeasure hne
  have hcontC : Continuous (cdf (cond μ (Ioo l u))) := by
    have : (cdf (cond μ (Ioo l u)) : ℝ → ℝ) =
        fun x ↦ (min (cdf μ u) (max (cdf μ l) (cdf μ x)) - cdf μ l) / (cdf μ u - cdf μ l) := by
      funext x
      rw [Measure.cdf_cond_Ioo μ hLR x, hreal_u]
    rw [this]
    exact (((continuous_const.min (continuous_const.max hcont)).sub continuous_const).div_const _)
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ hcontC, Measure.cdf_cond_Ioo μ hLR, hreal_u,
    leftFence_def,
    Measure.quantile_cond_Ioo μ hLR ⟨hp0, by linarith⟩,
    Measure.quantile_cond_Ioo μ hLR ⟨by linarith, by linarith⟩, hreal_u]
  have h1 : cdf μ l + p * (cdf μ u - cdf μ l) = p * cdf μ u + (1 - p) * cdf μ l := by ring
  have h2 : cdf μ l + (1 - p) * (cdf μ u - cdf μ l) = (1 - p) * cdf μ u + p * cdf μ l := by ring
  rw [h1, h2]

/-- Theorem 2(k), double-truncated right outside probability (clamped to `[F(l), F(u)]`, repairing
the unclamped source expression; see `README.md`, `## Formalization Notes`). -/
theorem rightOutsideProb_cond_Ioo [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {l u p : ℝ} (hlu : cdf μ l < cdf μ u) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (cond μ (Ioo l u)) p =
      (cdf μ u - min (cdf μ u) (max (cdf μ l) (cdf μ
        ((1 / p) * μ.quantile ((1 - p) * cdf μ u + p * cdf μ l) -
          ((1 - p) / p) * μ.quantile (p * cdf μ u + (1 - p) * cdf μ l))))) /
        (cdf μ u - cdf μ l) := by
  have hsing : μ {u} = 0 := (Measure.continuousAt_cdf_iff μ u).mp hcont.continuousAt
  have hreal_u : μ.real (Iio u) = cdf μ u := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]
  have hLR : cdf μ l < μ.real (Iio u) := hreal_u.symm ▸ hlu
  have hne : μ (Ioo l u) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← Iio_sdiff_Iic,
      μ.measureReal_sdiff_of_isLowerSet (IsLowerSet.Iio u) (IsLowerSet.Iic l) measurableSet_Iic,
      hreal_u, ← cdf_eq_real, max_eq_left (sub_nonneg.mpr hlu.le)]
    exact (sub_pos.mpr hlu).ne'
  have : IsProbabilityMeasure (cond μ (Ioo l u)) := cond_isProbabilityMeasure hne
  rw [rightOutsideProb_eq_one_sub_cdf, Measure.cdf_cond_Ioo μ hLR, hreal_u, rightFence_def,
    Measure.quantile_cond_Ioo μ hLR ⟨hp0, by linarith⟩,
    Measure.quantile_cond_Ioo μ hLR ⟨by linarith, by linarith⟩, hreal_u]
  have hd : cdf μ u - cdf μ l ≠ 0 := (sub_pos.mpr hlu).ne'
  have h1 : cdf μ l + (1 - p) * (cdf μ u - cdf μ l) = (1 - p) * cdf μ u + p * cdf μ l := by ring
  have h2 : cdf μ l + p * (cdf μ u - cdf μ l) = p * cdf μ u + (1 - p) * cdf μ l := by ring
  rw [h1, h2]
  field_simp [hd]
  ring

end ExtremesAndTruncation

end Papers.arxiv_1902_03810
