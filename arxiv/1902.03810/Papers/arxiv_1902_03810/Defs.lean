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

public import PaperLib.Probability.Cdf.RationalGrid
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Cdf

/-!
# Definitions and Monotonicity of $p$-Fences and Probabilities for $p$-Outside Values

This module introduces the empirical and theoretical $p$-left and $p$-right fences, the empirical
$p$-outside value counts $n_L(p, n)$ and $n_R(p, n)$, and the theoretical probabilities
$p_{L,p}(\mu)$ and $p_{R,p}(\mu)$ of observing left and right $p$-outside values for a real
probability law $\mu$, together with their fundamental algebraic identities and monotonicity in $p$
on $(0, 1/2]$.

## Main declarations

* `Papers.arxiv_1902_03810.empiricalQuantile`, `Papers.arxiv_1902_03810.empiricalLeftFence`,
  `Papers.arxiv_1902_03810.empiricalRightFence`: empirical $p$-quantile $F_n^\leftarrow(p) =
  X_{(\lfloor (n + 1) p \rfloor, n)}$ and empirical $p$-left and $p$-right fences $L_n, R_n$.
* `Papers.arxiv_1902_03810.IsLeftOutsideValue`, `Papers.arxiv_1902_03810.IsRightOutsideValue`,
  `Papers.arxiv_1902_03810.leftOutsideCount`, `Papers.arxiv_1902_03810.rightOutsideCount`:
  sample $p$-outside value predicates and counts $n_L(p, n)$ and $n_R(p, n)$.
* `Papers.arxiv_1902_03810.leftFence`, `Papers.arxiv_1902_03810.rightFence`,
  `Papers.arxiv_1902_03810.leftOutsideProb`, `Papers.arxiv_1902_03810.rightOutsideProb`:
  theoretical $p$-left and $p$-right fences $L(\mu, p), R(\mu, p)$ and probabilities
  $p_{L,p}(\mu), p_{R,p}(\mu)$.
* `Papers.arxiv_1902_03810.leftFence_add_rightFence`,
  `Papers.arxiv_1902_03810.mul_rightFence_sub_quantile`,
  `Papers.arxiv_1902_03810.mul_quantile_sub_leftFence`,
  `Papers.arxiv_1902_03810.leftFence_one_half`, `Papers.arxiv_1902_03810.rightFence_one_half`,
  `Papers.arxiv_1902_03810.leftOutsideProb_one_half`,
  `Papers.arxiv_1902_03810.rightOutsideProb_one_half`: fence symmetry, spread identities, and
  median evaluation at $p = 1/2$.
* `Papers.arxiv_1902_03810.hasDerivAt_quantile_of_hasDerivAt_cdf`,
  `Papers.arxiv_1902_03810.hasDerivAt_leftFence`,
  `Papers.arxiv_1902_03810.hasDerivAt_rightFence`,
  `Papers.arxiv_1902_03810.strictMonoOn_leftFence`,
  `Papers.arxiv_1902_03810.strictAntiOn_rightFence`,
  `Papers.arxiv_1902_03810.monotoneOn_leftFence`,
  `Papers.arxiv_1902_03810.antitoneOn_rightFence`,
  `Papers.arxiv_1902_03810.monotoneOn_leftOutsideProb`,
  `Papers.arxiv_1902_03810.monotoneOn_rightOutsideProb`: derivative formulas and monotonicity of
  $L(\mu, p)$, $R(\mu, p)$, $p_{L,p}(\mu)$, and $p_{R,p}(\mu)$ on $(0, 1/2]$.

## Source correspondence

Corresponds to Section 2 of Pavlina Jordanova, *Tails and probabilities for $p$-outside values*
(`arXiv:1902.03810`, `May_2019_Tails_and_probabilities_for_p_outliers.tex`):
* Lines 138–155: `empiricalQuantile`, `empiricalLeftFence`, `empiricalRightFence`,
  `empiricalLeftFence_add_empiricalRightFence`, `mul_empiricalRightFence_sub_empiricalQuantile`,
  `mul_empiricalQuantile_sub_empiricalLeftFence`.
* Definition 1 (lines 177–186): `IsLeftOutsideValue`, `IsRightOutsideValue`,
  `leftOutsideCount`, `rightOutsideCount`.
* Lines 188–212: `leftFence`, `rightFence`, `leftOutsideProb`, `rightOutsideProb`,
  `leftFence_add_rightFence`, `leftFence_one_half`, `rightFence_one_half`,
  `leftOutsideProb_one_half`, `rightOutsideProb_one_half`.
* Theorem 1 (lines 214–220): `hasDerivAt_leftFence`, `hasDerivAt_rightFence`,
  `strictMonoOn_leftFence`, `strictAntiOn_rightFence`, `monotoneOn_leftFence`,
  `antitoneOn_rightFence`, `monotoneOn_leftOutsideProb`, `monotoneOn_rightOutsideProb`.
-/

public section

noncomputable section

namespace Papers.arxiv_1902_03810

open Filter MeasureTheory ProbabilityTheory Set Topology

/-! ### Empirical Quantiles, Fences, and Outside-Value Counts -/

section Empirical

/-- Empirical $p$-quantile $F_n^\leftarrow(p) := X_{(\lfloor (n + 1) p \rfloor, n)}$ of the first
`n` observations of a real sequence `x : ℕ → ℝ`. -/
def empiricalQuantile (x : ℕ → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  seqOrderStatistic x n ⌊((n : ℝ) + 1) * p⌋₊

/-- Unfolding identity for `Papers.arxiv_1902_03810.empiricalQuantile`. -/
theorem empiricalQuantile_def (x : ℕ → ℝ) (n : ℕ) (p : ℝ) :
    empiricalQuantile x n p = seqOrderStatistic x n ⌊((n : ℝ) + 1) * p⌋₊ := by rfl

/-- Measurability of `x ↦ empiricalQuantile x n p`. -/
@[fun_prop]
theorem measurable_empiricalQuantile (n : ℕ) (p : ℝ) :
    Measurable (fun x : ℕ → ℝ ↦ empiricalQuantile x n p) :=
  measurable_seqOrderStatistic n ⌊((n : ℝ) + 1) * p⌋₊

/-- Empirical $p$-right fence
$R_n(x, p) = \frac{1}{p} F_n^\leftarrow(1 - p) - \frac{1 - p}{p} F_n^\leftarrow(p)$. -/
def empiricalRightFence (x : ℕ → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  (1 / p) * empiricalQuantile x n (1 - p) - ((1 - p) / p) * empiricalQuantile x n p

/-- Unfolding identity for `Papers.arxiv_1902_03810.empiricalRightFence`. -/
theorem empiricalRightFence_def (x : ℕ → ℝ) (n : ℕ) (p : ℝ) :
    empiricalRightFence x n p =
      (1 / p) * empiricalQuantile x n (1 - p) - ((1 - p) / p) * empiricalQuantile x n p := by rfl

/-- Spread form of the empirical $p$-right fence:
$R_n(x, p) = F_n^\leftarrow(1 - p) +
  \frac{1 - p}{p} (F_n^\leftarrow(1 - p) - F_n^\leftarrow(p))$. -/
theorem empiricalRightFence_eq_add_spread (x : ℕ → ℝ) (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    empiricalRightFence x n p =
      empiricalQuantile x n (1 - p) +
        ((1 - p) / p) * (empiricalQuantile x n (1 - p) - empiricalQuantile x n p) := by
  rw [empiricalRightFence_def]
  field_simp [hp]
  ring

/-- Empirical $p$-left fence
$L_n(x, p) = \frac{1}{p} F_n^\leftarrow(p) - \frac{1 - p}{p} F_n^\leftarrow(1 - p)$. -/
def empiricalLeftFence (x : ℕ → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  (1 / p) * empiricalQuantile x n p - ((1 - p) / p) * empiricalQuantile x n (1 - p)

/-- Unfolding identity for `Papers.arxiv_1902_03810.empiricalLeftFence`. -/
theorem empiricalLeftFence_def (x : ℕ → ℝ) (n : ℕ) (p : ℝ) :
    empiricalLeftFence x n p =
      (1 / p) * empiricalQuantile x n p - ((1 - p) / p) * empiricalQuantile x n (1 - p) := by rfl

/-- Spread form of the empirical $p$-left fence:
$L_n(x, p) = F_n^\leftarrow(p) -
  \frac{1 - p}{p} (F_n^\leftarrow(1 - p) - F_n^\leftarrow(p))$. -/
theorem empiricalLeftFence_eq_sub_spread (x : ℕ → ℝ) (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    empiricalLeftFence x n p =
      empiricalQuantile x n p -
        ((1 - p) / p) * (empiricalQuantile x n (1 - p) - empiricalQuantile x n p) := by
  rw [empiricalLeftFence_def]
  field_simp [hp]
  ring

/-- Measurability of `x ↦ empiricalRightFence x n p`. -/
@[fun_prop]
theorem measurable_empiricalRightFence (n : ℕ) (p : ℝ) :
    Measurable (fun x : ℕ → ℝ ↦ empiricalRightFence x n p) :=
  (measurable_const.mul (measurable_empiricalQuantile n (1 - p))).sub
    (measurable_const.mul (measurable_empiricalQuantile n p))

/-- Measurability of `x ↦ empiricalLeftFence x n p`. -/
@[fun_prop]
theorem measurable_empiricalLeftFence (n : ℕ) (p : ℝ) :
    Measurable (fun x : ℕ → ℝ ↦ empiricalLeftFence x n p) :=
  (measurable_const.mul (measurable_empiricalQuantile n p)).sub
    (measurable_const.mul (measurable_empiricalQuantile n (1 - p)))

/-- Sum of the empirical $p$-left and $p$-right fences equals the sum of the empirical $p$- and
$(1 - p)$-quantiles. -/
theorem empiricalLeftFence_add_empiricalRightFence (x : ℕ → ℝ) (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    empiricalLeftFence x n p + empiricalRightFence x n p =
      empiricalQuantile x n (1 - p) + empiricalQuantile x n p := by
  rw [empiricalLeftFence_def, empiricalRightFence_def]
  field_simp [hp]
  ring

/-- Spread identity for the empirical $p$-right fence:
$p (R_n(x, p) - F_n^\leftarrow(p)) = F_n^\leftarrow(1 - p) - F_n^\leftarrow(p)$. -/
theorem mul_empiricalRightFence_sub_empiricalQuantile (x : ℕ → ℝ) (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    p * (empiricalRightFence x n p - empiricalQuantile x n p) =
      empiricalQuantile x n (1 - p) - empiricalQuantile x n p := by
  rw [empiricalRightFence_def]
  field_simp [hp]
  ring

/-- Spread identity for the empirical $p$-left fence:
$p (F_n^\leftarrow(1 - p) - L_n(x, p)) = F_n^\leftarrow(1 - p) - F_n^\leftarrow(p)$. -/
theorem mul_empiricalQuantile_sub_empiricalLeftFence (x : ℕ → ℝ) (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    p * (empiricalQuantile x n (1 - p) - empiricalLeftFence x n p) =
      empiricalQuantile x n (1 - p) - empiricalQuantile x n p := by
  rw [empiricalLeftFence_def]
  field_simp [hp]
  ring

/-- Predicate that an observation `y` is a sample right $p$-outside value relative to the first `n`
terms of `x`: `y > R_n(x, p)`. -/
def IsRightOutsideValue (x : ℕ → ℝ) (n : ℕ) (p y : ℝ) : Prop :=
  empiricalRightFence x n p < y

/-- Predicate that an observation `y` is a sample left $p$-outside value relative to the first `n`
terms of `x`: `y < L_n(x, p)`. -/
def IsLeftOutsideValue (x : ℕ → ℝ) (n : ℕ) (p y : ℝ) : Prop :=
  y < empiricalLeftFence x n p

@[simp, grind =]
theorem isRightOutsideValue_iff (x : ℕ → ℝ) (n : ℕ) (p y : ℝ) :
    IsRightOutsideValue x n p y ↔ empiricalRightFence x n p < y := by rfl

@[simp, grind =]
theorem isLeftOutsideValue_iff (x : ℕ → ℝ) (n : ℕ) (p y : ℝ) :
    IsLeftOutsideValue x n p y ↔ y < empiricalLeftFence x n p := by rfl

/-- Number $n_R(p, n)$ of sample right $p$-outside values among `(x 0, ..., x (n - 1))`. -/
def rightOutsideCount (x : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j ↦ empiricalRightFence x n p < x j).card

/-- Number $n_L(p, n)$ of sample left $p$-outside values among `(x 0, ..., x (n - 1))`. -/
def leftOutsideCount (x : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j ↦ x j < empiricalLeftFence x n p).card

/-- Unfolding identity for `Papers.arxiv_1902_03810.rightOutsideCount`. -/
theorem rightOutsideCount_def (x : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    rightOutsideCount x p n =
      ((Finset.range n).filter fun j ↦ empiricalRightFence x n p < x j).card := by rfl

/-- Unfolding identity for `Papers.arxiv_1902_03810.leftOutsideCount`. -/
theorem leftOutsideCount_def (x : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    leftOutsideCount x p n =
      ((Finset.range n).filter fun j ↦ x j < empiricalLeftFence x n p).card := by rfl

/-- `rightOutsideCount x p n` is at most the sample size `n`. -/
theorem rightOutsideCount_le (x : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    rightOutsideCount x p n ≤ n := by
  rw [rightOutsideCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- `leftOutsideCount x p n` is at most the sample size `n`. -/
theorem leftOutsideCount_le (x : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    leftOutsideCount x p n ≤ n := by
  rw [leftOutsideCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- Real cast of `rightOutsideCount` as a sum of indicator values over `Finset.range n`. -/
theorem rightOutsideCount_cast_eq_sum (x : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    (rightOutsideCount x p n : ℝ) =
      ∑ j ∈ Finset.range n, if empiricalRightFence x n p < x j then (1 : ℝ) else 0 := by
  rw [rightOutsideCount_def, Finset.sum_boole]

/-- Real cast of `leftOutsideCount` as a sum of indicator values over `Finset.range n`. -/
theorem leftOutsideCount_cast_eq_sum (x : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    (leftOutsideCount x p n : ℝ) =
      ∑ j ∈ Finset.range n, if x j < empiricalLeftFence x n p then (1 : ℝ) else 0 := by
  rw [leftOutsideCount_def, Finset.sum_boole]

/-- Measurability of `x ↦ rightOutsideCount x p n`. -/
@[fun_prop]
theorem measurable_rightOutsideCount (p : ℝ) (n : ℕ) :
    Measurable (fun x : ℕ → ℝ ↦ rightOutsideCount x p n) := by
  have hcast : (fun x : ℕ → ℝ ↦ rightOutsideCount x p n) =
      fun x ↦ ∑ j ∈ Finset.range n, if empiricalRightFence x n p < x j then 1 else 0 := by
    funext x
    rw [rightOutsideCount_def, Finset.sum_boole]
    simp
  rw [hcast]
  refine Finset.measurable_sum (Finset.range n) fun j _ ↦ ?_
  exact Measurable.ite
    (measurableSet_lt (measurable_empiricalRightFence n p) (measurable_pi_apply j))
    measurable_const measurable_const

/-- Measurability of `x ↦ leftOutsideCount x p n`. -/
@[fun_prop]
theorem measurable_leftOutsideCount (p : ℝ) (n : ℕ) :
    Measurable (fun x : ℕ → ℝ ↦ leftOutsideCount x p n) := by
  have hcast : (fun x : ℕ → ℝ ↦ leftOutsideCount x p n) =
      fun x ↦ ∑ j ∈ Finset.range n, if x j < empiricalLeftFence x n p then 1 else 0 := by
    funext x
    rw [leftOutsideCount_def, Finset.sum_boole]
    simp
  rw [hcast]
  refine Finset.measurable_sum (Finset.range n) fun j _ ↦ ?_
  exact Measurable.ite
    (measurableSet_lt (measurable_pi_apply j) (measurable_empiricalLeftFence n p))
    measurable_const measurable_const

/-- Relation between `rightOutsideCount` and `prefixEmpiricalCdf`:
`rightOutsideCount x p n / n = 1 - prefixEmpiricalCdf x n (empiricalRightFence x n p)` for `0 < n`.
-/
theorem rightOutsideCount_div_eq_one_sub_prefixEmpiricalCdf (x : ℕ → ℝ) (p : ℝ) {n : ℕ}
    (hn : 0 < n) :
    (rightOutsideCount x p n : ℝ) / (n : ℝ) =
      1 - prefixEmpiricalCdf x n (empiricalRightFence x n p) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rightOutsideCount_cast_eq_sum, prefixEmpiricalCdf_apply, div_eq_inv_mul]
  have hsum : (∑ j ∈ Finset.range n, if empiricalRightFence x n p < x j then (1 : ℝ) else 0) +
      (∑ j ∈ Finset.range n, if x j ≤ empiricalRightFence x n p then (1 : ℝ) else 0) = (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j ∈ Finset.range n,
        (if empiricalRightFence x n p < x j then (1 : ℝ) else 0) +
          (if x j ≤ empiricalRightFence x n p then (1 : ℝ) else 0) = 1 := fun j _ ↦ by
      by_cases h : x j ≤ empiricalRightFence x n p
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hmul : (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n,
      if empiricalRightFence x n p < x j then (1 : ℝ) else 0) =
      (n : ℝ)⁻¹ * ((n : ℝ) - ∑ j ∈ Finset.range n,
        if x j ≤ empiricalRightFence x n p then (1 : ℝ) else 0) := by
    congr 1; linarith
  rw [hmul, mul_sub, inv_mul_cancel₀ hn0]

end Empirical

/-! ### Theoretical $p$-Fences and $p$-Outside Probabilities -/

section Theoretical

variable {μ : Measure ℝ}

/-- Theoretical $p$-right fence
$R(\mu, p) = \frac{1}{p} F_\mu^\leftarrow(1 - p) - \frac{1 - p}{p} F_\mu^\leftarrow(p)$. -/
def rightFence (μ : Measure ℝ) (p : ℝ) : ℝ :=
  (1 / p) * μ.quantile (1 - p) - ((1 - p) / p) * μ.quantile p

/-- Unfolding identity for `Papers.arxiv_1902_03810.rightFence`. -/
theorem rightFence_def (μ : Measure ℝ) (p : ℝ) :
    rightFence μ p = (1 / p) * μ.quantile (1 - p) - ((1 - p) / p) * μ.quantile p := by rfl

/-- Spread form of the theoretical $p$-right fence. -/
theorem rightFence_eq_add_spread (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    rightFence μ p =
      μ.quantile (1 - p) + ((1 - p) / p) * (μ.quantile (1 - p) - μ.quantile p) := by
  rw [rightFence_def]
  field_simp [hp]
  ring

/-- Theoretical $p$-left fence
$L(\mu, p) = \frac{1}{p} F_\mu^\leftarrow(p) - \frac{1 - p}{p} F_\mu^\leftarrow(1 - p)$. -/
def leftFence (μ : Measure ℝ) (p : ℝ) : ℝ :=
  (1 / p) * μ.quantile p - ((1 - p) / p) * μ.quantile (1 - p)

/-- Unfolding identity for `Papers.arxiv_1902_03810.leftFence`. -/
theorem leftFence_def (μ : Measure ℝ) (p : ℝ) :
    leftFence μ p = (1 / p) * μ.quantile p - ((1 - p) / p) * μ.quantile (1 - p) := by rfl

/-- Spread form of the theoretical $p$-left fence. -/
theorem leftFence_eq_sub_spread (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    leftFence μ p =
      μ.quantile p - ((1 - p) / p) * (μ.quantile (1 - p) - μ.quantile p) := by
  rw [leftFence_def]
  field_simp [hp]
  ring

/-- Sum of the theoretical $p$-left and $p$-right fences equals the sum of the $p$- and
$(1 - p)$-quantiles. -/
theorem leftFence_add_rightFence (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    leftFence μ p + rightFence μ p = μ.quantile (1 - p) + μ.quantile p := by
  rw [leftFence_def, rightFence_def]
  field_simp [hp]
  ring

/-- Spread identity for the theoretical $p$-right fence:
$p (R(\mu, p) - F_\mu^\leftarrow(p)) = F_\mu^\leftarrow(1 - p) - F_\mu^\leftarrow(p)$. -/
theorem mul_rightFence_sub_quantile (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    p * (rightFence μ p - μ.quantile p) = μ.quantile (1 - p) - μ.quantile p := by
  rw [rightFence_def]
  field_simp [hp]
  ring

/-- Spread identity for the theoretical $p$-left fence:
$p (F_\mu^\leftarrow(1 - p) - L(\mu, p)) = F_\mu^\leftarrow(1 - p) - F_\mu^\leftarrow(p)$. -/
theorem mul_quantile_sub_leftFence (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    p * (μ.quantile (1 - p) - leftFence μ p) = μ.quantile (1 - p) - μ.quantile p := by
  rw [leftFence_def]
  field_simp [hp]
  ring

/-- Ordering of fences and quantiles for `p ∈ (0, 1/2]`:
`leftFence μ p ≤ μ.quantile p ≤ μ.quantile (1 - p) ≤ rightFence μ p`. -/
theorem leftFence_le_quantile (μ : Measure ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftFence μ p ≤ μ.quantile p := by
  rw [leftFence_eq_sub_spread μ hp0.ne']
  have hq : μ.quantile p ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcoef : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  nlinarith

/-- Ordering `μ.quantile (1 - p) ≤ rightFence μ p` for `p ∈ (0, 1/2]`. -/
theorem quantile_le_rightFence (μ : Measure ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    μ.quantile (1 - p) ≤ rightFence μ p := by
  rw [rightFence_eq_add_spread μ hp0.ne']
  have hq : μ.quantile p ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcoef : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  nlinarith

/-- Theoretical probability $p_{L,p}(\mu) = \mu((-\infty, L(\mu, p)))$ of a left $p$-outside value.
-/
def leftOutsideProb (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.real (Iio (leftFence μ p))

/-- Theoretical probability $p_{R,p}(\mu) = \mu((R(\mu, p), \infty))$ of a right $p$-outside value.
-/
def rightOutsideProb (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.real (Ioi (rightFence μ p))

/-- Unfolding identity for `Papers.arxiv_1902_03810.leftOutsideProb`. -/
theorem leftOutsideProb_def (μ : Measure ℝ) (p : ℝ) :
    leftOutsideProb μ p = μ.real (Iio (leftFence μ p)) := by rfl

/-- Unfolding identity for `Papers.arxiv_1902_03810.rightOutsideProb`. -/
theorem rightOutsideProb_def (μ : Measure ℝ) (p : ℝ) :
    rightOutsideProb μ p = μ.real (Ioi (rightFence μ p)) := by rfl

/-- For a probability measure `μ`, `rightOutsideProb μ p = 1 - cdf μ (rightFence μ p)`. -/
theorem rightOutsideProb_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    rightOutsideProb μ p = 1 - cdf μ (rightFence μ p) :=
  μ.measureReal_Ioi_eq_one_sub_cdf (rightFence μ p)

/-- For a probability measure `μ` with continuous CDF,
`leftOutsideProb μ p = cdf μ (leftFence μ p)`. -/
theorem leftOutsideProb_eq_cdf_of_continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (p : ℝ) :
    leftOutsideProb μ p = cdf μ (leftFence μ p) := by
  have hsing : μ {leftFence μ p} = 0 :=
    (Measure.continuousAt_cdf_iff μ (leftFence μ p)).mp hcont.continuousAt
  rw [leftOutsideProb_def, cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]

/-- For an atomless probability measure `μ`, `leftOutsideProb μ p = cdf μ (leftFence μ p)`. -/
theorem leftOutsideProb_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (p : ℝ) : leftOutsideProb μ p = cdf μ (leftFence μ p) :=
  leftOutsideProb_eq_cdf_of_continuous_cdf μ (Measure.continuous_cdf_of_noAtoms μ) p

/-- At `p = 1 / 2`, the theoretical left fence equals the median `μ.quantile (1 / 2)`. -/
theorem leftFence_one_half (μ : Measure ℝ) : leftFence μ (1 / 2) = μ.quantile (1 / 2) := by
  rw [leftFence_def]
  norm_num
  ring

/-- At `p = 1 / 2`, the theoretical right fence equals the median `μ.quantile (1 / 2)`. -/
theorem rightFence_one_half (μ : Measure ℝ) : rightFence μ (1 / 2) = μ.quantile (1 / 2) := by
  rw [rightFence_def]
  norm_num
  ring

/-- For a probability law with continuous CDF, `leftOutsideProb μ (1 / 2) = 1 / 2`. -/
theorem leftOutsideProb_one_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : leftOutsideProb μ (1 / 2) = 1 / 2 := by
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf μ hcont, leftFence_one_half,
    Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)]

/-- For a probability law with continuous CDF, `rightOutsideProb μ (1 / 2) = 1 / 2`. -/
theorem rightOutsideProb_one_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : rightOutsideProb μ (1 / 2) = 1 / 2 := by
  rw [rightOutsideProb_eq_one_sub_cdf, rightFence_one_half,
    Measure.cdf_quantile μ hcont (by norm_num) (by norm_num)]
  norm_num

/-! ### Monotonicity in $p \in (0, 1/2]$ (Theorem 1) -/

/-- Inverse-function derivative of `μ.quantile` at `u ∈ (0, 1)`: if `cdf μ` is continuous and has
positive derivative `c > 0` at `μ.quantile u`, then `HasDerivAt μ.quantile c⁻¹ u`. -/
theorem hasDerivAt_quantile_of_hasDerivAt_cdf (μ : Measure ℝ) (hcont : Continuous (cdf μ))
    {u c : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hc : 0 < c)
    (hderiv : HasDerivAt (cdf μ) c (μ.quantile u)) :
    HasDerivAt μ.quantile c⁻¹ u := by
  have hcdf_q : cdf μ (μ.quantile u) = u := Measure.cdf_quantile μ hcont hu0 hu1
  have hcont_q : ContinuousAt μ.quantile u := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha' : cdf μ a < u := (Measure.lt_quantile_iff μ hu0 hu1).mp ha
      filter_upwards [Ioo_mem_nhds hu0 hu1, eventually_gt_nhds ha'] with v hv hav
      exact (Measure.lt_quantile_iff μ hv.1 hv.2).mpr hav
    · have hlt : u < cdf μ b := by
        have hslope := hderiv.tendsto_slope_zero_right
        have hmem1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) (b - μ.quantile u) :=
          Ioo_mem_nhdsGT (sub_pos.mpr hb)
        have hmem2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
            c / 2 < r⁻¹ • (cdf μ (μ.quantile u + r) - cdf μ (μ.quantile u)) :=
          hslope.eventually (Ioi_mem_nhds (half_lt_self hc))
        obtain ⟨r, ⟨hr_pos, hr_lt⟩, hr_slope⟩ := (hmem1.and hmem2).exists
        have hpos_slope : c / 2 < r⁻¹ * (cdf μ (μ.quantile u + r) - cdf μ (μ.quantile u)) := by
          simpa [smul_eq_mul] using hr_slope
        have hdiff_pos : 0 < cdf μ (μ.quantile u + r) - cdf μ (μ.quantile u) := by
          have hmul := mul_lt_mul_of_pos_left hpos_slope hr_pos
          rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
          exact (mul_pos hr_pos (half_pos hc)).trans hmul
        exact (by linarith : u < cdf μ (μ.quantile u + r)).trans_le
          (monotone_cdf μ (by linarith : μ.quantile u + r ≤ b))
      filter_upwards [Ioo_mem_nhds hu0 hu1, eventually_lt_nhds hlt] with v hv hvb
      have hle : μ.quantile v ≤ b := (Measure.quantile_le_iff μ hv.1 hv.2).mpr hvb.le
      refine hle.lt_of_ne fun heq ↦ ?_
      rw [← heq, Measure.cdf_quantile μ hcont hv.1 hv.2] at hvb
      exact lt_irrefl v hvb
  refine hderiv.of_local_left_inverse hcont_q hc.ne' ?_
  filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv
  exact Measure.cdf_quantile μ hcont hv.1 hv.2

/-- Explicit derivative of the theoretical $p$-left fence `p ↦ leftFence μ p` at `p ∈ (0, 1/2]`
when `cdf μ` is continuous and has positive derivatives `fp, f1p` at `μ.quantile p` and
`μ.quantile (1 - p)`. -/
theorem hasDerivAt_leftFence (μ : Measure ℝ) (hcont : Continuous (cdf μ))
    {p fp f1p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hfp : 0 < fp) (hf1p : 0 < f1p)
    (hd1 : HasDerivAt (cdf μ) fp (μ.quantile p))
    (hd2 : HasDerivAt (cdf μ) f1p (μ.quantile (1 - p))) :
    HasDerivAt (leftFence μ)
      (1 / (p * fp) + (μ.quantile (1 - p) - μ.quantile p) / p ^ 2 + (1 - p) / (p * f1p)) p := by
  have hp_lt1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hq1 : HasDerivAt μ.quantile fp⁻¹ p :=
    hasDerivAt_quantile_of_hasDerivAt_cdf μ hcont hp0 hp_lt1 hfp hd1
  have hq2 : HasDerivAt (fun t ↦ μ.quantile (1 - t)) (-f1p⁻¹) p := by
    have h := (hasDerivAt_quantile_of_hasDerivAt_cdf μ hcont h1p0 h1p1 hf1p hd2).comp p
      ((hasDerivAt_id p).const_sub 1)
    simpa [Function.comp_def] using h
  have hc1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / p ^ 2)) p := by
    simpa [one_div] using hasDerivAt_inv hp0.ne'
  have hc2 : HasDerivAt (fun t : ℝ ↦ (1 - t) / t) (-(1 / p ^ 2)) p := by
    have heq : (fun t : ℝ ↦ (1 - t) / t) =ᶠ[𝓝 p] fun t ↦ 1 / t - 1 := by
      filter_upwards [Ioi_mem_nhds hp0] with t (ht : 0 < t)
      field_simp [ht.ne']
    exact (hc1.sub_const 1).congr_of_eventuallyEq heq
  have htot := (hc1.mul hq1).sub (hc2.mul hq2)
  refine htot.congr_deriv ?_
  field_simp [hp0.ne', hfp.ne', hf1p.ne']
  ring

/-- Explicit derivative of the theoretical $p$-right fence `p ↦ rightFence μ p` at `p ∈ (0, 1/2]`
when `cdf μ` is continuous and has positive derivatives `fp, f1p` at `μ.quantile p` and
`μ.quantile (1 - p)`. -/
theorem hasDerivAt_rightFence (μ : Measure ℝ) (hcont : Continuous (cdf μ))
    {p fp f1p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hfp : 0 < fp) (hf1p : 0 < f1p)
    (hd1 : HasDerivAt (cdf μ) fp (μ.quantile p))
    (hd2 : HasDerivAt (cdf μ) f1p (μ.quantile (1 - p))) :
    HasDerivAt (rightFence μ)
      ((μ.quantile p - μ.quantile (1 - p)) / p ^ 2 - 1 / (p * f1p) - (1 - p) / (p * fp)) p := by
  have hp_lt1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hq1 : HasDerivAt μ.quantile fp⁻¹ p :=
    hasDerivAt_quantile_of_hasDerivAt_cdf μ hcont hp0 hp_lt1 hfp hd1
  have hq2 : HasDerivAt (fun t ↦ μ.quantile (1 - t)) (-f1p⁻¹) p := by
    have h := (hasDerivAt_quantile_of_hasDerivAt_cdf μ hcont h1p0 h1p1 hf1p hd2).comp p
      ((hasDerivAt_id p).const_sub 1)
    simpa [Function.comp_def] using h
  have hc1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / p ^ 2)) p := by
    simpa [one_div] using hasDerivAt_inv hp0.ne'
  have hc2 : HasDerivAt (fun t : ℝ ↦ (1 - t) / t) (-(1 / p ^ 2)) p := by
    have heq : (fun t : ℝ ↦ (1 - t) / t) =ᶠ[𝓝 p] fun t ↦ 1 / t - 1 := by
      filter_upwards [Ioi_mem_nhds hp0] with t (ht : 0 < t)
      field_simp [ht.ne']
    exact (hc1.sub_const 1).congr_of_eventuallyEq heq
  have htot := (hc1.mul hq2).sub (hc2.mul hq1)
  refine htot.congr_deriv ?_
  field_simp [hp0.ne', hfp.ne', hf1p.ne']
  ring

private lemma quantile_spread_nonneg_and_coef_le (μ : Measure ℝ) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioc (0 : ℝ) (1 / 2)) (hp₂ : p₂ ∈ Ioc (0 : ℝ) (1 / 2)) (h12 : p₁ ≤ p₂) :
    0 ≤ μ.quantile (1 - p₂) - μ.quantile p₂ ∧
      (1 - p₂) / p₂ ≤ (1 - p₁) / p₁ ∧ 0 ≤ (1 - p₁) / p₁ := by
  refine ⟨sub_nonneg.mpr (μ.monotoneOn_quantile ⟨hp₂.1, by linarith [hp₂.2]⟩
      ⟨by linarith [hp₂.2], by linarith [hp₂.1]⟩ (by linarith [hp₂.2])), ?_,
      div_nonneg (by linarith [hp₁.2]) hp₁.1.le⟩
  rw [div_le_div_iff₀ hp₂.1 hp₁.1]
  nlinarith

/-- For any real measure `μ`, the theoretical $p$-left fence `p ↦ leftFence μ p` is nondecreasing on
`(0, 1/2]`. -/
theorem monotoneOn_leftFence (μ : Measure ℝ) : MonotoneOn (leftFence μ) (Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ h12
  rw [leftFence_eq_sub_spread μ hp₁.1.ne', leftFence_eq_sub_spread μ hp₂.1.ne']
  have hq1 : μ.quantile p₁ ≤ μ.quantile p₂ :=
    μ.monotoneOn_quantile ⟨hp₁.1, by linarith [hp₁.2]⟩ ⟨hp₂.1, by linarith [hp₂.2]⟩ h12
  have hq2 : μ.quantile (1 - p₂) ≤ μ.quantile (1 - p₁) :=
    μ.monotoneOn_quantile ⟨by linarith [hp₂.2], by linarith [hp₂.1]⟩
      ⟨by linarith [hp₁.2], by linarith [hp₁.1]⟩ (by linarith)
  obtain ⟨hspread_nn, hcoef_le, hcoef_nn⟩ := quantile_spread_nonneg_and_coef_le μ hp₁ hp₂ h12
  nlinarith

/-- For any real measure `μ`, the theoretical $p$-right fence `p ↦ rightFence μ p` is nonincreasing
on `(0, 1/2]`. -/
theorem antitoneOn_rightFence (μ : Measure ℝ) : AntitoneOn (rightFence μ) (Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ h12
  rw [rightFence_eq_add_spread μ hp₁.1.ne', rightFence_eq_add_spread μ hp₂.1.ne']
  have hq1 : μ.quantile p₁ ≤ μ.quantile p₂ :=
    μ.monotoneOn_quantile ⟨hp₁.1, by linarith [hp₁.2]⟩ ⟨hp₂.1, by linarith [hp₂.2]⟩ h12
  have hq2 : μ.quantile (1 - p₂) ≤ μ.quantile (1 - p₁) :=
    μ.monotoneOn_quantile ⟨by linarith [hp₂.2], by linarith [hp₂.1]⟩
      ⟨by linarith [hp₁.2], by linarith [hp₁.1]⟩ (by linarith)
  obtain ⟨hspread_nn, hcoef_le, hcoef_nn⟩ := quantile_spread_nonneg_and_coef_le μ hp₁ hp₂ h12
  nlinarith

/-- For a law `μ` with continuous CDF, the theoretical $p$-left fence `p ↦ leftFence μ p` is
strictly increasing on `(0, 1/2]`. -/
theorem strictMonoOn_leftFence (μ : Measure ℝ) (hcont : Continuous (cdf μ)) :
    StrictMonoOn (leftFence μ) (Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ h12
  rw [leftFence_eq_sub_spread μ hp₁.1.ne', leftFence_eq_sub_spread μ hp₂.1.ne']
  have hq1 : μ.quantile p₁ < μ.quantile p₂ :=
    Measure.strictMonoOn_quantile μ hcont ⟨hp₁.1, by linarith [hp₁.2]⟩
      ⟨hp₂.1, by linarith [hp₂.2]⟩ h12
  have hq2 : μ.quantile (1 - p₂) < μ.quantile (1 - p₁) :=
    Measure.strictMonoOn_quantile μ hcont ⟨by linarith [hp₂.2], by linarith [hp₂.1]⟩
      ⟨by linarith [hp₁.2], by linarith [hp₁.1]⟩ (by linarith)
  obtain ⟨hspread_nn, hcoef_le, hcoef_nn⟩ := quantile_spread_nonneg_and_coef_le μ hp₁ hp₂ h12.le
  nlinarith

/-- For a law `μ` with continuous CDF, the theoretical $p$-right fence `p ↦ rightFence μ p` is
strictly decreasing on `(0, 1/2]`. -/
theorem strictAntiOn_rightFence (μ : Measure ℝ) (hcont : Continuous (cdf μ)) :
    StrictAntiOn (rightFence μ) (Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ h12
  rw [rightFence_eq_add_spread μ hp₁.1.ne', rightFence_eq_add_spread μ hp₂.1.ne']
  have hq1 : μ.quantile p₁ < μ.quantile p₂ :=
    Measure.strictMonoOn_quantile μ hcont ⟨hp₁.1, by linarith [hp₁.2]⟩
      ⟨hp₂.1, by linarith [hp₂.2]⟩ h12
  have hq2 : μ.quantile (1 - p₂) < μ.quantile (1 - p₁) :=
    Measure.strictMonoOn_quantile μ hcont ⟨by linarith [hp₂.2], by linarith [hp₂.1]⟩
      ⟨by linarith [hp₁.2], by linarith [hp₁.1]⟩ (by linarith)
  obtain ⟨hspread_nn, hcoef_le, hcoef_nn⟩ := quantile_spread_nonneg_and_coef_le μ hp₁ hp₂ h12.le
  nlinarith

/-- For any finite Borel measure `μ` on `ℝ`, the left $p$-outside probability
`p ↦ leftOutsideProb μ p` is nondecreasing on `(0, 1/2]`. -/
theorem monotoneOn_leftOutsideProb (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MonotoneOn (leftOutsideProb μ) (Ioc 0 (1 / 2)) := fun _ hp₁ _ hp₂ h12 ↦
  measureReal_mono (Iio_subset_Iio (monotoneOn_leftFence μ hp₁ hp₂ h12))

/-- For any finite Borel measure `μ` on `ℝ`, the right $p$-outside probability
`p ↦ rightOutsideProb μ p` is nondecreasing on `(0, 1/2]`. -/
theorem monotoneOn_rightOutsideProb (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MonotoneOn (rightOutsideProb μ) (Ioc 0 (1 / 2)) := fun _ hp₁ _ hp₂ h12 ↦
  measureReal_mono (Ioi_subset_Ioi (antitoneOn_rightFence μ hp₁ hp₂ h12))

end Theoretical

end Papers.arxiv_1902_03810
