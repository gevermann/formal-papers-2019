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

public import PaperLib.Probability.ConvexOrder.Increasing
public import PaperLib.Probability.Distributions.Frechet
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1902_03810.Defs

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
import Papers.arxiv_1902_03810.ParticularLaws2
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Product
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Dirichlet.StickBreaking.Basic
import TauCeti.Probability.Distributions.Dirichlet.StickBreaking.Finite
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Truncation
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Order-Statistic Distributional Identities, Conditional Laws, and Empirical Fence Laws

This module formalizes the finite-sample distributional theory of univariate and bivariate order
statistics, conditional truncated order-statistic laws, and empirical left and right fences at
rational grid levels $p = i / (i + j)$ under standard Lean axioms. Outside-value count probability
mass functions and order-statistic moments live in `Papers.arxiv_1902_03810.OrderStatisticCounts`.

## Main declarations

* `Papers.arxiv_1902_03810.tailQuantile`, `Papers.arxiv_1902_03810.survivalQuantile_eq_sInf`:
  tail quantile $(\frac{1}{1 - F})^\leftarrow(y) = F^\leftarrow(1 - y^{-1})$ and infimum
  characterization of `ProbabilityTheory.survivalQuantile`.
* `Papers.arxiv_1902_03810.map_betaMeasure_quantile_eq_orderStatistic`,
  `Papers.arxiv_1902_03810.map_betaMeasure_survivalQuantile_eq_orderStatistic`,
  `Papers.arxiv_1902_03810.map_betaMeasure_neg_log_div_eq_orderStatistic_exp`,
  `Papers.arxiv_1902_03810.map_betaMeasure_inv_mul_rpow_eq_orderStatistic_pareto`,
  `Papers.arxiv_1902_03810.map_betaMeasure_neg_inv_mul_log_eq_orderStatistic_frechet`,
  `Papers.arxiv_1902_03810.map_betaMeasure_neg_inv_mul_log_one_sub_eq_orderStatistic_frechet`,
  `Papers.arxiv_1902_03810.identDistrib_quantile_and_survivalQuantile_seqOrderStatistic`:
  univariate Beta representations of general, Exponential, Pareto, and Fréchet order statistics.
* `Papers.arxiv_1902_03810.map_mul_prod_betaMeasure_orderStatistic`,
  `Papers.arxiv_1902_03810.map_orderStatistic_pair_eq_prod_betaMeasure_quantile`,
  `Papers.arxiv_1902_03810.map_orderStatistic_pair_eq_prod_betaMeasure_survivalQuantile`,
  `Papers.arxiv_1902_03810.map_orderStatistic_pair_eq_prod_betaMeasure_tailQuantile`,
  `Papers.arxiv_1902_03810.empiricalRightFence_div_add_eq`,
  `Papers.arxiv_1902_03810.empiricalLeftFence_div_add_eq`,
  `Papers.arxiv_1902_03810.hasLaw_empiricalRightFence_div_add`,
  `Papers.arxiv_1902_03810.hasLaw_empiricalLeftFence_div_add`:
  bivariate Beta stick-breaking representations of $(X_{(j, n)}, X_{(i, n)})$ and empirical fences.
* `Papers.arxiv_1902_03810.map_orderStatistic_cond_Ioi_eq_map_betaMeasure`,
  `Papers.arxiv_1902_03810.map_orderStatistic_cond_Iio_eq_map_betaMeasure`,
  `Papers.arxiv_1902_03810.disintegration_orderStatistic_upper`,
  `Papers.arxiv_1902_03810.disintegration_orderStatistic_lower`:
  conditional truncated order-statistic laws and full bivariate measure disintegrations.

## Source correspondence

Corresponds to Section 4 (lines 883–927) of Pavlina Jordanova, *Tails and probabilities for
$p$-outside values* (`arXiv:1902.03810`, `May_2019_Tails_and_probabilities_for_p_outliers.tex`):
* Lemma 1 parts `i)`–`iv)` (lines 887–895): univariate Beta–order-statistic laws.
* Lemma 1 part `v)` (lines 896–900): conditional order-statistic laws via $G_x$ and $T_x$.
* Lemma 1 part `vi)` (Eqs. (30)–(31), lines 901–927):
  joint order-statistic and empirical fence representations via independent Beta variables.

## Formalization Notes

* In Lemma 1 part `iii)` (line 894), $u \mapsto -1 / (c \log u)$ is strictly increasing on
  $(0, 1)$ and equals $F^\leftarrow(u)$ for $\mathrm{Fr}(1, c)$ (`frechetScaleMeasure 1 c⁻¹`,
  Eq. (2)); hence $-1 / (c \log \xi)$ has the law of $\phi_{(i, i + j - 1)}$ rather than
  $\phi_{(j, i + j - 1)}$ when $i \neq j$ (disproved in `Papers.arxiv_1902_03810.Errata`),
  whereas $-1 / (c \log (1 - \xi))$ has the law of $\phi_{(j, i + j - 1)}$. Both identities are
  proved. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1902_03810

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal

/-! ### 1. Survival Quantile and Tail Quantile Helpers -/

section QuantileHelpers

/-- Tail quantile $(\frac{1}{1 - F_\mu})^\leftarrow(y) := F_\mu^\leftarrow(1 - y^{-1})$ of `μ`. -/
def tailQuantile (μ : Measure ℝ) (y : ℝ) : ℝ := survivalQuantile μ y⁻¹

/-- Unapplied unfolding identity for `Papers.arxiv_1902_03810.tailQuantile`. -/
theorem tailQuantile_def (μ : Measure ℝ) : tailQuantile μ = fun y ↦ μ.quantile (1 - y⁻¹) := by
  ext y; simp [tailQuantile]

/-- Pointwise unfolding identity for `Papers.arxiv_1902_03810.tailQuantile`. -/
@[simp, grind =]
theorem tailQuantile_apply (μ : Measure ℝ) (y : ℝ) : tailQuantile μ y = μ.quantile (1 - y⁻¹) := by
  simp [tailQuantile]

/-- Measurability of `tailQuantile μ`. -/
@[fun_prop]
theorem measurable_tailQuantile (μ : Measure ℝ) : Measurable (tailQuantile μ) :=
  (measurable_survivalQuantile μ).comp (by fun_prop)

/-- Relating `tailQuantile` at `1 / u` to `ProbabilityTheory.survivalQuantile` at `u`. -/
theorem tailQuantile_one_div (μ : Measure ℝ) (u : ℝ) :
    tailQuantile μ (1 / u) = survivalQuantile μ u := by simp [tailQuantile]

/-- Infimum characterization
`ProbabilityTheory.survivalQuantile μ u = sInf {x : ℝ | 1 - cdf μ x ≤ u}`. -/
theorem survivalQuantile_eq_sInf (μ : Measure ℝ) (u : ℝ) :
    survivalQuantile μ u = sInf {x : ℝ | 1 - cdf μ x ≤ u} := by
  rw [survivalQuantile_apply, Measure.quantile_def]; congr 1; ext x; exact sub_le_comm

/-- Infimum characterization `tailQuantile μ y = sInf {x : ℝ | 1 - cdf μ x ≤ y⁻¹}`. -/
theorem tailQuantile_eq_sInf (μ : Measure ℝ) (y : ℝ) :
    tailQuantile μ y = sInf {x : ℝ | 1 - cdf μ x ≤ y⁻¹} := by
  simpa using survivalQuantile_eq_sInf μ y⁻¹

end QuantileHelpers

/-! ### 2. Univariate Beta–Order-Statistic Laws -/

section UnivariateOrderStatistics

/-- Pushing `betaMeasure i j` (`1 ≤ i`, `1 ≤ j`) forward by `μ.quantile` yields the law of the
1-indexed `i`-th order statistic in an i.i.d. sample of size `i + j - 1` from `μ`. -/
theorem map_betaMeasure_quantile_eq_orderStatistic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (betaMeasure (i : ℝ) (j : ℝ)).map μ.quantile =
      (Measure.pi fun _ : Fin (i + j - 1) ↦ μ).map (TauCeti.orderStatistic ⟨i - 1, by omega⟩) := by
  rw [TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  have h1 : (((⟨i - 1, by omega⟩ : Fin (i + j - 1)) : ℕ) : ℝ) + 1 = (i : ℝ) := by
    change ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ); exact_mod_cast Nat.sub_add_cancel hi
  have h2 : ((i + j - 1 : ℕ) : ℝ) - (((⟨i - 1, by omega⟩ : Fin (i + j - 1)) : ℕ) : ℝ) =
      (j : ℝ) := by
    change ((i + j - 1 : ℕ) : ℝ) - ((i - 1 : ℕ) : ℝ) = (j : ℝ)
    rw [show i + j - 1 = (i - 1) + j by omega, Nat.cast_add]; ring
  rw [h1, h2]

private lemma map_betaMeasure_quantile_eq_orderStatistic_of_eq (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i j n k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hn : n = i + j - 1) (hk : k = i - 1) (hk_lt : k < n) :
    (betaMeasure (i : ℝ) (j : ℝ)).map μ.quantile =
      (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic ⟨k, hk_lt⟩) := by
  subst hn; subst hk; exact map_betaMeasure_quantile_eq_orderStatistic μ hi hj

/-- Pushing `betaMeasure i j` (`1 ≤ i`, `1 ≤ j`) forward by `survivalQuantile μ` yields the law of
the 1-indexed `j`-th order statistic in an i.i.d. sample of size `i + j - 1` from `μ`. -/
theorem map_betaMeasure_survivalQuantile_eq_orderStatistic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (betaMeasure (i : ℝ) (j : ℝ)).map (survivalQuantile μ) =
      (Measure.pi fun _ : Fin (i + j - 1) ↦ μ).map (TauCeti.orderStatistic ⟨j - 1, by omega⟩) := by
  rw [← map_betaMeasure_quantile_eq_orderStatistic_of_eq μ hj hi (by omega) rfl (by omega),
    ← betaMeasure_map_one_sub (i : ℝ) (j : ℝ),
    Measure.map_map (Measure.measurable_quantile μ) (by fun_prop), survivalQuantile_def]
  rfl

/-- For `ξ ~ Beta(i, j)` (`1 ≤ i`, `1 ≤ j`) and `c > 0`, `-log ξ / c` has the law of the `j`-th
order statistic of `i + j - 1` i.i.d. `expMeasure c` random variables. -/
theorem map_betaMeasure_neg_log_div_eq_orderStatistic_exp {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {c : ℝ} (hc : 0 < c) :
    (betaMeasure (i : ℝ) (j : ℝ)).map (fun u ↦ -Real.log u / c) =
      (Measure.pi fun _ : Fin (i + j - 1) ↦ expMeasure c).map
        (TauCeti.orderStatistic ⟨j - 1, by omega⟩) := by
  let _ : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  rw [← map_betaMeasure_survivalQuantile_eq_orderStatistic (expMeasure c) hi hj]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (i : ℝ) (j : ℝ)] with u hu
  rw [survivalQuantile_apply, quantile_expMeasure hc ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
    sub_sub_cancel]

/-- For `ξ ~ Beta(i, j)` (`1 ≤ i`, `1 ≤ j`), `c > 0`, and `α > 0`, `1 / (c * ξ ^ α)` has the law of
the `j`-th order statistic of `i + j - 1` i.i.d. `paretoMeasure (1 / c) (1 / α)` variables. -/
theorem map_betaMeasure_inv_mul_rpow_eq_orderStatistic_pareto {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    (betaMeasure (i : ℝ) (j : ℝ)).map (fun u ↦ 1 / (c * u ^ α)) =
      (Measure.pi fun _ : Fin (i + j - 1) ↦ paretoMeasure (1 / c) (1 / α)).map
        (TauCeti.orderStatistic ⟨j - 1, by omega⟩) := by
  have hc' : 0 < 1 / c := one_div_pos.mpr hc
  have hα' : 0 < 1 / α := one_div_pos.mpr hα
  let _ : IsProbabilityMeasure (paretoMeasure (1 / c) (1 / α)) :=
    isProbabilityMeasure_paretoMeasure hc' hα'
  rw [← map_betaMeasure_survivalQuantile_eq_orderStatistic (paretoMeasure (1 / c) (1 / α)) hi hj]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (i : ℝ) (j : ℝ)] with u hu
  rw [survivalQuantile_apply,
    quantile_paretoMeasure hc' hα' ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩, sub_sub_cancel,
    show -1 / (1 / α) = -α by field_simp [hα.ne'], Real.rpow_neg hu.1.le]
  field_simp [hc.ne', (Real.rpow_pos_of_pos hu.1 α).ne']

/-- For `ξ ~ Beta(i, j)` (`1 ≤ i`, `1 ≤ j`) and `c > 0`, `-1 / (c * log ξ)` has the law of the
`i`-th order statistic of `i + j - 1` i.i.d. `frechetScaleMeasure 1 c⁻¹` random variables. -/
theorem map_betaMeasure_neg_inv_mul_log_eq_orderStatistic_frechet {i j : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) :
    (betaMeasure (i : ℝ) (j : ℝ)).map (fun u ↦ -1 / (c * Real.log u)) =
      (Measure.pi fun _ : Fin (i + j - 1) ↦ frechetScaleMeasure 1 c⁻¹).map
        (TauCeti.orderStatistic ⟨i - 1, by omega⟩) := by
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 c⁻¹) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos hc'
  rw [← map_betaMeasure_quantile_eq_orderStatistic (frechetScaleMeasure 1 c⁻¹) hi hj]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (i : ℝ) (j : ℝ)] with u hu
  rw [quantile_frechetScaleMeasure one_pos hc' hu, show (-1 : ℝ) / 1 = -1 by norm_num,
    Real.rpow_neg_one]
  field_simp [hc.ne', (Real.log_neg hu.1 hu.2).ne]

/-- Reflected Fréchet order-statistic law: for `ξ ~ Beta(i, j)` (`1 ≤ i`, `1 ≤ j`) and `c > 0`,
`-1 / (c * log (1 - ξ))` has the law of the `j`-th order statistic of `i + j - 1` i.i.d.
`frechetScaleMeasure 1 c⁻¹` random variables. -/
theorem map_betaMeasure_neg_inv_mul_log_one_sub_eq_orderStatistic_frechet {i j : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) :
    (betaMeasure (i : ℝ) (j : ℝ)).map (fun u ↦ -1 / (c * Real.log (1 - u))) =
      (Measure.pi fun _ : Fin (i + j - 1) ↦ frechetScaleMeasure 1 c⁻¹).map
        (TauCeti.orderStatistic ⟨j - 1, by omega⟩) := by
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 c⁻¹) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos hc'
  rw [← map_betaMeasure_survivalQuantile_eq_orderStatistic (frechetScaleMeasure 1 c⁻¹) hi hj]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (i : ℝ) (j : ℝ)] with u hu
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [survivalQuantile_apply, quantile_frechetScaleMeasure one_pos hc' h1u,
    show (-1 : ℝ) / 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp [hc.ne', (Real.log_neg h1u.1 h1u.2).ne]

/-- `IdentDistrib` form of the general quantile and survival-quantile representations for
`seqOrderStatistic` on an i.i.d. sequence `X` and `ξ ~ Beta(i, j)`. -/
theorem identDistrib_quantile_and_survivalQuantile_seqOrderStatistic
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {ξ : Ω' → ℝ}
    (hξ : HasLaw ξ (betaMeasure (i : ℝ) (j : ℝ)) P') :
    IdentDistrib (fun ω' ↦ μ.quantile (ξ ω'))
        (fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) (i + j - 1) i) P' P ∧
      IdentDistrib (fun ω' ↦ survivalQuantile μ (ξ ω'))
        (fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) (i + j - 1) j) P' P := by
  let _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure_iff.mpr inferInstance
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) (j : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hj)
  let _ : IsProbabilityMeasure P' := hξ.isProbabilityMeasure_iff.mpr inferInstance
  let n := i + j - 1
  let Y : Fin n → Ω → ℝ := fun k ω ↦ X k ω
  have hmY : AEMeasurable (fun ω (k : Fin n) ↦ Y k ω) P :=
    AEMeasurable.of_eval fun k ↦ (hlaw k).aemeasurable
  have hpi : P.map (fun ω (k : Fin n) ↦ Y k ω) = Measure.pi fun _ : Fin n ↦ μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (f := Y) fun k ↦ (hlaw k).aemeasurable).mp
      (hindep.precomp Fin.val_injective) |>.trans (by congr 1; funext k; exact (hlaw k).map_eq)
  have hseq (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
      (fun ω ↦ seqOrderStatistic (fun m ↦ X m ω) n s) =
        (TauCeti.orderStatistic ⟨s - 1, by omega⟩) ∘ fun ω (k : Fin n) ↦ Y k ω :=
    funext fun _ ↦ seqOrderStatistic_of_mem _ ⟨hs, hsn⟩
  refine ⟨?_, ?_⟩
  · rw [hseq i hi (by omega)]
    refine ⟨(Measure.measurable_quantile μ).comp_aemeasurable hξ.aemeasurable,
      (TauCeti.measurable_orderStatistic _).comp_aemeasurable hmY, ?_⟩
    change P'.map (μ.quantile ∘ ξ) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (Measure.measurable_quantile μ).aemeasurable
        hξ.aemeasurable, hξ.map_eq, map_betaMeasure_quantile_eq_orderStatistic μ hi hj, ← hpi,
      AEMeasurable.map_map_of_aemeasurable (TauCeti.measurable_orderStatistic _).aemeasurable hmY]
  · rw [hseq j hj (by omega)]
    refine ⟨(measurable_survivalQuantile μ).comp_aemeasurable hξ.aemeasurable,
      (TauCeti.measurable_orderStatistic _).comp_aemeasurable hmY, ?_⟩
    change P'.map (survivalQuantile μ ∘ ξ) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_survivalQuantile μ).aemeasurable
        hξ.aemeasurable, hξ.map_eq, map_betaMeasure_survivalQuantile_eq_orderStatistic μ hi hj,
      ← hpi,
      AEMeasurable.map_map_of_aemeasurable (TauCeti.measurable_orderStatistic _).aemeasurable hmY]

end UnivariateOrderStatistics

/-! ### 3. Bivariate Stick-Breaking and Empirical Fence Laws -/

section BivariateStickBreaking

private lemma orderStatistic_of_monotone {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) (k : Fin n) :
    TauCeti.orderStatistic k y = y k := by
  refine le_antisymm ?_ (not_lt.mp fun hlt ↦ ?_)
  · rw [TauCeti.orderStatistic_le_iff]
    exact lt_of_lt_of_le (by simp) (Finset.card_le_card fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hy (Finset.mem_Iic.mp hr)⟩)
  · rw [TauCeti.orderStatistic_lt_iff] at hlt
    have hsub : Finset.univ.filter (fun r ↦ y r < y k) ⊆ Finset.Iio k := fun r hr ↦
      Finset.mem_Iio.mpr (lt_of_not_ge fun hge ↦ (Finset.mem_filter.mp hr).2.not_ge (hy hge))
    exact absurd (lt_of_lt_of_le hlt (Finset.card_le_card hsub)) (by simp)

private lemma orderStatistic_one_sub {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    TauCeti.orderStatistic k (fun m ↦ 1 - u m) = 1 - TauCeti.orderStatistic k.rev u := by
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort u)
  have hperm := TauCeti.orderStatistic_comp_perm k (fun m ↦ 1 - u m) σ
  have heq : ((fun m ↦ 1 - u m) ∘ ⇑σ) = fun r ↦ 1 - TauCeti.orderStatistic r.rev u := by
    ext r; simp [σ, TauCeti.orderStatistic_def]
  have hmono : Monotone (fun r : Fin n ↦ 1 - TauCeti.orderStatistic r.rev u) := fun a b hab ↦ by
    simpa only [sortTuple_apply] using
      sub_le_sub_left (monotone_sortTuple n u (Fin.rev_le_rev.mpr hab)) 1
  rw [← hperm, heq, orderStatistic_of_monotone hmono]

private lemma map_one_sub_pi_uniformMeasure (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1).map (fun u (k : Fin n) ↦ 1 - u k) =
      Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1 := by
  let _ : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [Measure.pi_map_pi fun _ ↦ (by fun_prop : Measurable fun t : ℝ ↦ 1 - t).aemeasurable]
  congr 1; funext _; rw [← betaMeasure_one_one, betaMeasure_map_one_sub]

private lemma map_quantile_uniformMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (uniformMeasure (0 : ℝ) 1).map μ.quantile = μ := by
  rw [uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul, ← restrict_Ioo_eq_restrict_Ioc]
  exact Measure.map_quantile_volume_Ioo μ

private lemma ae_mem_Ioo_pi_uniformMeasure (n : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1),
      ∀ k : Fin n, u k ∈ Ioo (0 : ℝ) 1 := by
  let _ : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  refine ae_all_iff.mpr fun k ↦ (Measure.tendsto_eval_ae_ae (i := k)).eventually ?_
  rw [uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul, ← restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

private lemma ae_strictMono_orderStatistic_pi_uniformMeasure (n : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1),
      StrictMono (fun k : Fin n ↦ TauCeti.orderStatistic k u) ∧
        ∀ k : Fin n, TauCeti.orderStatistic k u ∈ Ioo (0 : ℝ) 1 := by
  have hm : Measurable (fun u : Fin n → ℝ ↦ fun k : Fin n ↦ TauCeti.orderStatistic k u) :=
    Measurable.of_eval fun k ↦ TauCeti.measurable_orderStatistic k
  let S : Set (Fin n → ℝ) := {y | StrictMono y ∧ ∀ k, y k ∈ Ioo (0 : ℝ) 1}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
      have heq : {y : Fin n → ℝ | StrictMono y} =
          ⋂ (a : Fin n) (b : Fin n) (_ : a < b), {y | y a < y b} := by ext y; simp [StrictMono]
      rw [heq]; exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        MeasurableSet.iInter fun _ ↦
          measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
    have h2 : MeasurableSet {y : Fin n → ℝ | ∀ k, y k ∈ Ioo (0 : ℝ) 1} := by
      have heq : {y : Fin n → ℝ | ∀ k, y k ∈ Ioo (0 : ℝ) 1} =
          ⋂ k : Fin n, (fun y : Fin n → ℝ ↦ y k) ⁻¹' Ioo 0 1 := by ext y; simp
      rw [heq]; exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) measurableSet_Ioo
    exact h1.inter h2
  have hcompl : ((Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1).map
      (fun u k ↦ TauCeti.orderStatistic k u)) Sᶜ = 0 := by
    rw [map_orderStatistics_pi_uniformMeasure n, withDensity_apply _ hS.compl,
      setLIntegral_congr_fun hS.compl (fun _ hy ↦ indicator_of_notMem hy _), lintegral_zero]
  rw [Measure.map_apply hm hS.compl] at hcompl
  exact ae_iff.mpr hcompl

private def upperSpacingsLabel {i j : ℕ} (_ : 1 ≤ i) (_ : i < j)
    (k : Fin (i + j - 1 + 1)) : Option (Option (Fin i)) :=
  if (k : ℕ) < i then none
  else if (k : ℕ) < j then some none
  else some (some ⟨(k : ℕ) - j, by omega⟩)

private lemma map_uniform_stickSplit_upper {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    let n := i + j - 1
    (Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1).map (fun u ↦
      (TauCeti.orderStatistic ⟨i - 1, by omega⟩ u,
        ((TauCeti.orderStatistic ⟨j - 1, by omega⟩ u -
          TauCeti.orderStatistic ⟨i - 1, by omega⟩ u) /
          (1 - TauCeti.orderStatistic ⟨i - 1, by omega⟩ u),
          dirichletNormalize (fun t : Fin i ↦
            TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k u) ⟨j + t, by omega⟩)))) =
      (betaMeasure (i : ℝ) (j : ℝ)).prod
        ((betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)).prod
          (dirichletMeasure (fun _ : Fin i ↦ 1))) := by
  intro n
  let lbl := upperSpacingsLabel hi hij
  let qi : Fin n := ⟨i - 1, by omega⟩
  let qj : Fin n := ⟨j - 1, by omega⟩
  have hset_none : (Finset.univ.filter fun k : Fin (n + 1) ↦ lbl k = none) =
      Finset.Iic qi.castSucc := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
      Fin.val_castSucc, lbl, upperSpacingsLabel, qi]
    split_ifs with h1 h2 <;> simp <;> omega
  have hset_ssome (t : Fin i) : (Finset.univ.filter fun k : Fin (n + 1) ↦ lbl k = some (some t)) =
      {⟨j + t, by omega⟩} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, lbl,
      upperSpacingsLabel]
    split_ifs with h1 h2
    · refine ⟨by simp, fun hk ↦ ?_⟩; subst hk; dsimp at h1; omega
    · refine ⟨by simp, fun hk ↦ ?_⟩; subst hk; dsimp at h2; omega
    · simp only [Option.some.injEq, Fin.ext_iff]; omega
  have hsurj : Function.Surjective lbl := by
    rintro (_ | _ | t)
    · exact ⟨⟨0, by omega⟩, by simp [lbl, upperSpacingsLabel, show 0 < i by omega]⟩
    · exact ⟨⟨i, by omega⟩, by simp [lbl, upperSpacingsLabel, hij]⟩
    · exact ⟨⟨j + t, by omega⟩, by simp [lbl, upperSpacingsLabel,
        show ¬ (j + (t : ℕ) < i) by omega, show ¬ (j + (t : ℕ) < j) by omega]⟩
  let a : Option (Option (Fin i)) → ℝ := fun c ↦
    c.elim (i : ℝ) fun d ↦ d.elim ((j - i : ℕ) : ℝ) fun _ ↦ 1
  have ha_pos : ∀ c, 0 < a c := by
    rintro (_ | _ | _) <;> dsimp [a]
    · exact Nat.cast_pos.mpr hi
    · exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)
    · exact one_pos
  have hfib_sum : (fun c ↦ ∑ k : Fin (n + 1) with lbl k = c, (1 : ℝ)) = a := by
    ext c; rcases c with _ | _ | t
    · rw [hset_none, Finset.sum_const, Fin.card_Iic, Fin.val_castSucc, nsmul_eq_mul, mul_one]
      change ((i - 1 + 1 : ℕ) : ℝ) = (i : ℝ); exact_mod_cast Nat.sub_add_cancel hi
    · have hset : (Finset.univ.filter fun k : Fin (n + 1) ↦ lbl k = some none) =
          Finset.image (fun r : Fin (j - i) ↦ ⟨i + r, by omega⟩) Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, lbl,
          upperSpacingsLabel]
        split_ifs with h1 h2
        · exact ⟨by simp, fun ⟨r, hr⟩ ↦ by have := congrArg Fin.val hr; dsimp at this; omega⟩
        · exact ⟨fun _ ↦ ⟨⟨k - i, by omega⟩, Fin.ext (by dsimp; omega)⟩, fun _ ↦ rfl⟩
        · exact ⟨by simp, fun ⟨r, hr⟩ ↦ by have := congrArg Fin.val hr; dsimp at this; omega⟩
      rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_image_of_injective _
        (fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
        Finset.card_fin]; rfl
    · rw [hset_ssome t, Finset.sum_singleton]; rfl
  have hagg := congrArg (Measure.map (TauCeti.euclideanFiberSum lbl))
    (map_tupleSpacings_orderStatistics_pi_uniformMeasure n)
  rw [Measure.map_map (TauCeti.measurable_euclideanFiberSum lbl) (by fun_prop),
    map_euclideanFiberSum_dirichletMeasure hsurj (fun _ ↦ zero_lt_one), hfib_sum] at hagg
  have hsplit1 := congrArg (Measure.map dirichletStickSplit) hagg
  have hsum1 : (∑ c : Option (Fin i), a (some c)) = (j : ℝ) := by
    rw [Fintype.sum_option]; simp only [a, Option.elim_none, Option.elim_some, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_add_cancel hij.le
  rw [Measure.map_map measurable_dirichletStickSplit (by fun_prop),
    map_dirichletStickSplit_dirichletMeasure ha_pos, hsum1] at hsplit1
  have ha'_pos : ∀ c : Option (Fin i), 0 < a (some c) := fun c ↦ ha_pos (some c)
  have hsplit2 := congrArg (Measure.map (Prod.map id dirichletStickSplit)) hsplit1
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) (j : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij))
  let _ : Nonempty (Option (Fin i)) := ⟨none⟩
  let _ : Nonempty (Fin i) := ⟨⟨0, by omega⟩⟩
  let _ : IsProbabilityMeasure (dirichletMeasure fun c ↦ a (some c)) :=
    isProbabilityMeasure_dirichletMeasure ha'_pos
  rw [Measure.map_map (measurable_id.prodMap measurable_dirichletStickSplit) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id measurable_dirichletStickSplit, Measure.map_id,
    map_dirichletStickSplit_dirichletMeasure ha'_pos,
    show (∑ t : Fin i, a (some (some t))) = (i : ℝ) by simp [a]] at hsplit2
  change _ = (betaMeasure (i : ℝ) (j : ℝ)).prod
    ((betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)).prod (dirichletMeasure fun _ : Fin i ↦ 1)) at hsplit2
  rw [← hsplit2]
  refine Measure.map_congr ?_
  filter_upwards [ae_strictMono_orderStatistic_pi_uniformMeasure n] with u ⟨_, hu⟩
  set s : Fin n → ℝ := fun k ↦ TauCeti.orderStatistic k u
  let sp : Fin (n + 1) → ℝ := TauCeti.tupleSpacings 0 1 s
  have hsp_Iic (k : Fin n) : ∑ m ∈ Finset.Iic k.castSucc, sp m = s k := by
    simpa [sp, sub_zero, Fin.snoc_castSucc] using
      TauCeti.sum_Iic_tupleSpacings (0 : ℝ) 1 s k.castSucc
  have hsp_sum : ∑ m : Fin (n + 1), sp m = 1 := by simp [sp, sub_zero]
  let fib := TauCeti.euclideanFiberSum lbl ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm sp)
  have hfib_none : fib none = s qi := by
    rw [TauCeti.euclideanFiberSum_apply]
    change (∑ k with lbl k = none, sp k) = s qi; rw [hset_none]; exact hsp_Iic qi
  have hfib_snone : fib (some none) = s qj - s qi := by
    rw [TauCeti.euclideanFiberSum_apply]
    have hdisj : Disjoint (Finset.Iic qi.castSucc)
        (Finset.univ.filter fun k : Fin (n + 1) ↦ lbl k = some none) := by
      refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
      simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, qi, Finset.mem_filter,
        Finset.mem_univ, true_and, lbl, upperSpacingsLabel] at hk1 hk2
      split_ifs at hk2 with h1 h2 <;> omega
    have hunion : Finset.Iic qi.castSucc ∪
        (Finset.univ.filter fun k : Fin (n + 1) ↦ lbl k = some none) = Finset.Iic qj.castSucc := by
      ext k; simp only [Finset.mem_union, Finset.mem_Iic, Fin.le_def, Fin.val_castSucc,
        Finset.mem_filter, Finset.mem_univ, true_and, lbl, upperSpacingsLabel, qi, qj]
      split_ifs with h1 h2 <;> simp <;> omega
    have hsum_qj := hsp_Iic qj
    rw [← hunion, Finset.sum_union hdisj, hsp_Iic qi] at hsum_qj
    change (∑ k with lbl k = some none, sp k) = s qj - s qi
    linarith
  have hfib_ssome (t : Fin i) : fib (some (some t)) = sp ⟨j + t, by omega⟩ := by
    rw [TauCeti.euclideanFiberSum_apply]
    change (∑ k with lbl k = some (some t), sp k) = sp ⟨j + t, by omega⟩
    rw [hset_ssome t, Finset.sum_singleton]
  have hsum_some : ∑ c : Option (Fin i), fib (some c) = 1 - s qi := by
    have hfib_tot : ∑ c : Option (Option (Fin i)), fib c = 1 := by
      simp_rw [fib, TauCeti.euclideanFiberSum_apply]
      exact (Finset.sum_fiberwise Finset.univ lbl sp).trans hsp_sum
    rw [Fintype.sum_option, hfib_none] at hfib_tot; linarith
  have h1sqi : 1 - s qi ≠ 0 := sub_ne_zero.mpr (hu qi).2.ne'
  dsimp only [Function.comp_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.map_fst, id_eq, dirichletStickSplit_fst]; exact hfib_none.symm
  · rw [Prod.map_snd, dirichletStickSplit_fst, dirichletStickSplit_snd, dirichletNormalize_apply,
      hfib_snone, hsum_some]
  · have hscale : (fun t : Fin i ↦ dirichletNormalize (fun c ↦ fib (some c)) (some t)) =
        fun t : Fin i ↦ (1 - s qi)⁻¹ * sp ⟨j + t, by omega⟩ := by
      ext t; rw [dirichletNormalize_apply, hfib_ssome t, hsum_some, div_eq_inv_mul]
    rw [Prod.map_snd, dirichletStickSplit_snd, dirichletStickSplit_snd, hscale,
      dirichletNormalize_const_mul (inv_ne_zero h1sqi)]

/-- Product Beta identity: for independent `ξ** ~ Beta(i, j - i)` and `ξ*** ~ Beta(j, i)` with
`1 ≤ i < j`, the product `ξ** * ξ***` has distribution `Beta(i, j)`. -/
theorem map_mul_prod_betaMeasure_orderStatistic {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    ((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
      (fun z ↦ z.1 * z.2) = betaMeasure (i : ℝ) (j : ℝ) := by
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hji0 : (0 : ℝ) < ((j - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)
  have hadd1 : (i : ℝ) + ((j - i : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Nat.add_sub_of_le hij.le
  have hadd2 : ((j - i : ℕ) : ℝ) + (i : ℝ) = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hij.le
  simpa [hadd1, hadd2] using map_mul_prod_betaMeasure hi0 hji0 hi0

private lemma map_pi_quantile_pair_orderStatistic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (a b : Fin n) :
    (Measure.pi fun _ : Fin n ↦ μ).map
      (fun x ↦ (TauCeti.orderStatistic a x, TauCeti.orderStatistic b x)) =
      ((Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1).map
        (fun u ↦ (TauCeti.orderStatistic a u, TauCeti.orderStatistic b u))).map
          (Prod.map μ.quantile μ.quantile) := by
  let _ : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  have hpi : (Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1).map
      (fun u (k : Fin n) ↦ μ.quantile (u k)) = Measure.pi fun _ : Fin n ↦ μ := by
    rw [Measure.pi_map_pi fun _ ↦ (Measure.measurable_quantile μ).aemeasurable]
    simp_rw [map_quantile_uniformMeasure μ]
  have hm_vec : Measurable (fun u : Fin n → ℝ ↦ fun k : Fin n ↦ μ.quantile (u k)) :=
    Measurable.of_eval fun k ↦ (Measure.measurable_quantile μ).comp (measurable_pi_apply k)
  have hm_pair : Measurable (fun x : Fin n → ℝ ↦
      (TauCeti.orderStatistic a x, TauCeti.orderStatistic b x)) :=
    (TauCeti.measurable_orderStatistic a).prodMk (TauCeti.measurable_orderStatistic b)
  rw [← hpi, Measure.map_map hm_pair hm_vec,
    Measure.map_map ((Measure.measurable_quantile μ).prodMap (Measure.measurable_quantile μ))
      hm_pair]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioo_pi_uniformMeasure n] with u hu
  exact Prod.ext
    (TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hu a)
    (TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hu b)

private lemma map_uniform_orderStatistic_pair_forward {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (Measure.pi fun _ : Fin (i + j - 1) ↦ uniformMeasure (0 : ℝ) 1).map
      (fun u ↦ (TauCeti.orderStatistic ⟨i - 1, by omega⟩ u,
        TauCeti.orderStatistic ⟨j - 1, by omega⟩ u)) =
      ((betaMeasure (i : ℝ) (j : ℝ)).prod (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ))).map
        (fun z ↦ (z.1, z.1 + (1 - z.1) * z.2)) := by
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) (j : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij))
  let _ : IsProbabilityMeasure (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)) (Nat.cast_pos.mpr hi)
  let _ : Nonempty (Fin i) := ⟨⟨0, by omega⟩⟩
  let _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin i ↦ (1 : ℝ))) :=
    isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos
  have hfst := congrArg (Measure.map (Prod.map id Prod.fst)) (map_uniform_stickSplit_upper hi hij)
  rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul,
    Measure.map_map (measurable_id.prodMap measurable_fst) (by fun_prop)] at hfst
  have hpush := congrArg (Measure.map (fun z : ℝ × ℝ ↦ (z.1, z.1 + (1 - z.1) * z.2))) hfst
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hpush
  rw [← hpush]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioo_pi_uniformMeasure (i + j - 1)] with u hu
  have h1 : 1 - TauCeti.orderStatistic ⟨i - 1, by omega⟩ u ≠ 0 := by
    rw [TauCeti.orderStatistic_def]; exact sub_ne_zero.mpr (hu _).2.ne'
  ext; · rfl
  · dsimp; field_simp [h1]; ring

private lemma map_uniform_orderStatistic_pair_reflected {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (Measure.pi fun _ : Fin (i + j - 1) ↦ uniformMeasure (0 : ℝ) 1).map
      (fun u ↦ (TauCeti.orderStatistic ⟨j - 1, by omega⟩ u,
        TauCeti.orderStatistic ⟨i - 1, by omega⟩ u)) =
      ((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
        (fun z ↦ (1 - z.1 * z.2, 1 - z.2)) := by
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) (j : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij))
  let _ : IsProbabilityMeasure (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)) (Nat.cast_pos.mpr hi)
  let _ : IsProbabilityMeasure (betaMeasure (j : ℝ) (i : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij)) (Nat.cast_pos.mpr hi)
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij))
  have hm1 : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have hswap_push := congrArg (Measure.map Prod.swap)
    (map_uniform_orderStatistic_pair_forward hi hij)
  rw [Measure.map_map measurable_swap (by fun_prop),
    Measure.map_map measurable_swap (by fun_prop)] at hswap_push
  have hrefl : ((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))) =
      (((betaMeasure (i : ℝ) (j : ℝ)).prod (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ))).map
        (Prod.map (fun x ↦ 1 - x) (fun x ↦ 1 - x))).map Prod.swap := by
    rw [← Measure.map_prod_map _ _ hm1 hm1, betaMeasure_map_one_sub, betaMeasure_map_one_sub,
      Measure.prod_swap]
  rw [hrefl, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) (hm1.prodMap hm1)]
  refine hswap_push.trans (Measure.map_congr (Filter.Eventually.of_forall fun z ↦ ?_))
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

private lemma map_uniform_orderStatistic_pair_lower {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (Measure.pi fun _ : Fin (i + j - 1) ↦ uniformMeasure (0 : ℝ) 1).map
      (fun u ↦ (TauCeti.orderStatistic ⟨j - 1, by omega⟩ u,
        TauCeti.orderStatistic ⟨i - 1, by omega⟩ u)) =
      ((betaMeasure (j : ℝ) (i : ℝ)).prod (betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ))).map
        (fun z ↦ (z.1, z.1 * z.2)) := by
  let n := i + j - 1
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) (j : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij))
  let _ : IsProbabilityMeasure (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)) (Nat.cast_pos.mpr hi)
  have hm1 : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have hm_vec : Measurable (fun u : Fin n → ℝ ↦ fun k : Fin n ↦ 1 - u k) :=
    Measurable.of_eval fun k ↦ hm1.comp (measurable_pi_apply k)
  rw [← map_one_sub_pi_uniformMeasure n, Measure.map_map (by fun_prop) hm_vec]
  have hrev : ((fun u : Fin n → ℝ ↦ (TauCeti.orderStatistic ⟨j - 1, by omega⟩ u,
      TauCeti.orderStatistic ⟨i - 1, by omega⟩ u)) ∘ fun u k ↦ 1 - u k) =
      (Prod.map (fun x ↦ 1 - x) (fun x ↦ 1 - x)) ∘
        fun u ↦ (TauCeti.orderStatistic ⟨i - 1, by omega⟩ u,
          TauCeti.orderStatistic ⟨j - 1, by omega⟩ u) := by
    ext u <;> simp only [Function.comp_apply, Prod.map_apply, orderStatistic_one_sub] <;>
      (congr 2; ext; dsimp [Fin.rev]; omega)
  rw [hrev, ← Measure.map_map (hm1.prodMap hm1) (by fun_prop),
    map_uniform_orderStatistic_pair_forward hi hij, Measure.map_map (hm1.prodMap hm1) (by fun_prop)]
  have hrefl : ((betaMeasure (j : ℝ) (i : ℝ)).prod (betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ))) =
      ((betaMeasure (i : ℝ) (j : ℝ)).prod (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ))).map
        (Prod.map (fun x ↦ 1 - x) (fun x ↦ 1 - x)) := by
    rw [← Measure.map_prod_map _ _ hm1 hm1, betaMeasure_map_one_sub, betaMeasure_map_one_sub]
  rw [hrefl, Measure.map_map (by fun_prop) (hm1.prodMap hm1)]
  refine Measure.map_congr (Filter.Eventually.of_forall fun z ↦ ?_)
  exact Prod.ext (by dsimp) (by dsimp; ring)

/-- Joint quantile representation of `(X_{(j, i + j - 1)}, X_{(i, i + j - 1)})` for any real
probability measure `μ` (`1 ≤ i < j`) in terms of independent `(ξ**, ξ***) ~ Beta(i, j - i) ×
Beta(j, i)`: `(F^←(1 - ξ** ξ***), F^←(1 - ξ***))`. -/
theorem map_orderStatistic_pair_eq_prod_betaMeasure_quantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (Measure.pi fun _ : Fin (i + j - 1) ↦ μ).map
      (fun x ↦ (TauCeti.orderStatistic ⟨j - 1, by omega⟩ x,
        TauCeti.orderStatistic ⟨i - 1, by omega⟩ x)) =
      ((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
        (fun z ↦ (μ.quantile (1 - z.1 * z.2), μ.quantile (1 - z.2))) := by
  rw [map_pi_quantile_pair_orderStatistic μ, map_uniform_orderStatistic_pair_reflected hi hij,
    Measure.map_map ((Measure.measurable_quantile μ).prodMap (Measure.measurable_quantile μ))
      (by fun_prop)]
  rfl

/-- Joint survival-quantile representation of `(X_{(j, i + j - 1)}, X_{(i, i + j - 1)})` for any
real probability measure `μ` (`1 ≤ i < j`) via `(ξ**, ξ***) ~ Beta(i, j - i) × Beta(j, i)`:
`((1 - F)^←(ξ** ξ***), (1 - F)^←(ξ***))`. -/
theorem map_orderStatistic_pair_eq_prod_betaMeasure_survivalQuantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (Measure.pi fun _ : Fin (i + j - 1) ↦ μ).map
      (fun x ↦ (TauCeti.orderStatistic ⟨j - 1, by omega⟩ x,
        TauCeti.orderStatistic ⟨i - 1, by omega⟩ x)) =
      ((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
        (fun z ↦ (survivalQuantile μ (z.1 * z.2), survivalQuantile μ z.2)) := by
  simpa [survivalQuantile_apply] using map_orderStatistic_pair_eq_prod_betaMeasure_quantile μ hi hij

/-- Joint tail-quantile representation of `(X_{(j, i + j - 1)}, X_{(i, i + j - 1)})` for any real
probability measure `μ` (`1 ≤ i < j`) via `(ξ**, ξ***) ~ Beta(i, j - i) × Beta(j, i)`:
`((1 / (1 - F))^←(1 / (ξ** ξ***)), (1 / (1 - F))^←(1 / ξ***))`. -/
theorem map_orderStatistic_pair_eq_prod_betaMeasure_tailQuantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (Measure.pi fun _ : Fin (i + j - 1) ↦ μ).map
      (fun x ↦ (TauCeti.orderStatistic ⟨j - 1, by omega⟩ x,
        TauCeti.orderStatistic ⟨i - 1, by omega⟩ x)) =
      ((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
        (fun z ↦ (tailQuantile μ (1 / (z.1 * z.2)), tailQuantile μ (1 / z.2))) := by
  simpa [tailQuantile_one_div] using
    map_orderStatistic_pair_eq_prod_betaMeasure_survivalQuantile μ hi hij

/-- Forward stick-breaking quantile representation of `(X_{(i, i + j - 1)}, X_{(j, i + j - 1)})`
via `(ξ, ξ*) ~ Beta(i, j) × Beta(j - i, i)`: `(F^←(ξ), F^←(ξ + (1 - ξ) ξ*))`. -/
theorem map_orderStatistic_pair_forward_eq_prod_betaMeasure_quantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (Measure.pi fun _ : Fin (i + j - 1) ↦ μ).map
      (fun x ↦ (TauCeti.orderStatistic ⟨i - 1, by omega⟩ x,
        TauCeti.orderStatistic ⟨j - 1, by omega⟩ x)) =
      ((betaMeasure (i : ℝ) (j : ℝ)).prod (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ))).map
        (fun z ↦ (μ.quantile z.1, μ.quantile (z.1 + (1 - z.1) * z.2))) := by
  rw [map_pi_quantile_pair_orderStatistic μ, map_uniform_orderStatistic_pair_forward hi hij,
    Measure.map_map ((Measure.measurable_quantile μ).prodMap (Measure.measurable_quantile μ))
      (by fun_prop)]
  rfl

private lemma floor_grid_indices {i j : ℕ} (hi : 1 ≤ i) (_ : i < j) :
    ⌊(((i + j - 1 : ℕ) : ℝ) + 1) * ((i : ℝ) / ((i : ℝ) + (j : ℝ)))⌋₊ = i ∧
      ⌊(((i + j - 1 : ℕ) : ℝ) + 1) * (1 - (i : ℝ) / ((i : ℝ) + (j : ℝ)))⌋₊ = j := by
  have hn1 : ((i + j - 1 : ℕ) : ℝ) + 1 = (i : ℝ) + (j : ℝ) := by
    exact_mod_cast (show i + j - 1 + 1 = i + j by omega)
  have hsum_pos : (0 : ℝ) < (i : ℝ) + (j : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hn1, mul_div_cancel₀ _ hsum_pos.ne', Nat.floor_natCast]
  · have hsub : 1 - (i : ℝ) / ((i : ℝ) + (j : ℝ)) = (j : ℝ) / ((i : ℝ) + (j : ℝ)) := by
      field_simp [hsum_pos.ne']; ring
    rw [hn1, hsub, mul_div_cancel₀ _ hsum_pos.ne', Nat.floor_natCast]

/-- Deterministic order-statistic formula for the empirical `i / (i + j)`-right fence at sample size
`i + j - 1` (`1 ≤ i < j`):
`R_{i + j - 1}(x, i / (i + j)) = (1 + j / i) X_{(j, i + j - 1)} - (j / i) X_{(i, i + j - 1)}`. -/
theorem empiricalRightFence_div_add_eq (x : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    empiricalRightFence x (i + j - 1) ((i : ℝ) / ((i : ℝ) + (j : ℝ))) =
      (1 + (j : ℝ) / (i : ℝ)) * seqOrderStatistic x (i + j - 1) j -
        ((j : ℝ) / (i : ℝ)) * seqOrderStatistic x (i + j - 1) i := by
  obtain ⟨hfi, hfj⟩ := floor_grid_indices hi hij
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hij0 : (i : ℝ) + (j : ℝ) ≠ 0 := by positivity
  rw [empiricalRightFence_def, empiricalQuantile_def, empiricalQuantile_def, hfi, hfj]
  field_simp [hi0, hij0]; ring

/-- Deterministic order-statistic formula for the empirical `i / (i + j)`-left fence at sample size
`i + j - 1` (`1 ≤ i < j`):
`L_{i + j - 1}(x, i / (i + j)) = (1 + j / i) X_{(i, i + j - 1)} - (j / i) X_{(j, i + j - 1)}`. -/
theorem empiricalLeftFence_div_add_eq (x : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    empiricalLeftFence x (i + j - 1) ((i : ℝ) / ((i : ℝ) + (j : ℝ))) =
      (1 + (j : ℝ) / (i : ℝ)) * seqOrderStatistic x (i + j - 1) i -
        ((j : ℝ) / (i : ℝ)) * seqOrderStatistic x (i + j - 1) j := by
  obtain ⟨hfi, hfj⟩ := floor_grid_indices hi hij
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hij0 : (i : ℝ) + (j : ℝ) ≠ 0 := by positivity
  rw [empiricalLeftFence_def, empiricalQuantile_def, empiricalQuantile_def, hfi, hfj]
  field_simp [hi0, hij0]; ring

private lemma hasLaw_comp_pair_seqOrderStatistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    HasLaw (fun ω ↦ g (seqOrderStatistic (fun m ↦ X m ω) (i + j - 1) j,
        seqOrderStatistic (fun m ↦ X m ω) (i + j - 1) i))
      (((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
        (fun z ↦ g (survivalQuantile μ (z.1 * z.2), survivalQuantile μ z.2))) P := by
  let _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure_iff.mpr inferInstance
  let n := i + j - 1
  let Y : Fin n → Ω → ℝ := fun k ω ↦ X k ω
  have hmY : AEMeasurable (fun ω (k : Fin n) ↦ Y k ω) P :=
    AEMeasurable.of_eval fun k ↦ (hlaw k).aemeasurable
  have hpi : P.map (fun ω (k : Fin n) ↦ Y k ω) = Measure.pi fun _ : Fin n ↦ μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (f := Y) fun k ↦ (hlaw k).aemeasurable).mp
      (hindep.precomp Fin.val_injective) |>.trans (by congr 1; funext k; exact (hlaw k).map_eq)
  let pairOS : (Fin n → ℝ) → ℝ × ℝ := fun x ↦
    (TauCeti.orderStatistic ⟨j - 1, by omega⟩ x, TauCeti.orderStatistic ⟨i - 1, by omega⟩ x)
  have hpair : Measurable pairOS :=
    (TauCeti.measurable_orderStatistic _).prodMk (TauCeti.measurable_orderStatistic _)
  have hfun : (fun ω ↦ g (seqOrderStatistic (fun m ↦ X m ω) n j,
      seqOrderStatistic (fun m ↦ X m ω) n i)) = (g ∘ pairOS) ∘ (fun ω (k : Fin n) ↦ Y k ω) := by
    ext ω; dsimp [Function.comp_apply, pairOS, n]
    rw [seqOrderStatistic_of_mem _ ⟨Nat.zero_lt_of_lt hij, by omega⟩,
      seqOrderStatistic_of_mem _ ⟨hi, by omega⟩]
  rw [hfun]
  refine ⟨(hg.comp hpair).comp_aemeasurable hmY, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable (hg.comp hpair).aemeasurable hmY, hpi,
    ← Measure.map_map hg hpair,
    map_orderStatistic_pair_eq_prod_betaMeasure_survivalQuantile μ hi hij,
    Measure.map_map hg (by fun_prop)]
  rfl

/-- Exact law of the empirical `i / (i + j)`-right fence for an i.i.d. sequence `X` with common law
`μ` (`1 ≤ i < j`, `n = i + j - 1`) in terms of `(ξ**, ξ***) ~ Beta(i, j - i) × Beta(j, i)`. -/
theorem hasLaw_empiricalRightFence_div_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    HasLaw
      (fun ω ↦ empiricalRightFence (fun m ↦ X m ω) (i + j - 1) ((i : ℝ) / ((i : ℝ) + (j : ℝ))))
      (((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
        (fun z ↦ (1 + (j : ℝ) / (i : ℝ)) * survivalQuantile μ (z.1 * z.2) -
          ((j : ℝ) / (i : ℝ)) * survivalQuantile μ z.2)) P := by
  simpa [empiricalRightFence_div_add_eq _ hi hij] using
    hasLaw_comp_pair_seqOrderStatistic hindep hlaw hi hij
      (g := fun p ↦ (1 + (j : ℝ) / (i : ℝ)) * p.1 - ((j : ℝ) / (i : ℝ)) * p.2) (by fun_prop)

/-- Exact law of the empirical `i / (i + j)`-left fence for an i.i.d. sequence `X` with common law
`μ` (`1 ≤ i < j`, `n = i + j - 1`) in terms of `(ξ**, ξ***) ~ Beta(i, j - i) × Beta(j, i)`. -/
theorem hasLaw_empiricalLeftFence_div_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    HasLaw
      (fun ω ↦ empiricalLeftFence (fun m ↦ X m ω) (i + j - 1) ((i : ℝ) / ((i : ℝ) + (j : ℝ))))
      (((betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).prod (betaMeasure (j : ℝ) (i : ℝ))).map
        (fun z ↦ (1 + (j : ℝ) / (i : ℝ)) * survivalQuantile μ z.2 -
          ((j : ℝ) / (i : ℝ)) * survivalQuantile μ (z.1 * z.2))) P := by
  simpa [empiricalLeftFence_div_add_eq _ hi hij] using
    hasLaw_comp_pair_seqOrderStatistic hindep hlaw hi hij
      (g := fun p ↦ (1 + (j : ℝ) / (i : ℝ)) * p.2 - ((j : ℝ) / (i : ℝ)) * p.1) (by fun_prop)

end BivariateStickBreaking

/-! ### 4. Conditional Order-Statistic Laws via Truncated Distributions -/

section ConditionalTruncatedLaws

/-- Probability measure instance for the right-truncated conditional law `cond μ (Iio x)` when
`cdf μ` is continuous and `0 < cdf μ x`. -/
theorem isProbabilityMeasure_cond_Iio {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {x : ℝ} (hx : 0 < cdf μ x) :
    IsProbabilityMeasure (cond μ (Iio x)) := by
  have hsing : μ {x} = 0 := (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt
  have hreal : μ.real (Iio x) = cdf μ x := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]
  exact cond_isProbabilityMeasure fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal; linarith

/-- CDF formula for the right-truncated conditional law `cond μ (Iio x)` when `cdf μ` is continuous
and `0 < cdf μ x`: `cdf (cond μ (Iio x)) y = cdf μ y / cdf μ x` for `y < x` and `1` for `x ≤ y`. -/
theorem cdf_cond_Iio {μ : Measure ℝ} [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {x : ℝ} (hx : 0 < cdf μ x) (y : ℝ) :
    cdf (cond μ (Iio x)) y = if y < x then cdf μ y / cdf μ x else 1 := by
  have hsing : μ {x} = 0 := (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt
  have hreal : μ.real (Iio x) = cdf μ x := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hsing)]
  have hne : μ (Iio x) ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal; linarith
  rw [Measure.cdf_cond (μ := μ) hne y, hreal]
  split_ifs with hyx
  · rw [inter_eq_right.mpr fun z hz ↦ lt_of_le_of_lt hz hyx, ← cdf_eq_real]
  · rw [inter_eq_left.mpr fun z hz ↦ le_trans (le_of_lt hz) (not_lt.mp hyx), hreal, div_self hx.ne']

/-- Quantile formula for the left-truncated conditional law `cond μ (Ioi x)` (`cdf μ x < 1`,
`v ∈ (0, 1)`): `(cond μ (Ioi x)).quantile v = μ.quantile (cdf μ x + (1 - cdf μ x) * v)`. -/
theorem quantile_cond_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ} (hx : cdf μ x < 1)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    (cond μ (Ioi x)).quantile v = μ.quantile (cdf μ x + (1 - cdf μ x) * v) := by
  have h1x : 0 < 1 - cdf μ x := sub_pos.mpr hx
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun y ↦ ?_
  rw [cdf_cond_Ioi hx y]
  split_ifs with hyx
  · exact ⟨fun h ↦ False.elim (hv.1.not_ge h), fun h ↦ by
      linarith [monotone_cdf μ hyx, mul_pos h1x hv.1]⟩
  · rw [le_div_iff₀ h1x]; constructor <;> intro h <;> linarith

/-- Quantile formula for the right-truncated conditional law `cond μ (Iio x)` (`Continuous (cdf μ)`,
`0 < cdf μ x`, `v ∈ (0, 1)`): `(cond μ (Iio x)).quantile v = μ.quantile (cdf μ x * v)`. -/
theorem quantile_cond_Iio {μ : Measure ℝ} [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {x : ℝ} (hx : 0 < cdf μ x) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    (cond μ (Iio x)).quantile v = μ.quantile (cdf μ x * v) := by
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun y ↦ ?_
  rw [cdf_cond_Iio hcont hx y]
  split_ifs with hyx
  · rw [le_div_iff₀ hx, mul_comm]
  · exact ⟨fun _ ↦ (mul_le_of_le_one_right hx.le hv.2.le).trans (monotone_cdf μ (not_lt.mp hyx)),
      fun _ ↦ hv.2.le⟩

/-- Order-statistic representation for left-truncated draws (`1 ≤ i < j`, `cdf μ x < 1`):
the `(j - i)`-th order statistic of `j - 1` i.i.d. draws from `cond μ (Ioi x)` has the law of
`(cond μ (Ioi x)).quantile ∘ ξ*` where `ξ* ~ Beta(j - i, i)`. -/
theorem map_orderStatistic_cond_Ioi_eq_map_betaMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) {x : ℝ} (hx : cdf μ x < 1) :
    (Measure.pi fun _ : Fin (j - 1) ↦ cond μ (Ioi x)).map
      (TauCeti.orderStatistic ⟨j - i - 1, by omega⟩) =
      (betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)).map (cond μ (Ioi x)).quantile := by
  let _ : IsProbabilityMeasure (cond μ (Ioi x)) := isProbabilityMeasure_cond_Ioi hx
  exact (map_betaMeasure_quantile_eq_orderStatistic_of_eq (cond μ (Ioi x))
    (Nat.sub_pos_of_lt hij) hi (by omega) rfl (by omega)).symm

/-- Order-statistic representation for right-truncated draws (`1 ≤ i < j`, `Continuous (cdf μ)`,
`0 < cdf μ x`): the `i`-th order statistic of `j - 1` i.i.d. draws from `cond μ (Iio x)` has the
law of `(cond μ (Iio x)).quantile ∘ ξ**` where `ξ** ~ Beta(i, j - i)`. -/
theorem map_orderStatistic_cond_Iio_eq_map_betaMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    {x : ℝ} (hx : 0 < cdf μ x) :
    (Measure.pi fun _ : Fin (j - 1) ↦ cond μ (Iio x)).map
      (TauCeti.orderStatistic ⟨i - 1, by omega⟩) =
      (betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)).map (cond μ (Iio x)).quantile := by
  let _ : IsProbabilityMeasure (cond μ (Iio x)) := isProbabilityMeasure_cond_Iio hcont hx
  exact (map_betaMeasure_quantile_eq_orderStatistic_of_eq (cond μ (Iio x))
    hi (Nat.sub_pos_of_lt hij) (by omega) rfl (by omega)).symm

/-- Full joint measure disintegration of `(X_{(i, i + j - 1)}, X_{(j, i + j - 1)})` (`1 ≤ i < j`,
`Continuous (cdf μ)`): conditioning on `X_{(i, i + j - 1)} = x`, the regular conditional law of
`X_{(j, i + j - 1)}` is the law of the `(j - i)`-th order statistic of `j - 1` i.i.d. draws from
`cond μ (Ioi x)`. -/
theorem disintegration_orderStatistic_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    let ρ := Measure.pi fun _ : Fin (i + j - 1) ↦ μ
    (ρ.map (fun ω ↦ (TauCeti.orderStatistic ⟨i - 1, by omega⟩ ω,
      TauCeti.orderStatistic ⟨j - 1, by omega⟩ ω))) B =
      ∫⁻ x, ((Measure.pi fun _ : Fin (j - 1) ↦ cond μ (Ioi x)).map
        (fun y ↦ (x, TauCeti.orderStatistic ⟨j - i - 1, by omega⟩ y))) B
          ∂(ρ.map (TauCeti.orderStatistic ⟨i - 1, by omega⟩)) := by
  intro ρ
  let β1 := betaMeasure (i : ℝ) (j : ℝ)
  let β2 := betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)
  let _ : IsProbabilityMeasure β1 :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij))
  let _ : IsProbabilityMeasure β2 :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)) (Nat.cast_pos.mpr hi)
  let K : ℝ → ℝ≥0∞ := fun x ↦
    ∫⁻ v, B.indicator 1 (x, μ.quantile (cdf μ x + (1 - cdf μ x) * v)) ∂β2
  have hK_meas : Measurable K :=
    ((measurable_one.indicator hB).comp
      (measurable_fst.prodMk ((Measure.measurable_quantile μ).comp
        (((monotone_cdf μ).measurable.comp measurable_fst).add
          ((measurable_const.sub ((monotone_cdf μ).measurable.comp measurable_fst)).mul
            measurable_snd))))).lintegral_prod_right'
  have hae_lt : ∀ᵐ x ∂(β1.map μ.quantile), cdf μ x < 1 := by
    rw [ae_map_iff (Measure.measurable_quantile μ).aemeasurable
      (measurableSet_lt (monotone_cdf μ).measurable measurable_const)]
    filter_upwards [ae_mem_Ioo_betaMeasure (i : ℝ) (j : ℝ)] with u hu
    change cdf μ (μ.quantile u) < 1; rw [Measure.cdf_quantile μ hcont hu.1 hu.2]; exact hu.2
  have hK_ae :
      (fun x ↦ ((Measure.pi fun _ : Fin (j - 1) ↦ cond μ (Ioi x)).map
        (fun y ↦ (x, TauCeti.orderStatistic ⟨j - i - 1, by omega⟩ y))) B) =ᵐ[β1.map μ.quantile]
        K := by
    filter_upwards [hae_lt] with x hx
    rw [show (fun y : Fin (j - 1) → ℝ ↦ (x, TauCeti.orderStatistic ⟨j - i - 1, by omega⟩ y)) =
        (fun t : ℝ ↦ (x, t)) ∘ TauCeti.orderStatistic ⟨j - i - 1, by omega⟩ from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      map_orderStatistic_cond_Ioi_eq_map_betaMeasure hi hij hx,
      Measure.map_map (by fun_prop) (Measure.measurable_quantile _),
      ← lintegral_indicator_one hB, lintegral_map (measurable_one.indicator hB) (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_betaMeasure ((j - i : ℕ) : ℝ) (i : ℝ)] with v hv
    simp only [Function.comp_apply, quantile_cond_Ioi hx hv]
  dsimp only [ρ]
  rw [← map_betaMeasure_quantile_eq_orderStatistic μ hi (Nat.zero_lt_of_lt hij),
    lintegral_congr_ae hK_ae, lintegral_map hK_meas (Measure.measurable_quantile μ),
    map_orderStatistic_pair_forward_eq_prod_betaMeasure_quantile μ hi hij,
    ← lintegral_indicator_one hB, lintegral_map (measurable_one.indicator hB) (by fun_prop)]
  have hprod_meas : Measurable (fun z : ℝ × ℝ ↦
      B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (μ.quantile z.1, μ.quantile (z.1 + (1 - z.1) * z.2))) :=
    (measurable_one.indicator hB).comp
      (((Measure.measurable_quantile μ).comp measurable_fst).prodMk
        ((Measure.measurable_quantile μ).comp
          (measurable_fst.add ((measurable_const.sub measurable_fst).mul measurable_snd))))
  rw [MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (i : ℝ) (j : ℝ)] with u hu
  dsimp [K]; rw [Measure.cdf_quantile μ hcont hu.1 hu.2]

/-- Symmetric joint measure disintegration of `(X_{(j, i + j - 1)}, X_{(i, i + j - 1)})`
(`1 ≤ i < j`, `Continuous (cdf μ)`): conditioning on `X_{(j, i + j - 1)} = x`, the regular
conditional law of `X_{(i, i + j - 1)}` is the law of the `i`-th order statistic of `j - 1` i.i.d.
draws from `cond μ (Iio x)`. -/
theorem disintegration_orderStatistic_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    let ρ := Measure.pi fun _ : Fin (i + j - 1) ↦ μ
    (ρ.map (fun ω ↦ (TauCeti.orderStatistic ⟨j - 1, by omega⟩ ω,
      TauCeti.orderStatistic ⟨i - 1, by omega⟩ ω))) B =
      ∫⁻ x, ((Measure.pi fun _ : Fin (j - 1) ↦ cond μ (Iio x)).map
        (fun y ↦ (x, TauCeti.orderStatistic ⟨i - 1, by omega⟩ y))) B
          ∂(ρ.map (TauCeti.orderStatistic ⟨j - 1, by omega⟩)) := by
  intro ρ
  let β_ji := betaMeasure (j : ℝ) (i : ℝ)
  let β_sub := betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)
  let _ : IsProbabilityMeasure β_ji :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij)) (Nat.cast_pos.mpr hi)
  let _ : IsProbabilityMeasure β_sub :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij))
  let L : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ v, B.indicator 1 (x, μ.quantile (cdf μ x * v)) ∂β_sub
  have hL_meas : Measurable L :=
    ((measurable_one.indicator hB).comp
      (measurable_fst.prodMk ((Measure.measurable_quantile μ).comp
        (((monotone_cdf μ).measurable.comp measurable_fst).mul
          measurable_snd)))).lintegral_prod_right'
  have hmarg_j : ρ.map (TauCeti.orderStatistic ⟨j - 1, by omega⟩) = β_ji.map μ.quantile := by
    dsimp only [ρ, β_ji]
    rw [← map_betaMeasure_survivalQuantile_eq_orderStatistic μ hi (Nat.zero_lt_of_lt hij),
      ← betaMeasure_map_one_sub (i : ℝ) (j : ℝ),
      Measure.map_map (Measure.measurable_quantile μ) (by fun_prop), survivalQuantile_def]
    rfl
  have hpair_w : ρ.map (fun ω ↦ (TauCeti.orderStatistic ⟨j - 1, by omega⟩ ω,
      TauCeti.orderStatistic ⟨i - 1, by omega⟩ ω)) =
      (β_ji.prod β_sub).map (fun z ↦ (μ.quantile z.1, μ.quantile (z.1 * z.2))) := by
    dsimp only [ρ, β_ji, β_sub]
    rw [map_pi_quantile_pair_orderStatistic μ, map_uniform_orderStatistic_pair_lower hi hij,
      Measure.map_map ((Measure.measurable_quantile μ).prodMap (Measure.measurable_quantile μ))
        (by fun_prop)]
    rfl
  have hae_pos : ∀ᵐ x ∂(β_ji.map μ.quantile), 0 < cdf μ x := by
    rw [ae_map_iff (Measure.measurable_quantile μ).aemeasurable
      (measurableSet_lt measurable_const (monotone_cdf μ).measurable)]
    filter_upwards [ae_mem_Ioo_betaMeasure (j : ℝ) (i : ℝ)] with w hw
    change 0 < cdf μ (μ.quantile w); rw [Measure.cdf_quantile μ hcont hw.1 hw.2]; exact hw.1
  have hL_ae :
      (fun x ↦ ((Measure.pi fun _ : Fin (j - 1) ↦ cond μ (Iio x)).map
        (fun y ↦ (x, TauCeti.orderStatistic ⟨i - 1, by omega⟩ y))) B) =ᵐ[β_ji.map μ.quantile]
        L := by
    filter_upwards [hae_pos] with x hx
    rw [show (fun y : Fin (j - 1) → ℝ ↦ (x, TauCeti.orderStatistic ⟨i - 1, by omega⟩ y)) =
        (fun t : ℝ ↦ (x, t)) ∘ TauCeti.orderStatistic ⟨i - 1, by omega⟩ from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      map_orderStatistic_cond_Iio_eq_map_betaMeasure hcont hi hij hx,
      Measure.map_map (by fun_prop) (Measure.measurable_quantile _),
      ← lintegral_indicator_one hB, lintegral_map (measurable_one.indicator hB) (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_betaMeasure (i : ℝ) ((j - i : ℕ) : ℝ)] with v hv
    simp only [Function.comp_apply, quantile_cond_Iio hcont hx hv]
  rw [hmarg_j, lintegral_congr_ae hL_ae, lintegral_map hL_meas (Measure.measurable_quantile μ),
    hpair_w, ← lintegral_indicator_one hB,
    lintegral_map (measurable_one.indicator hB) (by fun_prop)]
  have hprod_meas : Measurable (fun z : ℝ × ℝ ↦
      B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (μ.quantile z.1, μ.quantile (z.1 * z.2))) :=
    (measurable_one.indicator hB).comp
      (((Measure.measurable_quantile μ).comp measurable_fst).prodMk
        ((Measure.measurable_quantile μ).comp (measurable_fst.mul measurable_snd)))
  rw [MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (j : ℝ) (i : ℝ)] with w hw
  dsimp [L]; rw [Measure.cdf_quantile μ hcont hw.1 hw.2]

end ConditionalTruncatedLaws

end Papers.arxiv_1902_03810
