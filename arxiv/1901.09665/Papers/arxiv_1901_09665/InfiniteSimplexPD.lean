module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Cerquetti, "Exact Good-Turing
   characterization of the two-parameter Poisson-Dirichlet superpopulation model",
   arXiv:1901.09665, https://arxiv.org/abs/1901.09665. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1901_09665.PDCharacterization
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Infinite-Dimensional Simplex $\mathrm{GEM}(\alpha, \theta)$ Superpopulation Model

This module constructs under standard Lean axioms the genuine infinite-dimensional simplex
two-parameter Poisson–Dirichlet / Griffiths–Engen–McCloskey ($\mathrm{GEM}(\alpha, \theta)$)
stick-breaking superpopulation for $0 \le \alpha < 1$ and $-\alpha < \theta$ (Pitman and Yor,
1997), proves its exact Kingman exchangeable partition probability function and structural
$\mathrm{Beta}(1 - \alpha, \theta + \alpha)$ distribution, establishes that it instantiates
`IsGibbsSuperpopulation` and `IsPDSuperpopulation`, formalizes Good's (1953) model $H_1$
reparametrization, and provides repaired intermediate proof chains together with concrete
discrepancy witnesses on $(\mathrm{gemMeasure}(1/2, 1), \mathrm{gemWeights})$.

## Main declarations

* `Papers.arxiv_1901_09665.gemStickLaw`, `Papers.arxiv_1901_09665.gemMeasure`,
  `Papers.arxiv_1901_09665.gemWeights`: independent
  $\mathrm{Beta}(1 - \alpha, \theta + (m+1)\alpha)$ stick-breaking coordinates, their countable
  product law on $\mathbb{N} \to \mathbb{R}$, and the induced stick-breaking species weights.
* `Papers.arxiv_1901_09665.isProbabilityMeasure_gemMeasure`,
  `Papers.arxiv_1901_09665.ae_tendsto_prod_one_sub_gemMeasure`,
  `Papers.arxiv_1901_09665.gem_isInfiniteDiscreteDist`,
  `Papers.arxiv_1901_09665.gem_isRandomDiscreteDist`: probability-measure property, almost-sure
  residual stick decay $\prod_{j < N} (1 - V_j) \to 0$, strict positivity of every weight, and
  almost-sure unit total mass.
* `Papers.arxiv_1901_09665.gemMeasure_map_zero_shift`,
  `Papers.arxiv_1901_09665.gem_kingmanEPPF_eq`,
  `Papers.arxiv_1901_09665.gem_structuralMeasure_eq_betaMeasure`: shift decomposition of
  `gemMeasure`, the Pitman–Yor Kingman EPPF formula via one-step shift recursion and contraction
  decay, and compact moment determinacy of the $\mathrm{Beta}(1 - \alpha, \theta + \alpha)$
  structural distribution.
* `Papers.arxiv_1901_09665.gem_isGibbsSuperpopulation`,
  `Papers.arxiv_1901_09665.gem_isPDSuperpopulation`,
  `Papers.arxiv_1901_09665.gem_firstCount_ne_zero`,
  `Papers.arxiv_1901_09665.gem_exactGoodTuring_eq`,
  `Papers.arxiv_1901_09665.gem_exactGoodTuring_eq_bayesianSequential`,
  `Papers.arxiv_1901_09665.gem_exactGoodTuring_eq_cond_orderedSpeciesFreq`: unconditional
  instantiation of `IsGibbsSuperpopulation` and `IsPDSuperpopulation` on the infinite-dimensional
  simplex, non-vanishing conditioning probabilities for $1 \le l \le n$, and unconditional exact
  Good–Turing / sequential Bayesian nonparametric agreement.
* `Papers.arxiv_1901_09665.goodModelH1AlphaStar`, `Papers.arxiv_1901_09665.goodModelH1Beta`,
  `Papers.arxiv_1901_09665.goodModelH1_structuralMeasure_eq`,
  `Papers.arxiv_1901_09665.goodModelH1_exactGoodTuring_reparam`: Good's (1953) model $H_1$
  reparametrization $\alpha^* = -\alpha - 1$, $\beta = \theta + \alpha - 1$ for $0 < \alpha < 1$.
* `Papers.arxiv_1901_09665.repaired_ellePD_chain`,
  `Papers.arxiv_1901_09665.repaired_pdat_good_chain`,
  `Papers.arxiv_1901_09665.printed_ellePD_middle_ne_true_at_half_one`,
  `Papers.arxiv_1901_09665.printed_pdat_good_middle_ne_true_at_half_one`: repaired intermediate
  algebraic chains and non-degenerate discrepancy witnesses on
  $(\mathrm{gemMeasure}(1/2, 1), \mathrm{gemWeights})$.

## Source correspondence

* Section 3, Pitman–Yor EPPF (Eq. (21), line 286) and Proposition 2 (lines 291–293):
  `gemStickLaw`, `gemMeasure`, `gemWeights`, `gem_kingmanEPPF_eq`,
  `gem_structuralMeasure_eq_betaMeasure`, `gem_isGibbsSuperpopulation`, `gem_isPDSuperpopulation`,
  `gem_firstCount_ne_zero`, `gem_exactGoodTuring_eq`,
  `gem_exactGoodTuring_eq_bayesianSequential`,
  `gem_exactGoodTuring_eq_cond_orderedSpeciesFreq`.
* Section 3, Remark 2 (Good's 1953 model $H_1$, line 312):
  `goodModelH1AlphaStar`, `goodModelH1Beta`, `goodModelH1_params_bounds`,
  `goodModelH1_structuralMeasure_eq`, `goodModelH1_exactGoodTuring_reparam`,
  `gem_exactGoodTuring_eq_goodModelH1`.
* Section 3, proof displays (Eq. (22), line 300; Eq. (23), line 306):
  `repaired_ellePD_chain`, `repaired_pdat_good_chain`,
  `printed_ellePD_middle_ne_true_at_half_one`, `printed_pdat_good_middle_ne_true_at_half_one`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for the two minor intermediate display slips in
Eqs. (22)–(23) (`repaired_ellePD_chain`, `repaired_pdat_good_chain`,
`printed_ellePD_middle_ne_true_at_half_one`, `printed_pdat_good_middle_ne_true_at_half_one`).
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology Finset

namespace Papers.arxiv_1901_09665

/-! ### 1. $\mathrm{GEM}(\alpha, \theta)$ stick-breaking measure and discrete distribution law -/

/-- Coordinate Beta law $\mathrm{Beta}(1 - \alpha, \theta + (m + 1)\alpha)$ of the $m$-th
stick-breaking proportion in the two-parameter $\mathrm{GEM}(\alpha, \theta)$ representation. -/
noncomputable def gemStickLaw (α θ : ℝ) (m : ℕ) : Measure ℝ :=
  betaMeasure (1 - α) (θ + (m + 1 : ℝ) * α)

/-- Definitional unfolding of `gemStickLaw`. -/
@[grind =]
theorem gemStickLaw_def (α θ : ℝ) (m : ℕ) :
    gemStickLaw α θ m = betaMeasure (1 - α) (θ + (m + 1 : ℝ) * α) := by
  rfl

/-- Infinite product law $\bigotimes_{m=0}^\infty \mathrm{Beta}(1 - \alpha, \theta + (m+1)\alpha)$
governing the stick-breaking proportions of the $\mathrm{GEM}(\alpha, \theta)$ model. -/
noncomputable def gemMeasure (α θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (gemStickLaw α θ)

/-- Definitional unfolding of `gemMeasure`. -/
@[grind =]
theorem gemMeasure_def (α θ : ℝ) :
    gemMeasure α θ = Measure.infinitePi (gemStickLaw α θ) := by
  rfl

/-- Stick-breaking weight map $w_n(v) = v_n \prod_{j < n} (1 - v_j)$ mapping a stick sequence
$v : \mathbb{N} \to \mathbb{R}$ to the $\mathrm{GEM}(\alpha, \theta)$ species frequencies. -/
def gemWeights (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  v n * ∏ j ∈ Finset.range n, (1 - v j)

/-- Definitional unfolding of `gemWeights`. -/
@[grind =]
theorem gemWeights_def (v : ℕ → ℝ) (n : ℕ) :
    gemWeights v n = v n * ∏ j ∈ Finset.range n, (1 - v j) := by
  rfl

/-- Explicit product formula for `gemWeights v n`. -/
theorem gemWeights_apply (v : ℕ → ℝ) (n : ℕ) :
    gemWeights v n = v n * ∏ j ∈ Finset.range n, (1 - v j) := by
  rfl

/-- Initial stick-breaking weight `gemWeights v 0 = v 0`. -/
@[simp, grind =]
theorem gemWeights_zero (v : ℕ → ℝ) :
    gemWeights v 0 = v 0 := by
  simp [gemWeights]

/-- Shift recursion `gemWeights v (n + 1) = (1 - v 0) * gemWeights (fun k ↦ v (k + 1)) n`. -/
theorem gemWeights_succ (v : ℕ → ℝ) (n : ℕ) :
    gemWeights v (n + 1) = (1 - v 0) * gemWeights (fun k ↦ v (k + 1)) n := by
  rw [gemWeights, Finset.prod_range_succ', gemWeights]; ring

/-- Telescoping partial sum identity $\sum_{n < N} w_n(v) = 1 - \prod_{j < N} (1 - v_j)$. -/
theorem sum_gemWeights_range (v : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, gemWeights v n = 1 - ∏ j ∈ Finset.range N, (1 - v j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.prod_range_succ, gemWeights]; ring

/-- Measurability of the `n`-th coordinate stick-breaking weight `v ↦ gemWeights v n`. -/
@[fun_prop]
theorem measurable_gemWeights_apply (n : ℕ) : Measurable fun v : ℕ → ℝ ↦ gemWeights v n :=
  (measurable_pi_apply n).mul <| Finset.measurable_prod (Finset.range n) fun j _ ↦
    measurable_const.sub (measurable_pi_apply j)

/-- Measurability of the sequence-valued map `gemWeights : (ℕ → ℝ) → (ℕ → ℝ)`. -/
@[fun_prop]
theorem measurable_gemWeights : Measurable gemWeights :=
  Measurable.of_eval measurable_gemWeights_apply

private lemma gem_second_shape_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hθ : -α < θ) (m : ℕ) :
    0 < θ + (m + 1 : ℝ) * α := by
  have hm : 0 ≤ (m : ℝ) * α := mul_nonneg (Nat.cast_nonneg m) hα0
  linarith

private lemma gem_total_shape_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) (m : ℕ) :
    0 < 1 + θ + (m : ℝ) * α := by
  linarith [sub_pos.mpr hα1, gem_second_shape_pos hα0 hθ m]

/-- For $0 \le \alpha < 1$ and $-\alpha < \theta$, each coordinate law `gemStickLaw α θ m` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_gemStickLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (m : ℕ) : IsProbabilityMeasure (gemStickLaw α θ m) := by
  rw [gemStickLaw_def]
  exact isProbabilityMeasureBeta (sub_pos.mpr hα1) (gem_second_shape_pos hα0 hθ m)

/-- For $0 \le \alpha < 1$ and $-\alpha < \theta$, `gemMeasure α θ` is a probability measure on
$\mathbb{N} \to \mathbb{R}$. -/
theorem isProbabilityMeasure_gemMeasure {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    IsProbabilityMeasure (gemMeasure α θ) := by
  let _ : ∀ m, IsProbabilityMeasure (gemStickLaw α θ m) :=
    fun m ↦ isProbabilityMeasure_gemStickLaw hα0 hα1 hθ m
  rw [gemMeasure_def]
  infer_instance

/-- Almost surely under `gemMeasure α θ` ($0 \le \alpha < 1$, $-\alpha < \theta$), every stick
proportion $v_m$ lies in the open unit interval $(0, 1)$. -/
theorem ae_forall_mem_Ioo_gemMeasure {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ∀ᵐ v ∂gemMeasure α θ, ∀ m, v m ∈ Set.Ioo (0 : ℝ) 1 := by
  let _ : ∀ m, IsProbabilityMeasure (gemStickLaw α θ m) :=
    fun m ↦ isProbabilityMeasure_gemStickLaw hα0 hα1 hθ m
  rw [gemMeasure_def, ae_all_iff]
  intro m
  refine (ae_map_iff (measurable_pi_apply m).aemeasurable measurableSet_Ioo).mp ?_
  rw [Measure.infinitePi_map_eval (gemStickLaw α θ) m, gemStickLaw_def]
  exact ae_mem_Ioo_betaMeasure (1 - α) (θ + (m + 1 : ℝ) * α)

/-- Almost surely under `gemMeasure α θ` ($0 \le \alpha < 1$, $-\alpha < \theta$), every
stick-breaking weight `gemWeights v n` is strictly positive. -/
theorem ae_pos_gemWeights {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ∀ᵐ v ∂gemMeasure α θ, ∀ n, 0 < gemWeights v n := by
  filter_upwards [ae_forall_mem_Ioo_gemMeasure hα0 hα1 hθ] with v hv n
  rw [gemWeights_apply]
  exact mul_pos (hv n).1 (Finset.prod_pos fun j _ ↦ sub_pos.mpr (hv j).2)

private lemma integral_one_sub_gemStickLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (j : ℕ) :
    ∫ x, (1 - x) ∂gemStickLaw α θ j =
      (θ + (j + 1 : ℝ) * α) / (1 + θ + (j : ℝ) * α) := by
  have ha : 0 < 1 - α := sub_pos.mpr hα1
  have hb : 0 < θ + (j + 1 : ℝ) * α := gem_second_shape_pos hα0 hθ j
  have hsub := integral_map (μ := betaMeasure (1 - α) (θ + (j + 1 : ℝ) * α))
    (φ := fun x : ℝ ↦ 1 - x) (f := id)
    (measurable_const.sub measurable_id).aemeasurable measurable_id.aestronglyMeasurable
  rw [betaMeasure_map_one_sub] at hsub
  rw [gemStickLaw_def]
  refine hsub.symm.trans ?_
  simp only [id_eq, integral_id_betaMeasure hb ha]
  congr 1; ring

/-- Exact expected residual stick length after $N$ breaks under `gemMeasure α θ`:
$\mathbb{E}[\prod_{j < N} (1 - V_j)]
  = \prod_{j < N} \frac{\theta + (j + 1)\alpha}{1 + \theta + j\alpha}$. -/
theorem integral_prod_one_sub_gemMeasure {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (N : ℕ) :
    ∫ v, (∏ j ∈ Finset.range N, (1 - v j)) ∂gemMeasure α θ =
      ∏ j ∈ Finset.range N, ((θ + (j + 1 : ℝ) * α) / (1 + θ + (j : ℝ) * α)) := by
  let _ : ∀ m, IsProbabilityMeasure (gemStickLaw α θ m) :=
    fun m ↦ isProbabilityMeasure_gemStickLaw hα0 hα1 hθ m
  have hVi : iIndepFun (fun j (v : ℕ → ℝ) ↦ v j) (gemMeasure α θ) := by
    rw [gemMeasure_def]; exact iIndepFun_eval_infinitePi (gemStickLaw α θ)
  let U : ℕ → (ℕ → ℝ) → ℝ := fun j v ↦ 1 - v j
  have hUi : iIndepFun U (gemMeasure α θ) :=
    hVi.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hUm : ∀ j, AEStronglyMeasurable (U j) (gemMeasure α θ) :=
    fun j ↦ (measurable_const.sub (measurable_pi_apply j)).aestronglyMeasurable
  have hco : (fun v : ℕ → ℝ ↦ ∏ j ∈ Finset.range N, U j v) =
      fun v ↦ ∏ j : Finset.range N, U j v :=
    funext fun v ↦ (Finset.prod_coe_sort (Finset.range N) fun j ↦ U j v).symm
  change ∫ v, (∏ j ∈ Finset.range N, U j v) ∂gemMeasure α θ = _
  rw [hco, (hUi.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral
    (fun j ↦ hUm j),
    Finset.prod_coe_sort (Finset.range N) (fun j ↦ ∫ v, U j v ∂gemMeasure α θ)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmap : (gemMeasure α θ).map (fun v : ℕ → ℝ ↦ v j) = gemStickLaw α θ j := by
    rw [gemMeasure_def]; exact Measure.infinitePi_map_eval (gemStickLaw α θ) j
  have hint := integral_map (μ := gemMeasure α θ) (φ := fun v : ℕ → ℝ ↦ v j)
    (f := fun x : ℝ ↦ 1 - x) (measurable_pi_apply j).aemeasurable
    (measurable_const.sub measurable_id).aestronglyMeasurable
  rw [hmap] at hint
  exact hint.symm.trans (integral_one_sub_gemStickLaw hα0 hα1 hθ j)

/-- The expected residual stick product
$\prod_{j < N} \frac{\theta + (j + 1)\alpha}{1 + \theta + j\alpha}$ converges to $0$ as
$N \to \infty$ whenever $0 \le \alpha < 1$ and $-\alpha < \theta$. -/
theorem tendsto_prod_gemStickRemainder_zero {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    Tendsto (fun N ↦ ∏ j ∈ Finset.range N, ((θ + (j + 1 : ℝ) * α) / (1 + θ + (j : ℝ) * α)))
      atTop (𝓝 0) := by
  let x : ℕ → ℝ := fun j ↦ (1 - α) / (1 + θ + (j : ℝ) * α)
  have hx_pos : ∀ j, 0 < x j :=
    fun j ↦ div_pos (sub_pos.mpr hα1) (gem_total_shape_pos hα0 hα1 hθ j)
  have hratio : ∀ j : ℕ, (θ + (j + 1 : ℝ) * α) / (1 + θ + (j : ℝ) * α) = 1 - x j := by
    intro j
    have hden : 1 + θ + (j : ℝ) * α ≠ 0 := (gem_total_shape_pos hα0 hα1 hθ j).ne'
    dsimp only [x]; field_simp [hden]; ring
  have h_not_summ : ¬ Summable x := by
    intro hsum
    obtain ⟨M, hM⟩ := exists_nat_gt (1 + θ)
    have hle : ∀ j : ℕ, 1 / ((j + M : ℕ) : ℝ) ≤ (1 / (1 - α)) * x j := by
      intro j
      have hden_pos : 0 < 1 + θ + (j : ℝ) * α := gem_total_shape_pos hα0 hα1 hθ j
      have hjα : (j : ℝ) * α ≤ (j : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hden_le : 1 + θ + (j : ℝ) * α ≤ ((j + M : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
      have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
      calc
        1 / ((j + M : ℕ) : ℝ) ≤ 1 / (1 + θ + (j : ℝ) * α) :=
          one_div_le_one_div_of_le hden_pos hden_le
        _ = (1 / (1 - α)) * x j := by dsimp only [x]; field_simp [h1α]
    have hharm_shift : Summable (fun j : ℕ ↦ 1 / ((j + M : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hsum.mul_left (1 / (1 - α)))
    exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff M).mp hharm_shift)
  have hsum_top : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, x j) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ (hx_pos j).le)).mp h_not_summ
  have hexp_zero : Tendsto (fun N ↦ Real.exp (- ∑ j ∈ Finset.range N, x j)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
  refine squeeze_zero (fun N ↦ Finset.prod_nonneg fun j _ ↦
    div_nonneg (gem_second_shape_pos hα0 hθ j).le (gem_total_shape_pos hα0 hα1 hθ j).le)
    (fun N ↦ ?_) hexp_zero
  calc
    (∏ j ∈ Finset.range N, ((θ + (j + 1 : ℝ) * α) / (1 + θ + (j : ℝ) * α)))
      = ∏ j ∈ Finset.range N, (1 - x j) := Finset.prod_congr rfl fun j _ ↦ hratio j
    _ ≤ ∏ j ∈ Finset.range N, Real.exp (- x j) :=
        Finset.prod_le_prod₀
          (fun j _ ↦ hratio j ▸ div_nonneg (gem_second_shape_pos hα0 hθ j).le
            (gem_total_shape_pos hα0 hα1 hθ j).le)
          (fun j _ ↦ by linarith [Real.add_one_le_exp (- x j)])
    _ = Real.exp (- ∑ j ∈ Finset.range N, x j) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- Almost surely under `gemMeasure α θ` ($0 \le \alpha < 1$, $-\alpha < \theta$), the residual
stick length $\prod_{j < N} (1 - v_j)$ converges to $0$ as $N \to \infty$. -/
theorem ae_tendsto_prod_one_sub_gemMeasure {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ∀ᵐ v ∂gemMeasure α θ, Tendsto (fun N ↦ ∏ j ∈ Finset.range N, (1 - v j)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (gemMeasure α θ) := isProbabilityMeasure_gemMeasure hα0 hα1 hθ
  let R : ℕ → (ℕ → ℝ) → ℝ := fun N v ↦ ∏ j ∈ Finset.range N, (1 - v j)
  let Rlim : (ℕ → ℝ) → ℝ := fun v ↦ ⨅ N : ℕ, R N v
  have hR_meas : ∀ N, AEStronglyMeasurable (R N) (gemMeasure α θ) := fun N ↦
    (Finset.measurable_prod (Finset.range N) fun j _ ↦
      measurable_const.sub (measurable_pi_apply j)).aestronglyMeasurable
  have h_anti : ∀ᵐ v ∂gemMeasure α θ,
      Antitone (fun N ↦ R N v) ∧ ∀ N, R N v ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_forall_mem_Ioo_gemMeasure hα0 hα1 hθ] with v hv
    have h01 : ∀ N, R N v ∈ Set.Icc (0 : ℝ) 1 := fun N ↦
      ⟨Finset.prod_nonneg fun j _ ↦ (sub_pos.mpr (hv j).2).le,
        Finset.prod_le_one₀ (fun j _ ↦ (sub_pos.mpr (hv j).2).le)
          fun j _ ↦ (sub_lt_self 1 (hv j).1).le⟩
    refine ⟨antitone_nat_of_succ_le fun N ↦ ?_, h01⟩
    change (∏ j ∈ Finset.range (N + 1), (1 - v j)) ≤ R N v
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (h01 N).1 (sub_lt_self 1 (hv N).1).le
  have h_tendsto : ∀ᵐ v ∂gemMeasure α θ, Tendsto (fun N ↦ R N v) atTop (𝓝 (Rlim v)) :=
    h_anti.mono fun _ ⟨hanti, h01⟩ ↦
      tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.mpr fun N ↦ (h01 N).1⟩
  have h_dom : Tendsto (fun N ↦ ∫ v, R N v ∂gemMeasure α θ) atTop
      (𝓝 (∫ v, Rlim v ∂gemMeasure α θ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hR_meas (integrable_const 1)
      (fun N ↦ h_anti.mono fun _ ⟨_, h01⟩ ↦ (Real.norm_of_nonneg (h01 N).1).trans_le (h01 N).2)
      h_tendsto
  have h_zero : Tendsto (fun N ↦ ∫ v, R N v ∂gemMeasure α θ) atTop (𝓝 0) := by
    simp_rw [R, integral_prod_one_sub_gemMeasure hα0 hα1 hθ]
    exact tendsto_prod_gemStickRemainder_zero hα0 hα1 hθ
  have hRlim_int : Integrable Rlim (gemMeasure α θ) :=
    Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hR_meas h_tendsto) 1 <|
      h_anti.mono fun _ ⟨_, h01⟩ ↦ by
        rw [Real.norm_of_nonneg (le_ciInf fun N ↦ (h01 N).1)]
        exact ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr fun N ↦ (h01 N).1⟩ 0 (h01 0).2
  have hRlim_ae : Rlim =ᵐ[gemMeasure α θ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (h_anti.mono fun _ ⟨_, h01⟩ ↦ le_ciInf fun N ↦ (h01 N).1) hRlim_int).mp
      (tendsto_nhds_unique h_dom h_zero)
  filter_upwards [h_tendsto, hRlim_ae] with v hv h0
  have h0' : Rlim v = 0 := h0
  rwa [h0'] at hv

/-- Almost surely under `gemMeasure α θ` ($0 \le \alpha < 1$, $-\alpha < \theta$), the
stick-breaking weights `gemWeights v` sum to $1$. -/
theorem ae_hasSum_gemWeights {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ∀ᵐ v ∂gemMeasure α θ, HasSum (gemWeights v) 1 := by
  filter_upwards [ae_forall_mem_Ioo_gemMeasure hα0 hα1 hθ,
    ae_tendsto_prod_one_sub_gemMeasure hα0 hα1 hθ] with v hv hrem
  have hnn : ∀ n, 0 ≤ gemWeights v n := fun n ↦ by
    rw [gemWeights_def]
    exact mul_nonneg (hv n).1.le (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hv j).2.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn 1]
  simp_rw [sum_gemWeights_range]
  simpa using tendsto_const_nhds.sub hrem

/-- For $0 \le \alpha < 1$ and $-\alpha < \theta$, `(gemMeasure α θ, gemWeights)` is a strictly
positive infinite-support random discrete distribution (`IsInfiniteDiscreteDist`). -/
theorem gem_isInfiniteDiscreteDist {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    IsInfiniteDiscreteDist (gemMeasure α θ) gemWeights := by
  rw [isInfiniteDiscreteDist_def, isRandomDiscreteDist_def]
  refine ⟨⟨isProbabilityMeasure_gemMeasure hα0 hα1 hθ, measurable_gemWeights, ?_⟩,
    ae_pos_gemWeights hα0 hα1 hθ⟩
  filter_upwards [ae_pos_gemWeights hα0 hα1 hθ, ae_hasSum_gemWeights hα0 hα1 hθ] with v hpos hsum
  exact ⟨fun j ↦ (hpos j).le, hsum⟩

/-- For $0 \le \alpha < 1$ and $-\alpha < \theta$, `(gemMeasure α θ, gemWeights)` is a random
discrete distribution (`IsRandomDiscreteDist`). -/
theorem gem_isRandomDiscreteDist {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    IsRandomDiscreteDist (gemMeasure α θ) gemWeights :=
  (gem_isInfiniteDiscreteDist hα0 hα1 hθ).isRandomDiscreteDist

/-! ### 2. Shift property, Pitman–Yor Kingman EPPF, and Beta structural distribution -/

/-- **Shift decomposition of `gemMeasure`**: under `gemMeasure α θ` ($0 \le \alpha < 1$,
$-\alpha < \theta$), the initial stick proportion $v_0$ and the shifted sequence
$(v_{k+1})_{k \ge 0}$ are independent with laws $\mathrm{Beta}(1 - \alpha, \theta + \alpha)$ and
`gemMeasure α (θ + α)`. -/
theorem gemMeasure_map_zero_shift {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    (gemMeasure α θ).map (fun v : ℕ → ℝ ↦ (v 0, fun k ↦ v (k + 1))) =
      (betaMeasure (1 - α) (θ + α)).prod (gemMeasure α (θ + α)) := by
  let _ : ∀ m, IsProbabilityMeasure (gemStickLaw α θ m) :=
    fun m ↦ isProbabilityMeasure_gemStickLaw hα0 hα1 hθ m
  have hdisj : Disjoint (Set.range fun _ : Unit ↦ (0 : ℕ)) (Set.range fun k : ℕ ↦ k + 1) := by
    refine Set.disjoint_left.mpr ?_; rintro _ ⟨_, rfl⟩ ⟨k, hk⟩; exact Nat.succ_ne_zero k hk
  have hpair_comp := infinitePi_map_pair_comp (gemStickLaw α θ)
    (e := fun _ : Unit ↦ (0 : ℕ)) (g := fun k : ℕ ↦ k + 1)
    (fun _ _ h ↦ Nat.succ.inj h) hdisj
  let pairMap : (ℕ → ℝ) → (Unit → ℝ) × (ℕ → ℝ) := fun v ↦ (fun _ ↦ v 0, fun k ↦ v (k + 1))
  let evalFst : (Unit → ℝ) × (ℕ → ℝ) → ℝ × (ℕ → ℝ) := Prod.map (fun u : Unit → ℝ ↦ u ()) id
  have hpair_meas : Measurable pairMap :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply 0).prodMk
      (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))
  have heval_meas : Measurable evalFst := (measurable_pi_apply ()).prodMap measurable_id
  have hlaw0 : gemStickLaw α θ 0 = betaMeasure (1 - α) (θ + α) := by
    rw [gemStickLaw_def]; congr 1; simp
  have hlaw_shift : (fun k ↦ gemStickLaw α θ (k + 1)) = gemStickLaw α (θ + α) := by
    ext k : 1; rw [gemStickLaw_def, gemStickLaw_def]; congr 1; push_cast; ring
  have hfst :
      ((Measure.infinitePi (gemStickLaw α θ)).map fun v : ℕ → ℝ ↦ fun _ : Unit ↦ v 0).map
          (fun u : Unit → ℝ ↦ u ()) =
        betaMeasure (1 - α) (θ + α) :=
    (Measure.map_map (measurable_pi_apply ())
      (Measurable.of_eval fun _ : Unit ↦ measurable_pi_apply (0 : ℕ))).trans
      ((Measure.infinitePi_map_eval (gemStickLaw α θ) 0).trans hlaw0)
  rw [gemMeasure_def, gemMeasure_def]
  change (Measure.infinitePi (gemStickLaw α θ)).map (evalFst ∘ pairMap) = _
  rw [← Measure.map_map heval_meas hpair_meas, hpair_comp,
    ← Measure.map_prod_map _ _ (measurable_pi_apply ()) measurable_id, Measure.map_id,
    hfst, hlaw_shift]

private lemma integral_zero_mul_shift_gemMeasure {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) {φ : ℝ → ℝ} {ψ : (ℕ → ℝ) → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫ v, φ (v 0) * ψ (fun k ↦ v (k + 1)) ∂gemMeasure α θ =
      (∫ x, φ x ∂betaMeasure (1 - α) (θ + α)) * (∫ w, ψ w ∂gemMeasure α (θ + α)) := by
  let _ : ∀ m, IsProbabilityMeasure (gemStickLaw α θ m) :=
    fun m ↦ isProbabilityMeasure_gemStickLaw hα0 hα1 hθ m
  have hdisj : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) := by
    rw [Set.disjoint_singleton_left]; rintro ⟨k, hk⟩; exact Nat.succ_ne_zero k hk
  let X : (ℕ → ℝ) → ℝ := fun v ↦ v 0
  let Y : (ℕ → ℝ) → (ℕ → ℝ) := fun v k ↦ v (k + 1)
  have hXY : X ⟂ᵢ[gemMeasure α θ] Y := by
    rw [gemMeasure_def]
    exact (indepFun_domRestrict_infinitePi (gemStickLaw α θ) hdisj).comp
      (measurable_pi_apply ⟨0, rfl⟩)
      (Measurable.of_eval fun k ↦ measurable_pi_apply ⟨k + 1, k, rfl⟩)
  have hX_meas : Measurable X := measurable_pi_apply 0
  have hY_meas : Measurable Y := Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
  have hmapX : (gemMeasure α θ).map X = betaMeasure (1 - α) (θ + α) := by
    rw [gemMeasure_def, Measure.infinitePi_map_eval, gemStickLaw_def]; congr 2; simp
  have hmapY : (gemMeasure α θ).map Y = gemMeasure α (θ + α) := by
    have hshift := congrArg (Measure.map Prod.snd) (gemMeasure_map_zero_shift hα0 hα1 hθ)
    let _ := isProbabilityMeasureBeta (sub_pos.mpr hα1) (by linarith : 0 < θ + α)
    let _ := isProbabilityMeasure_gemMeasure hα0 hα1 (by linarith : -α < θ + α)
    rw [Measure.map_map measurable_snd (hX_meas.prodMk hY_meas), ← Measure.snd,
      Measure.snd_prod] at hshift
    exact hshift
  calc
    ∫ v, φ (v 0) * ψ (fun k ↦ v (k + 1)) ∂gemMeasure α θ
      = (∫ v, φ (X v) ∂gemMeasure α θ) * (∫ v, ψ (Y v) ∂gemMeasure α θ) :=
        hXY.integral_fun_comp_mul_comp hX_meas.aemeasurable hY_meas.aemeasurable
          hφ.aestronglyMeasurable hψ.aestronglyMeasurable
    _ = (∫ x, φ x ∂(gemMeasure α θ).map X) * (∫ w, ψ w ∂(gemMeasure α θ).map Y) := by
        rw [integral_map hX_meas.aemeasurable hφ.aestronglyMeasurable,
          integral_map hY_meas.aemeasurable hψ.aestronglyMeasurable]
    _ = (∫ x, φ x ∂betaMeasure (1 - α) (θ + α)) * (∫ w, ψ w ∂gemMeasure α (θ + α)) := by
        rw [hmapX, hmapY]

private lemma gamma_add_natCast_eq_ascPochhammer {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + (m : ℝ)) = (ascPochhammer ℝ m).eval x * Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hxm : 0 < x + (m : ℝ) := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg m)
    have hadd : x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one hxm.ne', ih, ascPochhammer_succ_eval]; ring

private lemma integral_pow_mul_one_sub_pow_betaMeasure_eq_ascPochhammer
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r s : ℕ) :
    ∫ q, q ^ r * (1 - q) ^ s ∂betaMeasure a b =
      (ascPochhammer ℝ r).eval a * (ascPochhammer ℝ s).eval b /
        (ascPochhammer ℝ (r + s)).eval (a + b) := by
  have heq : (fun q : ℝ ↦ q ^ r * (1 - q) ^ s) = fun q ↦ q ^ (r : ℝ) * (1 - q) ^ (s : ℝ) := by
    ext q; rw [Real.rpow_natCast, Real.rpow_natCast]
  have har : 0 < a + (r : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg r)
  have hbs : 0 < b + (s : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg s)
  have hab : 0 < a + b := add_pos ha hb
  rw [heq, integral_rpow_mul_one_sub_rpow_betaMeasure ha hb har hbs, beta, beta]
  have hsum : a + (r : ℝ) + (b + (s : ℝ)) = (a + b) + ((r + s : ℕ) : ℝ) := by push_cast; ring
  rw [hsum, gamma_add_natCast_eq_ascPochhammer ha r, gamma_add_natCast_eq_ascPochhammer hb s,
    gamma_add_natCast_eq_ascPochhammer hab (r + s)]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
    (Real.Gamma_pos_of_pos hab).ne', (ascPochhammer_pos (r + s) (a + b) hab).ne']

private lemma integral_one_sub_pow_betaMeasure_eq_ascPochhammer
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∫ q, (1 - q) ^ n ∂betaMeasure a b =
      (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval (a + b) := by
  simpa using integral_pow_mul_one_sub_pow_betaMeasure_eq_ascPochhammer ha hb 0 n

private lemma integral_pow_betaMeasure_eq_ascPochhammer
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∫ q, q ^ n ∂betaMeasure a b =
      (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (a + b) := by
  simpa using integral_pow_mul_one_sub_pow_betaMeasure_eq_ascPochhammer ha hb n 0

private lemma ascPochhammer_succ_first (x : ℝ) (m : ℕ) :
    (ascPochhammer ℝ (m + 1)).eval x = x * (ascPochhammer ℝ m).eval (x + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval (m + 1) x, ih, ascPochhammer_succ_eval m (x + 1)]; push_cast; ring

private lemma ascStepFactorial_cons_left (x α : ℝ) (k : ℕ) :
    x * ascStepFactorial (x + α) α k = ascStepFactorial x α (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascStepFactorial_succ (x + α) α k, ← mul_assoc, ih, ascStepFactorial_succ x α (k + 1)]
    push_cast; ring

private lemma kingmanEPPF_nonneg_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P)
    {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j) :
    0 ≤ kingmanEPPF μ P m ∧ kingmanEPPF μ P m ≤ 1 := by
  let _ := hP.isProbabilityMeasure
  have hint_f : ∀ f : Fin k ↪ ℕ, Integrable (fun ω ↦ ∏ j : Fin k, P ω (f j) ^ m j) μ := fun f ↦ by
    refine Integrable.of_bound
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (((measurable_pi_apply (f j)).comp hP.measurable).pow_const (m j))).aestronglyMeasurable
      1 ?_
    filter_upwards [hP.ae_nonneg, hP.ae_le_one] with ω h0 hp1
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _)]
    exact Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (h0 _) _) fun j _ ↦ pow_le_one₀ (h0 _) (hp1 _)
  rw [kingmanEPPF_def]
  refine ⟨tsum_nonneg fun f ↦ integral_nonneg_of_ae (hP.ae_nonneg.mono fun ω h0 ↦
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (h0 _) _),
    (hP.summable_kingmanEPPF hm).tsum_le_of_sum_le fun u ↦ ?_⟩
  rw [← integral_finsetSum u fun f _ ↦ hint_f f]
  have hle : (∫ ω, ∑ f ∈ u, ∏ j : Fin k, P ω (f j) ^ m j ∂μ) ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
    refine integral_mono_ae (integrable_finsetSum u fun f _ ↦ hint_f f) (integrable_const 1) ?_
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum, hP.ae_le_one] with ω h0 h1 hp1
    let u' : Finset (Fin k → ℕ) := u.map ⟨DFunLike.coe, DFunLike.coe_injective⟩
    calc
      (∑ f ∈ u, ∏ j : Fin k, P ω (f j) ^ m j)
        ≤ ∑ f ∈ u, ∏ j : Fin k, P ω (f j) := by
          refine Finset.sum_le_sum fun f _ ↦
            Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (h0 _) _) fun j _ ↦ ?_
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (hm j)
          rw [hq, pow_succ']
          exact mul_le_of_le_one_right (h0 _) (pow_le_one₀ (h0 _) (hp1 _))
      _ = ∑ g ∈ u', ∏ j : Fin k, P ω (g j) :=
          (Finset.sum_map u ⟨DFunLike.coe, DFunLike.coe_injective⟩
            (fun g : Fin k → ℕ ↦ ∏ j : Fin k, P ω (g j))).symm
      _ ≤ ∑' g : Fin k → ℕ, ∏ j : Fin k, P ω (g j) :=
          Summable.sum_le_tsum u' (fun g _ ↦ sampleProd_nonneg h0 g)
            (hasSum_sampleProd h0 h1 k).summable
      _ = 1 := (hasSum_sampleProd h0 h1 k).tsum_eq
  simpa using hle

private lemma pdGibbsWeight_shift_bounded {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (R : ℕ) :
    0 ≤ pdGibbsWeight α (θ + (R : ℝ) * α) n k ∧
      pdGibbsWeight α (θ + (R : ℝ) * α) n k ≤
        1 / (ascPochhammer ℝ (n - k)).eval (θ + 1 + ((k - 1 : ℕ) : ℝ)) := by
  set θ' : ℝ := θ + (R : ℝ) * α
  have hR0 : 0 ≤ (R : ℝ) * α := mul_nonneg (Nat.cast_nonneg R) hα0
  have hθ' : -α < θ' := by linarith
  refine ⟨(pdGibbsWeight_pos_of_nonneg hα0 hα1 hθ' n k).le, ?_⟩
  rw [pdGibbsWeight_def]
  have hn_split : n - 1 = (k - 1) + (n - k) := by omega
  have hpoch_mul :
      (ascPochhammer ℝ (n - 1)).eval (θ' + 1) =
        (ascPochhammer ℝ (k - 1)).eval (θ' + 1) *
          (ascPochhammer ℝ (n - k)).eval (θ' + 1 + ((k - 1 : ℕ) : ℝ)) := by
    rw [hn_split, ← ascPochhammer_mul ℝ (k - 1) (n - k)]
    simp [Polynomial.eval_mul, Polynomial.eval_comp]
  have hstep_le : ascStepFactorial (θ' + α) α (k - 1) ≤
      (ascPochhammer ℝ (k - 1)).eval (θ' + 1) := by
    rw [← ascStepFactorial_one_right (θ' + 1) (k - 1), ascStepFactorial_def, ascStepFactorial_def]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hα0]
    · linarith [mul_le_mul_of_nonneg_left hα1.le (Nat.cast_nonneg (α := ℝ) i)]
  have hmono_poch : ∀ (m : ℕ) {x y : ℝ}, 0 < x → x ≤ y →
      (ascPochhammer ℝ m).eval x ≤ (ascPochhammer ℝ m).eval y := by
    intro m; induction m with
    | zero => intros; simp
    | succ m ih =>
      intro x y hx hxy
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      exact mul_le_mul (ih hx hxy) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (ascPochhammer_pos m y (lt_of_lt_of_le hx hxy)).le
  have hx_pos : 0 < θ + 1 + ((k - 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
  have htail_le : (ascPochhammer ℝ (n - k)).eval (θ + 1 + ((k - 1 : ℕ) : ℝ)) ≤
      (ascPochhammer ℝ (n - k)).eval (θ' + 1 + ((k - 1 : ℕ) : ℝ)) :=
    hmono_poch (n - k) hx_pos (by linarith)
  have hden1_pos : 0 < (ascPochhammer ℝ (k - 1)).eval (θ' + 1) :=
    ascPochhammer_pos (k - 1) (θ' + 1) (by linarith)
  have hden2_pos : 0 < (ascPochhammer ℝ (n - k)).eval (θ + 1 + ((k - 1 : ℕ) : ℝ)) :=
    ascPochhammer_pos (n - k) _ hx_pos
  rw [hpoch_mul, div_mul_eq_div_div]
  calc
    (ascStepFactorial (θ' + α) α (k - 1) / (ascPochhammer ℝ (k - 1)).eval (θ' + 1)) /
        (ascPochhammer ℝ (n - k)).eval (θ' + 1 + ((k - 1 : ℕ) : ℝ))
      ≤ 1 / (ascPochhammer ℝ (n - k)).eval (θ' + 1 + ((k - 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right ((div_le_one hden1_pos).mpr hstep_le)
          (lt_of_lt_of_le hden2_pos htail_le).le
    _ ≤ 1 / (ascPochhammer ℝ (n - k)).eval (θ + 1 + ((k - 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le hden2_pos htail_le

private lemma eq_of_shift_contraction {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {K F A : ℝ → ℝ}
    (hK_eq : ∀ θ, -α < θ →
      K θ = A θ + (∫ x, (1 - x) ^ n ∂betaMeasure (1 - α) (θ + α)) * K (θ + α))
    (hF_eq : ∀ θ, -α < θ →
      F θ = A θ + (∫ x, (1 - x) ^ n ∂betaMeasure (1 - α) (θ + α)) * F (θ + α))
    (hbound : ∀ θ, -α < θ →
      ∃ M ≥ 0, ∀ R : ℕ, |K (θ + (R : ℝ) * α) - F (θ + (R : ℝ) * α)| ≤ M) :
    ∀ θ, -α < θ → K θ = F θ := by
  intro θ hθ
  obtain ⟨M, _hM0, hM⟩ := hbound θ hθ
  have hiter : ∀ R : ℕ,
      K θ - F θ =
        (∏ u ∈ Finset.range R, ∫ x, (1 - x) ^ n ∂gemStickLaw α θ u) *
          (K (θ + (R : ℝ) * α) - F (θ + (R : ℝ) * α)) := by
    intro R; induction R with
    | zero => simp
    | succ R ih =>
      have hθR : -α < θ + (R : ℝ) * α := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hα0]
      have hstep : K (θ + (R : ℝ) * α) - F (θ + (R : ℝ) * α) =
          (∫ x, (1 - x) ^ n ∂betaMeasure (1 - α) (θ + (R : ℝ) * α + α)) *
            (K (θ + (R : ℝ) * α + α) - F (θ + (R : ℝ) * α + α)) := by
        rw [hK_eq _ hθR, hF_eq _ hθR]; ring
      have hlaw_u : betaMeasure (1 - α) (θ + (R : ℝ) * α + α) = gemStickLaw α θ R := by
        rw [gemStickLaw_def]; congr 1; ring
      have hshift_R : θ + (R : ℝ) * α + α = θ + ((R + 1 : ℕ) : ℝ) * α := by push_cast; ring
      rw [ih, hstep, hlaw_u, hshift_R, Finset.prod_range_succ, mul_assoc]
  have hle_rem : ∀ u : ℕ,
      0 ≤ ∫ x, (1 - x) ^ n ∂gemStickLaw α θ u ∧
        (∫ x, (1 - x) ^ n ∂gemStickLaw α θ u) ≤ ∫ x, (1 - x) ∂gemStickLaw α θ u := by
    intro u
    let _ := isProbabilityMeasure_gemStickLaw hα0 hα1 hθ u
    have hae : ∀ᵐ x ∂gemStickLaw α θ u, x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [gemStickLaw_def]; exact ae_mem_Ioo_betaMeasure _ _
    have hint1 : Integrable (fun x : ℝ ↦ (1 - x) ^ n) (gemStickLaw α θ u) := by
      refine Integrable.of_bound
        ((measurable_const.sub measurable_id).pow_const n).aestronglyMeasurable 1
        (hae.mono fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (sub_pos.mpr hx.2).le n)]
      exact pow_le_one₀ (sub_pos.mpr hx.2).le (sub_lt_self 1 hx.1).le
    have hint2 : Integrable (fun x : ℝ ↦ 1 - x) (gemStickLaw α θ u) := by
      refine Integrable.of_bound (measurable_const.sub measurable_id).aestronglyMeasurable 1
        (hae.mono fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (sub_pos.mpr hx.2).le]; exact (sub_lt_self 1 hx.1).le
    refine ⟨integral_nonneg_of_ae (hae.mono fun x hx ↦ pow_nonneg (sub_pos.mpr hx.2).le n),
      integral_mono_ae hint1 hint2 (hae.mono fun x hx ↦ ?_)⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    dsimp only
    rw [pow_succ']
    exact mul_le_of_le_one_right (sub_pos.mpr hx.2).le
      (pow_le_one₀ (sub_pos.mpr hx.2).le (sub_lt_self 1 hx.1).le)
  have habs_le : ∀ R : ℕ,
      |K θ - F θ| ≤
        M * ∏ u ∈ Finset.range R, ((θ + (u + 1 : ℝ) * α) / (1 + θ + (u : ℝ) * α)) := by
    intro R
    rw [hiter R, abs_mul]
    have hprod_nn : 0 ≤ ∏ u ∈ Finset.range R, ∫ x, (1 - x) ^ n ∂gemStickLaw α θ u :=
      Finset.prod_nonneg fun u _ ↦ (hle_rem u).1
    rw [abs_of_nonneg hprod_nn, mul_comm]
    refine mul_le_mul (hM R) ?_ hprod_nn (le_trans (abs_nonneg _) (hM 0))
    calc
      (∏ u ∈ Finset.range R, ∫ x, (1 - x) ^ n ∂gemStickLaw α θ u)
        ≤ ∏ u ∈ Finset.range R, ∫ x, (1 - x) ∂gemStickLaw α θ u :=
          Finset.prod_le_prod₀ (fun u _ ↦ (hle_rem u).1) (fun u _ ↦ (hle_rem u).2)
      _ = ∏ u ∈ Finset.range R, ((θ + (u + 1 : ℝ) * α) / (1 + θ + (u : ℝ) * α)) :=
          Finset.prod_congr rfl fun u _ ↦ integral_one_sub_gemStickLaw hα0 hα1 hθ u
  have htend_rhs : Tendsto
      (fun R ↦ M * ∏ u ∈ Finset.range R, ((θ + (u + 1 : ℝ) * α) / (1 + θ + (u : ℝ) * α)))
      atTop (𝓝 0) := by
    simpa using (tendsto_prod_gemStickRemainder_zero hα0 hα1 hθ).const_mul M
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend_rhs (Eventually.of_forall habs_le)))

private def shiftEmbEquiv (r : ℕ) :
    (Fin (r + 1) ↪ ℕ) ≃ {f : Fin (r + 1) ↪ ℕ // ∀ j, f j ≠ 0} where
  toFun f' := ⟨⟨fun j ↦ f' j + 1, fun _ _ h ↦ f'.injective (Nat.succ.inj h)⟩,
    fun _ ↦ Nat.succ_ne_zero _⟩
  invFun f := ⟨fun j ↦ f.1 j - 1, fun i j h ↦ f.1.injective (by
    dsimp only at h; have hi := f.2 i; have hj := f.2 j; omega)⟩
  left_inv f' := by ext j; change (f' j + 1) - 1 = f' j; omega
  right_inv f := by ext j; change (f.1 j - 1) + 1 = f.1 j; have := f.2 j; omega

private def consZeroEmbEquiv (r : ℕ) :
    (Fin r ↪ ℕ) ≃ {f : Fin (r + 1) ↪ ℕ // f 0 = 0} where
  toFun f' :=
    ⟨⟨Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ f' i + 1), by
        intro a b
        refine Fin.cases ?_ ?_ a <;> [refine Fin.cases ?_ ?_ b; (intro i; refine Fin.cases ?_ ?_ b)]
        · intro _; rfl
        · intro j hj; simp only [Fin.cons_zero, Fin.cons_succ] at hj; omega
        · intro hi; simp only [Fin.cons_zero, Fin.cons_succ] at hi; omega
        · intro j hij; simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (f'.injective (Nat.succ.inj hij))⟩, rfl⟩
  invFun f :=
    ⟨fun i ↦ f.1 i.succ - 1, fun i j hij ↦ by
      dsimp only at hij
      have hi : f.1 i.succ ≠ 0 := fun h ↦ Fin.succ_ne_zero i (f.1.injective (h.trans f.2.symm))
      have hj : f.1 j.succ ≠ 0 := fun h ↦ Fin.succ_ne_zero j (f.1.injective (h.trans f.2.symm))
      exact Fin.succ_injective _ (f.1.injective (by omega))⟩
  left_inv f' := by
    ext i
    change Fin.cons (α := fun _ ↦ ℕ) 0 (fun k ↦ f' k + 1) i.succ - 1 = f' i
    simp
  right_inv f := by
    ext j; refine Fin.cases f.2.symm (fun i ↦ ?_) j
    have hi : f.1 i.succ ≠ 0 := fun h ↦ Fin.succ_ne_zero i (f.1.injective (h.trans f.2.symm))
    change (f.1 i.succ - 1) + 1 = f.1 i.succ; omega

private lemma tsum_emb_split_zero {r : ℕ} {H : (Fin (r + 1) ↪ ℕ) → ℝ}
    (hnn : ∀ f, 0 ≤ H f) (hsum : Summable H) :
    (∑' f : Fin (r + 1) ↪ ℕ, H f) =
      (∑' f : {f : Fin (r + 1) ↪ ℕ // ∀ j, f j ≠ 0}, H f.1) +
        ∑ j₀ : Fin (r + 1), ∑' f : {f : Fin (r + 1) ↪ ℕ // f j₀ = 0}, H f.1 := by
  classical
  have hpoint : ∀ f : Fin (r + 1) ↪ ℕ,
      H f = (if ∀ j, f j ≠ 0 then H f else 0) +
        ∑ j₀ : Fin (r + 1), (if f j₀ = 0 then H f else 0) := by
    intro f
    by_cases hall : ∀ j, f j ≠ 0
    · rw [ite_eq_left hall, Finset.sum_eq_zero fun j₀ _ ↦ ite_eq_right (hall j₀), add_zero]
    · rw [ite_eq_right hall, zero_add]
      push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
      rw [Finset.sum_eq_single j₀]
      · exact (ite_eq_left hj₀).symm
      · exact fun j _ hj ↦ ite_eq_right fun hfj ↦ hj (f.injective (hfj.trans hj₀.symm))
      · exact fun hnot ↦ absurd (Finset.mem_univ j₀) hnot
  have hsum_none : Summable fun f : Fin (r + 1) ↪ ℕ ↦ if ∀ j, f j ≠ 0 then H f else 0 :=
    Summable.of_nonneg_of_le (fun f ↦ by split_ifs <;> [exact hnn f; exact le_rfl])
      (fun f ↦ by split_ifs <;> [exact le_rfl; exact hnn f]) hsum
  have hsum_at : ∀ j₀ : Fin (r + 1),
      Summable fun f : Fin (r + 1) ↪ ℕ ↦ if f j₀ = 0 then H f else 0 :=
    fun j₀ ↦ Summable.of_nonneg_of_le (fun f ↦ by split_ifs <;> [exact hnn f; exact le_rfl])
      (fun f ↦ by split_ifs <;> [exact le_rfl; exact hnn f]) hsum
  conv_lhs => rw [funext hpoint]
  rw [Summable.tsum_add hsum_none (summable_sum fun j₀ _ ↦ hsum_at j₀),
    Summable.tsum_finsetSum (fun j₀ _ ↦ hsum_at j₀)]
  congr 1
  · symm
    refine (tsum_subtype {f : Fin (r + 1) ↪ ℕ | ∀ j, f j ≠ 0} H).trans ?_
    congr 1 with f
    by_cases hf : ∀ j, f j ≠ 0
    · rw [Set.indicator_of_mem (show f ∈ {g | ∀ j, g j ≠ 0} from hf), ite_eq_left hf]
    · rw [Set.indicator_of_notMem (show f ∉ {g | ∀ j, g j ≠ 0} from hf), ite_eq_right hf]
  · refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    symm
    refine (tsum_subtype {f : Fin (r + 1) ↪ ℕ | f j₀ = 0} H).trans ?_
    congr 1 with f
    by_cases hf : f j₀ = 0
    · rw [Set.indicator_of_mem (show f ∈ {g | g j₀ = 0} from hf), ite_eq_left hf]
    · rw [Set.indicator_of_notMem (show f ∉ {g | g j₀ = 0} from hf), ite_eq_right hf]

private lemma tsum_none_eq_shift_kingmanEPPF {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    {r : ℕ} (m : Fin (r + 1) → ℕ) :
    (∑' f : {f : Fin (r + 1) ↪ ℕ // ∀ j, f j ≠ 0},
        ∫ v, (∏ j : Fin (r + 1), gemWeights v (f.1 j) ^ m j) ∂gemMeasure α θ) =
      (∫ x, (1 - x) ^ (∑ j : Fin (r + 1), m j) ∂betaMeasure (1 - α) (θ + α)) *
        kingmanEPPF (gemMeasure α (θ + α)) gemWeights m := by
  rw [← (shiftEmbEquiv r).tsum_eq]
  have hterm : ∀ f' : Fin (r + 1) ↪ ℕ,
      (∫ v, (∏ j : Fin (r + 1), gemWeights v ((shiftEmbEquiv r f').1 j) ^ m j) ∂gemMeasure α θ) =
        (∫ x, (1 - x) ^ (∑ j : Fin (r + 1), m j) ∂betaMeasure (1 - α) (θ + α)) *
          ∫ w, (∏ j : Fin (r + 1), gemWeights w (f' j) ^ m j) ∂gemMeasure α (θ + α) := by
    intro f'
    have hpt : ∀ v : ℕ → ℝ,
        (∏ j : Fin (r + 1), gemWeights v ((shiftEmbEquiv r f').1 j) ^ m j) =
          (1 - v 0) ^ (∑ j : Fin (r + 1), m j) *
            ∏ j : Fin (r + 1), gemWeights (fun k ↦ v (k + 1)) (f' j) ^ m j := by
      intro v
      have hsucc : ∀ j : Fin (r + 1), gemWeights v ((shiftEmbEquiv r f').1 j) ^ m j =
          (1 - v 0) ^ m j * gemWeights (fun k ↦ v (k + 1)) (f' j) ^ m j := fun j ↦ by
        change gemWeights v (f' j + 1) ^ m j = _; rw [gemWeights_succ, mul_pow]
      simp_rw [hsucc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp_rw [hpt]
    exact integral_zero_mul_shift_gemMeasure hα0 hα1 hθ
      ((measurable_const.sub measurable_id).pow_const _)
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_gemWeights_apply (f' j)).pow_const (m j))
  simp_rw [hterm, tsum_mul_left, kingmanEPPF_def]

private lemma tsum_zero_at_eq_cons_kingmanEPPF {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    {r : ℕ} (m : Fin (r + 1) → ℕ) (j₀ : Fin (r + 1)) :
    (∑' f : {f : Fin (r + 1) ↪ ℕ // f j₀ = 0},
        ∫ v, (∏ j : Fin (r + 1), gemWeights v (f.1 j) ^ m j) ∂gemMeasure α θ) =
      (∫ x, x ^ (m j₀) * (1 - x) ^ ((∑ j : Fin (r + 1), m j) - m j₀)
          ∂betaMeasure (1 - α) (θ + α)) *
        kingmanEPPF (gemMeasure α (θ + α)) gemWeights
          (fun i : Fin r ↦ m (Equiv.swap 0 j₀ i.succ)) := by
  classical
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 j₀
  let swapZeroEquiv : {f : Fin (r + 1) ↪ ℕ // f 0 = 0} ≃
      {f : Fin (r + 1) ↪ ℕ // f j₀ = 0} :=
    { toFun := fun f ↦ ⟨σ.toEmbedding.trans f.1, by
        change f.1 (σ j₀) = 0; rw [Equiv.swap_apply_right, f.2]⟩
      invFun := fun g ↦ ⟨σ.toEmbedding.trans g.1, by
        change g.1 (σ 0) = 0; rw [Equiv.swap_apply_left, g.2]⟩
      left_inv := fun f ↦ by ext j; change f.1 (σ (σ j)) = f.1 j; simp [σ]
      right_inv := fun g ↦ by ext j; change g.1 (σ (σ j)) = g.1 j; simp [σ] }
  rw [← swapZeroEquiv.tsum_eq, ← (consZeroEmbEquiv r).tsum_eq]
  have hsum_tail : (∑ i : Fin r, m (σ i.succ)) = (∑ j : Fin (r + 1), m j) - m j₀ := by
    have htot : ∑ j : Fin (r + 1), m (σ j) = ∑ j : Fin (r + 1), m j := Equiv.sum_comp σ m
    rw [Fin.sum_univ_succ, Equiv.swap_apply_left] at htot; omega
  have hterm : ∀ f' : Fin r ↪ ℕ,
      (∫ v, (∏ j : Fin (r + 1),
          gemWeights v ((swapZeroEquiv (consZeroEmbEquiv r f')).1 j) ^ m j) ∂gemMeasure α θ) =
        (∫ x, x ^ (m j₀) * (1 - x) ^ ((∑ j : Fin (r + 1), m j) - m j₀)
            ∂betaMeasure (1 - α) (θ + α)) *
          ∫ w, (∏ i : Fin r, gemWeights w (f' i) ^ m (σ i.succ)) ∂gemMeasure α (θ + α) := by
    intro f'
    have hpt : ∀ v : ℕ → ℝ,
        (∏ j : Fin (r + 1),
            gemWeights v ((swapZeroEquiv (consZeroEmbEquiv r f')).1 j) ^ m j) =
          (v 0 ^ (m j₀) * (1 - v 0) ^ ((∑ j : Fin (r + 1), m j) - m j₀)) *
            ∏ i : Fin r, gemWeights (fun k ↦ v (k + 1)) (f' i) ^ m (σ i.succ) := by
      intro v
      let g0 := (consZeroEmbEquiv r f').1
      have hperm : (∏ j : Fin (r + 1), gemWeights v (g0 (σ j)) ^ m j) =
          ∏ j : Fin (r + 1), gemWeights v (g0 j) ^ m (σ j) :=
        Fintype.prod_equiv σ (fun j ↦ gemWeights v (g0 (σ j)) ^ m j)
          (fun j ↦ gemWeights v (g0 j) ^ m (σ j)) fun j ↦ by
            rw [Equiv.swap_apply_self 0 j₀ j]
      change (∏ j : Fin (r + 1), gemWeights v (g0 (σ j)) ^ m j) = _
      rw [hperm, Fin.prod_univ_succ]
      have hg0_zero : gemWeights v (g0 0) ^ m (σ 0) = v 0 ^ m j₀ := by
        have h0 : g0 0 = 0 := rfl
        rw [h0, Equiv.swap_apply_left 0 j₀, gemWeights_zero]
      have hg0_succ : ∀ i : Fin r, gemWeights v (g0 i.succ) ^ m (σ i.succ) =
          (1 - v 0) ^ m (σ i.succ) * gemWeights (fun k ↦ v (k + 1)) (f' i) ^ m (σ i.succ) :=
        fun i ↦ by have hi : g0 i.succ = f' i + 1 := rfl; rw [hi, gemWeights_succ, mul_pow]
      simp_rw [hg0_zero, hg0_succ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        hsum_tail, mul_assoc]
    simp_rw [hpt]
    exact integral_zero_mul_shift_gemMeasure hα0 hα1 hθ
      ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_gemWeights_apply (f' i)).pow_const (m (σ i.succ)))
  simp_rw [hterm]
  rw [tsum_mul_left, kingmanEPPF_def]

private lemma pdGibbsWeight_shift_fixedPoint {α : ℝ} (hα1 : α < 1) {n r : ℕ} (hn : 1 ≤ n)
    (P : ℝ) {θ' : ℝ} (hθ' : -α < θ') :
    pdGibbsWeight α θ' n (r + 1) * P =
      (((n : ℝ) - ((r + 1 : ℕ) : ℝ) * α) * ascStepFactorial (θ' + α) α r /
          (ascPochhammer ℝ n).eval (θ' + 1)) * P +
        (∫ x, (1 - x) ^ n ∂betaMeasure (1 - α) (θ' + α)) *
          (pdGibbsWeight α (θ' + α) n (r + 1) * P) := by
  have ha : 0 < 1 - α := sub_pos.mpr hα1
  have hb : 0 < θ' + α := by linarith
  have hab : (1 - α) + (θ' + α) = θ' + 1 := by ring
  rw [integral_one_sub_pow_betaMeasure_eq_ascPochhammer ha hb n, hab,
    pdGibbsWeight_def, pdGibbsWeight_def, Nat.add_sub_cancel]
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.mpr hn
  rw [hq, Nat.add_sub_cancel, ascPochhammer_succ_eval q (θ' + 1),
    ascPochhammer_succ_first (θ' + α) q]
  have hstep_r : (θ' + α) * ascStepFactorial (θ' + α + α) α r =
      ascStepFactorial (θ' + α) α r * (θ' + α + (r : ℝ) * α) := by
    rw [ascStepFactorial_cons_left, ascStepFactorial_succ]
  have hden1 : (ascPochhammer ℝ q).eval (θ' + 1) ≠ 0 :=
    (ascPochhammer_pos q (θ' + 1) (by linarith)).ne'
  have hden2 : θ' + 1 + (q : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hden3 : (ascPochhammer ℝ q).eval (θ' + α + 1) ≠ 0 :=
    (ascPochhammer_pos q (θ' + α + 1) (by linarith)).ne'
  have hsecond :
      ((θ' + α) * (ascPochhammer ℝ q).eval (θ' + α + 1) /
          ((ascPochhammer ℝ q).eval (θ' + 1) * (θ' + 1 + (q : ℝ)))) *
        (ascStepFactorial (θ' + α + α) α r / (ascPochhammer ℝ q).eval (θ' + α + 1) * P) =
      (ascStepFactorial (θ' + α) α r * (θ' + α + (r : ℝ) * α) /
          ((ascPochhammer ℝ q).eval (θ' + 1) * (θ' + 1 + (q : ℝ)))) * P := by
    calc
      ((θ' + α) * (ascPochhammer ℝ q).eval (θ' + α + 1) /
          ((ascPochhammer ℝ q).eval (θ' + 1) * (θ' + 1 + (q : ℝ)))) *
        (ascStepFactorial (θ' + α + α) α r / (ascPochhammer ℝ q).eval (θ' + α + 1) * P)
        = (((θ' + α) * ascStepFactorial (θ' + α + α) α r) /
            ((ascPochhammer ℝ q).eval (θ' + 1) * (θ' + 1 + (q : ℝ)))) * P := by
          field_simp [hden1, hden2, hden3]
      _ = (ascStepFactorial (θ' + α) α r * (θ' + α + (r : ℝ) * α) /
            ((ascPochhammer ℝ q).eval (θ' + 1) * (θ' + 1 + (q : ℝ)))) * P := by rw [hstep_r]
  rw [hsecond]
  field_simp [hden1, hden2]
  push_cast; ring

private lemma kingman_pd_shift_bound {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {r : ℕ}
    {m : Fin (r + 1) → ℕ} (hm : ∀ j, 1 ≤ m j) {θ' : ℝ} (hθ' : -α < θ') :
    ∃ M ≥ 0, ∀ R : ℕ,
      |kingmanEPPF (gemMeasure α (θ' + (R : ℝ) * α)) gemWeights m -
        pdGibbsWeight α (θ' + (R : ℝ) * α) (∑ j, m j) (r + 1) *
          ∏ j : Fin (r + 1), (ascPochhammer ℝ (m j - 1)).eval (1 - α)| ≤ M := by
  have hk_le_n : r + 1 ≤ ∑ j : Fin (r + 1), m j := by
    calc
      r + 1 = ∑ _j : Fin (r + 1), 1 := by simp
      _ ≤ ∑ j : Fin (r + 1), m j := Finset.sum_le_sum fun j _ ↦ hm j
  let P : ℝ := ∏ j : Fin (r + 1), (ascPochhammer ℝ (m j - 1)).eval (1 - α)
  let C := 1 / (ascPochhammer ℝ ((∑ j, m j) - (r + 1))).eval
    (θ' + 1 + ((r + 1 - 1 : ℕ) : ℝ)) * P
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun j _ ↦
    (ascPochhammer_pos (m j - 1) (1 - α) (sub_pos.mpr hα1)).le
  have hC_nn : 0 ≤ C := mul_nonneg
    (one_div_nonneg.mpr (ascPochhammer_pos _ _ (by
      linarith [Nat.cast_nonneg (α := ℝ) (r + 1 - 1)])).le) hP_nn
  refine ⟨1 + C, by linarith, fun R ↦ ?_⟩
  have hθR : -α < θ' + (R : ℝ) * α := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hα0]
  have hK_bd := kingmanEPPF_nonneg_le_one (gem_isRandomDiscreteDist hα0 hα1 hθR) hm
  have hF_bd := pdGibbsWeight_shift_bounded hα0 hα1 hθ' (Nat.succ_pos r) hk_le_n R
  have hF0 : 0 ≤ pdGibbsWeight α (θ' + (R : ℝ) * α) (∑ j, m j) (r + 1) * P :=
    mul_nonneg hF_bd.1 hP_nn
  have hFC : pdGibbsWeight α (θ' + (R : ℝ) * α) (∑ j, m j) (r + 1) * P ≤ C :=
    mul_le_mul_of_nonneg_right hF_bd.2 hP_nn
  rw [abs_le]; exact ⟨by linarith [hK_bd.1], by linarith [hK_bd.2]⟩

/-- **Pitman–Yor exchangeable partition probability function of $\mathrm{GEM}(\alpha, \theta)$**:
for $0 \le \alpha < 1$, $-\alpha < \theta$, $1 \le k$, and block sizes
$m : \mathrm{Fin}\,k \to \mathbb{N}$ with $1 \le m_j$ for all $j$,
`kingmanEPPF (gemMeasure α θ) gemWeights m` equals
$\frac{(\theta + \alpha)_{k - 1 \uparrow \alpha}}{(\theta + 1)_{n - 1}}
  \prod_{j=0}^{k-1} (1 - \alpha)_{m_j - 1}$ where $n = \sum_j m_j$. -/
theorem gem_kingmanEPPF_eq {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j) :
    kingmanEPPF (gemMeasure α θ) gemWeights m =
      pdGibbsWeight α θ (∑ j, m j) k *
        ∏ j : Fin k, (ascPochhammer ℝ (m j - 1)).eval (1 - α) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  clear hk
  induction r generalizing θ with
  | zero =>
    have hn_eq : ∑ j : Fin (0 + 1), m j = m 0 := by rw [Fin.sum_univ_succ]; simp
    have hn : 1 ≤ ∑ j : Fin (0 + 1), m j := hn_eq.symm ▸ hm 0
    let P : ℝ := ∏ j : Fin (0 + 1), (ascPochhammer ℝ (m j - 1)).eval (1 - α)
    have hP_eq : P = (ascPochhammer ℝ (m 0 - 1)).eval (1 - α) := by
      dsimp only [P]; rw [Fin.prod_univ_succ]; simp
    refine eq_of_shift_contraction hα0 hα1 hn
      (K := fun θ' ↦ kingmanEPPF (gemMeasure α θ') gemWeights m)
      (F := fun θ' ↦ pdGibbsWeight α θ' (∑ j, m j) (0 + 1) * P)
      (A := fun θ' ↦ (((∑ j, m j : ℕ) : ℝ) - ((0 + 1 : ℕ) : ℝ) * α) *
        ascStepFactorial (θ' + α) α 0 / (ascPochhammer ℝ (∑ j, m j)).eval (θ' + 1) * P)
      (fun θ' hθ' ↦ ?_) (fun θ' hθ' ↦ pdGibbsWeight_shift_fixedPoint hα1 hn P hθ')
      (fun _ hθ' ↦ kingman_pd_shift_bound hα0 hα1 hm hθ') θ hθ
    have hP_dist := gem_isRandomDiscreteDist hα0 hα1 hθ'
    let _ := hP_dist.isProbabilityMeasure
    have hnn : ∀ f : Fin (0 + 1) ↪ ℕ,
        0 ≤ ∫ v, (∏ j : Fin (0 + 1), gemWeights v (f j) ^ m j) ∂gemMeasure α θ' :=
      fun f ↦ integral_nonneg_of_ae (hP_dist.ae_nonneg.mono fun _ h0 ↦
        Finset.prod_nonneg fun _ _ ↦ pow_nonneg (h0 _) _)
    have hsum_j0 :
        (∑ j₀ : Fin (0 + 1), ∑' f : {f : Fin (0 + 1) ↪ ℕ // f j₀ = 0},
            ∫ v, (∏ j : Fin (0 + 1), gemWeights v (f.1 j) ^ m j) ∂gemMeasure α θ') =
          ∑' f : {f : Fin (0 + 1) ↪ ℕ // f 0 = 0},
            ∫ v, (∏ j : Fin (0 + 1), gemWeights v (f.1 j) ^ m j) ∂gemMeasure α θ' := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rw [kingmanEPPF_def, tsum_emb_split_zero hnn (hP_dist.summable_kingmanEPPF hm),
      tsum_none_eq_shift_kingmanEPPF hα0 hα1 hθ' m, hsum_j0,
      tsum_zero_at_eq_cons_kingmanEPPF hα0 hα1 hθ' m 0]
    have h_k0 : kingmanEPPF (gemMeasure α (θ' + α)) gemWeights
        (fun i : Fin 0 ↦ m (Equiv.swap 0 0 i.succ)) = 1 := by
      let _ := isProbabilityMeasure_gemMeasure hα0 hα1 (by linarith : -α < θ' + α)
      have : Unique (Fin 0 ↪ ℕ) :=
        { default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
          uniq := fun f ↦ by ext i; exact i.elim0 }
      rw [kingmanEPPF_def, tsum_fintype, Fintype.sum_unique]; simp
    have ha : 0 < 1 - α := sub_pos.mpr hα1
    have hb : 0 < θ' + α := by linarith
    have hab : (1 - α) + (θ' + α) = θ' + 1 := by ring
    rw [h_k0, mul_one, hn_eq, Nat.sub_self, add_comm]
    congr 1
    have hpow0 : (∫ x, x ^ m 0 * (1 - x) ^ 0 ∂betaMeasure (1 - α) (θ' + α)) =
        ∫ x, x ^ m 0 ∂betaMeasure (1 - α) (θ' + α) := by simp
    rw [hpow0, integral_pow_betaMeasure_eq_ascPochhammer ha hb (m 0), hab, hP_eq,
      ascStepFactorial_zero]
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.mpr (hm 0)
    rw [hq, Nat.add_sub_cancel, ascPochhammer_succ_eval]
    push_cast; ring
  | succ r ih =>
    have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
    have hn : 1 ≤ ∑ j : Fin (r + 1 + 1), m j := by
      have : r + 1 + 1 ≤ ∑ j : Fin (r + 1 + 1), m j := by
        calc
          r + 1 + 1 = ∑ _j : Fin (r + 1 + 1), 1 := by simp
          _ ≤ ∑ j : Fin (r + 1 + 1), m j := Finset.sum_le_sum fun j _ ↦ hm j
      omega
    let P : ℝ := ∏ j : Fin (r + 1 + 1), (ascPochhammer ℝ (m j - 1)).eval (1 - α)
    refine eq_of_shift_contraction hα0 hα1 hn
      (K := fun θ' ↦ kingmanEPPF (gemMeasure α θ') gemWeights m)
      (F := fun θ' ↦ pdGibbsWeight α θ' (∑ j, m j) (r + 1 + 1) * P)
      (A := fun θ' ↦ (((∑ j, m j : ℕ) : ℝ) - ((r + 1 + 1 : ℕ) : ℝ) * α) *
        ascStepFactorial (θ' + α) α (r + 1) / (ascPochhammer ℝ (∑ j, m j)).eval (θ' + 1) * P)
      (fun θ' hθ' ↦ ?_) (fun θ' hθ' ↦ pdGibbsWeight_shift_fixedPoint hα1 hn P hθ')
      (fun _ hθ' ↦ kingman_pd_shift_bound hα0 hα1 hm hθ') θ hθ
    have hP_dist := gem_isRandomDiscreteDist hα0 hα1 hθ'
    let _ := hP_dist.isProbabilityMeasure
    have hnn : ∀ f : Fin (r + 1 + 1) ↪ ℕ,
        0 ≤ ∫ v, (∏ j : Fin (r + 1 + 1), gemWeights v (f j) ^ m j) ∂gemMeasure α θ' :=
      fun f ↦ integral_nonneg_of_ae (hP_dist.ae_nonneg.mono fun _ h0 ↦
        Finset.prod_nonneg fun _ _ ↦ pow_nonneg (h0 _) _)
    rw [kingmanEPPF_def, tsum_emb_split_zero hnn (hP_dist.summable_kingmanEPPF hm),
      tsum_none_eq_shift_kingmanEPPF hα0 hα1 hθ' m]
    have hj₀_term : ∀ j₀ : Fin (r + 1 + 1),
        (∑' f : {f : Fin (r + 1 + 1) ↪ ℕ // f j₀ = 0},
            ∫ v, (∏ j : Fin (r + 1 + 1), gemWeights v (f.1 j) ^ m j) ∂gemMeasure α θ') =
          (((m j₀ : ℝ) - α) * ascStepFactorial (θ' + α) α (r + 1) /
            (ascPochhammer ℝ (∑ j, m j)).eval (θ' + 1)) * P := by
      intro j₀
      classical
      let σ : Equiv.Perm (Fin (r + 1 + 1)) := Equiv.swap 0 j₀
      let m' : Fin (r + 1) → ℕ := fun i ↦ m (σ i.succ)
      have hm' : ∀ i : Fin (r + 1), 1 ≤ m' i := fun i ↦ hm (σ i.succ)
      have hsum_m' : ∑ i : Fin (r + 1), m' i = (∑ j, m j) - m j₀ := by
        have htot : ∑ j : Fin (r + 1 + 1), m (σ j) = ∑ j, m j := Equiv.sum_comp σ m
        rw [Fin.sum_univ_succ, Equiv.swap_apply_left] at htot; dsimp only [m']; omega
      have hk'_le_rem : r + 1 ≤ (∑ j, m j) - m j₀ := by
        rw [← hsum_m']
        calc
          r + 1 = ∑ _i : Fin (r + 1), 1 := by simp
          _ ≤ ∑ i : Fin (r + 1), m' i := Finset.sum_le_sum fun i _ ↦ hm' i
      have hrem_pos : 1 ≤ (∑ j, m j) - m j₀ := le_trans hr1 hk'_le_rem
      have hm_j₀_le : m j₀ ≤ ∑ j, m j := Finset.single_le_sum (fun j _ ↦ Nat.zero_le _)
        (Finset.mem_univ j₀)
      have hP_split :
          (ascPochhammer ℝ (m j₀ - 1)).eval (1 - α) *
            (∏ i : Fin (r + 1), (ascPochhammer ℝ (m' i - 1)).eval (1 - α)) = P := by
        have hcomp : ∏ j : Fin (r + 1 + 1), (ascPochhammer ℝ (m (σ j) - 1)).eval (1 - α) = P :=
          Equiv.prod_comp σ fun j ↦ (ascPochhammer ℝ (m j - 1)).eval (1 - α)
        rw [Fin.prod_univ_succ, Equiv.swap_apply_left] at hcomp; exact hcomp
      have ha : 0 < 1 - α := sub_pos.mpr hα1
      have hb : 0 < θ' + α := by linarith
      have hab : (1 - α) + (θ' + α) = θ' + 1 := by ring
      rw [tsum_zero_at_eq_cons_kingmanEPPF hα0 hα1 hθ' m j₀,
        ih (by linarith : -α < θ' + α) hm', hsum_m',
        integral_pow_mul_one_sub_pow_betaMeasure_eq_ascPochhammer ha hb
          (m j₀) ((∑ j, m j) - m j₀),
        hab, Nat.add_sub_of_le hm_j₀_le, pdGibbsWeight_def]
      have hpoch_mj0 : (ascPochhammer ℝ (m j₀)).eval (1 - α) =
          (ascPochhammer ℝ (m j₀ - 1)).eval (1 - α) * ((m j₀ : ℝ) - α) := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.mpr (hm j₀)
        rw [hq, Nat.add_sub_cancel, ascPochhammer_succ_eval]; push_cast; ring
      have hpoch_rem : (ascPochhammer ℝ ((∑ j, m j) - m j₀)).eval (θ' + α) =
          (θ' + α) * (ascPochhammer ℝ ((∑ j, m j) - m j₀ - 1)).eval (θ' + α + 1) := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.mpr hrem_pos
        rw [hq, Nat.add_sub_cancel, ascPochhammer_succ_first]
      have hstep_k : (θ' + α) * ascStepFactorial (θ' + α + α) α (r + 1 - 1) =
          ascStepFactorial (θ' + α) α (r + 1) := by
        rw [ascStepFactorial_cons_left, Nat.sub_add_cancel hr1]
      have hden_rem : (ascPochhammer ℝ ((∑ j, m j) - m j₀ - 1)).eval (θ' + α + 1) ≠ 0 :=
        (ascPochhammer_pos _ (θ' + α + 1) (by linarith)).ne'
      have hden_n : (ascPochhammer ℝ (∑ j, m j)).eval (θ' + 1) ≠ 0 :=
        (ascPochhammer_pos _ (θ' + 1) (by linarith)).ne'
      rw [hpoch_mj0, hpoch_rem]
      calc
        ((ascPochhammer ℝ (m j₀ - 1)).eval (1 - α) * ((m j₀ : ℝ) - α) *
            ((θ' + α) * (ascPochhammer ℝ ((∑ j, m j) - m j₀ - 1)).eval (θ' + α + 1)) /
            (ascPochhammer ℝ (∑ j, m j)).eval (θ' + 1)) *
          (ascStepFactorial (θ' + α + α) α (r + 1 - 1) /
            (ascPochhammer ℝ ((∑ j, m j) - m j₀ - 1)).eval (θ' + α + 1) *
            ∏ i : Fin (r + 1), (ascPochhammer ℝ (m' i - 1)).eval (1 - α))
          = (((m j₀ : ℝ) - α) * ((θ' + α) * ascStepFactorial (θ' + α + α) α (r + 1 - 1)) /
              (ascPochhammer ℝ (∑ j, m j)).eval (θ' + 1)) *
            ((ascPochhammer ℝ (m j₀ - 1)).eval (1 - α) *
              ∏ i : Fin (r + 1), (ascPochhammer ℝ (m' i - 1)).eval (1 - α)) := by
            field_simp [hden_rem, hden_n]
        _ = (((m j₀ : ℝ) - α) * ascStepFactorial (θ' + α) α (r + 1) /
              (ascPochhammer ℝ (∑ j, m j)).eval (θ' + 1)) * P := by rw [hstep_k, hP_split]
    simp_rw [hj₀_term]
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, add_comm]
    congr 4
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sum]

/-- **Structural Beta theorem for $\mathrm{GEM}(\alpha, \theta)$**: for $0 \le \alpha < 1$ and
$-\alpha < \theta$, the structural distribution of `(gemMeasure α θ, gemWeights)` is
$\mathrm{Beta}(1 - \alpha, \theta + \alpha)$. -/
theorem gem_structuralMeasure_eq_betaMeasure {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    structuralMeasure (gemMeasure α θ) gemWeights = betaMeasure (1 - α) (θ + α) := by
  have hP := gem_isRandomDiscreteDist hα0 hα1 hθ
  have ha : 0 < 1 - α := sub_pos.mpr hα1
  have hb : 0 < θ + α := by linarith
  let _ : IsProbabilityMeasure (structuralMeasure (gemMeasure α θ) gemWeights) :=
    hP.isProbabilityMeasure_structuralMeasure
  let _ : IsProbabilityMeasure (betaMeasure (1 - α) (θ + α)) :=
    isProbabilityMeasureBeta ha hb
  have hsupp_beta : betaMeasure (1 - α) (θ + α) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp (ae_mem_Icc_betaMeasure (1 - α) (θ + α))
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
    hP.structuralMeasure_compl_Icc_eq_zero hsupp_beta fun r ↦ ?_
  rw [hP.integral_pow_structuralMeasure r]
  let fin1Equiv : ℕ ≃ (Fin 1 ↪ ℕ) :=
    { toFun := fun j ↦ ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; rw [Subsingleton.elim i 0]; rfl }
  have htsum_eppf :
      (∑' j : ℕ, ∫ v, gemWeights v j ^ (r + 1) ∂gemMeasure α θ) =
        kingmanEPPF (gemMeasure α θ) gemWeights (fun _ : Fin 1 ↦ r + 1) := by
    rw [kingmanEPPF_def, ← fin1Equiv.tsum_eq]
    congr 1 with j
    congr 1 with v
    rw [Fin.prod_univ_one]
    rfl
  rw [htsum_eppf, gem_kingmanEPPF_eq hα0 hα1 hθ le_rfl (fun _ ↦ by omega)]
  have hab : (1 - α) + (θ + α) = θ + 1 := by ring
  rw [integral_pow_betaMeasure_eq_ascPochhammer ha hb r, hab, pdGibbsWeight_def,
    Fin.sum_univ_one, Fin.prod_univ_one]
  simp only [Nat.add_sub_cancel, Nat.sub_self, ascStepFactorial_zero]
  ring

/-- `(gemMeasure α θ, gemWeights)` is a Gibbs-type superpopulation with discount $\alpha$ and
Poisson–Dirichlet Gibbs weights `pdGibbsWeight α θ` whenever $0 \le \alpha < 1$ and
$-\alpha < \theta$. -/
theorem gem_isGibbsSuperpopulation {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    IsGibbsSuperpopulation (gemMeasure α θ) gemWeights α (pdGibbsWeight α θ) := by
  have hP := gem_isRandomDiscreteDist hα0 hα1 hθ
  have hPD : IsPDParameter α θ := (isPDParameter_iff α θ).mpr (Or.inl ⟨hα0, hα1, hθ⟩)
  rw [isGibbsSuperpopulation_def]
  refine ⟨hP, hPD.isGibbsWeights, fun n hn π ↦ ?_⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hk : 1 ≤ π.parts.card := parts_card_pos_of_pos hn_pos π
  have hm : ∀ j : Fin π.parts.card, 1 ≤ (orderedPartsEquiv π j).1.card := fun j ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2)
  rw [hP.measureReal_sampleFinpartition_eq_kingmanEPPF π,
    gem_kingmanEPPF_eq hα0 hα1 hθ hk hm, gibbsEPPF_def]
  have hsum_blocks :
      (∑ j : Fin π.parts.card, (orderedPartsEquiv π j).1.card) =
        (Finset.univ : Finset (Fin n)).card := by
    calc
      (∑ j : Fin π.parts.card, (orderedPartsEquiv π j).1.card)
        = ∑ B : π.parts, B.1.card := Equiv.sum_comp (orderedPartsEquiv π) (fun B ↦ B.1.card)
      _ = ∑ B ∈ π.parts, B.card := Finset.sum_coe_sort π.parts (fun B ↦ B.card)
      _ = (Finset.univ : Finset (Fin n)).card := π.sum_card_parts
  have hprod_blocks :
      (∏ j : Fin π.parts.card,
          (ascPochhammer ℝ ((orderedPartsEquiv π j).1.card - 1)).eval (1 - α)) =
        ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α) := by
    calc
      (∏ j : Fin π.parts.card,
          (ascPochhammer ℝ ((orderedPartsEquiv π j).1.card - 1)).eval (1 - α))
        = ∏ B : π.parts, (ascPochhammer ℝ (B.1.card - 1)).eval (1 - α) :=
          Equiv.prod_comp (orderedPartsEquiv π)
            (fun B : π.parts ↦ (ascPochhammer ℝ (B.1.card - 1)).eval (1 - α))
      _ = ∏ B ∈ π.parts, (ascPochhammer ℝ (B.card - 1)).eval (1 - α) :=
          Finset.prod_coe_sort π.parts
            (fun B : Finset (Fin n) ↦ (ascPochhammer ℝ (B.card - 1)).eval (1 - α))
  rw [hsum_blocks, hprod_blocks]

/-- `(gemMeasure α θ, gemWeights)` instantiates `IsPDSuperpopulation` on the infinite-dimensional
simplex for all $0 \le \alpha < 1$ and $-\alpha < \theta$. -/
theorem gem_isPDSuperpopulation {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    IsPDSuperpopulation (gemMeasure α θ) gemWeights α θ := by
  rw [isPDSuperpopulation_def]
  exact ⟨(isPDParameter_iff α θ).mpr (Or.inl ⟨hα0, hα1, hθ⟩),
    gem_isGibbsSuperpopulation hα0 hα1 hθ,
    gem_structuralMeasure_eq_betaMeasure hα0 hα1 hθ⟩

/-- Under any strictly positive infinite-support random discrete distribution, every first-pick
count multiplicity $1 \le l \le n$ occurs with strictly positive joint probability. -/
theorem IsInfiniteDiscreteDist.firstCount_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsInfiniteDiscreteDist μ P)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    superpopJointMeasure μ P n
      {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
      0 := by
  let _ := hP.isRandomDiscreteDist.isProbabilityMeasure
  let _ := hP.isRandomDiscreteDist.isProbabilityMeasure_superpopJointMeasure n
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)
  let x₀ : Fin n → ℕ := fun i ↦ if (i : ℕ) < l then 0 else 1
  have hx₀_zero : x₀ ⟨0, hn⟩ = 0 := ite_eq_left (by omega : (0 : ℕ) < l)
  have hx₀_count : superpopFirstCount hn x₀ = l := by
    rw [superpopFirstCount_def, hx₀_zero, superpopAbundance_def]
    have hfilt : ({i : Fin n | x₀ i = 0} : Finset (Fin n)) =
        Finset.univ.map ⟨Fin.castLE hln, Fin.castLE_injective hln⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, x₀]
      refine ⟨fun hi ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ ite_eq_left j.isLt⟩
      by_cases hlt : (i : ℕ) < l
      · exact ⟨⟨i, hlt⟩, rfl⟩
      · rw [ite_eq_right hlt] at hi; omega
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsub : (Set.univ ×ˢ ({x₀} : Set (Fin n → ℕ)) : Set (Ω × (Fin n → ℕ))) ⊆
      {z | superpopFirstCount hn z.2 = l} := by
    rintro ⟨ω, x⟩ ⟨_, hx⟩; rw [Set.mem_singleton_iff] at hx; subst hx; exact hx₀_count
  intro hzero
  have hreal_zero : (superpopJointMeasure μ P n).real (Set.univ ×ˢ {x₀}) = 0 := by
    rw [measureReal_def, measure_mono_null hsub hzero, ENNReal.toReal_zero]
  rw [hP.isRandomDiscreteDist.superpopJointMeasure_real_univ_prod_singleton x₀] at hreal_zero
  have hae_eq_zero : (fun ω ↦ ∏ i : Fin n, P ω (x₀ i)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (hP.isRandomDiscreteDist.ae_nonneg.mono fun _ h0 ↦ sampleProd_nonneg h0 x₀)
      (integrable_sampleProd hP.isRandomDiscreteDist x₀)).mp hreal_zero
  have hae_false : ∀ᵐ _ω ∂μ, False := by
    filter_upwards [hP.ae_pos, hae_eq_zero] with ω hpos hz
    exact (Finset.prod_pos fun i _ ↦ hpos (x₀ i)).ne' hz
  exact absurd (ae_iff.mp hae_false) (by simp)

/-- For $0 \le \alpha < 1$, $-\alpha < \theta$, and every $1 \le l \le n$, the conditioning event
$\{N_{1,n} = l\}$ has strictly positive probability under
`superpopJointMeasure (gemMeasure α θ) gemWeights n`. -/
theorem gem_firstCount_ne_zero {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    superpopJointMeasure (gemMeasure α θ) gemWeights n
      {z | superpopFirstCount (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l} ≠
      0 :=
  (gem_isInfiniteDiscreteDist hα0 hα1 hθ).firstCount_ne_zero hl hln

/-- **Unconditional exact Good–Turing posterior expectation for $\mathrm{GEM}(\alpha, \theta)$**:
for $0 \le \alpha < 1$, $-\alpha < \theta$, and any $1 \le l \le n$,
$\mathbb{E}_{\alpha, \theta}[\tilde{P}_1 \mid N_{1,n} = l] = \frac{l - \alpha}{\theta + n}$. -/
theorem gem_exactGoodTuring_eq {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∫ z, superpopFirstPickFreq gemWeights
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
      ∂((superpopJointMeasure (gemMeasure α θ) gemWeights n)[|{z | superpopFirstCount
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      ((l : ℝ) - α) / (θ + (n : ℝ)) :=
  (gem_isPDSuperpopulation hα0 hα1 hθ).integral_superpopFirstPickFreq_cond_eq hl hln

/-- **Unconditional exact Good–Turing / Bayesian nonparametric agreement for
$\mathrm{GEM}(\alpha, \theta)$**: for $0 \le \alpha < 1$, $-\alpha < \theta$, any block count
$k \in \mathbb{N}$ (in particular every $1 \le k \le n$), and every multiplicity $1 \le l \le n$,
the exact Good–Turing posterior expectation coincides with the sequential Bayesian nonparametric
prediction rule `gibbsOldSpeciesProb α (pdGibbsWeight α θ) n k l`. -/
theorem gem_exactGoodTuring_eq_bayesianSequential {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) {n l : ℕ} (k : ℕ) (hl : 1 ≤ l) (hln : l ≤ n) :
    ∫ z, superpopFirstPickFreq gemWeights
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
      ∂((superpopJointMeasure (gemMeasure α θ) gemWeights n)[|{z | superpopFirstCount
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      gibbsOldSpeciesProb α (pdGibbsWeight α θ) n k l :=
  (gem_isPDSuperpopulation hα0 hα1 hθ).exactGoodTuring_eq_bayesianSequential hl hln
    (pdGibbsWeight_pos_of_nonneg hα0 hα1 hθ n k).ne'

/-- **Unconditional full conditional-expectation agreement for $\mathrm{GEM}(\alpha, \theta)$**:
for $0 \le \alpha < 1$, $-\alpha < \theta$, any sample partition $\pi$ of `Fin n`, and any block
index $r < \pi.\mathrm{parts.card}$ of multiplicity $l = |\pi_{r+1}|$, the exact Good–Turing
conditional expectation agrees identically with the partition-conditioned posterior expectation of
$\tilde{P}_{r+1}$ and equals $(l - \alpha) / (\theta + n)$. -/
theorem gem_exactGoodTuring_eq_cond_orderedSpeciesFreq {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {r : ℕ} (hr : r < π.parts.card) :
    ∫ z, superpopFirstPickFreq gemWeights (pos_of_lt_parts_card hr) z
        ∂((superpopJointMeasure (gemMeasure α θ) gemWeights n)[|{z | superpopFirstCount
          (pos_of_lt_parts_card hr) z.2 = (orderedPartsEquiv π ⟨r, hr⟩).1.card}]) =
      ∫ z, orderedSpeciesFreq gemWeights z.1 z.2 r
        ∂((superpopJointMeasure (gemMeasure α θ) gemWeights n)[|{z | sampleFinpartition z.2 = π}]) ∧
    ∫ z, orderedSpeciesFreq gemWeights z.1 z.2 r
        ∂((superpopJointMeasure (gemMeasure α θ) gemWeights n)[|{z | sampleFinpartition z.2 = π}]) =
      (((orderedPartsEquiv π ⟨r, hr⟩).1.card : ℝ) - α) / (θ + (n : ℝ)) := by
  have hPD := gem_isPDSuperpopulation hα0 hα1 hθ
  have hV_ne : pdGibbsWeight α θ n π.parts.card ≠ 0 :=
    (pdGibbsWeight_pos_of_nonneg hα0 hα1 hθ n π.parts.card).ne'
  exact ⟨hPD.exactGoodTuring_eq_cond_orderedSpeciesFreq π hV_ne hr,
    hPD.integral_orderedSpeciesFreq_cond_sampleFinpartition_pd π hV_ne hr⟩

/-! ### 3. Good's (1953) model $H_1$ reparametrization -/

/-- First shape parameter $\alpha^* = -\alpha - 1$ in Good's (1953) model $H_1$ corresponding to
discount parameter $\alpha \in (0, 1)$. -/
def goodModelH1AlphaStar (α : ℝ) : ℝ :=
  -α - 1

/-- Definitional unfolding of `goodModelH1AlphaStar`. -/
@[simp, grind =]
theorem goodModelH1AlphaStar_def (α : ℝ) :
    goodModelH1AlphaStar α = -α - 1 := by
  rfl

/-- Second shape parameter $\beta = \theta + \alpha - 1$ in Good's (1953) model $H_1$
corresponding to parameters $(\alpha, \theta)$. -/
def goodModelH1Beta (α θ : ℝ) : ℝ :=
  θ + α - 1

/-- Definitional unfolding of `goodModelH1Beta`. -/
@[simp, grind =]
theorem goodModelH1Beta_def (α θ : ℝ) :
    goodModelH1Beta α θ = θ + α - 1 := by
  rfl

/-- Parameter range equivalence for Good's (1953) model $H_1$: $0 < \alpha < 1$ and
$-\alpha < \theta$ map onto $-2 < \alpha^* < -1$ and $-1 < \beta$. -/
theorem goodModelH1_params_bounds {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    -2 < goodModelH1AlphaStar α ∧ goodModelH1AlphaStar α < -1 ∧ -1 < goodModelH1Beta α θ := by
  simp only [goodModelH1AlphaStar_def, goodModelH1Beta_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Under Good's (1953) model $H_1$ reparametrization ($\alpha^* = -\alpha - 1$,
$\beta = \theta + \alpha - 1$) for $0 < \alpha < 1$ and $-\alpha < \theta$, the size-biased Beta
law $\mathrm{Beta}(\alpha^* + 2, \beta + 1)$ equals the structural distribution of
`(gemMeasure α θ, gemWeights)`. -/
theorem goodModelH1_structuralMeasure_eq {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    betaMeasure (goodModelH1AlphaStar α + 2) (goodModelH1Beta α θ + 1) =
      structuralMeasure (gemMeasure α θ) gemWeights := by
  rw [gem_structuralMeasure_eq_betaMeasure hα0.le hα1 hθ,
    goodModelH1AlphaStar_def, goodModelH1Beta_def]
  congr 1 <;> ring

/-- Algebraic correspondence between the $\mathrm{PD}(\alpha, \theta)$ exact Good–Turing formula
$(l - \alpha) / (\theta + n)$ and Good's (1953) model $H_1$ formula
$(l + \alpha^* + 1) / (n + \alpha^* + \beta + 2)$. -/
theorem goodModelH1_exactGoodTuring_reparam (α θ : ℝ) (n l : ℕ) :
    ((l : ℝ) - α) / (θ + (n : ℝ)) =
      ((l : ℝ) + goodModelH1AlphaStar α + 1) /
        ((n : ℝ) + goodModelH1AlphaStar α + goodModelH1Beta α θ + 2) := by
  simp only [goodModelH1AlphaStar_def, goodModelH1Beta_def]
  congr 1 <;> ring

/-- Posterior expectation under $\mathrm{GEM}(\alpha, \theta)$ ($0 < \alpha < 1$,
$-\alpha < \theta$) expressed in Good's (1953) model $H_1$ parameters $(\alpha^*, \beta)$. -/
theorem gem_exactGoodTuring_eq_goodModelH1 {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∫ z, superpopFirstPickFreq gemWeights
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z
      ∂((superpopJointMeasure (gemMeasure α θ) gemWeights n)[|{z | superpopFirstCount
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hl hln)) z.2 = l}]) =
      ((l : ℝ) + goodModelH1AlphaStar α + 1) /
        ((n : ℝ) + goodModelH1AlphaStar α + goodModelH1Beta α θ + 2) := by
  rw [gem_exactGoodTuring_eq hα0.le hα1 hθ hl hln, goodModelH1_exactGoodTuring_reparam]

/-! ### 4. Repaired intermediate proof chains and non-degenerate discrepancy witnesses -/

/-- **Repaired sequential Gibbs ratio chain**: for $-1 < \theta$, $1 \le k \le n$, and
$(\theta + \alpha)_{k - 1 \uparrow \alpha} \ne 0$, retaining the factor $(l - \alpha)$ in the
intermediate fraction product yields $(l - \alpha) / (\theta + n)$. -/
theorem repaired_ellePD_chain {α θ : ℝ} (hθ : -1 < θ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (l : ℕ) (hstep : ascStepFactorial (θ + α) α (k - 1) ≠ 0) :
    ((l : ℝ) - α) * (pdGibbsWeight α θ (n + 1) k / pdGibbsWeight α θ n k) =
        ((l : ℝ) - α) *
          ((ascStepFactorial (θ + α) α (k - 1) / (ascPochhammer ℝ n).eval (θ + 1)) *
            ((ascPochhammer ℝ (n - 1)).eval (θ + 1) /
              ascStepFactorial (θ + α) α (k - 1))) ∧
      ((l : ℝ) - α) *
          ((ascStepFactorial (θ + α) α (k - 1) / (ascPochhammer ℝ n).eval (θ + 1)) *
            ((ascPochhammer ℝ (n - 1)).eval (θ + 1) /
              ascStepFactorial (θ + α) α (k - 1))) =
        ((l : ℝ) - α) / (θ + (n : ℝ)) := by
  have hn : 1 ≤ n := le_trans hk hkn
  refine ⟨by rw [pdGibbsWeight_def, pdGibbsWeight_def, Nat.add_sub_cancel, div_eq_mul_inv, inv_div],
    ?_⟩
  have hpoch : (ascPochhammer ℝ n).eval (θ + 1) =
      (ascPochhammer ℝ (n - 1)).eval (θ + 1) * (θ + (n : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, ascPochhammer_succ_eval]
    congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hden_n1 : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0 :=
    (ascPochhammer_pos (n - 1) (θ + 1) (by linarith)).ne'
  have hθn : θ + (n : ℝ) ≠ 0 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hpoch]; field_simp [hstep, hden_n1, hθn]

/-- **Repaired Beta structural moment-ratio chain**: for $0 < 1 - \alpha$, $0 < \theta + \alpha$,
and $1 \le l \le n$, the ratio of structural Beta moments factors with $(\theta + \alpha)_{n - l}$
in both numerator and denominator and simplifies to $(l - \alpha) / (\theta + n)$. -/
theorem repaired_pdat_good_chain {α θ : ℝ} (ha : 0 < 1 - α) (hb : 0 < θ + α)
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    (∫ q, q ^ l * (1 - q) ^ (n - l) ∂betaMeasure (1 - α) (θ + α)) /
          (∫ q, q ^ (l - 1) * (1 - q) ^ (n - l) ∂betaMeasure (1 - α) (θ + α)) =
        ((ascPochhammer ℝ l).eval (1 - α) * (ascPochhammer ℝ (n - l)).eval (θ + α) /
            (ascPochhammer ℝ n).eval (θ + 1)) *
          ((ascPochhammer ℝ (n - 1)).eval (θ + 1) /
            ((ascPochhammer ℝ (l - 1)).eval (1 - α) *
              (ascPochhammer ℝ (n - l)).eval (θ + α))) ∧
      ((ascPochhammer ℝ l).eval (1 - α) * (ascPochhammer ℝ (n - l)).eval (θ + α) /
            (ascPochhammer ℝ n).eval (θ + 1)) *
          ((ascPochhammer ℝ (n - 1)).eval (θ + 1) /
            ((ascPochhammer ℝ (l - 1)).eval (1 - α) *
              (ascPochhammer ℝ (n - l)).eval (θ + α))) =
        ((l : ℝ) - α) / (θ + (n : ℝ)) := by
  have hab : (1 - α) + (θ + α) = θ + 1 := by ring
  have hsum1 : l + (n - l) = n := Nat.add_sub_of_le hln
  have hsum2 : (l - 1) + (n - l) = n - 1 := by omega
  have hmid :
      (∫ q, q ^ l * (1 - q) ^ (n - l) ∂betaMeasure (1 - α) (θ + α)) /
          (∫ q, q ^ (l - 1) * (1 - q) ^ (n - l) ∂betaMeasure (1 - α) (θ + α)) =
        ((ascPochhammer ℝ l).eval (1 - α) * (ascPochhammer ℝ (n - l)).eval (θ + α) /
            (ascPochhammer ℝ n).eval (θ + 1)) *
          ((ascPochhammer ℝ (n - 1)).eval (θ + 1) /
            ((ascPochhammer ℝ (l - 1)).eval (1 - α) *
              (ascPochhammer ℝ (n - l)).eval (θ + α))) := by
    rw [integral_pow_mul_one_sub_pow_betaMeasure_eq_ascPochhammer ha hb l (n - l),
      integral_pow_mul_one_sub_pow_betaMeasure_eq_ascPochhammer ha hb (l - 1) (n - l),
      hab, hsum1, hsum2, div_eq_mul_inv, inv_div]
  exact ⟨hmid, hmid.symm.trans (integral_betaMeasure_pd_ratio ha hb hl hln)⟩

/-- Concrete non-degenerate `IsPDSuperpopulation` witness at $(\alpha, \theta) = (1/2, 1)$ on the
infinite-dimensional simplex. -/
theorem gem_half_one_isPDSuperpopulation :
    IsPDSuperpopulation (gemMeasure (1 / 2) 1) gemWeights (1 / 2) 1 :=
  gem_isPDSuperpopulation (by norm_num) (by norm_num) (by norm_num)

/-- **Discrepancy witness for the omitted $(l - \alpha)$ factor** on the genuine infinite-simplex
model `(gemMeasure (1 / 2) 1, gemWeights)` at $(\alpha, \theta, n, l, k) = (1/2, 1, 2, 1, 2)$:
both the exact Good–Turing posterior expectation and `gibbsOldSpeciesProb` equal $1/6$, whereas
the unscaled fraction product without $(l - \alpha)$ evaluates to $1/3 \ne 1/6$. -/
theorem printed_ellePD_middle_ne_true_at_half_one :
    IsPDSuperpopulation (gemMeasure (1 / 2) 1) gemWeights (1 / 2) 1 ∧
      ∫ z, superpopFirstPickFreq gemWeights Nat.two_pos z
          ∂((superpopJointMeasure (gemMeasure (1 / 2) 1) gemWeights 2)[|{z |
            superpopFirstCount Nat.two_pos z.2 = 1}]) = 1 / 6 ∧
      gibbsOldSpeciesProb (1 / 2) (pdGibbsWeight (1 / 2) 1) 2 2 1 = 1 / 6 ∧
      (ascStepFactorial (1 + 1 / 2) (1 / 2) (2 - 1) /
            (ascPochhammer ℝ 2).eval (1 + 1)) *
          ((ascPochhammer ℝ (2 - 1)).eval (1 + 1) /
            ascStepFactorial (1 + 1 / 2) (1 / 2) (2 - 1)) = 1 / 3 ∧
      (ascStepFactorial (1 + 1 / 2) (1 / 2) (2 - 1) /
            (ascPochhammer ℝ 2).eval (1 + 1)) *
          ((ascPochhammer ℝ (2 - 1)).eval (1 + 1) /
            ascStepFactorial (1 + 1 / 2) (1 / 2) (2 - 1)) ≠
        ∫ z, superpopFirstPickFreq gemWeights Nat.two_pos z
          ∂((superpopJointMeasure (gemMeasure (1 / 2) 1) gemWeights 2)[|{z |
            superpopFirstCount Nat.two_pos z.2 = 1}]) := by
  have hgt :
      ∫ z, superpopFirstPickFreq gemWeights Nat.two_pos z
          ∂((superpopJointMeasure (gemMeasure (1 / 2) 1) gemWeights 2)[|{z |
            superpopFirstCount Nat.two_pos z.2 = 1}]) = 1 / 6 := by
    rw [gem_exactGoodTuring_eq (by norm_num) (by norm_num) (by norm_num)
      (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)]
    norm_num
  have hseq : gibbsOldSpeciesProb (1 / 2) (pdGibbsWeight (1 / 2) 1) 2 2 1 = 1 / 6 := by
    rw [gibbsOldSpeciesProb_pdGibbsWeight (by norm_num : (-1 : ℝ) < 1) (by decide : 1 ≤ 2) 1
      (pdGibbsWeight_pos_of_nonneg (by norm_num) (by norm_num) (by norm_num) 2 2).ne']
    norm_num
  have hmid :
      (ascStepFactorial (1 + 1 / 2) (1 / 2) (2 - 1) /
            (ascPochhammer ℝ 2).eval (1 + 1)) *
          ((ascPochhammer ℝ (2 - 1)).eval (1 + 1) /
            ascStepFactorial (1 + 1 / 2) (1 / 2) (2 - 1)) = 1 / 3 := by
    norm_num [ascStepFactorial_one, ascPochhammer_succ_eval, ascPochhammer_one]
  refine ⟨gem_half_one_isPDSuperpopulation, hgt, hseq, hmid, ?_⟩
  rw [hmid, hgt]; norm_num

/-- **Discrepancy witness for the $(\theta + 1)_{n - l}$ denominator typo** on the genuine
infinite-simplex model `(gemMeasure (1 / 2) 1, gemWeights)` at
$(\alpha, \theta, n, l) = (1/2, 1, 2, 1)$: the true posterior expectation equals $1/6$, whereas
substituting $(\theta + 1)_{n - l}$ for $(\theta + \alpha)_{n - l}$ in the second denominator
yields $1/8 \ne 1/6$. -/
theorem printed_pdat_good_middle_ne_true_at_half_one :
    IsPDSuperpopulation (gemMeasure (1 / 2) 1) gemWeights (1 / 2) 1 ∧
      ∫ z, superpopFirstPickFreq gemWeights Nat.two_pos z
          ∂((superpopJointMeasure (gemMeasure (1 / 2) 1) gemWeights 2)[|{z |
            superpopFirstCount Nat.two_pos z.2 = 1}]) = 1 / 6 ∧
      ((ascPochhammer ℝ 1).eval (1 - 1 / 2) *
            (ascPochhammer ℝ (2 - 1)).eval (1 + 1 / 2) /
            (ascPochhammer ℝ 2).eval (1 + 1)) *
          ((ascPochhammer ℝ (2 - 1)).eval (1 + 1) /
            ((ascPochhammer ℝ (1 - 1)).eval (1 - 1 / 2) *
              (ascPochhammer ℝ (2 - 1)).eval (1 + 1))) = 1 / 8 ∧
      ((ascPochhammer ℝ 1).eval (1 - 1 / 2) *
            (ascPochhammer ℝ (2 - 1)).eval (1 + 1 / 2) /
            (ascPochhammer ℝ 2).eval (1 + 1)) *
          ((ascPochhammer ℝ (2 - 1)).eval (1 + 1) /
            ((ascPochhammer ℝ (1 - 1)).eval (1 - 1 / 2) *
              (ascPochhammer ℝ (2 - 1)).eval (1 + 1))) ≠
        ∫ z, superpopFirstPickFreq gemWeights Nat.two_pos z
          ∂((superpopJointMeasure (gemMeasure (1 / 2) 1) gemWeights 2)[|{z |
            superpopFirstCount Nat.two_pos z.2 = 1}]) := by
  have hgt :
      ∫ z, superpopFirstPickFreq gemWeights Nat.two_pos z
          ∂((superpopJointMeasure (gemMeasure (1 / 2) 1) gemWeights 2)[|{z |
            superpopFirstCount Nat.two_pos z.2 = 1}]) = 1 / 6 := by
    rw [gem_exactGoodTuring_eq (by norm_num) (by norm_num) (by norm_num)
      (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)]
    norm_num
  have hmid :
      ((ascPochhammer ℝ 1).eval (1 - 1 / 2) *
            (ascPochhammer ℝ (2 - 1)).eval (1 + 1 / 2) /
            (ascPochhammer ℝ 2).eval (1 + 1)) *
          ((ascPochhammer ℝ (2 - 1)).eval (1 + 1) /
            ((ascPochhammer ℝ (1 - 1)).eval (1 - 1 / 2) *
              (ascPochhammer ℝ (2 - 1)).eval (1 + 1))) = 1 / 8 := by
    norm_num [ascPochhammer_succ_eval, ascPochhammer_one, ascPochhammer_zero]
  refine ⟨gem_half_one_isPDSuperpopulation, hgt, hmid, ?_⟩
  rw [hmid, hgt]; norm_num

end Papers.arxiv_1901_09665
