module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Module

/-!
# Sample Error Decomposition, Target Functions, and Empirical Risk

This file formalizes the least-square error functional, the regular-conditional-kernel regression
function and its orthogonal `L^2` sample error decomposition, target risk minimizers over compact
convex hypothesis classes in `C(ℰ, V)`, the convexity variational inequality bounding `L^2(ρ_ℰ)`
distance by excess risk, and empirical least-square error functionals.

## Main declarations

* `Papers.arxiv_1911_05482.leastSquareError`: least-square error `ε(f) = ∫ ‖f(e) - c‖^2 dρ(e, c)`.
* `Papers.arxiv_1911_05482.regressionFunction`: conditional expectation `f_ρ(e) = ∫ c dρ(c | e)`
  defined via the disintegrating Markov kernel `ρ.condKernel`.
* `Papers.arxiv_1911_05482.leastSquareError_eq_add_regressionFunction`,
  `Papers.arxiv_1911_05482.leastSquareError_regressionFunction_le`: orthogonal `L^2` decomposition
  of `leastSquareError` around `regressionFunction` and global optimality of `regressionFunction`.
* `Papers.arxiv_1911_05482.IsTargetFunction`,
  `Papers.arxiv_1911_05482.exists_isTargetFunction`,
  `Papers.arxiv_1911_05482.integral_norm_sub_sq_le_leastSquareError_sub`: target minimizers
  `f_ℱ ∈ ℱ`, existence on nonempty compact `ℱ ⊆ C(ℰ, V)`, and convexity variational inequality.
* `Papers.arxiv_1911_05482.empiricalError`, `Papers.arxiv_1911_05482.IsEmpiricalTarget`,
  `Papers.arxiv_1911_05482.exists_isEmpiricalTarget`,
  `Papers.arxiv_1911_05482.continuous_empiricalError`,
  `Papers.arxiv_1911_05482.measurable_empiricalError`: empirical least-square error `ε_S(f)`,
  minimizer existence, continuity, and Borel measurability.

## Source correspondence

Corresponds to Definitions 15–17 and Proposition 4 in Section 3.4 ("Learning theory") of
`arXiv:1911.05482v1`.

## Formalization notes

In the display defining the empirical error `ε_S(f)` (Section 3.4, Definition 17), a trailing `dρ`
appears after the finite sample average `(1 / m) ∑_{i=1}^m ‖f(e_i) - c_i‖^2`; this typographical
remnant is omitted in `Papers.arxiv_1911_05482.empiricalError`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_1911_05482

/-! ### Least-square error -/

section LeastSquareError

variable {ℰ V : Type*} [MeasurableSpace ℰ] [SeminormedAddCommGroup V] [MeasurableSpace V]

/-- Least-square error `ε(f) = ∫ ‖f(e) - c‖^2 dρ(e, c)` of a function `f : ℰ → V` with respect to
a measure `ρ` on `ℰ × V`. -/
noncomputable def leastSquareError (ρ : Measure (ℰ × V)) (f : ℰ → V) : ℝ :=
  ∫ z, ‖f z.1 - z.2‖ ^ 2 ∂ρ

lemma leastSquareError_def (ρ : Measure (ℰ × V)) (f : ℰ → V) :
    leastSquareError ρ f = ∫ z, ‖f z.1 - z.2‖ ^ 2 ∂ρ :=
  rfl

/-- The least-square error is always nonnegative. -/
theorem leastSquareError_nonneg (ρ : Measure (ℰ × V)) (f : ℰ → V) :
    0 ≤ leastSquareError ρ f :=
  integral_nonneg fun _ ↦ sq_nonneg _

end LeastSquareError

/-! ### Regression function and sample error decomposition -/

section RegressionFunction

variable {ℰ V : Type*} [MeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Regression function `f_ρ(e) = ∫ c dρ(c | e)` associated with a finite measure `ρ` on `ℰ × V`,
defined via its regular conditional distribution `ρ.condKernel`. -/
noncomputable def regressionFunction (ρ : Measure (ℰ × V)) [IsFiniteMeasure ρ] (e : ℰ) : V :=
  ∫ c, c ∂(ρ.condKernel e)

lemma regressionFunction_def (ρ : Measure (ℰ × V)) [IsFiniteMeasure ρ] (e : ℰ) :
    regressionFunction ρ e = ∫ c, c ∂(ρ.condKernel e) :=
  rfl

/-- The regression function `regressionFunction ρ` is strongly measurable on `ℰ`. -/
theorem stronglyMeasurable_regressionFunction (ρ : Measure (ℰ × V)) [IsFiniteMeasure ρ] :
    StronglyMeasurable (regressionFunction ρ) :=
  stronglyMeasurable_id.integral_kernel

omit [BorelSpace V] in
/-- Pointwise fiberwise orthogonal decomposition on any probability measure `ν` on `V` with finite
second moment: `∫ ‖y - c‖^2 dν(c) = ‖y - ∫ c dν‖^2 + ∫ ‖(∫ c dν) - c‖^2 dν(c)`. -/
private lemma integral_norm_sub_sq_eq_add_mean {ν : Measure V} [IsProbabilityMeasure ν]
    (h_id : Integrable (fun c : V ↦ c) ν) (h_sq : Integrable (fun c : V ↦ ‖c‖ ^ 2) ν) (y : V) :
    ∫ c, ‖y - c‖ ^ 2 ∂ν = ‖y - ∫ c, c ∂ν‖ ^ 2 + ∫ c, ‖(∫ c, c ∂ν) - c‖ ^ 2 ∂ν := by
  set m : V := ∫ c, c ∂ν
  have hm_sub_sq : Integrable (fun c : V ↦ ‖m - c‖ ^ 2) ν := by
    have hexp : (fun c : V ↦ ‖m - c‖ ^ 2) =
        fun c : V ↦ (‖m‖ ^ 2 - 2 * ⟪m, c⟫_ℝ) + ‖c‖ ^ 2 := by ext c; exact norm_sub_sq_real m c
    rw [hexp]
    have hlin : Integrable (fun c : V ↦ ‖m‖ ^ 2 - 2 * ⟪m, c⟫_ℝ) ν :=
      (integrable_const _).sub (((innerSL ℝ m).integrable_comp h_id).const_mul 2)
    exact hlin.add h_sq
  have hcross_int : Integrable (fun c : V ↦ 2 * ⟪y - m, m - c⟫_ℝ) ν := by
    have hexp : (fun c : V ↦ 2 * ⟪y - m, m - c⟫_ℝ) =
        fun c : V ↦ 2 * ⟪y - m, m⟫_ℝ - 2 * ⟪y - m, c⟫_ℝ := by ext c; rw [inner_sub_right]; ring
    rw [hexp]
    exact (integrable_const _).sub (((innerSL ℝ (y - m)).integrable_comp h_id).const_mul 2)
  have hcross_zero : ∫ c, 2 * ⟪y - m, m - c⟫_ℝ ∂ν = 0 := by
    have hlin_int : Integrable (fun c : V ↦ 2 * (innerSL ℝ (y - m) c)) ν :=
      ((innerSL ℝ (y - m)).integrable_comp h_id).const_mul 2
    have hexp : (fun c : V ↦ 2 * ⟪y - m, m - c⟫_ℝ) =
        fun c : V ↦ 2 * ⟪y - m, m⟫_ℝ - 2 * (innerSL ℝ (y - m) c) := by
      ext c; simp only [innerSL_apply_apply, inner_sub_right]; ring
    rw [hexp, integral_sub (integrable_const _) hlin_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, ContinuousLinearMap.integral_comp_comm _ h_id]
    simp only [innerSL_apply_apply, m, sub_self]
  have hpt : (fun c : V ↦ ‖y - c‖ ^ 2) =
      fun c : V ↦ (‖y - m‖ ^ 2 + 2 * ⟪y - m, m - c⟫_ℝ) + ‖m - c‖ ^ 2 := by
    ext c; rw [show y - c = (y - m) + (m - c) by abel, norm_add_sq_real]
  have hint₁ : Integrable (fun c : V ↦ ‖y - m‖ ^ 2 + 2 * ⟪y - m, m - c⟫_ℝ) ν :=
    (integrable_const _).add hcross_int
  rw [hpt, integral_add hint₁ hm_sub_sq, integral_add (integrable_const _) hcross_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul, hcross_zero, add_zero]

/-- If the second coordinate is in `L^2(ρ)`, then `z ↦ regressionFunction ρ z.1` is also in
`L^2(ρ)`. -/
theorem memLp_regressionFunction {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) :
    MemLp (fun z : ℰ × V ↦ regressionFunction ρ z.1) 2 ρ := by
  have hc_int : Integrable Prod.snd ρ := hc.integrable one_le_two
  have hc_sq : Integrable (fun z : ℰ × V ↦ ‖z.2‖ ^ 2) ρ := hc.norm.integrable_sq
  have hsm : StronglyMeasurable (regressionFunction ρ) := stronglyMeasurable_regressionFunction ρ
  have h_fst_int : Integrable (fun e : ℰ ↦ ‖regressionFunction ρ e‖ ^ 2) ρ.fst := by
    refine hc_sq.integral_condKernel.mono' (hsm.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hc_int.condKernel_ae, hc_sq.condKernel_ae] with e he_id he_sq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 := integral_norm_sub_sq_eq_add_mean he_id he_sq 0
    simp only [zero_sub, norm_neg, ← regressionFunction_def] at h0
    have hnonneg : 0 ≤ ∫ c, ‖regressionFunction ρ e - c‖ ^ 2 ∂(ρ.condKernel e) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have h_comp_int : Integrable (fun z : ℰ × V ↦ ‖regressionFunction ρ z.1‖ ^ 2) ρ :=
    (integrable_map_measure (hsm.norm.pow 2).aestronglyMeasurable measurable_fst.aemeasurable).mp
      h_fst_int
  exact (memLp_two_iff_integrable_sq_norm
    (hsm.comp_measurable measurable_fst).aestronglyMeasurable).mpr h_comp_int

/-- Orthogonal `L^2` sample error decomposition around the regression function:
`ε(f) = ∫ ‖f(e) - f_ρ(e)‖^2 dρ_ℰ(e) + ε(f_ρ)`. -/
theorem leastSquareError_eq_add_regressionFunction {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    {f : ℰ → V} (hc : MemLp Prod.snd 2 ρ) (hf : MemLp (fun z : ℰ × V ↦ f z.1) 2 ρ) :
    leastSquareError ρ f =
      (∫ e, ‖f e - regressionFunction ρ e‖ ^ 2 ∂(ρ.map Prod.fst)) +
        leastSquareError ρ (regressionFunction ρ) := by
  have hc_int : Integrable Prod.snd ρ := hc.integrable one_le_two
  have hc_sq : Integrable (fun z : ℰ × V ↦ ‖z.2‖ ^ 2) ρ := hc.norm.integrable_sq
  have hreg_lp : MemLp (fun z : ℰ × V ↦ regressionFunction ρ z.1) 2 ρ :=
    memLp_regressionFunction hc
  have hf_sub_c : Integrable (fun z : ℰ × V ↦ ‖f z.1 - z.2‖ ^ 2) ρ :=
    (hf.sub hc).norm.integrable_sq
  have hreg_sub_c : Integrable (fun z : ℰ × V ↦ ‖regressionFunction ρ z.1 - z.2‖ ^ 2) ρ :=
    (hreg_lp.sub hc).norm.integrable_sq
  have hf_sub_reg_pair :
      Integrable (fun z : ℰ × V ↦ ‖f z.1 - regressionFunction ρ z.1‖ ^ 2) ρ :=
    (hf.sub hreg_lp).norm.integrable_sq
  have h_diff_int : Integrable (fun e : ℰ ↦ ‖f e - regressionFunction ρ e‖ ^ 2) ρ.fst := by
    have h1 := hf_sub_reg_pair.integral_condKernel
    simpa [integral_const, probReal_univ] using h1
  have h_rem_int :
      Integrable (fun e : ℰ ↦ ∫ c, ‖regressionFunction ρ e - c‖ ^ 2 ∂(ρ.condKernel e)) ρ.fst :=
    hreg_sub_c.integral_condKernel
  rw [leastSquareError_def, ← Measure.integral_condKernel hf_sub_c]
  have hae : ∀ᵐ e ∂ρ.fst, ∫ c, ‖f e - c‖ ^ 2 ∂(ρ.condKernel e) =
      ‖f e - regressionFunction ρ e‖ ^ 2 +
        ∫ c, ‖regressionFunction ρ e - c‖ ^ 2 ∂(ρ.condKernel e) := by
    filter_upwards [hc_int.condKernel_ae, hc_sq.condKernel_ae] with e he_id he_sq
    simpa [regressionFunction_def] using integral_norm_sub_sq_eq_add_mean he_id he_sq (f e)
  rw [integral_congr_ae hae, integral_add h_diff_int h_rem_int,
    Measure.integral_condKernel hreg_sub_c, ← leastSquareError_def]
  rfl

/-- The regression function `regressionFunction ρ` globally minimizes `leastSquareError ρ` over all
`f : ℰ → V` with `z ↦ f z.1` in `L^2(ρ)`. -/
theorem leastSquareError_regressionFunction_le {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    {f : ℰ → V} (hc : MemLp Prod.snd 2 ρ) (hf : MemLp (fun z : ℰ × V ↦ f z.1) 2 ρ) :
    leastSquareError ρ (regressionFunction ρ) ≤ leastSquareError ρ f := by
  rw [leastSquareError_eq_add_regressionFunction hc hf]
  have hnonneg : 0 ≤ ∫ e, ‖f e - regressionFunction ρ e‖ ^ 2 ∂(ρ.map Prod.fst) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

end RegressionFunction

/-! ### Target function, convexity variational inequality, and empirical risk minimization -/

section TargetAndEmpiricalDefs

/-- Predicate asserting that `f_ℱ ∈ ℱ` minimizes `leastSquareError ρ` over a hypothesis class
`ℱ ⊆ C(ℰ, V)`. -/
def IsTargetFunction {ℰ V : Type*} [TopologicalSpace ℰ] [MeasurableSpace ℰ]
    [SeminormedAddCommGroup V] [MeasurableSpace V]
    (ρ : Measure (ℰ × V)) (ℱ : Set C(ℰ, V)) (f_ℱ : C(ℰ, V)) : Prop :=
  f_ℱ ∈ ℱ ∧ ∀ f ∈ ℱ, leastSquareError ρ f_ℱ ≤ leastSquareError ρ f

lemma isTargetFunction_def {ℰ V : Type*} [TopologicalSpace ℰ] [MeasurableSpace ℰ]
    [SeminormedAddCommGroup V] [MeasurableSpace V]
    (ρ : Measure (ℰ × V)) (ℱ : Set C(ℰ, V)) (f_ℱ : C(ℰ, V)) :
    IsTargetFunction ρ ℱ f_ℱ ↔
      f_ℱ ∈ ℱ ∧ ∀ f ∈ ℱ, leastSquareError ρ f_ℱ ≤ leastSquareError ρ f :=
  Iff.rfl

@[simp, grind =]
lemma isTargetFunction_iff {ℰ V : Type*} [TopologicalSpace ℰ] [MeasurableSpace ℰ]
    [SeminormedAddCommGroup V] [MeasurableSpace V]
    (ρ : Measure (ℰ × V)) (ℱ : Set C(ℰ, V)) (f_ℱ : C(ℰ, V)) :
    IsTargetFunction ρ ℱ f_ℱ ↔
      f_ℱ ∈ ℱ ∧ ∀ f ∈ ℱ, leastSquareError ρ f_ℱ ≤ leastSquareError ρ f :=
  Iff.rfl

/-- Empirical least-square error `ε_S(f) = m⁻¹ ∑_{k=1}^m ‖f(e_k) - c_k‖^2` on an `m`-sample `S`. -/
noncomputable def empiricalError {ℰ V : Type*} [SeminormedAddCommGroup V] {m : ℕ}
    (S : Fin m → ℰ × V) (f : ℰ → V) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin m, ‖f (S k).1 - (S k).2‖ ^ 2

lemma empiricalError_def {ℰ V : Type*} [SeminormedAddCommGroup V] {m : ℕ}
    (S : Fin m → ℰ × V) (f : ℰ → V) :
    empiricalError S f = (m : ℝ)⁻¹ * ∑ k : Fin m, ‖f (S k).1 - (S k).2‖ ^ 2 :=
  rfl

/-- The empirical error is always nonnegative. -/
theorem empiricalError_nonneg {ℰ V : Type*} [SeminormedAddCommGroup V] {m : ℕ}
    (S : Fin m → ℰ × V) (f : ℰ → V) :
    0 ≤ empiricalError S f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Predicate asserting that `f_S ∈ ℱ` minimizes `empiricalError S` over `ℱ ⊆ C(ℰ, V)`. -/
def IsEmpiricalTarget {ℰ V : Type*} [TopologicalSpace ℰ] [SeminormedAddCommGroup V] {m : ℕ}
    (S : Fin m → ℰ × V) (ℱ : Set C(ℰ, V)) (f_S : C(ℰ, V)) : Prop :=
  f_S ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalError S f_S ≤ empiricalError S f

lemma isEmpiricalTarget_def {ℰ V : Type*} [TopologicalSpace ℰ] [SeminormedAddCommGroup V] {m : ℕ}
    (S : Fin m → ℰ × V) (ℱ : Set C(ℰ, V)) (f_S : C(ℰ, V)) :
    IsEmpiricalTarget S ℱ f_S ↔
      f_S ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalError S f_S ≤ empiricalError S f :=
  Iff.rfl

@[simp, grind =]
lemma isEmpiricalTarget_iff {ℰ V : Type*} [TopologicalSpace ℰ] [SeminormedAddCommGroup V] {m : ℕ}
    (S : Fin m → ℰ × V) (ℱ : Set C(ℰ, V)) (f_S : C(ℰ, V)) :
    IsEmpiricalTarget S ℱ f_S ↔
      f_S ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalError S f_S ≤ empiricalError S f :=
  Iff.rfl

/-- For fixed sample `S`, `f ↦ empiricalError S f` is continuous on `C(ℰ, V)`. -/
theorem continuous_empiricalError {ℰ V : Type*} [TopologicalSpace ℰ] [SeminormedAddCommGroup V]
    {m : ℕ} (S : Fin m → ℰ × V) :
    Continuous (fun f : C(ℰ, V) ↦ empiricalError S f) := by
  unfold empiricalError
  refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
  exact (((continuous_eval_const (S k).1).sub continuous_const).norm.pow 2)

/-- Every nonempty compact family `ℱ ⊆ C(ℰ, V)` admits an empirical target minimizer for every
sample `S`. -/
theorem exists_isEmpiricalTarget {ℰ V : Type*} [TopologicalSpace ℰ] [SeminormedAddCommGroup V]
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) {m : ℕ}
    (S : Fin m → ℰ × V) :
    ∃ f_S, IsEmpiricalTarget S ℱ f_S := by
  obtain ⟨f_S, hf_mem, hf_min⟩ :=
    hℱ_comp.exists_isMinOn hℱ_ne (continuous_empiricalError S).continuousOn
  exact ⟨f_S, hf_mem, fun f hf ↦ hf_min hf⟩

/-- For fixed `f : C(ℰ, V)`, `S ↦ empiricalError S f` is measurable on `Fin m → ℰ × V`. -/
theorem measurable_empiricalError {ℰ V : Type*} [TopologicalSpace ℰ] [MeasurableSpace ℰ]
    [OpensMeasurableSpace ℰ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (m : ℕ) (f : C(ℰ, V)) :
    Measurable (fun S : Fin m → ℰ × V ↦ empiricalError S f) := by
  unfold empiricalError
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
  have h1 : Measurable (fun S : Fin m → ℰ × V ↦ (f : ℰ → V) (S k).1) :=
    f.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply k))
  have h2 : Measurable (fun S : Fin m → ℰ × V ↦ (S k).2) :=
    measurable_snd.comp (measurable_pi_apply k)
  exact ((h1.sub h2).norm).pow_const 2

private lemma abs_norm_sub_sq_sub_le {V : Type*} [SeminormedAddCommGroup V] (u v c : V) :
    |‖u - c‖ ^ 2 - ‖v - c‖ ^ 2| ≤ (‖u - c‖ + ‖v - c‖) * ‖u - v‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u - c‖ + ‖v - c‖)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |‖u - c‖ - ‖v - c‖| ≤ ‖(u - c) - (v - c)‖ := abs_norm_sub_norm_le _ _
    _ = ‖u - v‖ := by congr 1; abel

end TargetAndEmpiricalDefs

section CompactSetting

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma memLp_continuousMap_fst (ρ : Measure (ℰ × V)) [IsFiniteMeasure ρ] (f : C(ℰ, V)) :
    MemLp (fun z : ℰ × V ↦ f z.1) 2 ρ :=
  MemLp.of_bound (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun z ↦ f.norm_coe_le_norm z.1)

private lemma integrable_norm_sub_sq_continuousMap {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) (f : C(ℰ, V)) :
    Integrable (fun z : ℰ × V ↦ ‖(f : ℰ → V) z.1 - z.2‖ ^ 2) ρ :=
  ((memLp_continuousMap_fst ρ f).sub hc).norm.integrable_sq

/-- On `C(ℰ, V)` for compact `ℰ`, `f ↦ leastSquareError ρ f` is continuous whenever `ρ` is finite
and has finite second moment in its second coordinate. -/
theorem continuous_leastSquareError {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) :
    Continuous (fun f : C(ℰ, V) ↦ leastSquareError ρ f) := by
  rw [Metric.continuous_iff]
  intro g ε hε
  have hc_int : Integrable (fun z : ℰ × V ↦ ‖z.2‖) ρ := (hc.integrable one_le_two).norm
  set K : ℝ := ρ.real Set.univ * (2 * ‖g‖ + 1) + 2 * ∫ z, ‖z.2‖ ∂ρ + 1
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ ρ.real Set.univ * (2 * ‖g‖ + 1) := by positivity
    have h2 : 0 ≤ 2 * ∫ z, ‖z.2‖ ∂ρ :=
      mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _)
    linarith
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun f hfg ↦ ?_⟩
  have hfg1 : ‖f - g‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact hfg.le.trans (min_le_left _ _)
  have hfnorm : ‖f‖ ≤ ‖g‖ + 1 := by
    calc
      ‖f‖ = ‖(f - g) + g‖ := by congr 1; abel
      _ ≤ ‖f - g‖ + ‖g‖ := norm_add_le _ _
      _ ≤ ‖g‖ + 1 := by linarith
  have hdiff : leastSquareError ρ f - leastSquareError ρ g =
      ∫ z, (‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2) ∂ρ := by
    rw [leastSquareError_def, leastSquareError_def,
      ← integral_sub (integrable_norm_sub_sq_continuousMap hc f)
        (integrable_norm_sub_sq_continuousMap hc g)]
  rw [Real.dist_eq, hdiff]
  have hdom_int : Integrable (fun z : ℰ × V ↦ ‖f - g‖ * ((2 * ‖g‖ + 1) + 2 * ‖z.2‖)) ρ :=
    ((integrable_const _).add (hc_int.const_mul 2)).const_mul ‖f - g‖
  have hpt : ∀ z : ℰ × V,
      ‖‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2‖ ≤
        ‖f - g‖ * ((2 * ‖g‖ + 1) + 2 * ‖z.2‖) := by
    intro z
    rw [Real.norm_eq_abs]
    have hsum : ‖(f : ℰ → V) z.1 - z.2‖ + ‖(g : ℰ → V) z.1 - z.2‖ ≤
        (2 * ‖g‖ + 1) + 2 * ‖z.2‖ := by
      have hf1 : ‖(f : ℰ → V) z.1 - z.2‖ ≤ ‖(f : ℰ → V) z.1‖ + ‖z.2‖ := norm_sub_le _ _
      have hg1 : ‖(g : ℰ → V) z.1 - z.2‖ ≤ ‖(g : ℰ → V) z.1‖ + ‖z.2‖ := norm_sub_le _ _
      have hf2 : ‖(f : ℰ → V) z.1‖ ≤ ‖g‖ + 1 := (f.norm_coe_le_norm z.1).trans hfnorm
      have hg2 : ‖(g : ℰ → V) z.1‖ ≤ ‖g‖ := g.norm_coe_le_norm z.1
      linarith
    have hsub : ‖(f : ℰ → V) z.1 - g z.1‖ ≤ ‖f - g‖ := (f - g).norm_coe_le_norm z.1
    calc
      |‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2|
        ≤ (‖(f : ℰ → V) z.1 - z.2‖ + ‖(g : ℰ → V) z.1 - z.2‖) * ‖(f : ℰ → V) z.1 - g z.1‖ :=
          abs_norm_sub_sq_sub_le _ _ _
      _ ≤ ((2 * ‖g‖ + 1) + 2 * ‖z.2‖) * ‖f - g‖ :=
          mul_le_mul hsum hsub (norm_nonneg _) (by positivity)
      _ = ‖f - g‖ * ((2 * ‖g‖ + 1) + 2 * ‖z.2‖) := mul_comm _ _
  have hint_bound :
      |∫ z, (‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2) ∂ρ| ≤
        ‖f - g‖ * (ρ.real Set.univ * (2 * ‖g‖ + 1) + 2 * ∫ z, ‖z.2‖ ∂ρ) := by
    calc
      |∫ z, (‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2) ∂ρ|
        ≤ ∫ z, ‖‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2‖ ∂ρ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun z : ℰ × V ↦
              ‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2
      _ ≤ ∫ z, ‖f - g‖ * ((2 * ‖g‖ + 1) + 2 * ‖z.2‖) ∂ρ :=
          integral_mono
            ((integrable_norm_sub_sq_continuousMap hc f).sub
              (integrable_norm_sub_sq_continuousMap hc g)).norm
            hdom_int hpt
      _ = ‖f - g‖ * (ρ.real Set.univ * (2 * ‖g‖ + 1) + 2 * ∫ z, ‖z.2‖ ∂ρ) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hc_int.const_mul 2),
            integral_const, smul_eq_mul, integral_const_mul]
  have hfg_lt : ‖f - g‖ < ε / K := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le hfg (min_le_right _ _)
  calc
    |∫ z, (‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(g : ℰ → V) z.1 - z.2‖ ^ 2) ∂ρ|
      ≤ ‖f - g‖ * K := by
        refine hint_bound.trans ?_
        exact mul_le_mul_of_nonneg_left (by simp [K]) (norm_nonneg _)
    _ < (ε / K) * K := mul_lt_mul_of_pos_right hfg_lt hK_pos
    _ = ε := div_mul_cancel₀ ε hK_pos.ne'

/-- Every nonempty compact family `ℱ ⊆ C(ℰ, V)` admits a target function minimizing
`leastSquareError ρ` whenever `ρ` is finite with square-integrable second coordinate. -/
theorem exists_isTargetFunction {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) :
    ∃ f_ℱ, IsTargetFunction ρ ℱ f_ℱ := by
  obtain ⟨f_ℱ, hf_mem, hf_min⟩ :=
    hℱ_comp.exists_isMinOn hℱ_ne (continuous_leastSquareError hc).continuousOn
  exact ⟨f_ℱ, hf_mem, fun f hf ↦ hf_min hf⟩

/-- **Convexity variational inequality**: if `ℱ ⊆ C(ℰ, V)` is convex and `f_ℱ` is a target
function for `ℱ`, then for every `f ∈ ℱ`,
`∫ ‖f(e) - f_ℱ(e)‖^2 dρ_ℰ(e) ≤ ε(f) - ε(f_ℱ)`. -/
theorem integral_norm_sub_sq_le_leastSquareError_sub {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) {ℱ : Set C(ℰ, V)} (hℱ_conv : Convex ℝ ℱ)
    {f_ℱ f : C(ℰ, V)} (htarget : IsTargetFunction ρ ℱ f_ℱ) (hf : f ∈ ℱ) :
    (∫ e, ‖(f : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst)) ≤
      leastSquareError ρ f - leastSquareError ρ f_ℱ := by
  set I : ℝ := ∫ e, ‖(f : ℰ → V) e - f_ℱ e‖ ^ 2 ∂(ρ.map Prod.fst)
  set D : ℝ := leastSquareError ρ f - leastSquareError ρ f_ℱ
  have hI_eq : I = ∫ z, ‖(f : ℰ → V) z.1 - f_ℱ z.1‖ ^ 2 ∂ρ := by
    exact integral_map measurable_fst.aemeasurable
      (f := fun e : ℰ ↦ ‖(f : ℰ → V) e - f_ℱ e‖ ^ 2)
      (((f - f_ℱ).continuous.norm.pow 2).aestronglyMeasurable)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hD_nonneg : 0 ≤ D := sub_nonneg.mpr (htarget.2 f hf)
  have ht_ineq : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * I ≤ D := by
    intro t ht0 ht1
    set g : C(ℰ, V) := (1 - t) • f_ℱ + t • f
    have hg_mem : g ∈ ℱ :=
      hℱ_conv htarget.1 hf (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hg_ge : 0 ≤ leastSquareError ρ g - leastSquareError ρ f_ℱ :=
      sub_nonneg.mpr (htarget.2 g hg_mem)
    have hpt : (fun z : ℰ × V ↦ ‖(g : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(f_ℱ : ℰ → V) z.1 - z.2‖ ^ 2) =
        fun z : ℰ × V ↦
          t * (‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(f_ℱ : ℰ → V) z.1 - z.2‖ ^ 2) -
            t * (1 - t) * ‖(f : ℰ → V) z.1 - f_ℱ z.1‖ ^ 2 := by
      ext z
      set u : V := (f_ℱ : ℰ → V) z.1 - z.2
      set w : V := (f : ℰ → V) z.1 - f_ℱ z.1
      have hgz : (g : ℰ → V) z.1 - z.2 = u + t • w := by
        simp only [g, u, w, ContinuousMap.add_apply, ContinuousMap.smul_apply]
        module
      have hfz : (f : ℰ → V) z.1 - z.2 = u + w := by
        simp only [u, w]
        abel
      rw [hgz, hfz, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hint_f : Integrable
        (fun z : ℰ × V ↦ ‖(f : ℰ → V) z.1 - z.2‖ ^ 2 - ‖(f_ℱ : ℰ → V) z.1 - z.2‖ ^ 2) ρ :=
      (integrable_norm_sub_sq_continuousMap hc f).sub
        (integrable_norm_sub_sq_continuousMap hc f_ℱ)
    have hint_w : Integrable (fun z : ℰ × V ↦ ‖(f : ℰ → V) z.1 - f_ℱ z.1‖ ^ 2) ρ :=
      ((memLp_continuousMap_fst ρ f).sub (memLp_continuousMap_fst ρ f_ℱ)).norm.integrable_sq
    have hident : leastSquareError ρ g - leastSquareError ρ f_ℱ =
        t * D - t * (1 - t) * I := by
      rw [leastSquareError_def, leastSquareError_def,
        ← integral_sub (integrable_norm_sub_sq_continuousMap hc g)
          (integrable_norm_sub_sq_continuousMap hc f_ℱ),
        hpt, integral_sub (hint_f.const_mul t) (hint_w.const_mul (t * (1 - t))),
        integral_const_mul, integral_const_mul,
        integral_sub (integrable_norm_sub_sq_continuousMap hc f)
          (integrable_norm_sub_sq_continuousMap hc f_ℱ),
        ← leastSquareError_def, ← leastSquareError_def, ← hI_eq]
    rw [hident] at hg_ge
    nlinarith
  rcases hI_nonneg.eq_or_lt with hI0 | hI_pos
  · linarith
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set t : ℝ := min (1 / 2) (ε / (2 * I))
    have ht0 : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1 : (1 - t) * I ≤ D := ht_ineq t ht0 ht1
    have htI : t * I < ε := by
      calc
        t * I ≤ (ε / (2 * I)) * I :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hI_pos.le
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    linarith


end CompactSetting

end Papers.arxiv_1911_05482
