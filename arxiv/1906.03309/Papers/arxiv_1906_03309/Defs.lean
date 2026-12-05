module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Yan Xu, "An optimal
   transport problem with backward martingale constraints motivated by insider trading",
   arXiv:1906.03309, https://arxiv.org/abs/1906.03309, DOI: https://doi.org/10.1214/21-aap1678.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Core Definitions for Backward Martingale Optimal Transport (`arXiv:1906.03309`)

Shared definitions, measurability/integrability lemmas, Minty 1-Lipschitz parametrization of
maximal monotone sets in `ℝ × ℝ`, and non-`@[expose]` API for Kramkov–Xu's backward martingale
optimal transport problem, dual functions `φ_G` and `ψ_G`, `𝓓`-regularity, optimal maps, and
insider-trading equilibria.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### 1. Covariance-Type Cost and Planar Euclidean Norm -/

/-- Covariance-type transport cost $c(x, y) = (x_1 - y_1)(x_2 - y_2)$ on $\mathbb{R}^2$. -/
def cost (x y : ℝ × ℝ) : ℝ :=
  (x.1 - y.1) * (x.2 - y.2)

/-- Definitional unfolding of `cost`. -/
theorem cost_def (x y : ℝ × ℝ) : cost x y = (x.1 - y.1) * (x.2 - y.2) := (rfl)

/-- Evaluation of `cost` in coordinates. -/
@[simp] theorem cost_apply (x y : ℝ × ℝ) : cost x y = (x.1 - y.1) * (x.2 - y.2) := (rfl)

/-- Symmetry of the covariance-type cost: `c(x, y) = c(y, x)`. -/
theorem cost_comm (x y : ℝ × ℝ) : cost x y = cost y x := by
  simp only [cost_apply]; ring

/-- Vanishing of `cost` on the diagonal: `c(x, x) = 0`. -/
theorem cost_self (x : ℝ × ℝ) : cost x x = 0 := by
  simp only [cost_apply, sub_self, mul_zero]

/-- Continuity of `cost` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
theorem continuous_cost : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ cost z.1 z.2) := by
  simp only [cost_apply]
  fun_prop

/-- Measurability of `cost` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
theorem measurable_cost : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ cost z.1 z.2) :=
  continuous_cost.measurable

/-- Bilinear expansion `c(x, y) = y₁ y₂ - (x₁ y₂ + x₂ y₁ - x₁ x₂)`. -/
theorem cost_eq_sub_linear (x y : ℝ × ℝ) :
    cost x y = y.1 * y.2 - (x.1 * y.2 + x.2 * y.1 - x.1 * x.2) := by
  simp only [cost_apply]; ring

/-- Squared Euclidean norm $x_1^2 + x_2^2$ on $\mathbb{R}^2$. -/
def euclidNormSq (x : ℝ × ℝ) : ℝ :=
  x.1 ^ 2 + x.2 ^ 2

/-- Definitional unfolding of `euclidNormSq`. -/
theorem euclidNormSq_def (x : ℝ × ℝ) : euclidNormSq x = x.1 ^ 2 + x.2 ^ 2 := (rfl)

/-- Evaluation of `euclidNormSq` in coordinates. -/
@[simp] theorem euclidNormSq_apply (x : ℝ × ℝ) : euclidNormSq x = x.1 ^ 2 + x.2 ^ 2 := (rfl)

/-- Euclidean norm $\sqrt{x_1^2 + x_2^2}$ on $\mathbb{R}^2$. -/
def euclidNorm (x : ℝ × ℝ) : ℝ :=
  Real.sqrt (euclidNormSq x)

/-- Definitional unfolding of `euclidNorm`. -/
theorem euclidNorm_def (x : ℝ × ℝ) : euclidNorm x = Real.sqrt (euclidNormSq x) := (rfl)

/-- Evaluation of `euclidNorm`. -/
@[simp] theorem euclidNorm_apply (x : ℝ × ℝ) :
    euclidNorm x = Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := (rfl)

theorem euclidNormSq_nonneg (x : ℝ × ℝ) : 0 ≤ euclidNormSq x := by
  simp only [euclidNormSq_apply]; positivity

theorem euclidNorm_nonneg (x : ℝ × ℝ) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

theorem sq_euclidNorm (x : ℝ × ℝ) : euclidNorm x ^ 2 = euclidNormSq x := by
  rw [euclidNorm_def]
  exact Real.sq_sqrt (euclidNormSq_nonneg x)

theorem continuous_euclidNormSq : Continuous euclidNormSq := by
  have h : euclidNormSq = fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2 := funext euclidNormSq_def
  rw [h]
  fun_prop

theorem continuous_euclidNorm : Continuous euclidNorm := by
  have h : euclidNorm = fun x : ℝ × ℝ ↦ Real.sqrt (euclidNormSq x) := funext euclidNorm_def
  rw [h]
  exact continuous_euclidNormSq.sqrt

theorem norm_sq_le_euclidNormSq (x : ℝ × ℝ) : ‖x‖ ^ 2 ≤ euclidNormSq x := by
  have h1 : |x.1| ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x.2])
  have h2 : |x.2| ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x.1])
  have hnorm : ‖x‖ = max |x.1| |x.2| := Prod.norm_def x
  rw [hnorm]
  calc (max |x.1| |x.2|) ^ 2 ≤ (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ 2 := by
        gcongr; exact max_le h1 h2
    _ = euclidNormSq x := Real.sq_sqrt (euclidNormSq_nonneg x)

theorem euclidNormSq_le_two_mul_norm_sq (x : ℝ × ℝ) : euclidNormSq x ≤ 2 * ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ = max |x.1| |x.2| := Prod.norm_def x
  have h1 : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs x.1, hnorm]
    gcongr; exact le_max_left _ _
  have h2 : x.2 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs x.2, hnorm]
    gcongr; exact le_max_right _ _
  simp only [euclidNormSq_apply]
  linarith

theorem abs_cost_le_euclidNormSq (x y : ℝ × ℝ) :
    |cost x y| ≤ euclidNormSq x + euclidNormSq y := by
  have h1 : |(x.1 - y.1) * (x.2 - y.2)| ≤ ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x.1 - y.1| - |x.2 - y.2|), sq_abs (x.1 - y.1), sq_abs (x.2 - y.2)]
  have h2 : (x.1 - y.1) ^ 2 ≤ 2 * (x.1 ^ 2 + y.1 ^ 2) := by nlinarith [sq_nonneg (x.1 + y.1)]
  have h3 : (x.2 - y.2) ^ 2 ≤ 2 * (x.2 ^ 2 + y.2 ^ 2) := by nlinarith [sq_nonneg (x.2 + y.2)]
  simp only [cost_apply, euclidNormSq_apply]
  linarith

theorem hasFiniteMoment_two_iff_integrable_euclidNormSq (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] : TauCeti.HasFiniteMoment 2 μ ↔ Integrable euclidNormSq μ := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ × ℝ))
    measurable_edist_right.aestronglyMeasurable]
  have htwo0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htwoTop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hae_edist : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ edist (0 : ℝ × ℝ) x) μ :=
    measurable_edist_right.aestronglyMeasurable
  have hae_id : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ x) μ :=
    continuous_id.aestronglyMeasurable
  have hmem_edist : MemLp (fun x : ℝ × ℝ ↦ edist (0 : ℝ × ℝ) x) 2 μ ↔
      MemLp (fun x : ℝ × ℝ ↦ x) 2 μ := by
    change eLpNorm (fun x : ℝ × ℝ ↦ edist (0 : ℝ × ℝ) x) 2 μ < ∞ ↔
      eLpNorm (fun x : ℝ × ℝ ↦ x) 2 μ < ∞
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top htwo0 htwoTop hae_edist,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top htwo0 htwoTop hae_id]
    simp only [eNorm_eq_self, edist_zero_left, eNorm_eq_nnNorm]
  rw [hmem_edist, memLp_two_iff_integrable_sq_norm hae_id]
  constructor
  · intro h
    refine (h.const_mul 2).mono' continuous_euclidNormSq.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (euclidNormSq_nonneg x)]
    exact euclidNormSq_le_two_mul_norm_sq x
  · intro h
    refine h.mono' (by fun_prop : Continuous fun x : ℝ × ℝ ↦ ‖x‖ ^ 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_le_euclidNormSq x

/-! ### 2. Backward Martingale Plans, `Gamma`, and `IsOptimalPlan` -/

/-- A probability measure $\gamma$ on $\mathbb{R}^2 \times \mathbb{R}^2$ is a martingale plan if
it has finite second moments and $\gamma(y \mid x) = x$. -/
def IsMartingaleMeasure (γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  IsProbabilityMeasure γ ∧ TauCeti.HasFiniteMoment 2 γ ∧
    γ[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[γ] Prod.fst

/-- Definitional unfolding of `IsMartingaleMeasure`. -/
theorem isMartingaleMeasure_def (γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) :
    IsMartingaleMeasure γ ↔
      IsProbabilityMeasure γ ∧ TauCeti.HasFiniteMoment 2 γ ∧
        γ[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[γ] Prod.fst :=
  Iff.rfl

/-- Family $\Gamma(\nu)$ of backward martingale plans with $y$-marginal $\nu$. -/
def Gamma (ν : Measure (ℝ × ℝ)) : Set (Measure ((ℝ × ℝ) × (ℝ × ℝ))) :=
  {γ | IsMartingaleMeasure γ ∧ γ.snd = ν}

/-- Membership in `Gamma ν`. -/
@[simp] theorem mem_Gamma_iff {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))} :
    γ ∈ Gamma ν ↔ IsMartingaleMeasure γ ∧ γ.snd = ν := Iff.rfl

/-- View of $\Gamma(\nu)$ inside `TauCeti.WassersteinSpace 2 ((ℝ × ℝ) × (ℝ × ℝ))`. -/
def GammaW2 (ν : TauCeti.WassersteinSpace 2 (ℝ × ℝ)) :
    Set (TauCeti.WassersteinSpace 2 ((ℝ × ℝ) × (ℝ × ℝ))) :=
  {γ | ((γ : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ))) : Measure ((ℝ × ℝ) × (ℝ × ℝ))) ∈
    Gamma ((ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ))}

/-- Membership in `GammaW2 ν`. -/
@[simp] theorem mem_GammaW2_iff {ν : TauCeti.WassersteinSpace 2 (ℝ × ℝ)}
    {γ : TauCeti.WassersteinSpace 2 ((ℝ × ℝ) × (ℝ × ℝ))} :
    γ ∈ GammaW2 ν ↔
      ((γ : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ))) : Measure ((ℝ × ℝ) × (ℝ × ℝ))) ∈
        Gamma ((ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) :=
  Iff.rfl

/-- A measure $\gamma$ is an optimal plan for problem (5) with target marginal $\nu$. -/
def IsOptimalPlan (ν : Measure (ℝ × ℝ)) (γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  γ ∈ Gamma ν ∧ ∀ ζ ∈ Gamma ν, ∫ z, cost z.1 z.2 ∂γ ≤ ∫ z, cost z.1 z.2 ∂ζ

/-- Definitional unfolding of `IsOptimalPlan`. -/
theorem isOptimalPlan_def (ν : Measure (ℝ × ℝ)) (γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) :
    IsOptimalPlan ν γ ↔
      γ ∈ Gamma ν ∧ ∀ ζ ∈ Gamma ν, ∫ z, cost z.1 z.2 ∂γ ≤ ∫ z, cost z.1 z.2 ∂ζ :=
  Iff.rfl

namespace IsMartingaleMeasure

theorem isProbabilityMeasure {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : IsProbabilityMeasure γ := hγ.1

theorem hasFiniteMoment {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : TauCeti.HasFiniteMoment 2 γ := hγ.2.1

theorem condExp_snd_ae_eq {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) :
    γ[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[γ] Prod.fst := hγ.2.2

theorem memLp_id {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : MemLp id 2 γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  exact hγ.hasFiniteMoment.memLp_id

theorem memLp_fst {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : MemLp Prod.fst 2 γ :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp_memLp' hγ.memLp_id

theorem memLp_snd {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : MemLp Prod.snd 2 γ :=
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp_memLp' hγ.memLp_id

theorem integrable_fst {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : Integrable Prod.fst γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  exact hγ.memLp_fst.integrable one_le_two

theorem integrable_snd {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : Integrable Prod.snd γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  exact hγ.memLp_snd.integrable one_le_two

theorem integrable_euclidNormSq_fst {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : Integrable (fun z ↦ euclidNormSq z.1) γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.1) 2 γ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hγ.memLp_fst
  have h2 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.2) 2 γ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hγ.memLp_fst
  simpa only [euclidNormSq_apply, Pi.add_def] using (h1.integrable_sq).add (h2.integrable_sq)

theorem integrable_euclidNormSq_snd {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : Integrable (fun z ↦ euclidNormSq z.2) γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1) 2 γ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hγ.memLp_snd
  have h2 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2) 2 γ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hγ.memLp_snd
  simpa only [euclidNormSq_apply, Pi.add_def] using (h1.integrable_sq).add (h2.integrable_sq)

theorem integrable_cost {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : Integrable (fun z ↦ cost z.1 z.2) γ := by
  refine (hγ.integrable_euclidNormSq_fst.add hγ.integrable_euclidNormSq_snd).mono'
    continuous_cost.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, Pi.add_apply]
  exact abs_cost_le_euclidNormSq z.1 z.2

theorem integrable_fst_prod {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : Integrable (fun z ↦ z.1.1 * z.1.2) γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.1) 2 γ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hγ.memLp_fst
  have h2 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.2) 2 γ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hγ.memLp_fst
  exact h1.integrable_mul h2

theorem integrable_snd_prod {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) : Integrable (fun z ↦ z.2.1 * z.2.2) γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1) 2 γ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hγ.memLp_snd
  have h2 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2) 2 γ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hγ.memLp_snd
  exact h1.integrable_mul h2

theorem integral_comp_fst_smul_sub_eq_zero {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsMartingaleMeasure γ) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    ∫ z, f z.1 • (z.2 - z.1) ∂γ = 0 := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hbdd
  let m₁ : MeasurableSpace ((ℝ × ℝ) × (ℝ × ℝ)) :=
    MeasurableSpace.comap Prod.fst Prod.instMeasurableSpace
  have hm₁ : m₁ ≤ Prod.instMeasurableSpace :=
    @Measurable.comap_le ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ) Prod.instMeasurableSpace
      Prod.instMeasurableSpace Prod.fst measurable_fst
  have hfm : StronglyMeasurable[m₁] (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ f z.1) :=
    (hf.comp (measurable_iff_comap_le.2 le_rfl)).stronglyMeasurable
  have hsub_int : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2 - z.1) γ :=
    hγ.integrable_snd.sub hγ.integrable_fst
  have hint : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ f z.1 • (z.2 - z.1)) γ := by
    refine (hsub_int.norm.const_mul C).mono'
      ((hf.comp measurable_fst).aestronglyMeasurable.smul hsub_int.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg _)
  have hce_smul : γ[fun z ↦ f z.1 • (z.2 - z.1) | m₁] =ᵐ[γ]
      fun z ↦ f z.1 • γ[fun z ↦ z.2 - z.1 | m₁] z :=
    condExp_smul_of_aestronglyMeasurable_left (m := m₁) hfm.aestronglyMeasurable hint hsub_int
  have hce_sub : γ[fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2 - z.1 | m₁] =ᵐ[γ] 0 := by
    have hfun : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2 - z.1) = Prod.snd - Prod.fst :=
      funext fun z ↦ (Pi.sub_apply _ _ z).symm
    have h1 := condExp_sub hγ.integrable_snd hγ.integrable_fst m₁
    have h2 : γ[Prod.fst | m₁] =ᵐ[γ] Prod.fst :=
      EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hm₁
        ((measurable_iff_comap_le (f := Prod.fst)).2 le_rfl).stronglyMeasurable hγ.integrable_fst
    filter_upwards [h1, hγ.condExp_snd_ae_eq, h2] with z hz hzs hzf
    simp only [Pi.zero_apply, Pi.sub_apply] at hz hzs hzf ⊢
    change γ[(fun w ↦ w.2 - w.1) | m₁] z = 0
    rw [hfun, hz, hzs, hzf, sub_self]
  rw [← integral_condExp hm₁]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hce_smul, hce_sub] with z hz1 hz2
  simp only [Pi.zero_apply] at hz2 ⊢
  rw [hz1, hz2, smul_zero]

end IsMartingaleMeasure

/-! ### 3. Monotone Sets, Maximal Monotone Sets, and Dual Functions -/

/-- A subset $G \subseteq \mathbb{R}^2$ is monotone if $(r_1 - s_1)(r_2 - s_2) \ge 0$ for all
$r, s \in G$. -/
def IsMonotoneSet (G : Set (ℝ × ℝ)) : Prop :=
  ∀ r ∈ G, ∀ s ∈ G, 0 ≤ cost r s

/-- Definitional unfolding of `IsMonotoneSet`. -/
theorem isMonotoneSet_def (G : Set (ℝ × ℝ)) :
    IsMonotoneSet G ↔ ∀ r ∈ G, ∀ s ∈ G, 0 ≤ cost r s := Iff.rfl

/-- A set $G \subseteq \mathbb{R}^2$ is maximal monotone if it is monotone and admits no strict
monotone superset. -/
def IsMaximalMonotoneSet (G : Set (ℝ × ℝ)) : Prop :=
  IsMonotoneSet G ∧ ∀ G' : Set (ℝ × ℝ), IsMonotoneSet G' → G ⊆ G' → G' = G

/-- Definitional unfolding of `IsMaximalMonotoneSet`. -/
theorem isMaximalMonotoneSet_def (G : Set (ℝ × ℝ)) :
    IsMaximalMonotoneSet G ↔
      IsMonotoneSet G ∧ ∀ G' : Set (ℝ × ℝ), IsMonotoneSet G' → G ⊆ G' → G' = G :=
  Iff.rfl

/-- Characterization of maximal monotonicity via pointwise monotone extension. -/
theorem isMaximalMonotoneSet_iff_pointwise (G : Set (ℝ × ℝ)) :
    IsMaximalMonotoneSet G ↔ IsMonotoneSet G ∧ ∀ z : ℝ × ℝ, (∀ r ∈ G, 0 ≤ cost z r) → z ∈ G := by
  constructor
  · rintro ⟨hG, hmax⟩
    refine ⟨hG, fun z hz ↦ ?_⟩
    have hmono : IsMonotoneSet (insert z G) := by
      rintro r (rfl | hr) s (rfl | hs)
      · exact (cost_self _).ge
      · exact hz s hs
      · rw [cost_comm]; exact hz r hr
      · exact hG r hr s hs
    have heq := hmax (insert z G) hmono (subset_insert z G)
    rw [← heq]
    exact mem_insert z G
  · rintro ⟨hG, hpt⟩
    refine ⟨hG, fun G' hG' hsub ↦ Subset.antisymm (fun z hz ↦ hpt z fun r hr ↦ hG' z hz r (hsub hr))
      hsub⟩

/-- Equivalence between planar maximal monotone sets $G \subseteq \mathbb{R}^2$ and
`MonotoneOperator.IsMaximalMonotone` on $\mathbb{R}$. -/
theorem isMaximalMonotoneSet_iff_operator (G : Set (ℝ × ℝ)) :
    IsMaximalMonotoneSet G ↔
      MonotoneOperator.IsMaximalMonotone (fun x₁ : ℝ ↦ {x₂ : ℝ | (x₁, x₂) ∈ G}) := by
  rw [isMaximalMonotoneSet_iff_pointwise, MonotoneOperator.isMaximalMonotone_iff,
    MonotoneOperator.isSetMonotone_iff]
  constructor
  · rintro ⟨hG, hpt⟩
    refine ⟨fun x₁ y₁ x₂ y₂ hx hy ↦ ?_, fun x₁ x₂ h ↦ hpt (x₁, x₂) fun r hr ↦ ?_⟩
    · simpa [real_inner_eq_re_inner, cost_apply, mul_comm] using hG (x₁, x₂) hx (y₁, y₂) hy
    · simpa [real_inner_eq_re_inner, cost_apply, mul_comm] using h hr
  · rintro ⟨hG, hpt⟩
    refine ⟨fun r hr s hs ↦ ?_, fun z hz ↦ hpt z.1 z.2 fun r₁ r₂ hr ↦ ?_⟩
    · simpa [real_inner_eq_re_inner, cost_apply, mul_comm] using hG hr hs
    · simpa [real_inner_eq_re_inner, cost_apply, mul_comm] using hz (r₁, r₂) hr

/-- Minty's first-coordinate parametrization $s \mapsto x_1$ solving $x_1 + x_2 = s$ for
$(x_1, x_2) \in G$. -/
def mintyLeft (G : Set (ℝ × ℝ)) (s : ℝ) : ℝ :=
  MonotoneOperator.resolvent (fun x₁ : ℝ ↦ {x₂ : ℝ | (x₁, x₂) ∈ G}) 1 s

/-- Minty's second-coordinate parametrization $s \mapsto s - x_1$ solving $x_1 + x_2 = s$. -/
def mintyRight (G : Set (ℝ × ℝ)) (s : ℝ) : ℝ :=
  s - mintyLeft G s

theorem mintyLeft_def (G : Set (ℝ × ℝ)) (s : ℝ) :
    mintyLeft G s =
      MonotoneOperator.resolvent (fun x₁ : ℝ ↦ {x₂ : ℝ | (x₁, x₂) ∈ G}) 1 s := (rfl)

theorem mintyRight_def (G : Set (ℝ × ℝ)) (s : ℝ) :
    mintyRight G s = s - mintyLeft G s := (rfl)

@[simp] theorem mintyLeft_add_mintyRight (G : Set (ℝ × ℝ)) (s : ℝ) :
    mintyLeft G s + mintyRight G s = s := by
  simp only [mintyRight_def]; ring

theorem IsMaximalMonotoneSet.minty_mem {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) (s : ℝ) :
    (mintyLeft G s, mintyRight G s) ∈ G := by
  have hop := (isMaximalMonotoneSet_iff_operator G).1 hG
  have hmem := hop.sub_resolvent_mem zero_lt_one s
  simpa [mintyLeft_def, mintyRight_def] using hmem

theorem IsMaximalMonotoneSet.mem_iff_minty {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {x : ℝ × ℝ} :
    x ∈ G ↔ x = (mintyLeft G (x.1 + x.2), mintyRight G (x.1 + x.2)) := by
  constructor
  · intro hx
    have hop := (isMaximalMonotoneSet_iff_operator G).1 hG
    have heq : x.1 = mintyLeft G (x.1 + x.2) := by
      rw [mintyLeft_def, hop.eq_resolvent_iff zero_lt_one]
      exact ⟨x.2, hx, by simp⟩
    ext
    · exact heq
    · rw [mintyRight_def, ← heq]; ring
  · intro hx
    rw [hx]
    exact hG.minty_mem _

theorem IsMaximalMonotoneSet.nonempty {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : G.Nonempty :=
  ⟨(mintyLeft G 0, mintyRight G 0), hG.minty_mem 0⟩

theorem IsMaximalMonotoneSet.minty_mono {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    mintyLeft G s₁ ≤ mintyLeft G s₂ ∧ mintyRight G s₁ ≤ mintyRight G s₂ := by
  have hcost := hG.1 _ (hG.minty_mem s₁) _ (hG.minty_mem s₂)
  simp only [cost_apply, mintyRight_def] at hcost ⊢
  set a := mintyLeft G s₂ - mintyLeft G s₁
  set b := (s₂ - mintyLeft G s₂) - (s₁ - mintyLeft G s₁)
  have hab : a + b = s₂ - s₁ := by simp only [a, b]; ring
  have hmul : 0 ≤ a * b := by
    have : (mintyLeft G s₁ - mintyLeft G s₂) * ((s₁ - mintyLeft G s₁) - (s₂ - mintyLeft G s₂)) =
        a * b := by simp only [a, b]; ring
    linarith
  have ha0 : 0 ≤ a := by nlinarith
  have hb0 : 0 ≤ b := by nlinarith
  exact ⟨sub_nonneg.1 ha0, by linarith⟩

theorem IsMaximalMonotoneSet.mintyLeft_mono {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : Monotone (mintyLeft G) := fun _ _ h ↦
  (hG.minty_mono h).1

theorem IsMaximalMonotoneSet.mintyRight_mono {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : Monotone (mintyRight G) := fun _ _ h ↦
  (hG.minty_mono h).2

theorem IsMaximalMonotoneSet.lipschitzWith_mintyLeft {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : LipschitzWith 1 (mintyLeft G) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total s₁ s₂ with hs | hs
  · obtain ⟨ha, hb⟩ := hG.minty_mono hs
    have hdiff : mintyLeft G s₂ - mintyLeft G s₁ ≤ s₂ - s₁ := by
      simp only [mintyRight_def] at hb; linarith
    rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.2 hs), abs_le]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨ha, hb⟩ := hG.minty_mono hs
    have hdiff : mintyLeft G s₁ - mintyLeft G s₂ ≤ s₁ - s₂ := by
      simp only [mintyRight_def] at hb; linarith
    rw [abs_of_nonneg (sub_nonneg.2 hs), abs_le]
    exact ⟨by linarith, by linarith⟩

theorem IsMaximalMonotoneSet.continuous_mintyLeft {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : Continuous (mintyLeft G) :=
  hG.lipschitzWith_mintyLeft.continuous

theorem IsMaximalMonotoneSet.continuous_mintyRight {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : Continuous (mintyRight G) := by
  have hfun : mintyRight G = id - mintyLeft G := funext (mintyRight_def G)
  rw [hfun]
  exact continuous_id.sub hG.continuous_mintyLeft

theorem IsMaximalMonotoneSet.isClosed {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : IsClosed G := by
  rw [← isSeqClosed_iff_isClosed]
  intro x x₀ hx hlim
  refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 x₀ fun r hr ↦ ?_
  have hcont : Tendsto (fun n ↦ cost (x n) r) atTop (𝓝 (cost x₀ r)) :=
    (continuous_cost.comp (Continuous.prodMk_left r)).continuousAt.tendsto.comp hlim
  exact ge_of_tendsto hcont (Eventually.of_forall fun n ↦ hG.1 (x n) (hx n) r hr)

/-- Planar graph `{((s + w s)/2, (s - w s)/2) | s : ℝ}` of a `1`-Lipschitz function in rotated
coordinates `(s, w) = (x₁ + x₂, x₁ - x₂)`. -/
def ofAntiDiagGraph (w : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x = ((x.1 + x.2 + w (x.1 + x.2)) / 2, (x.1 + x.2 - w (x.1 + x.2)) / 2)}

/-- Any `1`-Lipschitz function `w : ℝ → ℝ` induces a maximal monotone set in `ℝ × ℝ`. -/
theorem isMaximalMonotoneSet_ofAntiDiagGraph {w : ℝ → ℝ} (hw : LipschitzWith 1 w) :
    IsMaximalMonotoneSet (ofAntiDiagGraph w) := by
  rw [isMaximalMonotoneSet_iff_operator]
  refine MonotoneOperator.IsSetMonotone.isMaximalMonotone_of_surjective_id_add ?_ ?_
  · rintro x₁ y₁ x₂ y₂ hx hy
    change (x₁, x₂) ∈ ofAntiDiagGraph w at hx
    change (y₁, y₂) ∈ ofAntiDiagGraph w at hy
    rw [ofAntiDiagGraph] at hx hy
    have hwx : x₁ - x₂ = w (x₁ + x₂) := by
      have h1 := congrArg Prod.fst hx
      have h2 := congrArg Prod.snd hx
      dsimp at h1 h2
      linarith
    have hwy : y₁ - y₂ = w (y₁ + y₂) := by
      have h1 := congrArg Prod.fst hy
      have h2 := congrArg Prod.snd hy
      dsimp at h1 h2
      linarith
    have hdist : |w (x₁ + x₂) - w (y₁ + y₂)| ≤ |(x₁ + x₂) - (y₁ + y₂)| := by
      simpa [Real.dist_eq] using hw.dist_le_mul (x₁ + x₂) (y₁ + y₂)
    have hsq := sq_le_sq.2 hdist
    rw [← hwx, ← hwy] at hsq
    change 0 ≤ RCLike.re (inner ℝ (x₁ - y₁) (x₂ - y₂))
    simp only [RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
    nlinarith
  · intro s
    refine ⟨(s + w s) / 2, ?_⟩
    change ((s + w s) / 2, s - (s + w s) / 2) ∈ ofAntiDiagGraph w
    rw [ofAntiDiagGraph, Set.mem_ofPred_eq]
    refine Prod.ext ?_ ?_ <;> ring_nf

/-- Dual function $\phi_G(y) = \inf_{x \in G} c(x, y) \in [-\infty, 0]$ for
$G \subseteq \mathbb{R}^2$. -/
def phiG (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : EReal :=
  ⨅ (x : ℝ × ℝ) (_ : x ∈ G), (cost x y : EReal)

/-- Definitional unfolding of `phiG`. -/
theorem phiG_def (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    phiG G y = ⨅ (x : ℝ × ℝ) (_ : x ∈ G), (cost x y : EReal) := (rfl)

theorem phiG_le_cost {G : Set (ℝ × ℝ)} {x y : ℝ × ℝ} (hx : x ∈ G) :
    phiG G y ≤ (cost x y : EReal) := by
  rw [phiG_def]
  exact iInf₂_le x hx

theorem le_phiG_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} {a : EReal} :
    a ≤ phiG G y ↔ ∀ x ∈ G, a ≤ (cost x y : EReal) := by
  rw [phiG_def]
  exact le_iInf₂_iff

theorem phiG_ne_top {G : Set (ℝ × ℝ)} (hG : G.Nonempty) (y : ℝ × ℝ) :
    phiG G y ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hG
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (phiG_le_cost hx)

/-- The $c$-conjugate $\phi^c(x) = \inf_{y \in \mathbb{R}^2} (c(x, y) - \phi(y))$ of an
`EReal`-valued function $\phi$. -/
def cConj (φ : ℝ × ℝ → EReal) (x : ℝ × ℝ) : EReal :=
  ⨅ y : ℝ × ℝ, (cost x y : EReal) - φ y

/-- Definitional unfolding of `cConj`. -/
theorem cConj_def (φ : ℝ × ℝ → EReal) (x : ℝ × ℝ) :
    cConj φ x = ⨅ y : ℝ × ℝ, (cost x y : EReal) - φ y := (rfl)

theorem cConj_le_sub (φ : ℝ × ℝ → EReal) (x y : ℝ × ℝ) :
    cConj φ x ≤ (cost x y : EReal) - φ y := by
  rw [cConj_def]
  exact iInf_le _ y

/-- Closed convex dual potential $\psi_G(y) = \sup_{x \in G} (x_1 y_2 + x_2 y_1 - x_1 x_2)$. -/
def psiG (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : EReal :=
  ⨆ (x : ℝ × ℝ) (_ : x ∈ G), ((x.1 * y.2 + x.2 * y.1 - x.1 * x.2 : ℝ) : EReal)

/-- Definitional unfolding of `psiG`. -/
theorem psiG_def (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    psiG G y =
      ⨆ (x : ℝ × ℝ) (_ : x ∈ G), ((x.1 * y.2 + x.2 * y.1 - x.1 * x.2 : ℝ) : EReal) := (rfl)

theorem le_psiG {G : Set (ℝ × ℝ)} {x y : ℝ × ℝ} (hx : x ∈ G) :
    ((x.1 * y.2 + x.2 * y.1 - x.1 * x.2 : ℝ) : EReal) ≤ psiG G y := by
  rw [psiG_def]
  exact le_iSup₂_of_le (f := fun x (_ : x ∈ G) ↦
    ((x.1 * y.2 + x.2 * y.1 - x.1 * x.2 : ℝ) : EReal)) x hx le_rfl

theorem psiG_ne_bot {G : Set (ℝ × ℝ)} (hG : G.Nonempty) (y : ℝ × ℝ) :
    psiG G y ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hG
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_psiG hx)

theorem psiG_eq_sub_phiG {G : Set (ℝ × ℝ)} (hG : G.Nonempty) (y : ℝ × ℝ) :
    psiG G y = (y.1 * y.2 : EReal) - phiG G y := by
  have hle : psiG G y ≤ (y.1 * y.2 : EReal) - phiG G y := by
    rw [psiG_def]
    refine iSup₂_le fun x hx ↦ ?_
    have hc : phiG G y ≤ (cost x y : EReal) := phiG_le_cost hx
    rw [← EReal.coe_mul]
    rcases eq_or_ne (phiG G y) ⊥ with hbot | hnbot
    · rw [hbot, EReal.sub_bot (EReal.coe_ne_bot _)]
      exact le_top
    · rw [← EReal.coe_toReal (phiG_ne_top hG y) hnbot] at hc ⊢
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [EReal.coe_le_coe_iff, cost_eq_sub_linear] at hc
      linarith
  have hge : (y.1 * y.2 : EReal) - phiG G y ≤ psiG G y := by
    have hlow : (y.1 * y.2 : EReal) - psiG G y ≤ phiG G y := by
      refine le_phiG_iff.2 fun x hx ↦ ?_
      have hle_x := le_psiG (y := y) hx
      rw [← EReal.coe_mul]
      rcases eq_or_ne (psiG G y) ⊤ with htop | hntop
      · rw [htop, EReal.sub_top]
        exact bot_le
      · rw [← EReal.coe_toReal hntop (psiG_ne_bot hG y)] at hle_x ⊢
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, cost_eq_sub_linear]
        rw [EReal.coe_le_coe_iff] at hle_x
        linarith
    rcases eq_or_ne (psiG G y) ⊤ with htop | hntop
    · have hphi_bot : phiG G y = ⊥ := by
        by_contra hnbot
        have hpsi_le : psiG G y ≤ ((y.1 * y.2 - (phiG G y).toReal : ℝ) : EReal) := by
          rw [psiG_def]
          refine iSup₂_le fun x hx ↦ ?_
          have hc := phiG_le_cost (y := y) hx
          rw [← EReal.coe_toReal (phiG_ne_top hG y) hnbot, EReal.coe_le_coe_iff,
            cost_eq_sub_linear] at hc
          rw [EReal.coe_le_coe_iff]
          linarith
        rw [htop] at hpsi_le
        exact not_le_of_gt (EReal.coe_lt_top _) hpsi_le
      rw [htop, hphi_bot, ← EReal.coe_mul, EReal.sub_bot (EReal.coe_ne_bot _)]
    · rw [← EReal.coe_toReal hntop (psiG_ne_bot hG y)] at hlow ⊢
      have hphi_nbot : phiG G y ≠ ⊥ := by
        intro hbot
        rw [hbot, ← EReal.coe_mul, ← EReal.coe_sub] at hlow
        exact EReal.coe_ne_bot _ (le_bot_iff.1 hlow)
      rw [← EReal.coe_toReal (phiG_ne_top hG y) hphi_nbot] at hlow ⊢
      rw [← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hlow ⊢
      linarith
  exact le_antisymm hle hge

/-- Extended-real integral $\int \phi \, d\mu \in [-\infty, 0]$ for non-positive measurable
functions $\phi \le 0$. -/
def negERealIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (φ : α → EReal) : EReal :=
  -((∫⁻ a, (-φ a).toENNReal ∂μ : ℝ≥0∞) : EReal)

theorem negERealIntegral_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (φ : α → EReal) :
    negERealIntegral μ φ = -((∫⁻ a, (-φ a).toENNReal ∂μ : ℝ≥0∞) : EReal) := (rfl)

theorem negERealIntegral_le_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → EReal) : negERealIntegral μ φ ≤ 0 := by
  rw [negERealIntegral_def, ← neg_zero, EReal.neg_le_neg_iff]
  exact EReal.coe_ennreal_nonneg _

theorem negERealIntegral_ne_top {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → EReal) : negERealIntegral μ φ ≠ ⊤ := by
  rw [negERealIntegral_def]
  simp

theorem negERealIntegral_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {φ₁ φ₂ : α → EReal} (hle : ∀ a, φ₁ a ≤ φ₂ a) :
    negERealIntegral μ φ₁ ≤ negERealIntegral μ φ₂ := by
  rw [negERealIntegral_def, negERealIntegral_def, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact lintegral_mono fun a ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hle a))

theorem negERealIntegral_le_integral_of_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {φ : α → EReal} {f : α → ℝ} (hf : Integrable f μ) (hle : ∀ a, φ a ≤ (f a : EReal)) :
    negERealIntegral μ φ ≤ ((∫ a, f a ∂μ : ℝ) : EReal) := by
  have hneg_le : ∫⁻ a, ENNReal.ofReal (-f a) ∂μ ≤ ∫⁻ a, (-φ a).toENNReal ∂μ := by
    refine lintegral_mono fun a ↦ ?_
    rcases le_total 0 (-f a) with hfa | hfa
    · have hcoe : ENNReal.ofReal (-f a) = ((-f a : ℝ) : EReal).toENNReal := by
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      rw [hcoe]
      refine EReal.toENNReal_le_toENNReal ?_
      rw [EReal.coe_neg]
      exact EReal.neg_le_neg_iff.2 (hle a)
    · rw [ENNReal.ofReal_of_nonpos hfa]
      exact bot_le
  have hpos_fin : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hf.hasFiniteIntegral.ne (lintegral_mono fun a ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hneg_fin : ∫⁻ a, ENNReal.ofReal (-f a) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hf.hasFiniteIntegral.ne (lintegral_mono fun a ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hint_eq : ∫ a, f a ∂μ =
      (∫⁻ a, ENNReal.ofReal (f a) ∂μ).toReal -
        (∫⁻ a, ENNReal.ofReal (-f a) ∂μ).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf
  rw [negERealIntegral_def]
  calc -((∫⁻ a, (-φ a).toENNReal ∂μ : ℝ≥0∞) : EReal)
      ≤ -((∫⁻ a, ENNReal.ofReal (-f a) ∂μ : ℝ≥0∞) : EReal) := by
          rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
          exact hneg_le
    _ = ((-((∫⁻ a, ENNReal.ofReal (-f a) ∂μ).toReal) : ℝ) : EReal) := by
          rw [← EReal.coe_ennreal_toReal hneg_fin, EReal.coe_neg]
    _ ≤ ((∫ a, f a ∂μ : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff, hint_eq]
          linarith [ENNReal.toReal_nonneg (a := ∫⁻ a, ENNReal.ofReal (f a) ∂μ)]

/-- Sublevel optimal argument set $\mathrm{Arg}_G(y) = \{x \in G \mid \phi_G(y) = c(x, y)\}$. -/
def ArgG (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x ∈ G | phiG G y = (cost x y : EReal)}

/-- Effective domain $\mathrm{dom}\,\phi_G = \{y \in \mathbb{R}^2 \mid \phi_G(y) > -\infty\}$. -/
def domPhi (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y | ⊥ < phiG G y}

/-- Effective domain $\mathrm{dom}\,\psi_G = \{y \in \mathbb{R}^2 \mid \psi_G(y) < \infty\}$. -/
def domPsi (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y | psiG G y < ⊤}

/-- Domain where $\mathrm{Arg}_G(y)$ is nonempty. -/
def domArg (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y | (ArgG G y).Nonempty}

/-- Domain $\widehat{\mathrm{dom}}(\mathrm{Arg}_G)$ where $\mathrm{Arg}_G(y)$ is a singleton. -/
def udomArg (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y | ∃! x, x ∈ ArgG G y}

/-- Vertical slice $E_1^G(t) = \{(t, x_2) \in G\}$. -/
def EVert (G : Set (ℝ × ℝ)) (t : ℝ) : Set (ℝ × ℝ) :=
  {x ∈ G | x.1 = t}

/-- Horizontal slice $E_2^G(t) = \{(x_1, t) \in G\}$. -/
def EHoriz (G : Set (ℝ × ℝ)) (t : ℝ) : Set (ℝ × ℝ) :=
  {x ∈ G | x.2 = t}

/-- First-coordinate values where $G$ contains a non-degenerate vertical line segment. -/
def TVert (G : Set (ℝ × ℝ)) : Set ℝ :=
  {t | (EVert G t).Nontrivial}

/-- Second-coordinate values where $G$ contains a non-degenerate horizontal line segment. -/
def THoriz (G : Set (ℝ × ℝ)) : Set ℝ :=
  {t | (EHoriz G t).Nontrivial}

/-- Union $E^G = E_1^G \cup E_2^G$ of non-degenerate vertical and horizontal segments of $G$. -/
def ESeg (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t)

/-- Definitional unfolding of `ESeg`. -/
theorem ESeg_def (G : Set (ℝ × ℝ)) :
    ESeg G = (⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t) := (rfl)

@[simp] theorem mem_ESeg_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ ESeg G ↔ (∃ t ∈ TVert G, y ∈ EVert G t) ∨ (∃ t ∈ THoriz G, y ∈ EHoriz G t) := by
  simp only [ESeg_def, mem_union, mem_iUnion, exists_prop]

/-- Relative boundary $\partial A = \mathrm{cl}(A) \setminus \mathrm{ri}(A)$. -/
def relBoundary (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure A \ intrinsicInterior ℝ A

@[simp] theorem mem_ArgG_iff {G : Set (ℝ × ℝ)} {x y : ℝ × ℝ} :
    x ∈ ArgG G y ↔ x ∈ G ∧ phiG G y = (cost x y : EReal) := Iff.rfl

@[simp] theorem mem_domPhi_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ domPhi G ↔ ⊥ < phiG G y := Iff.rfl

@[simp] theorem mem_domPsi_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ domPsi G ↔ psiG G y < ⊤ := Iff.rfl

@[simp] theorem mem_domArg_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ domArg G ↔ (ArgG G y).Nonempty := Iff.rfl

@[simp] theorem mem_udomArg_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ udomArg G ↔ ∃! x, x ∈ ArgG G y := Iff.rfl

@[simp] theorem mem_EVert_iff {G : Set (ℝ × ℝ)} {t : ℝ} {x : ℝ × ℝ} :
    x ∈ EVert G t ↔ x ∈ G ∧ x.1 = t := Iff.rfl

@[simp] theorem mem_EHoriz_iff {G : Set (ℝ × ℝ)} {t : ℝ} {x : ℝ × ℝ} :
    x ∈ EHoriz G t ↔ x ∈ G ∧ x.2 = t := Iff.rfl

@[simp] theorem mem_TVert_iff {G : Set (ℝ × ℝ)} {t : ℝ} :
    t ∈ TVert G ↔ (EVert G t).Nontrivial := Iff.rfl

@[simp] theorem mem_THoriz_iff {G : Set (ℝ × ℝ)} {t : ℝ} :
    t ∈ THoriz G ↔ (EHoriz G t).Nontrivial := Iff.rfl

@[simp] theorem mem_relBoundary_iff {A : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ relBoundary A ↔ y ∈ closure A ∧ y ∉ intrinsicInterior ℝ A := Iff.rfl

/-! ### 4. $\mathcal{D}$-Regularity, Optimal Maps $\mathcal{X}(Y)$, and Equilibria -/

/-- A subset $D \subseteq \mathbb{R}^2$ belongs to the family $\mathcal{D}$ iff it is the graph
of a strictly decreasing bi-Lipschitz function on a closed interval (allowing singletons). -/
def IsBiLipschitzDecGraph (D : Set (ℝ × ℝ)) : Prop :=
  ∃ (t₀ t₁ K : ℝ) (h : ℝ → ℝ), t₀ ≤ t₁ ∧ 0 < K ∧
    (∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → (t - s) / K ≤ h s - h t ∧ h s - h t ≤ K * (t - s)) ∧
    D = (fun t ↦ (t, h t)) '' Set.Icc t₀ t₁

/-- Definitional unfolding of `IsBiLipschitzDecGraph`. -/
theorem isBiLipschitzDecGraph_def (D : Set (ℝ × ℝ)) :
    IsBiLipschitzDecGraph D ↔
      ∃ (t₀ t₁ K : ℝ) (h : ℝ → ℝ), t₀ ≤ t₁ ∧ 0 < K ∧
        (∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → (t - s) / K ≤ h s - h t ∧ h s - h t ≤ K * (t - s)) ∧
        D = (fun t ↦ (t, h t)) '' Set.Icc t₀ t₁ :=
  Iff.rfl

/-- The family $\mathcal{D}$ of Definition 1. -/
def DClass : Set (Set (ℝ × ℝ)) :=
  {D | IsBiLipschitzDecGraph D}

@[simp] theorem mem_DClass_iff {D : Set (ℝ × ℝ)} :
    D ∈ DClass ↔ IsBiLipschitzDecGraph D := Iff.rfl

theorem singleton_mem_DClass (x : ℝ × ℝ) : ({x} : Set (ℝ × ℝ)) ∈ DClass := by
  refine ⟨x.1, x.1, 1, fun _ ↦ x.2, le_rfl, zero_lt_one, ?_, ?_⟩
  · intro s t hs hst ht
    have heq : s = t := le_antisymm hst (ht.trans hs)
    subst heq; simp
  · ext z
    simp [eq_comm, Prod.ext_iff]

/-- A Borel probability measure on $\mathbb{R}^2$ is $\mathcal{D}$-regular if it gives zero mass
to every $D \in \mathcal{D}$. -/
def IsDRegular (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ D ∈ DClass, μ D = 0

theorem isDRegular_def (μ : Measure (ℝ × ℝ)) :
    IsDRegular μ ↔ ∀ D ∈ DClass, μ D = 0 := Iff.rfl

theorem IsDRegular.measure_singleton_eq_zero {μ : Measure (ℝ × ℝ)} (hμ : IsDRegular μ)
    (x : ℝ × ℝ) : μ {x} = 0 :=
  hμ {x} (singleton_mem_DClass x)

/-- Admissible class $\mathcal{X}(Y)$ of $Y$-measurable square-integrable martingale projections
satisfying $\mathbb{E}[Y \mid X] = X$. -/
def Xcal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ × ℝ) :
    Set (Ω → ℝ × ℝ) :=
  {X | Measurable X ∧ MemLp X 2 P ∧
    (∃ f : ℝ × ℝ → ℝ × ℝ, Measurable f ∧ X =ᵐ[P] f ∘ Y) ∧
    P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] X}

@[simp] theorem mem_Xcal_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y X : Ω → ℝ × ℝ} :
    X ∈ Xcal P Y ↔
      Measurable X ∧ MemLp X 2 P ∧
      (∃ f : ℝ × ℝ → ℝ × ℝ, Measurable f ∧ X =ᵐ[P] f ∘ Y) ∧
      P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] X := Iff.rfl

/-- An element $X \in \mathcal{X}(Y)$ is an optimal map for problem (21). -/
def IsOptimalMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y X : Ω → ℝ × ℝ) : Prop :=
  X ∈ Xcal P Y ∧ ∀ X' ∈ Xcal P Y, ∫ ω, cost (X ω) (Y ω) ∂P ≤ ∫ ω, cost (X' ω) (Y ω) ∂P

theorem isOptimalMap_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y X : Ω → ℝ × ℝ) :
    IsOptimalMap P Y X ↔
      X ∈ Xcal P Y ∧ ∀ X' ∈ Xcal P Y, ∫ ω, cost (X ω) (Y ω) ∂P ≤ ∫ ω, cost (X' ω) (Y ω) ∂P :=
  Iff.rfl

/-- Equilibrium $(Q, f)$ of Definition 2: $(U, V)$-measurable insider strategy $Q$ with
measurable total order $R = Q + U$ and Borel pricing rule $f : \mathbb{R} \to \overline{\mathbb{R}}$
giving efficient price $S = f(R) = \mathbb{E}[V \mid R]$ and insider profit optimality. -/
def IsEquilibrium {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V Q : Ω → ℝ) (f : ℝ → EReal) : Prop :=
  (∃ g : ℝ × ℝ → ℝ, Measurable g ∧ Q =ᵐ[P] fun ω ↦ g (U ω, V ω)) ∧
    Measurable f ∧
    Measurable (fun ω ↦ Q ω + U ω) ∧
    (let R : Ω → ℝ := fun ω ↦ Q ω + U ω
     ∀ᵐ ω ∂P, f (R ω) = (P[V | MeasurableSpace.comap R inferInstance] ω : EReal)) ∧
    (∀ᵐ ω ∂P, ∀ q : ℝ,
      (q : EReal) * ((V ω : EReal) - f (q + U ω)) ≤
        (Q ω : EReal) * ((V ω : EReal) - f (Q ω + U ω)))

theorem isEquilibrium_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V Q : Ω → ℝ) (f : ℝ → EReal) :
    IsEquilibrium P U V Q f ↔
      (∃ g : ℝ × ℝ → ℝ, Measurable g ∧ Q =ᵐ[P] fun ω ↦ g (U ω, V ω)) ∧
      Measurable f ∧
      Measurable (fun ω ↦ Q ω + U ω) ∧
      (∀ᵐ ω ∂P, f (Q ω + U ω) =
        (P[V | MeasurableSpace.comap (fun ω ↦ Q ω + U ω) inferInstance] ω : EReal)) ∧
      (∀ᵐ ω ∂P, ∀ q : ℝ,
        (q : EReal) * ((V ω : EReal) - f (q + U ω)) ≤
          (Q ω : EReal) * ((V ω : EReal) - f (Q ω + U ω))) :=
  Iff.rfl

end Papers.arxiv_1906_03309
