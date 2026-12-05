module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.MultivariateCumulant
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1907_09611.GeneralizedLinearModels

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Probability.Independence.InfinitePi

/-!
# Regression models and specialized Bernstein–von Mises theorems

This module specializes `theorem:GLMs` from `GeneralizedLinearModels` to the three canonical
regression families in §6.2 of Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage
of generalized posteriors* (`arXiv:1907.09611`, v2): linear (`theorem:linear-regression`), logistic
(`theorem:logreg`), and Poisson (`theorem:poisson`) regression, with 2D non-degenerate witnesses,
under standard Lean axioms.

## Main declarations
* `linearRegressionBaseMeasure`, `linearRegressionStat`, `linearRegressionMLE`,
  `linearRegression_satisfies_altogether`, `linearRegression_bvm_laplace_and_concentration`,
  `linearRegression_witness`: Gaussian linear regression (§6.2.1).
* `logisticBaseMeasure`, `logisticStat`, `logisticSigmoid`, `logistic_cumulant_third_deriv_eq`,
  `logistic_cumulant_third_deriv_prose_counterexample`, `logisticRegression_satisfies_altogether`,
  `logisticRegression_bvm_laplace_and_concentration`, `logisticRegression_witness`: Bernoulli
  logistic regression (§6.2.2).
* `poissonBaseMeasure`, `poissonStat`, `poissonRegression_satisfies_altogether`,
  `poissonRegression_bvm_laplace_and_concentration`, `poissonRegression_witness`: Poisson
  log-linear regression (§6.2.3, on count space `ℕ`).

## Source correspondence & errata
* `section:generalized-applications`, `theorem:linear-regression`, `theorem:logreg`,
  `theorem:poisson` (`arXiv:1907.09611v2`).
* Note: `paper.tex` writes `κ''' = σ(1-σ)(1-2σ)^2 - 2σ^2(1-σ)^2` in prose for logistic regression;
  the exact third derivative is `σ(1-σ)(1-2σ)` (`logistic_cumulant_third_deriv_eq`), falsifying the
  prose formula at `η = 0` (`logistic_cumulant_third_deriv_prose_counterexample`) while still
  satisfying `|κ'''(η)| ≤ 1 ≤ 3`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal ProbabilityTheory
  RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Shared exponential-family, measurability, and asymptotic helpers -/

section SharedHelpers

private lemma single_zero_inner {𝒴 : Type*} (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    ⟪EuclideanSpace.single (0 : Fin 1) η, glmCanonicalStat s y⟫_ℝ = η * s y := by
  simp [glmCanonicalStat_apply, EuclideanSpace.inner_single_left]

private lemma sq_inner_eq_sum {D : ℕ} (v x : EuclideanSpace ℝ (Fin D)) :
    ⟪v, x⟫_ℝ ^ 2 = ∑ r : Fin D, ∑ s : Fin D, (v r * v s) * (x r * x s) := by
  have hv : ⟪v, x⟫_ℝ = ∑ r : Fin D, v r * x r := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
  rw [hv, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma measurable_sSup_triple {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} {κ : ℝ → ℝ}
    (hκ3_cont : Continuous (iteratedDeriv 3 κ)) {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r)
    {X₀ : Ω → EuclideanSpace ℝ (Fin D)} (hX₀ : Measurable X₀) (j k l : Fin D) :
    Measurable fun ω ↦ sSup ((fun θ ↦ |iteratedDeriv 3 κ ⟪θ, X₀ ω⟫_ℝ * X₀ ω j * X₀ ω k *
      X₀ ω l|) '' closure E) := by
  rcases hE_ball with ⟨c_E, r_E, hr_E, rfl⟩
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin D))
  have hCE_cnt : Countable ↑(S ∩ Metric.ball c_E r_E) :=
    (hS_cnt.mono Set.inter_subset_left).to_subtype
  have hfn_eq : (fun ω ↦ sSup ((fun θ ↦ |iteratedDeriv 3 κ ⟪θ, X₀ ω⟫_ℝ * X₀ ω j * X₀ ω k *
        X₀ ω l|) '' closure (Metric.ball c_E r_E))) =
      fun ω ↦ ⨆ q : ↑(S ∩ Metric.ball c_E r_E),
        |iteratedDeriv 3 κ ⟪q.1, X₀ ω⟫_ℝ * X₀ ω j * X₀ ω k * X₀ ω l| := by
    ext ω
    refine sSup_image_closure_eq_ciSup Metric.isOpen_ball ⟨c_E, Metric.mem_ball_self hr_E⟩
      Metric.isBounded_ball.isCompact_closure hS_dense ?_
    have hin : Continuous fun θ : EuclideanSpace ℝ (Fin D) ↦ ⟪θ, X₀ ω⟫_ℝ := by
      have h : (fun θ : EuclideanSpace ℝ (Fin D) ↦ ⟪θ, X₀ ω⟫_ℝ) = ⇑(innerSL ℝ (X₀ ω)) :=
        funext fun θ ↦ real_inner_comm (X₀ ω) θ
      rw [h]; exact (innerSL ℝ (X₀ ω)).continuous
    exact (((hκ3_cont.comp hin).mul_const _).mul_const _).mul_const _ |>.abs.continuousOn
  rw [hfn_eq]; refine Measurable.iSup fun q ↦ ?_
  have hc (r : Fin D) : Measurable fun ω ↦ X₀ ω r :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp hX₀
  have hin : Measurable fun ω ↦ ⟪q.1, X₀ ω⟫_ℝ := (innerSL ℝ q.1).continuous.measurable.comp hX₀
  exact continuous_abs.measurable.comp
    ((((hκ3_cont.measurable.comp hin).mul (hc j)).mul (hc k)).mul (hc l))

private def matEntryCLM {D : ℕ} (r s : Fin D) : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ where
  toFun A := A r s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

private lemma rademacherSquareMeasure_nondeg (a : EuclideanSpace ℝ (Fin 2))
    (hae : ∀ᵐ x ∂rademacherSquareMeasure, ⟪a, x⟫_ℝ = 0) : a = 0 := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ⟪a, x⟫_ℝ = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hc : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  rw [rademacherSquareMeasure_def, ae_iff] at hae
  simp only [Measure.coe_nnreal_smul_apply, mul_eq_zero, hc, false_or, ← ae_iff,
    ae_add_measure_iff, ae_dirac_iff hm] at hae
  obtain ⟨⟨⟨h11, h1m⟩, _⟩, _⟩ := hae
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at h11 h1m
  ext i; fin_cases i <;> simp <;> linarith

private lemma bvm_of_satisfies {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} {ν : Measure 𝒴} {s : 𝒴 → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → 𝒴} {θ₀ : EuclideanSpace ℝ (Fin D)} {π : EuclideanSpace ℝ (Fin D) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r) (hθ₀_E : θ₀ ∈ E)
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀)
    (hsat : ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ glmEmpiricalLoss ν s X Y n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3 (fun θ ↦ glmEmpiricalLoss ν s X Y n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ glmEmpiricalLoss ν s X Y n θ ω)) ∧
      (∀ θ ∈ Set.univ, Tendsto (fun n ↦ glmEmpiricalLoss ν s X Y n θ ω) atTop
        (𝓝 (glmPopulationLoss ν s P (X 0) (Y 0) θ))) ∧
      coordGradient (glmPopulationLoss ν s P (X 0) (Y 0)) θ₀ = 0 ∧
      (coordHessian (glmPopulationLoss ν s P (X 0) (Y 0)) θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E,
        frobeniusNormThree (fun η ↦ glmEmpiricalLoss ν s X Y n η ω) θ ≤ C)) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ glmEmpiricalLoss ν s X Y n θ ω) (glmPopulationLoss ν s P (X 0) (Y 0)) := by
  rcases hE_ball with ⟨c_E, r_E, hr_E, rfl⟩
  filter_upwards [hsat] with ω ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3⟩
  exact altogether_of_convex MeasurableSet.univ (subset_univ _) Metric.isOpen_ball
    Metric.isBounded_ball hθ₀_E hπ_meas (fun θ _ ↦ hπ_nn θ) (by simpa using hπ_int1) hπ_cont
    hπ_pos hmeas hcd hlim hpd hf3 hconv hgrad

end SharedHelpers

/-! ### 2. Gaussian linear regression (§6.2.1, `theorem:linear-regression`) -/

section LinearRegression

/-- Gaussian reference measure `𝓝(0, σ²)` on `ℝ` for linear regression. -/
def linearRegressionBaseMeasure (σ : ℝ) : Measure ℝ := gaussianReal 0 (σ ^ 2).toNNReal

theorem linearRegressionBaseMeasure_def (σ : ℝ) :
    linearRegressionBaseMeasure σ = gaussianReal 0 (σ ^ 2).toNNReal := by rfl

@[simp, grind =] theorem linearRegressionBaseMeasure_apply (σ : ℝ) (B : Set ℝ) :
    linearRegressionBaseMeasure σ B = gaussianReal 0 (σ ^ 2).toNNReal B := by rfl

/-- Canonical sufficient statistic `s(y) = y / σ²` for Gaussian linear regression. -/
def linearRegressionStat (σ y : ℝ) : ℝ := y / σ ^ 2

theorem linearRegressionStat_def (σ : ℝ) : linearRegressionStat σ = fun y ↦ y / σ ^ 2 := by rfl

@[simp, grind =] theorem linearRegressionStat_apply (σ y : ℝ) :
    linearRegressionStat σ y = y / σ ^ 2 := by rfl

/-- Population ordinary least-squares solution `θ₀ = (𝔼[X₀ X₀ᵀ])⁻¹ 𝔼[Y₀ X₀]`. -/
def linearRegressionMLE {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (P : Measure Ω)
    (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → ℝ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 ((∫ ω, Matrix.of (fun r s : Fin D ↦ X₀ ω r * X₀ ω s) ∂P)⁻¹ *ᵥ
    (WithLp.ofLp (∫ ω, Y₀ ω • X₀ ω ∂P)))

theorem linearRegressionMLE_def {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (P : Measure Ω)
    (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → ℝ) :
    linearRegressionMLE P X₀ Y₀ = WithLp.toLp 2
      ((∫ ω, Matrix.of (fun r s : Fin D ↦ X₀ ω r * X₀ ω s) ∂P)⁻¹ *ᵥ
        (WithLp.ofLp (∫ ω, Y₀ ω • X₀ ω ∂P))) := by rfl

@[simp, grind =] theorem linearRegressionMLE_apply {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    (P : Measure Ω) (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → ℝ) (i : Fin D) :
    linearRegressionMLE P X₀ Y₀ i = ((∫ ω, Matrix.of (fun r s : Fin D ↦ X₀ ω r * X₀ ω s) ∂P)⁻¹ *ᵥ
      (WithLp.ofLp (∫ ω, Y₀ ω • X₀ ω ∂P))) i := by rfl

/-- The natural domain of Gaussian linear regression is all of `ℝ`. -/
theorem linearRegression_glmDomain (σ : ℝ) :
    glmDomain (linearRegressionBaseMeasure σ) (linearRegressionStat σ) = Set.univ := by
  ext η; simp only [Set.mem_univ, iff_true, mem_glmDomain_iff, mem_expFamilyDomain_iff]
  have hint : Integrable (fun y ↦ Real.exp ((η / σ ^ 2) * y)) (linearRegressionBaseMeasure σ) :=
    integrable_exp_mul_gaussianReal _
  have hpart_eq : expFamilyPartition (linearRegressionBaseMeasure σ)
      (glmCanonicalStat (linearRegressionStat σ)) (EuclideanSpace.single 0 η) =
      ∫⁻ y, ENNReal.ofReal (Real.exp ((η / σ ^ 2) * y)) ∂(linearRegressionBaseMeasure σ) := by
    rw [expFamilyPartition_def]; refine lintegral_congr fun y ↦ ?_
    rw [single_zero_inner, linearRegressionStat_apply]; ring_nf
  rw [hpart_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  refine ⟨ne_of_gt (ENNReal.ofReal_pos.mpr ?_), ENNReal.ofReal_ne_top⟩
  have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := (σ ^ 2).toNNReal)) (η / σ ^ 2)
  rw [mgf, ← linearRegressionBaseMeasure_def] at hmgf
  simpa [id_def] using hmgf.symm ▸ Real.exp_pos _

/-- Closed-form cumulant generating function `κ(η) = η² / (2σ²)` for Gaussian linear regression. -/
theorem linearRegression_glmCumulant {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    glmCumulant (linearRegressionBaseMeasure σ) (linearRegressionStat σ) η =
      η ^ 2 / (2 * σ ^ 2) := by
  have hs : Measurable (glmCanonicalStat (linearRegressionStat σ)) :=
    measurable_glmCanonicalStat (continuous_id.div_const _ |>.measurable)
  rw [glmCumulant_apply, expFamilyCumulant_eq_log_integral hs]
  have heq : (fun y ↦ Real.exp ⟪EuclideanSpace.single (0 : Fin 1) η,
      glmCanonicalStat (linearRegressionStat σ) y⟫_ℝ) =
      fun y ↦ Real.exp ((η / σ ^ 2) * y) := by
    ext y; rw [single_zero_inner, linearRegressionStat_apply]; ring_nf
  have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := (σ ^ 2).toNNReal)) (η / σ ^ 2)
  rw [mgf] at hmgf
  have hmgf' : ∫ y, Real.exp ((η / σ ^ 2) * y) ∂gaussianReal 0 (σ ^ 2).toNNReal =
      Real.exp (0 * (η / σ ^ 2) + ↑(σ ^ 2).toNNReal * (η / σ ^ 2) ^ 2 / 2) := by
    simpa [id_def] using hmgf
  rw [heq, linearRegressionBaseMeasure_def, hmgf', Real.log_exp,
    Real.coe_toNNReal _ (sq_nonneg σ), zero_mul, zero_add]
  have hσ0 : σ ≠ 0 := hσ.ne'; field_simp [hσ0]

/-- Identifiability of `η ↦ expFamilyMeasure ... (EuclideanSpace.single 0 η)` for Gaussian
linear regression (`0 < σ`). -/
theorem linearRegression_injOn {σ : ℝ} (hσ : 0 < σ) :
    Set.InjOn (fun η ↦ expFamilyMeasure (linearRegressionBaseMeasure σ)
      (glmCanonicalStat (linearRegressionStat σ)) (EuclideanSpace.single 0 η))
      (glmDomain (linearRegressionBaseMeasure σ) (linearRegressionStat σ)) := by
  have hv_ne : (σ ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr (sq_pos_of_pos hσ)
  have hg0 := gaussianReal_of_var_ne_zero (0 : ℝ) hv_ne
  have hmeas_eq : ∀ η, expFamilyMeasure (linearRegressionBaseMeasure σ)
      (glmCanonicalStat (linearRegressionStat σ)) (EuclideanSpace.single 0 η) =
      gaussianReal η (σ ^ 2).toNNReal := fun η ↦ by
    have hdens_m : Measurable fun y : ℝ ↦ ENNReal.ofReal (expFamilyDensity
        (volume.withDensity (gaussianPDF 0 (σ ^ 2).toNNReal))
        (glmCanonicalStat (linearRegressionStat σ)) (EuclideanSpace.single 0 η) y) := by
      simp only [expFamilyDensity_apply, single_zero_inner, linearRegressionStat_apply]; fun_prop
    rw [expFamilyMeasure_def, linearRegressionBaseMeasure_def, hg0,
      gaussianReal_of_var_ne_zero η hv_ne, ← withDensity_mul _ (measurable_gaussianPDF 0 _) hdens_m]
    congr 1; ext y
    simp only [Pi.mul_apply, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    rw [expFamilyDensity_apply, single_zero_inner, linearRegressionStat_apply,
      show (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 (σ ^ 2).toNNReal x)) =
        linearRegressionBaseMeasure σ from by
          rw [linearRegressionBaseMeasure_def, hg0]; rfl,
      ← glmCumulant_apply, linearRegression_glmCumulant hσ η,
      gaussianPDFReal, gaussianPDFReal, mul_assoc, ← Real.exp_add]
    congr 2; rw [Real.coe_toNNReal _ (sq_nonneg σ)]
    have hσ0 : σ ≠ 0 := hσ.ne'; field_simp [hσ0]; ring
  intro η₁ _ η₂ _ h12; dsimp only at h12
  rw [hmeas_eq η₁, hmeas_eq η₂, gaussianReal_ext_iff] at h12; exact h12.1

private lemma posDef_expected_outer {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} {P : Measure Ω}
    {X₀ : Ω → EuclideanSpace ℝ (Fin D)}
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦ X₀ ω r * X₀ ω s) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X₀ ω⟫_ℝ = 0) → a = 0) :
    (∫ ω, Matrix.of (fun r s : Fin D ↦ X₀ ω r * X₀ ω s) ∂P).PosDef := by
  set M := ∫ ω, Matrix.of (fun r s : Fin D ↦ X₀ ω r * X₀ ω s) ∂P
  have hM_entry : ∀ r s : Fin D, M r s = ∫ ω, X₀ ω r * X₀ ω s ∂P := fun r s ↦
    ((matEntryCLM r s).integral_comp_comm hXX_int).symm
  have hM_int : ∀ r s : Fin D, Integrable (fun ω ↦ X₀ ω r * X₀ ω s) P := fun r s ↦
    (matEntryCLM r s).integrable_comp hXX_int
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (by
    ext r s; simp only [Matrix.transpose_apply, hM_entry, mul_comm])) fun a ha ↦ ?_
  set v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 a
  have hv_ne : v ≠ 0 := fun hv0 ↦ ha (congrArg WithLp.ofLp hv0)
  have hsq_eq : (fun ω ↦ ⟪v, X₀ ω⟫_ℝ ^ 2) =
      fun ω ↦ ∑ r : Fin D, ∑ s : Fin D, (a r * a s) * (X₀ ω r * X₀ ω s) :=
    funext fun ω ↦ sq_inner_eq_sum v (X₀ ω)
  have hsum_int : ∀ r, Integrable (fun ω ↦ ∑ s : Fin D, (a r * a s) * (X₀ ω r * X₀ ω s)) P :=
    fun r ↦ integrable_finsetSum _ fun s _ ↦ (hM_int r s).const_mul _
  have hsq_int : Integrable (fun ω ↦ ⟪v, X₀ ω⟫_ℝ ^ 2) P := by
    rw [hsq_eq]; exact integrable_finsetSum _ fun r _ ↦ hsum_int r
  have hint_eq : star a ⬝ᵥ (M *ᵥ a) = ∫ ω, ⟪v, X₀ ω⟫_ℝ ^ 2 ∂P := by
    rw [hsq_eq, integral_finsetSum _ fun r _ ↦ hsum_int r]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ (hM_int r s).const_mul _]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul, hM_entry]; ring
  rw [hint_eq]; by_contra hnot
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hsq_int).mp (le_antisymm (not_lt.mp hnot) (integral_nonneg fun _ ↦ sq_nonneg _))
  exact hv_ne (hX_nondeg v (hae0.mono fun ω hω ↦ sq_eq_zero_iff.mp hω))

private lemma linearRegression_kappa_int {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {σ : ℝ} (hσ : 0 < σ)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦ X₀ ω r * X₀ ω s) P)
    (θ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ glmCumulant (linearRegressionBaseMeasure σ) (linearRegressionStat σ)
      ⟪θ, X₀ ω⟫_ℝ) P := by
  have hpt : (fun ω ↦ glmCumulant (linearRegressionBaseMeasure σ) (linearRegressionStat σ)
      ⟪θ, X₀ ω⟫_ℝ) = fun ω ↦ (2 * σ ^ 2)⁻¹ *
        ∑ r : Fin D, ∑ s : Fin D, (θ r * θ s) * (X₀ ω r * X₀ ω s) :=
    funext fun ω ↦ by rw [linearRegression_glmCumulant hσ, div_eq_inv_mul, sq_inner_eq_sum]
  rw [hpt]
  exact (integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
    ((matEntryCLM r s).integrable_comp hXX_int).const_mul _).const_mul _

/-- Stationary-point identity `coordGradient f (linearRegressionMLE P X₀ Y₀) = 0`. -/
theorem coordGradient_linearRegressionPopulationLoss_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ} {P : Measure Ω} {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {Y₀ : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hYX_int : Integrable (fun ω ↦ Y₀ ω • X₀ ω) P)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦ X₀ ω r * X₀ ω s) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X₀ ω⟫_ℝ = 0) → a = 0) :
    coordGradient (glmPopulationLoss (linearRegressionBaseMeasure σ) (linearRegressionStat σ)
      P X₀ Y₀) (linearRegressionMLE P X₀ Y₀) = 0 := by
  set M := ∫ ω, Matrix.of (fun r s : Fin D ↦ X₀ ω r * X₀ ω s) ∂P
  set b := ∫ ω, Y₀ ω • X₀ ω ∂P
  set θ₀ := linearRegressionMLE P X₀ Y₀
  have hM_pd := posDef_expected_outer hXX_int hX_nondeg
  have hM_entry : ∀ r s : Fin D, M r s = ∫ ω, X₀ ω r * X₀ ω s ∂P := fun r s ↦
    ((matEntryCLM r s).integral_comp_comm hXX_int).symm
  have hM_int : ∀ r s : Fin D, Integrable (fun ω ↦ X₀ ω r * X₀ ω s) P := fun r s ↦
    (matEntryCLM r s).integrable_comp hXX_int
  let p : Fin D → EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := fun r ↦ EuclideanSpace.proj r
  have hf_eq : glmPopulationLoss (linearRegressionBaseMeasure σ) (linearRegressionStat σ) P X₀ Y₀ =
      fun θ ↦ (2 * σ ^ 2)⁻¹ * (∑ r : Fin D, ∑ s : Fin D, (p r θ * p s θ) * M r s) -
        (σ ^ 2)⁻¹ * ∑ r : Fin D, p r θ * b r := by
    ext θ
    have hsXY_int : Integrable (fun ω ↦ linearRegressionStat σ (Y₀ ω) • X₀ ω) P :=
      (hYX_int.smul (σ ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp [linearRegressionStat_apply, div_eq_inv_mul, smul_smul, mul_comm])
    have hsum_int : ∀ r : Fin D, Integrable (fun ω ↦
        ∑ s : Fin D, (θ r * θ s) * (X₀ ω r * X₀ ω s)) P := fun r ↦
      integrable_finsetSum _ fun s _ ↦ (hM_int r s).const_mul _
    rw [glmPopulationLoss_eq_sub_inner _ _ _ hsXY_int θ (linearRegression_kappa_int hσ hXX_int θ)]
    have hκ_int_eq : (∫ ω, glmCumulant (linearRegressionBaseMeasure σ) (linearRegressionStat σ)
        ⟪θ, X₀ ω⟫_ℝ ∂P) = (2 * σ ^ 2)⁻¹ * ∑ r : Fin D, ∑ s : Fin D, (p r θ * p s θ) * M r s := by
      have hfn : (fun ω ↦ glmCumulant (linearRegressionBaseMeasure σ) (linearRegressionStat σ)
          ⟪θ, X₀ ω⟫_ℝ) = fun ω ↦ (2 * σ ^ 2)⁻¹ *
            ∑ r : Fin D, ∑ s : Fin D, (θ r * θ s) * (X₀ ω r * X₀ ω s) :=
        funext fun ω ↦ by rw [linearRegression_glmCumulant hσ, div_eq_inv_mul, sq_inner_eq_sum]
      rw [hfn, integral_const_mul, integral_finsetSum _ fun r _ ↦ hsum_int r]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum _ fun s _ ↦ (hM_int r s).const_mul _]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul, hM_entry]; rfl
    have hs0 : ∫ ω, linearRegressionStat σ (Y₀ ω) • X₀ ω ∂P = (σ ^ 2)⁻¹ • b := by
      rw [← integral_smul]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simp [linearRegressionStat_apply, div_eq_inv_mul, smul_smul, mul_comm])
    rw [hκ_int_eq, hs0, inner_smul_right, PiLp.inner_apply]
    congr 2; exact Finset.sum_congr rfl fun r _ ↦ by simp [p, mul_comm]
  have hterm : ∀ r s : Fin D, HasFDerivAt (fun θ ↦ (p r θ * p s θ) * M r s)
      (M r s • (p r θ₀ • p s + p s θ₀ • p r)) θ₀ := fun r s ↦
    (((p r).hasFDerivAt.mul (p s).hasFDerivAt).mul_const (M r s)).congr_fderiv (by
      ext v; simp [smul_comm (M r s)])
  have h1 : HasFDerivAt (fun θ ↦ (2 * σ ^ 2)⁻¹ * ∑ r : Fin D, ∑ s : Fin D,
      (p r θ * p s θ) * M r s)
      ((2 * σ ^ 2)⁻¹ • ∑ r : Fin D, ∑ s : Fin D, M r s • (p r θ₀ • p s + p s θ₀ • p r)) θ₀ :=
    (HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun s _ ↦ hterm r s).const_mul _
  have h2 : HasFDerivAt (fun θ ↦ (σ ^ 2)⁻¹ * ∑ r : Fin D, p r θ * b r)
      ((σ ^ 2)⁻¹ • ∑ r : Fin D, b r • p r) θ₀ :=
    (HasFDerivAt.fun_sum fun r _ ↦ ((p r).hasFDerivAt.mul_const (b r)).congr_fderiv (by
      ext v; simp)).const_mul _
  have htot := h1.fun_sub h2
  rw [← hf_eq] at htot
  ext j; rw [PiLp.zero_apply, coordGradient_apply, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil, htot.fderiv]
  have hsingle (r : Fin D) : (EuclideanSpace.single j (1 : ℝ)).ofLp r = if r = j then 1 else 0 :=
    PiLp.single_apply 2 ℝ j 1 r
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_eq_mul, p,
    EuclideanSpace.coe_proj, hsingle]
  have hs1 : ∑ r : Fin D, ∑ s : Fin D, M r s *
      (θ₀ r * (if s = j then (1 : ℝ) else 0) + θ₀ s * (if r = j then 1 else 0)) =
      2 * ∑ s : Fin D, M j s * θ₀ s := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun r s ↦ if r = j then M r s * θ₀ s else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hswap : ∑ r : Fin D, M r j * θ₀ r = ∑ s : Fin D, M j s * θ₀ s :=
      Finset.sum_congr rfl fun r _ ↦ by simp only [hM_entry, mul_comm]
    rw [hswap]; ring
  have hs2 : ∑ r : Fin D, b r * (if r = j then (1 : ℝ) else 0) = b j := by simp
  have hMb : ∑ s : Fin D, M j s * θ₀ s = b j := by
    have hmul : M *ᵥ WithLp.ofLp θ₀ = WithLp.ofLp b := by
      have heq : WithLp.ofLp θ₀ = M⁻¹ *ᵥ WithLp.ofLp b := by
        ext i; simp [θ₀, linearRegressionMLE_apply, M, b]
      rw [heq, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M (IsUnit.mk0 M.det hM_pd.det_pos.ne'), Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun hmul j
  rw [hs1, hs2, hMb]; have hσ0 : σ ≠ 0 := hσ.ne'; field_simp [hσ0]; ring

/-- **Linear regression (`theorem:linear-regression`)**: under `0 < σ`, finite moments
`𝔼‖Y₀ • X₀‖ < ∞`, `𝔼‖X₀ X₀ᵀ‖ < ∞`, and non-degeneracy of `X₀`, almost surely the empirical
Gaussian linear-regression loss satisfies all hypotheses of `altogether_of_convex` on any open ball
`E` containing `θ₀ := linearRegressionMLE P X₀ Y₀`. -/
theorem linearRegression_satisfies_altogether {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hYX_int : Integrable (fun ω ↦ Y 0 ω • X 0 ω) P)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦ X 0 ω r * X 0 ω s) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : linearRegressionMLE P (X 0) (Y 0) ∈ E) :
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ glmEmpiricalLoss (linearRegressionBaseMeasure σ)
        (linearRegressionStat σ) X Y n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3 (fun θ ↦ glmEmpiricalLoss (linearRegressionBaseMeasure σ)
        (linearRegressionStat σ) X Y n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ glmEmpiricalLoss (linearRegressionBaseMeasure σ)
        (linearRegressionStat σ) X Y n θ ω)) ∧
      (∀ θ ∈ Set.univ, Tendsto (fun n ↦ glmEmpiricalLoss (linearRegressionBaseMeasure σ)
        (linearRegressionStat σ) X Y n θ ω) atTop
          (𝓝 (glmPopulationLoss (linearRegressionBaseMeasure σ)
            (linearRegressionStat σ) P (X 0) (Y 0) θ))) ∧
      coordGradient (glmPopulationLoss (linearRegressionBaseMeasure σ)
        (linearRegressionStat σ) P (X 0) (Y 0)) (linearRegressionMLE P (X 0) (Y 0)) = 0 ∧
      (coordHessian (glmPopulationLoss (linearRegressionBaseMeasure σ)
        (linearRegressionStat σ) P (X 0) (Y 0)) (linearRegressionMLE P (X 0) (Y 0))).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ glmEmpiricalLoss
        (linearRegressionBaseMeasure σ) (linearRegressionStat σ) X Y n η ω) θ ≤ C) := by
  have hs : Measurable (linearRegressionStat σ) := continuous_id.div_const _ |>.measurable
  have hℰ : IsOpen (glmDomain (linearRegressionBaseMeasure σ) (linearRegressionStat σ)) := by
    rw [linearRegression_glmDomain σ]; exact isOpen_univ
  have hsXY_int : Integrable (fun ω ↦ linearRegressionStat σ (Y 0 ω) • X 0 ω) P :=
    (hYX_int.smul (σ ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun ω ↦ by
      simp [linearRegressionStat_apply, div_eq_inv_mul, smul_smul, mul_comm])
  have hκ3_zero : ∀ η : ℝ, iteratedDeriv 3
      (glmCumulant (linearRegressionBaseMeasure σ) (linearRegressionStat σ)) η = 0 := fun η ↦ by
    have hκ_eq : glmCumulant (linearRegressionBaseMeasure σ) (linearRegressionStat σ) =
        fun η ↦ (2 * σ ^ 2)⁻¹ * η ^ 2 :=
      funext fun η ↦ by rw [linearRegression_glmCumulant hσ, div_eq_inv_mul]
    have hd1 : deriv (fun η : ℝ ↦ (2 * σ ^ 2)⁻¹ * η ^ 2) = fun η ↦ (σ ^ 2)⁻¹ * η := by
      ext η; rw [((hasDerivAt_pow 2 η).const_mul (2 * σ ^ 2)⁻¹).deriv]
      have hσ0 : σ ≠ 0 := hσ.ne'; field_simp [hσ0]; ring
    have hd2 : deriv (fun η : ℝ ↦ (σ ^ 2)⁻¹ * η) = fun _ ↦ (σ ^ 2)⁻¹ := by
      ext η; exact ((hasDerivAt_id η).const_mul _).deriv.trans (mul_one _)
    rw [hκ_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, deriv_const]
  have h3_int : ∀ j k l : Fin D, Integrable (fun ω ↦ sSup ((fun θ ↦ |iteratedDeriv 3
      (glmCumulant (linearRegressionBaseMeasure σ) (linearRegressionStat σ)) ⟪θ, X 0 ω⟫_ℝ *
      X 0 ω j * X 0 ω k * X 0 ω l|) '' closure E)) P := fun j k l ↦ by
    rcases hE_ball with ⟨c_E, r_E, hr_E, rfl⟩
    have hne : (closure (Metric.ball c_E r_E)).Nonempty :=
      ⟨c_E, subset_closure (Metric.mem_ball_self hr_E)⟩
    have hzero : (fun ω ↦ sSup ((fun θ ↦ |iteratedDeriv 3 (glmCumulant
        (linearRegressionBaseMeasure σ) (linearRegressionStat σ)) ⟪θ, X 0 ω⟫_ℝ *
        X 0 ω j * X 0 ω k * X 0 ω l|) '' closure (Metric.ball c_E r_E))) = fun _ ↦ (0 : ℝ) := by
      ext ω; simp only [hκ3_zero, zero_mul, abs_zero, hne.image_const, csSup_singleton]
    rw [hzero]; exact integrable_zero _ _ _
  exact glm_satisfies_altogether (𝒳 := Set.univ) (Θ := Set.univ) hs isOpen_univ convex_univ hℰ
    (linearRegression_injOn hσ) (fun _ _ _ _ ↦ by rw [linearRegression_glmDomain σ]; trivial)
    (fun _ _ ↦ trivial) hX_meas hY_meas hindep hident
    (coordGradient_linearRegressionPopulationLoss_eq_zero hσ hYX_int hXX_int hX_nondeg)
    hsXY_int (fun θ _ ↦ linearRegression_kappa_int hσ hXX_int θ) hX_nondeg hE_ball hθ₀_E
    (subset_univ _) h3_int

/-- Full Bernstein–von Mises, Laplace, and concentration corollary for Gaussian linear
regression. -/
theorem linearRegression_bvm_laplace_and_concentration {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hYX_int : Integrable (fun ω ↦ Y 0 ω • X 0 ω) P)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦ X 0 ω r * X 0 ω s) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : linearRegressionMLE P (X 0) (Y 0) ∈ E) {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π (linearRegressionMLE P (X 0) (Y 0)))
    (hπ_pos : 0 < π (linearRegressionMLE P (X 0) (Y 0))) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E (linearRegressionMLE P (X 0) (Y 0)) π
      (fun n θ ↦ glmEmpiricalLoss (linearRegressionBaseMeasure σ) (linearRegressionStat σ)
        X Y n θ ω) (glmPopulationLoss (linearRegressionBaseMeasure σ)
        (linearRegressionStat σ) P (X 0) (Y 0)) :=
  bvm_of_satisfies hE_ball hθ₀_E hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos
    (linearRegression_satisfies_altogether hσ hX_meas hY_meas hindep hident hYX_int hXX_int
      hX_nondeg hE_ball hθ₀_E)

end LinearRegression

/-! ### 3. Logistic regression (§6.2.2, `theorem:logreg`) -/

section LogisticRegression

/-- Bernoulli counting reference measure `δ₀ + δ₁` on `ℝ` for logistic regression. -/
def logisticBaseMeasure : Measure ℝ := Measure.dirac 0 + Measure.dirac 1

theorem logisticBaseMeasure_def : logisticBaseMeasure = Measure.dirac 0 + Measure.dirac 1 := by rfl

@[simp, grind =] theorem logisticBaseMeasure_apply (B : Set ℝ) :
    logisticBaseMeasure B = Measure.dirac 0 B + Measure.dirac 1 B := by rfl

/-- Canonical sufficient statistic `s(y) = y` for logistic regression. -/
def logisticStat (y : ℝ) : ℝ := y

theorem logisticStat_def : logisticStat = fun y ↦ y := by rfl

@[simp, grind =] theorem logisticStat_apply (y : ℝ) : logisticStat y = y := by rfl

/-- Logistic sigmoid function `σ(η) = (1 + exp(-η))⁻¹`. -/
def logisticSigmoid (η : ℝ) : ℝ := (1 + Real.exp (-η))⁻¹

theorem logisticSigmoid_def : logisticSigmoid = fun η ↦ (1 + Real.exp (-η))⁻¹ := by rfl

@[simp, grind =] theorem logisticSigmoid_apply (η : ℝ) :
    logisticSigmoid η = (1 + Real.exp (-η))⁻¹ := by rfl

theorem logisticSigmoid_pos (η : ℝ) : 0 < logisticSigmoid η := by
  rw [logisticSigmoid_apply]; positivity

theorem logisticSigmoid_lt_one (η : ℝ) : logisticSigmoid η < 1 := by
  rw [logisticSigmoid_apply]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos (-η)))

theorem logisticSigmoid_injective : Function.Injective logisticSigmoid := by
  intro η₁ η₂ h
  simp only [logisticSigmoid_apply, inv_inj, add_right_inj, Real.exp_eq_exp, neg_inj] at h; exact h

private lemma hasDerivAt_logisticSigmoid (η : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid η * (1 - logisticSigmoid η)) η := by
  have h1 := ((hasDerivAt_neg η).exp.const_add 1).inv (by positivity : 1 + Real.exp (-η) ≠ 0)
  change HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) _ η
  refine h1.congr_deriv ?_; rw [logisticSigmoid_apply]
  have hp : (0 : ℝ) < 1 + Real.exp (-η) := by positivity
  field_simp [hp.ne']; ring

private lemma logistic_expFamilyPartition (η : ℝ) :
    expFamilyPartition logisticBaseMeasure (glmCanonicalStat logisticStat)
      (EuclideanSpace.single 0 η) = ENNReal.ofReal (1 + Real.exp η) := by
  rw [expFamilyPartition_def, logisticBaseMeasure_def, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, single_zero_inner, single_zero_inner, logisticStat_apply, logisticStat_apply,
    mul_zero, mul_one, Real.exp_zero, ENNReal.ofReal_one,
    ENNReal.ofReal_add zero_le_one (Real.exp_pos η).le, ENNReal.ofReal_one]

/-- The natural domain of logistic regression is all of `ℝ`. -/
theorem logistic_glmDomain : glmDomain logisticBaseMeasure logisticStat = Set.univ := by
  ext η; simp only [Set.mem_univ, iff_true, mem_glmDomain_iff, mem_expFamilyDomain_iff,
    logistic_expFamilyPartition]
  exact ⟨ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)), ENNReal.ofReal_ne_top⟩

/-- Closed-form cumulant generating function `κ(η) = log(1 + exp(η))` for logistic regression. -/
theorem logistic_glmCumulant (η : ℝ) :
    glmCumulant logisticBaseMeasure logisticStat η = Real.log (1 + Real.exp η) := by
  rw [glmCumulant_apply, expFamilyCumulant_def, logistic_expFamilyPartition,
    ENNReal.toReal_ofReal (by positivity)]

/-- Identifiability of the logistic exponential family via evaluation at `{1}`. -/
theorem logistic_injOn :
    Set.InjOn (fun η ↦ expFamilyMeasure logisticBaseMeasure (glmCanonicalStat logisticStat)
      (EuclideanSpace.single 0 η)) (glmDomain logisticBaseMeasure logisticStat) := by
  have hmass : ∀ η, expFamilyMeasure logisticBaseMeasure (glmCanonicalStat logisticStat)
      (EuclideanSpace.single 0 η) {1} = ENNReal.ofReal (logisticSigmoid η) := fun η ↦ by
    rw [expFamilyMeasure_apply _ _ _ (measurableSet_singleton 1),
      ← lintegral_indicator (measurableSet_singleton 1), logisticBaseMeasure_def,
      lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [Set.mem_singleton_iff, zero_ne_one, not_false_eq_true, Set.indicator_of_notMem,
      Set.indicator_of_mem, zero_add]
    congr 1
    rw [expFamilyDensity_apply, single_zero_inner, logisticStat_apply, mul_one,
      ← logisticBaseMeasure_def, ← glmCumulant_apply, logistic_glmCumulant η, Real.exp_sub,
      Real.exp_log (by positivity : 0 < 1 + Real.exp η), logisticSigmoid_apply, Real.exp_neg]
    field_simp [(Real.exp_pos η).ne']; ring
  intro η₁ _ η₂ _ h12; dsimp only at h12
  have hpt := congrArg (fun μ : Measure ℝ ↦ μ {1}) h12
  rw [hmass η₁, hmass η₂, ENNReal.ofReal_eq_ofReal_iff (logisticSigmoid_pos η₁).le
    (logisticSigmoid_pos η₂).le] at hpt
  exact logisticSigmoid_injective hpt

private lemma iteratedDeriv_three_logistic :
    iteratedDeriv 3 (glmCumulant logisticBaseMeasure logisticStat) =
      fun t ↦ logisticSigmoid t * (1 - logisticSigmoid t) * (1 - 2 * logisticSigmoid t) := by
  have hκ_eq : glmCumulant logisticBaseMeasure logisticStat = fun t ↦ Real.log (1 + Real.exp t) :=
    funext logistic_glmCumulant
  have hκ_deriv : deriv (glmCumulant logisticBaseMeasure logisticStat) = logisticSigmoid := by
    ext t; rw [hκ_eq]
    refine (((Real.hasDerivAt_exp t).const_add 1).log (by positivity)).congr_deriv ?_ |>.deriv
    rw [logisticSigmoid_apply, Real.exp_neg]; field_simp [(Real.exp_pos t).ne']; ring
  have hσ_deriv : deriv logisticSigmoid = fun t ↦ logisticSigmoid t * (1 - logisticSigmoid t) :=
    funext fun t ↦ (hasDerivAt_logisticSigmoid t).deriv
  ext t; rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hκ_deriv, hσ_deriv]
  have hd := hasDerivAt_logisticSigmoid t
  exact (by convert hd.mul ((hasDerivAt_const t 1).sub hd) using 1; simp only [Pi.sub_apply]; ring :
    HasDerivAt (fun u ↦ logisticSigmoid u * (1 - logisticSigmoid u))
      (logisticSigmoid t * (1 - logisticSigmoid t) * (1 - 2 * logisticSigmoid t)) t).deriv

/-- Exact third derivative of `glmCumulant logisticBaseMeasure logisticStat`:
`κ'''(η) = σ(η)(1 - σ(η))(1 - 2σ(η))`. -/
theorem logistic_cumulant_third_deriv_eq (η : ℝ) :
    iteratedDeriv 3 (glmCumulant logisticBaseMeasure logisticStat) η =
      logisticSigmoid η * (1 - logisticSigmoid η) * (1 - 2 * logisticSigmoid η) := by
  rw [iteratedDeriv_three_logistic]

/-- Counterexample at `η = 0` to the prose identity
`κ''' = σ(1 - σ)(1 - 2σ)^2 - 2σ^2(1 - σ)^2` in the proof of `theorem:logreg`
(`arXiv:1907.09611v2`, `paper.tex` line 1301): the actual third derivative at `0` is `0`,
whereas the right-hand side evaluates to `-1 / 8`. -/
theorem logistic_cumulant_third_deriv_prose_counterexample :
    iteratedDeriv 3 (glmCumulant logisticBaseMeasure logisticStat) 0 = 0 ∧
      logisticSigmoid 0 * (1 - logisticSigmoid 0) * (1 - 2 * logisticSigmoid 0) ^ 2 -
        2 * logisticSigmoid 0 ^ 2 * (1 - logisticSigmoid 0) ^ 2 = -(1 / 8 : ℝ) := by
  have hσ0 : logisticSigmoid 0 = 1 / 2 := by rw [logisticSigmoid_apply]; norm_num
  rw [iteratedDeriv_three_logistic]; dsimp only; rw [hσ0]; norm_num

/-- Global bound `|κ'''(η)| ≤ 3` (in fact `≤ 1`) for the logistic cumulant function. -/
theorem abs_iteratedDeriv_three_logistic_le (η : ℝ) :
    |iteratedDeriv 3 (glmCumulant logisticBaseMeasure logisticStat) η| ≤ 3 := by
  rw [iteratedDeriv_three_logistic]; dsimp only
  have hσ0 := (logisticSigmoid_pos η).le
  have hσ1 := (logisticSigmoid_lt_one η).le
  have h1 : 0 ≤ logisticSigmoid η * (1 - logisticSigmoid η) := mul_nonneg hσ0 (sub_nonneg.mpr hσ1)
  have h2 : logisticSigmoid η * (1 - logisticSigmoid η) ≤ 1 :=
    (mul_le_mul hσ1 (sub_le_self 1 hσ0) (sub_nonneg.mpr hσ1) zero_le_one).trans_eq (one_mul _)
  rw [abs_mul, abs_of_nonneg h1]
  calc logisticSigmoid η * (1 - logisticSigmoid η) * |1 - 2 * logisticSigmoid η|
      ≤ 1 * 1 := mul_le_mul h2 (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
    _ ≤ 3 := by norm_num

/-- **Logistic regression (`theorem:logreg`)**: under binary `Y_i ∈ {0, 1}`, finite third
moments `𝔼|X_{0j} X_{0k} X_{0l}| < ∞`, non-degeneracy of `X₀`, and stationary population point
`coordGradient f θ₀ = 0`, almost surely the logistic regression loss satisfies all hypotheses of
`altogether_of_convex` on any open ball `E` containing `θ₀`. -/
theorem logisticRegression_satisfies_altogether {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → ℝ} {θ₀ : EuclideanSpace ℝ (Fin D)} (hY_mem : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1)
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hgrad₀ : coordGradient (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0))
      θ₀ = 0)
    (hX3_int : ∀ j k l : Fin D, Integrable (fun ω ↦ |X 0 ω j * X 0 ω k * X 0 ω l|) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r) (hθ₀_E : θ₀ ∈ E) :
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3
        (fun θ ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ
        (fun θ ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω)) ∧
      (∀ θ ∈ Set.univ, Tendsto
        (fun n ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω) atTop
          (𝓝 (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0) θ))) ∧
      coordGradient (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0)) θ₀ = 0 ∧
      (coordHessian (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0))
        θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree
        (fun η ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n η ω) θ ≤ C) := by
  have hℰ : IsOpen (glmDomain logisticBaseMeasure logisticStat) := by
    rw [logistic_glmDomain]; exact isOpen_univ
  have hc_meas : ∀ r : Fin D, Measurable fun ω ↦ X 0 ω r := fun r ↦
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp (hX_meas 0)
  have hX1_int : ∀ j : Fin D, Integrable (fun ω ↦ |X 0 ω j|) P := fun j ↦ by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hX3_int j j j))
      (continuous_abs.measurable.comp (hc_meas j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]; dsimp only [Pi.add_apply]
    have h0 : 0 ≤ |X 0 ω j| := abs_nonneg _
    rcases le_or_gt |X 0 ω j| 1 with h1 | h1
    · linarith [abs_nonneg (X 0 ω j * X 0 ω j * X 0 ω j)]
    · have h3 : |X 0 ω j| * |X 0 ω j| * |X 0 ω j| = |X 0 ω j * X 0 ω j * X 0 ω j| := by
        simp only [abs_mul]
      nlinarith
  have hYX_int : Integrable (fun ω ↦ logisticStat (Y 0 ω) • X 0 ω) P := by
    have hsum : Integrable (fun ω ↦ ∑ j : Fin D, (Y 0 ω * X 0 ω j) •
        EuclideanSpace.single j (1 : ℝ)) P := integrable_finsetSum _ fun j _ ↦ by
      have hj : Integrable (fun ω ↦ Y 0 ω * X 0 ω j) P :=
        Integrable.mono' (hX1_int j) ((hY_meas 0).mul (hc_meas j)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]; rcases hY_mem 0 ω with h | h <;> simp [h])
      exact hj.smul_const _
    exact hsum.congr (Filter.Eventually.of_forall fun ω ↦ by
      ext r; simp [Finset.sum_apply, Pi.single_apply])
  have hκ_int : ∀ θ : EuclideanSpace ℝ (Fin D), Integrable (fun ω ↦ glmCumulant
      logisticBaseMeasure logisticStat ⟪θ, X 0 ω⟫_ℝ) P := fun θ ↦ by
    have hdom_int : Integrable (fun ω ↦ Real.log 2 + ∑ j : Fin D, |θ j| * |X 0 ω j|) P :=
      (integrable_const _).add (integrable_finsetSum _ fun j _ ↦ (hX1_int j).const_mul _)
    rw [show (fun ω ↦ glmCumulant logisticBaseMeasure logisticStat ⟪θ, X 0 ω⟫_ℝ) =
        fun ω ↦ Real.log (1 + Real.exp ⟪θ, X 0 ω⟫_ℝ) from funext fun ω ↦ logistic_glmCumulant _]
    have hm : Measurable fun ω ↦ Real.log (1 + Real.exp ⟪θ, X 0 ω⟫_ℝ) :=
      ((continuous_const.add Real.continuous_exp).log fun _ ↦
        (add_pos zero_lt_one (Real.exp_pos _)).ne').measurable.comp
        ((innerSL ℝ θ).continuous.measurable.comp (hX_meas 0))
    refine Integrable.mono' hdom_int hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))]
    have h1 : 1 + Real.exp ⟪θ, X 0 ω⟫_ℝ ≤ 2 * Real.exp |⟪θ, X 0 ω⟫_ℝ| := by
      linarith [Real.one_le_exp (abs_nonneg ⟪θ, X 0 ω⟫_ℝ),
        Real.exp_le_exp.mpr (le_abs_self ⟪θ, X 0 ω⟫_ℝ)]
    have hlog_bd := (Real.log_le_log (by positivity) h1).trans_eq
      (by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp])
    have hin_bd : |⟪θ, X 0 ω⟫_ℝ| ≤ ∑ j : Fin D, |θ j| * |X 0 ω j| := by
      rw [PiLp.inner_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, abs_mul, mul_comm])
    linarith
  have hκ3_cont : Continuous (iteratedDeriv 3 (glmCumulant logisticBaseMeasure logisticStat)) := by
    have hσ_cont : Continuous logisticSigmoid :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_logisticSigmoid t).continuousAt
    rw [iteratedDeriv_three_logistic]
    exact (hσ_cont.mul (continuous_const.sub hσ_cont)).mul
      (continuous_const.sub (continuous_const.mul hσ_cont))
  have h3_int : ∀ j k l : Fin D, Integrable (fun ω ↦ sSup ((fun θ ↦ |iteratedDeriv 3
      (glmCumulant logisticBaseMeasure logisticStat) ⟪θ, X 0 ω⟫_ℝ *
      X 0 ω j * X 0 ω k * X 0 ω l|) '' closure E)) P := fun j k l ↦ by
    refine Integrable.mono' ((hX3_int j k l).const_mul 3)
      (measurable_sSup_triple hκ3_cont hE_ball (hX_meas 0) j k l).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rcases hE_ball with ⟨c_E, r_E, hr_E, hE_eq⟩
    have hne : (closure E).Nonempty := ⟨c_E, subset_closure (hE_eq ▸ Metric.mem_ball_self hr_E)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; positivity))]
    refine csSup_le (hne.image _) ?_; rintro _ ⟨θ, _, rfl⟩
    dsimp only
    rw [show |iteratedDeriv 3 (glmCumulant logisticBaseMeasure logisticStat) ⟪θ, X 0 ω⟫_ℝ *
        X 0 ω j * X 0 ω k * X 0 ω l| =
        |iteratedDeriv 3 (glmCumulant logisticBaseMeasure logisticStat) ⟪θ, X 0 ω⟫_ℝ| *
        |X 0 ω j * X 0 ω k * X 0 ω l| from by simp only [abs_mul]; ring]
    exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_three_logistic_le _) (abs_nonneg _)
  exact glm_satisfies_altogether (𝒳 := Set.univ) (Θ := Set.univ) measurable_id isOpen_univ
    convex_univ hℰ logistic_injOn (fun _ _ _ _ ↦ by rw [logistic_glmDomain]; trivial)
    (fun _ _ ↦ trivial) hX_meas hY_meas hindep hident hgrad₀ hYX_int (fun θ _ ↦ hκ_int θ)
    hX_nondeg hE_ball hθ₀_E (subset_univ _) h3_int

/-- Full Bernstein–von Mises, Laplace, and concentration corollary for logistic regression. -/
theorem logisticRegression_bvm_laplace_and_concentration {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → ℝ} {θ₀ : EuclideanSpace ℝ (Fin D)} (hY_mem : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1)
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hgrad₀ : coordGradient (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0))
      θ₀ = 0)
    (hX3_int : ∀ j k l : Fin D, Integrable (fun ω ↦ |X 0 ω j * X 0 ω k * X 0 ω l|) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r) (hθ₀_E : θ₀ ∈ E)
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int1 : ∫ θ, π θ = 1) (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω)
      (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0)) :=
  bvm_of_satisfies hE_ball hθ₀_E hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos
    (logisticRegression_satisfies_altogether hY_mem hX_meas hY_meas hindep hident hgrad₀ hX3_int
      hX_nondeg hE_ball hθ₀_E)

end LogisticRegression

/-! ### 4. Poisson regression (§6.2.3, `theorem:poisson`) -/

section PoissonRegression

/-- Poisson counting reference measure `∑_{n=0}^∞ (n!)⁻¹ δ_n` on `ℕ`. -/
def poissonBaseMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) • Measure.dirac n

theorem poissonBaseMeasure_def : poissonBaseMeasure =
    Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) • Measure.dirac n := by rfl

@[simp, grind =] theorem poissonBaseMeasure_apply {B : Set ℕ} (hB : MeasurableSet B) :
    poissonBaseMeasure B = ∑' n : ℕ, ((n.factorial : ℝ≥0∞)⁻¹) * Measure.dirac n B := by
  simp [poissonBaseMeasure_def, Measure.sum_apply _ hB]

/-- Canonical sufficient statistic `s(y) = (y : ℝ)` on `ℕ` for Poisson regression. -/
def poissonStat (y : ℕ) : ℝ := y

theorem poissonStat_def : poissonStat = fun y : ℕ ↦ (y : ℝ) := by rfl

@[simp, grind =] theorem poissonStat_apply (y : ℕ) : poissonStat y = (y : ℝ) := by rfl

private lemma poisson_expFamilyPartition (η : ℝ) :
    expFamilyPartition poissonBaseMeasure (glmCanonicalStat poissonStat)
      (EuclideanSpace.single 0 η) = ENNReal.ofReal (Real.exp (Real.exp η)) := by
  rw [expFamilyPartition_def, poissonBaseMeasure_def, lintegral_sum_measure]
  have hterm : ∀ n : ℕ, ∫⁻ y, ENNReal.ofReal (Real.exp ⟪EuclideanSpace.single (0 : Fin 1) η,
      glmCanonicalStat poissonStat y⟫_ℝ) ∂(((n.factorial : ℝ≥0∞)⁻¹) • Measure.dirac n) =
      ENNReal.ofReal ((Real.exp η) ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [lintegral_smul_measure, lintegral_dirac, single_zero_inner, poissonStat_apply, mul_comm η,
      Real.exp_nat_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity),
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (Real.summable_pow_div_factorial _)]
  congr 1; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The natural domain of Poisson regression is all of `ℝ`. -/
theorem poisson_glmDomain : glmDomain poissonBaseMeasure poissonStat = Set.univ := by
  ext η; simp only [Set.mem_univ, iff_true, mem_glmDomain_iff, mem_expFamilyDomain_iff,
    poisson_expFamilyPartition]
  exact ⟨ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)), ENNReal.ofReal_ne_top⟩

/-- Closed-form cumulant generating function `κ(η) = exp(η)` for Poisson regression. -/
theorem poisson_glmCumulant (η : ℝ) :
    glmCumulant poissonBaseMeasure poissonStat η = Real.exp η := by
  rw [glmCumulant_apply, expFamilyCumulant_def, poisson_expFamilyPartition,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- Identifiability of the Poisson exponential family via evaluation at `{0}`. -/
theorem poisson_injOn :
    Set.InjOn (fun η ↦ expFamilyMeasure poissonBaseMeasure (glmCanonicalStat poissonStat)
      (EuclideanSpace.single 0 η)) (glmDomain poissonBaseMeasure poissonStat) := by
  have hmass : ∀ η, expFamilyMeasure poissonBaseMeasure (glmCanonicalStat poissonStat)
      (EuclideanSpace.single 0 η) {0} = ENNReal.ofReal (Real.exp (-Real.exp η)) := fun η ↦ by
    rw [expFamilyMeasure_apply _ _ _ (measurableSet_singleton 0),
      ← lintegral_indicator (measurableSet_singleton 0), poissonBaseMeasure_def,
      lintegral_sum_measure]
    have hterm : ∀ n : ℕ, ∫⁻ y, ({0} : Set ℕ).indicator (fun y ↦ ENNReal.ofReal (expFamilyDensity
        poissonBaseMeasure (glmCanonicalStat poissonStat) (EuclideanSpace.single 0 η) y)) y
        ∂(((n.factorial : ℝ≥0∞)⁻¹) • Measure.dirac n) =
        if n = 0 then ENNReal.ofReal (Real.exp (-Real.exp η)) else 0 := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [expFamilyDensity_apply, glmCanonicalStat_apply, EuclideanSpace.inner_single_left,
          poissonStat_apply, ← glmCumulant_apply, poisson_glmCumulant]
      · simp [hn]
    rw [tsum_congr fun n ↦ by simpa only [poissonBaseMeasure_def] using hterm n, tsum_ite_eq]
  intro η₁ _ η₂ _ h12; dsimp only at h12
  have hpt := congrArg (fun μ : Measure ℕ ↦ μ {0}) h12
  rw [hmass η₁, hmass η₂, ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
    (Real.exp_pos _).le] at hpt
  exact Real.exp_injective (neg_inj.mp (Real.exp_injective hpt))

/-- **Poisson regression (`theorem:poisson`)**: under count responses `Y_i ∈ ℕ`,
`𝔼‖(Y₀ : ℝ) • X₀‖ < ∞`, finite exponential moments `𝔼 exp(c ‖X₀‖) < ∞` for all `c > 0`,
non-degeneracy of `X₀`, and `coordGradient f θ₀ = 0`, almost surely the Poisson regression loss
satisfies all hypotheses of `altogether_of_convex` on any open ball `E` containing `θ₀`. -/
theorem poissonRegression_satisfies_altogether {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → ℕ} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hgrad₀ : coordGradient (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0))
      θ₀ = 0)
    (hYX_int : Integrable (fun ω ↦ poissonStat (Y 0 ω) • X 0 ω) P)
    (hexp_int : ∀ c : ℝ, 0 < c → Integrable (fun ω ↦ Real.exp (c * ‖X 0 ω‖)) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r) (hθ₀_E : θ₀ ∈ E) :
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3
        (fun θ ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ
        (fun θ ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω)) ∧
      (∀ θ ∈ Set.univ, Tendsto
        (fun n ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω) atTop
          (𝓝 (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0) θ))) ∧
      coordGradient (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0)) θ₀ = 0 ∧
      (coordHessian (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0))
        θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree
        (fun η ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n η ω) θ ≤ C) := by
  have hℰ : IsOpen (glmDomain poissonBaseMeasure poissonStat) := by
    rw [poisson_glmDomain]; exact isOpen_univ
  have hκ_int : ∀ θ : EuclideanSpace ℝ (Fin D), Integrable (fun ω ↦ glmCumulant
      poissonBaseMeasure poissonStat ⟪θ, X 0 ω⟫_ℝ) P := fun θ ↦ by
    rw [show (fun ω ↦ glmCumulant poissonBaseMeasure poissonStat ⟪θ, X 0 ω⟫_ℝ) =
        fun ω ↦ Real.exp ⟪θ, X 0 ω⟫_ℝ from funext fun ω ↦ poisson_glmCumulant _]
    refine Integrable.mono' (hexp_int (‖θ‖ + 1) (by positivity))
      (Real.continuous_exp.measurable.comp
        ((innerSL ℝ θ).continuous.measurable.comp (hX_meas 0))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm θ (X 0 ω)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))))
  have hκ3_eq : iteratedDeriv 3 (glmCumulant poissonBaseMeasure poissonStat) = Real.exp := by
    have hκ_eq : glmCumulant poissonBaseMeasure poissonStat = Real.exp := funext poisson_glmCumulant
    rw [hκ_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp,
      Real.deriv_exp, Real.deriv_exp]
  have h3_int : ∀ j k l : Fin D, Integrable (fun ω ↦ sSup ((fun θ ↦ |iteratedDeriv 3
      (glmCumulant poissonBaseMeasure poissonStat) ⟪θ, X 0 ω⟫_ℝ *
      X 0 ω j * X 0 ω k * X 0 ω l|) '' closure E)) P := fun j k l ↦ by
    rcases hE_ball with ⟨c_E, r_E, hr_E, rfl⟩
    set c : ℝ := ‖c_E‖ + r_E + 1
    refine Integrable.mono' ((hexp_int (c + 1) (by positivity)).const_mul 6)
      (measurable_sSup_triple (hκ3_eq ▸ Real.continuous_exp) ⟨c_E, r_E, hr_E, rfl⟩
        (hX_meas 0) j k l).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hne : (closure (Metric.ball c_E r_E)).Nonempty :=
      ⟨c_E, subset_closure (Metric.mem_ball_self hr_E)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; positivity))]
    refine csSup_le (hne.image _) ?_; rintro _ ⟨θ, hθ, rfl⟩
    have hθ_norm : ‖θ‖ ≤ ‖c_E‖ + r_E := by
      have hdist := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hθ)
      calc ‖θ‖ = ‖(θ - c_E) + c_E‖ := by abel_nf
        _ ≤ ‖θ - c_E‖ + ‖c_E‖ := norm_add_le _ _
        _ ≤ ‖c_E‖ + r_E := by rw [← dist_eq_norm]; linarith
    have hexp_bd : Real.exp ⟪θ, X 0 ω⟫_ℝ ≤ Real.exp (c * ‖X 0 ω‖) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm θ (X 0 ω)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))))
    have hpow_bd : |X 0 ω j| * |X 0 ω k| * |X 0 ω l| ≤ 6 * Real.exp ‖X 0 ω‖ := by
      have h1 (r : Fin D) : |X 0 ω r| ≤ ‖X 0 ω‖ := PiLp.norm_apply_le (X 0 ω) r
      have hn3 : |X 0 ω j| * |X 0 ω k| * |X 0 ω l| ≤ ‖X 0 ω‖ ^ 3 := by
        have := mul_le_mul (mul_le_mul (h1 j) (h1 k) (abs_nonneg _) (norm_nonneg _)) (h1 l)
          (abs_nonneg _) (by positivity)
        linarith [show ‖X 0 ω‖ * ‖X 0 ω‖ * ‖X 0 ω‖ = ‖X 0 ω‖ ^ 3 by ring]
      have h6 := Real.pow_div_factorial_le_exp ‖X 0 ω‖ (norm_nonneg _) 3
      norm_num [Nat.factorial] at h6; linarith
    rw [hκ3_eq]
    calc |Real.exp ⟪θ, X 0 ω⟫_ℝ * X 0 ω j * X 0 ω k * X 0 ω l|
        = Real.exp ⟪θ, X 0 ω⟫_ℝ * (|X 0 ω j| * |X 0 ω k| * |X 0 ω l|) := by
          simp only [abs_mul, abs_of_pos (Real.exp_pos _)]; ring
      _ ≤ Real.exp (c * ‖X 0 ω‖) * (6 * Real.exp ‖X 0 ω‖) :=
          mul_le_mul hexp_bd hpow_bd (by positivity) (Real.exp_pos _).le
      _ = 6 * Real.exp ((c + 1) * ‖X 0 ω‖) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  exact glm_satisfies_altogether (𝒳 := Set.univ) (Θ := Set.univ) Measurable.of_discrete
    isOpen_univ convex_univ hℰ poisson_injOn (fun _ _ _ _ ↦ by rw [poisson_glmDomain]; trivial)
    (fun _ _ ↦ trivial) hX_meas hY_meas hindep hident hgrad₀ hYX_int (fun θ _ ↦ hκ_int θ)
    hX_nondeg hE_ball hθ₀_E (subset_univ _) h3_int

/-- Full Bernstein–von Mises, Laplace, and concentration corollary for Poisson regression. -/
theorem poissonRegression_bvm_laplace_and_concentration {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → ℕ} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hgrad₀ : coordGradient (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0))
      θ₀ = 0)
    (hYX_int : Integrable (fun ω ↦ poissonStat (Y 0 ω) • X 0 ω) P)
    (hexp_int : ∀ c : ℝ, 0 < c → Integrable (fun ω ↦ Real.exp (c * ‖X 0 ω‖)) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r) (hθ₀_E : θ₀ ∈ E)
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int1 : ∫ θ, π θ = 1) (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E θ₀ π
      (fun n θ ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω)
      (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0)) :=
  bvm_of_satisfies hE_ball hθ₀_E hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos
    (poissonRegression_satisfies_altogether hX_meas hY_meas hindep hident hgrad₀ hYX_int hexp_int
      hX_nondeg hE_ball hθ₀_E)

end PoissonRegression

/-! ### 5. Two-dimensional non-degenerate regression witnesses -/

section Witnesses

private lemma integrable_rademacherSquareMeasure {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    Integrable f rademacherSquareMeasure := by
  have hd (p : EuclideanSpace ℝ (Fin 2)) : Integrable f (Measure.dirac p) :=
    integrable_dirac (by simp)
  rw [rademacherSquareMeasure_def, ← Measure.coe_nnreal_smul]
  exact (((hd _).add_measure (hd _)).add_measure (hd _)).add_measure (hd _) |>.smul_measure
    ENNReal.coe_ne_top

private lemma integral_rademacherSquareMeasure_local (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂rademacherSquareMeasure =
      (f (WithLp.toLp 2 ![1, 1]) + f (WithLp.toLp 2 ![1, -1]) +
        f (WithLp.toLp 2 ![-1, 1]) + f (WithLp.toLp 2 ![-1, -1])) / 4 := by
  have hd (p : EuclideanSpace ℝ (Fin 2)) : Integrable f (Measure.dirac p) :=
    integrable_dirac (by simp)
  have h12 := (hd (WithLp.toLp 2 ![1, 1])).add_measure (hd (WithLp.toLp 2 ![1, -1]))
  have h123 := h12.add_measure (hd (WithLp.toLp 2 ![-1, 1]))
  rw [rademacherSquareMeasure_def, integral_smul_nnreal_measure,
    integral_add_measure h123 (hd (WithLp.toLp 2 ![-1, -1])),
    integral_add_measure h12 (hd (WithLp.toLp 2 ![-1, 1])),
    integral_add_measure (hd (WithLp.toLp 2 ![1, 1])) (hd (WithLp.toLp 2 ![1, -1])),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]; ring

private lemma rademacher_outer_integral :
    ∫ x, Matrix.of (fun r s : Fin 2 ↦ x r * x s) ∂rademacherSquareMeasure = 1 := by
  ext r s
  change matEntryCLM r s (∫ x, Matrix.of (fun r s : Fin 2 ↦ x r * x s) ∂rademacherSquareMeasure) =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) r s
  rw [← (matEntryCLM r s).integral_comp_comm (integrable_rademacherSquareMeasure _)]
  dsimp only [matEntryCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [integral_rademacherSquareMeasure_local]; fin_cases r <;> fin_cases s <;> norm_num

private lemma integrable_rademacherCoin {E : Type*} [NormedAddCommGroup E]
    (μc : Measure (Fin 2)) [IsProbabilityMeasure μc]
    (f : EuclideanSpace ℝ (Fin 2) × Fin 2 → E) (hf : AEStronglyMeasurable f
      (rademacherSquareMeasure.prod μc)) :
    Integrable f (rademacherSquareMeasure.prod μc) := by
  rw [integrable_prod_iff' hf]
  exact ⟨Filter.Eventually.of_forall fun _ ↦ integrable_rademacherSquareMeasure _,
    Integrable.of_finite⟩

private lemma isProb_coinFin2 :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0) • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)) := by
  constructor
  simp only [Measure.coe_nnreal_smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply]
  push_cast; rw [one_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma rademacherCoin_grad_zero {𝒴 : Type*} [MeasurableSpace 𝒴] {ν : Measure 𝒴}
    {s : 𝒴 → ℝ} {κ : ℝ → ℝ} (hκ_eq : ∀ η, glmCumulant ν s η = κ η)
    (hκ_cont : Continuous κ) {c : ℝ} (hκ_deriv : HasDerivAt κ c 0)
    (y_fn : Fin 2 → 𝒴) (hy_meas : Measurable y_fn) (hs_cast : ∀ k : Fin 2, s (y_fn k) = (k : ℝ)) :
    let coin : Measure (Fin 2) := (1 / 2 : ℝ≥0) • (Measure.dirac 0 + Measure.dirac 1)
    let P := Measure.infinitePi fun _ : ℕ ↦ rademacherSquareMeasure.prod coin
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) → 𝒴 := fun i ω ↦ y_fn (ω i).2
    IsProbabilityMeasure P ∧ (∀ i, P.map (fun ω ↦ ω i) = rademacherSquareMeasure.prod coin) ∧
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) ∧
      Integrable (fun ω ↦ s (Y 0 ω) • X 0 ω) P ∧
      coordGradient (glmPopulationLoss ν s P (X 0) (Y 0)) 0 = 0 ∧
      (∀ a : EuclideanSpace ℝ (Fin 2), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0) := by
  let coin : Measure (Fin 2) := (1 / 2 : ℝ≥0) • (Measure.dirac 0 + Measure.dirac 1)
  have : IsProbabilityMeasure coin := isProb_coinFin2
  let μ := rademacherSquareMeasure.prod coin
  let P := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ (ω i).1
  let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) → 𝒴 := fun i ω ↦ y_fn (ω i).2
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    (hy_meas.comp measurable_snd).comp (measurable_pi_apply i)
  let φ : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2) × 𝒴 := fun p ↦ (p.1, y_fn p.2)
  have hφ : Measurable φ := measurable_fst.prodMk (hy_meas.comp measurable_snd)
  have hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ p ↦ p)
      (fun _ ↦ measurable_id)).comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hmap : ∀ i, P.map (fun ω ↦ ω i) = μ := fun i ↦ Measure.infinitePi_map_eval _ i
  have hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P :=
    fun i ↦
    { aemeasurable_fst := ((hX_meas i).prodMk (hY_meas i)).aemeasurable
      aemeasurable_snd := ((hX_meas 0).prodMk (hY_meas 0)).aemeasurable
      map_eq := by
        rw [show (fun ω ↦ (X i ω, Y i ω)) = φ ∘ (fun ω ↦ ω i) from rfl,
          show (fun ω ↦ (X 0 ω, Y 0 ω)) = φ ∘ (fun ω ↦ ω 0) from rfl,
          ← Measure.map_map hφ (measurable_pi_apply i),
          ← Measure.map_map hφ (measurable_pi_apply 0), hmap i, hmap 0] }
  have hsy_meas : Measurable fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ s (y_fn p.2) • p.1 := by
    have h1 : (fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ s (y_fn p.2) • p.1) =
        fun p ↦ (p.2 : ℝ) • p.1 := funext fun p ↦ by rw [hs_cast p.2]
    rw [h1]
    exact ((Measurable.of_discrete (f := fun k : Fin 2 ↦ (k : ℝ))).comp
      measurable_snd).smul measurable_fst
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ s (y_fn p.2) • p.1) μ :=
    integrable_rademacherCoin coin _ hsy_meas.aestronglyMeasurable
  have hsYX_int : Integrable (fun ω ↦ s (Y 0 ω) • X 0 ω) P :=
    (integrable_map_measure (by rw [hmap 0]; exact hsy_meas.aestronglyMeasurable)
      (measurable_pi_apply 0).aemeasurable).mp (by rwa [hmap 0])
  have hr_zero : ∫ x : EuclideanSpace ℝ (Fin 2), x ∂rademacherSquareMeasure = 0 := by
    ext r
    change EuclideanSpace.proj (𝕜 := ℝ) r (∫ x, x ∂rademacherSquareMeasure) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm
      (integrable_rademacherSquareMeasure _)]
    simp only [EuclideanSpace.coe_proj]
    rw [integral_rademacherSquareMeasure_local]; fin_cases r <;> norm_num
  have hsYX_zero : ∫ ω, s (Y 0 ω) • X 0 ω ∂P = 0 := by
    have hev := integral_map (φ := fun ω : ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ ω 0)
      (f := fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ s (y_fn p.2) • p.1)
      (measurable_pi_apply 0).aemeasurable
      (by rw [hmap 0]; exact hsy_meas.aestronglyMeasurable)
    change ∫ ω, (fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ s (y_fn p.2) • p.1) (ω 0) ∂P = 0
    rw [← hev, hmap 0, integral_prod _ hint_prod]
    have h_in : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫ y : Fin 2, s (y_fn y) • x ∂coin) =
        fun x ↦ (∫ y : Fin 2, s (y_fn y) ∂coin) • x :=
      funext fun x ↦ integral_smul_const (fun y ↦ s (y_fn y)) x
    rw [h_in, integral_smul, hr_zero, smul_zero]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let v₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  have hf_eq : glmPopulationLoss ν s P (X 0) (Y 0) = fun θ ↦
      (1 / 4 : ℝ) * (κ ⟪θ, v₁⟫_ℝ + κ ⟪θ, v₂⟫_ℝ + κ ⟪θ, v₃⟫_ℝ + κ ⟪θ, v₄⟫_ℝ) := by
    ext θ
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ κ ⟪θ, p.1⟫_ℝ :=
      hκ_cont.comp ((innerSL ℝ θ).continuous.comp continuous_fst)
    have hκ_int : Integrable (fun ω ↦ glmCumulant ν s ⟪θ, X 0 ω⟫_ℝ) P := by
      simp_rw [hκ_eq]
      exact (integrable_map_measure hcont.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mp
        (by rw [hmap 0]; exact integrable_rademacherCoin coin _ hcont.aestronglyMeasurable)
    rw [glmPopulationLoss_eq_sub_inner _ _ _ hsYX_int θ hκ_int, hsYX_zero,
      inner_zero_right, sub_zero]
    simp_rw [hκ_eq]
    have hev := integral_map (φ := fun ω : ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ ω 0)
      (f := fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ κ ⟪θ, p.1⟫_ℝ)
      (measurable_pi_apply 0).aemeasurable (by rw [hmap 0]; exact hcont.aestronglyMeasurable)
    change (∫ ω, (fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ κ ⟪θ, p.1⟫_ℝ) (ω 0) ∂P) = _
    rw [← hev, hmap 0,
      integral_prod _ (integrable_rademacherCoin coin _ hcont.aestronglyMeasurable)]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
    dsimp only [v₁, v₂, v₃, v₄]
    rw [integral_rademacherSquareMeasure_local]; ring
  have hgrad₀ : coordGradient (glmPopulationLoss ν s P (X 0) (Y 0)) 0 = 0 := by
    have hd (v : EuclideanSpace ℝ (Fin 2)) :
        HasDerivAt κ c ((innerSL ℝ v) (0 : EuclideanSpace ℝ (Fin 2))) := by
      simpa only [innerSL_apply_apply, inner_zero_right] using hκ_deriv
    have hdc (v : EuclideanSpace ℝ (Fin 2)) :=
      (hd v).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) (by
        simpa only [show (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ⟪θ, v⟫_ℝ) = ⇑(innerSL ℝ v) from
          funext fun θ ↦ real_inner_comm v θ] using (innerSL ℝ v).hasFDerivAt)
    have htot :=
      ((((hdc v₁).fun_add (hdc v₂)).fun_add (hdc v₃)).fun_add (hdc v₄)).const_mul (1 / 4 : ℝ)
    have hf_eq' : glmPopulationLoss ν s P (X 0) (Y 0) = fun y ↦ (1 / 4 : ℝ) *
        ((κ ∘ ⇑(innerSL ℝ v₁)) y + (κ ∘ ⇑(innerSL ℝ v₂)) y +
          (κ ∘ ⇑(innerSL ℝ v₃)) y + (κ ∘ ⇑(innerSL ℝ v₄)) y) := by
      rw [hf_eq]; ext y; simp only [Function.comp_def, innerSL_apply_apply, real_inner_comm]
    rw [← hf_eq'] at htot
    refine (coordGradient_eq_zero_iff _ _).mpr (htot.fderiv.trans ?_)
    ext u; simp [v₁, v₂, v₃, v₄, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hnondeg : ∀ a : EuclideanSpace ℝ (Fin 2), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0 :=
    fun a hae ↦ rademacherSquareMeasure_nondeg a (by
      have hmapX : P.map (X 0) = rademacherSquareMeasure := by
        rw [show X 0 = Prod.fst ∘ (fun ω ↦ ω 0) from rfl,
          ← Measure.map_map measurable_fst (measurable_pi_apply 0), hmap 0,
          Measure.map_fst_prod, measure_univ, one_smul]
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ⟪a, x⟫_ℝ = 0} :=
        (isClosed_eq (by fun_prop) continuous_const).measurableSet
      rwa [← hmapX, ae_map_iff (hX_meas 0).aemeasurable hm])
  exact ⟨inferInstance, hmap, hX_meas, hY_meas, hindep, hident, hsYX_int, hgrad₀, hnondeg⟩

/-- Two-dimensional non-degenerate witness for Gaussian linear regression (`σ = 1`, `X` planar
Rademacher, `Y = X₀ + 2 X₁`, target `θ₀ = (1, 2)`). -/
theorem linearRegression_witness :
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
      Measure.infinitePi fun _ : ℕ ↦ rademacherSquareMeasure
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
    let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun i ω ↦ ω i 0 + 2 * ω i 1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let E := Metric.ball θ₀ 1
    IsProbabilityMeasure P ∧ linearRegressionMLE P (X 0) (Y 0) = θ₀ ∧
      ∀ᵐ ω ∂P,
        (∀ n, Measurable (fun θ ↦ glmEmpiricalLoss (linearRegressionBaseMeasure 1)
          (linearRegressionStat 1) X Y n θ ω)) ∧
        (∀ n, ContDiffOn ℝ 3 (fun θ ↦ glmEmpiricalLoss (linearRegressionBaseMeasure 1)
          (linearRegressionStat 1) X Y n θ ω) E) ∧
        (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ glmEmpiricalLoss (linearRegressionBaseMeasure 1)
          (linearRegressionStat 1) X Y n θ ω)) ∧
        (∀ θ ∈ Set.univ, Tendsto (fun n ↦ glmEmpiricalLoss (linearRegressionBaseMeasure 1)
          (linearRegressionStat 1) X Y n θ ω) atTop
            (𝓝 (glmPopulationLoss (linearRegressionBaseMeasure 1)
              (linearRegressionStat 1) P (X 0) (Y 0) θ))) ∧
        coordGradient (glmPopulationLoss (linearRegressionBaseMeasure 1)
          (linearRegressionStat 1) P (X 0) (Y 0)) θ₀ = 0 ∧
        (coordHessian (glmPopulationLoss (linearRegressionBaseMeasure 1)
          (linearRegressionStat 1) P (X 0) (Y 0)) θ₀).PosDef ∧
        (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ glmEmpiricalLoss
          (linearRegressionBaseMeasure 1) (linearRegressionStat 1) X Y n η ω) θ ≤ C) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ rademacherSquareMeasure
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + 2 * x 1
  let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun i ω ↦ g (X i ω)
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hg_cont : Continuous g := by fun_prop
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hg_cont.measurable.comp (hX_meas i)
  have hpair : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, g x) :=
    measurable_id.prodMk hg_cont.measurable
  have hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherSquareMeasure)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).comp (fun _ x ↦ (x, g x)) (fun _ ↦ hpair)
  have hmap : ∀ i, P.map (X i) = rademacherSquareMeasure := fun i ↦ Measure.infinitePi_map_eval _ i
  have hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P :=
    fun i ↦
    { aemeasurable_fst := ((hX_meas i).prodMk (hY_meas i)).aemeasurable
      aemeasurable_snd := ((hX_meas 0).prodMk (hY_meas 0)).aemeasurable
      map_eq := by
        rw [show (fun ω ↦ (X i ω, Y i ω)) = (fun x ↦ (x, g x)) ∘ X i from rfl,
          show (fun ω ↦ (X 0 ω, Y 0 ω)) = (fun x ↦ (x, g x)) ∘ X 0 from rfl,
          ← Measure.map_map hpair (hX_meas i), ← Measure.map_map hpair (hX_meas 0),
          hmap i, hmap 0] }
  have hgx_cont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ g x • x := by fun_prop
  have hYX_int : Integrable (fun ω ↦ Y 0 ω • X 0 ω) P :=
    (integrable_map_measure hgx_cont.aestronglyMeasurable (hX_meas 0).aemeasurable).mp
      (by rw [hmap 0]; exact integrable_rademacherSquareMeasure _)
  have hmat_cont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.of fun r s : Fin 2 ↦ x r * x s :=
    continuous_matrix fun r s ↦
      (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) s).continuous
  have hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin 2 ↦ X 0 ω r * X 0 ω s) P :=
    (integrable_map_measure hmat_cont.aestronglyMeasurable (hX_meas 0).aemeasurable).mp
      (by rw [hmap 0]; exact integrable_rademacherSquareMeasure _)
  have hM_eq : ∫ ω, Matrix.of (fun r s : Fin 2 ↦ X 0 ω r * X 0 ω s) ∂P = 1 := by
    change ∫ ω, (fun x : EuclideanSpace ℝ (Fin 2) ↦ Matrix.of fun r s : Fin 2 ↦ x r * x s)
      (X 0 ω) ∂P = 1
    rw [← integral_map (hX_meas 0).aemeasurable hmat_cont.aestronglyMeasurable, hmap 0]
    exact rademacher_outer_integral
  have hb_eq : ∫ ω, Y 0 ω • X 0 ω ∂P = θ₀ := by
    change ∫ ω, (fun x ↦ g x • x) (X 0 ω) ∂P = θ₀
    rw [← integral_map (hX_meas 0).aemeasurable hgx_cont.aestronglyMeasurable, hmap 0]
    ext r
    change EuclideanSpace.proj (𝕜 := ℝ) r (∫ x, g x • x ∂rademacherSquareMeasure) = θ₀ r
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm
      (integrable_rademacherSquareMeasure _)]
    simp only [EuclideanSpace.coe_proj]
    rw [integral_rademacherSquareMeasure_local]; fin_cases r <;> norm_num [g, θ₀]
  have hmle : linearRegressionMLE P (X 0) (Y 0) = θ₀ := by
    rw [linearRegressionMLE_def, hM_eq, inv_one, Matrix.one_mulVec, hb_eq, WithLp.toLp_ofLp]
  have hnondeg : ∀ a : EuclideanSpace ℝ (Fin 2), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0 :=
    fun a hae ↦ rademacherSquareMeasure_nondeg a (by
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ⟪a, x⟫_ℝ = 0} :=
        (isClosed_eq (by fun_prop) continuous_const).measurableSet
      rwa [← hmap 0, ae_map_iff (hX_meas 0).aemeasurable hm])
  have hsat := linearRegression_satisfies_altogether (σ := 1) one_pos hX_meas hY_meas hindep
    hident hYX_int hXX_int hnondeg ⟨θ₀, 1, one_pos, rfl⟩ (hmle ▸ Metric.mem_ball_self one_pos)
  rw [hmle] at hsat; exact ⟨inferInstance, hmle, hsat⟩

/-- Two-dimensional non-degenerate witness for logistic regression (`X` planar Rademacher, `Y`
independent fair `{0, 1}` coin, target `θ₀ = 0`). -/
theorem logisticRegression_witness :
    let coin : Measure (Fin 2) := (1 / 2 : ℝ≥0) • (Measure.dirac 0 + Measure.dirac 1)
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) :=
      Measure.infinitePi fun _ : ℕ ↦ rademacherSquareMeasure.prod coin
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) → ℝ := fun i ω ↦ ((ω i).2 : ℝ)
    let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let E := Metric.ball θ₀ 1
    IsProbabilityMeasure P ∧
      ∀ᵐ ω ∂P,
        (∀ n, Measurable (fun θ ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω)) ∧
        (∀ n, ContDiffOn ℝ 3
          (fun θ ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω) E) ∧
        (∀ n, ConvexOn ℝ Set.univ
          (fun θ ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω)) ∧
        (∀ θ ∈ Set.univ, Tendsto
          (fun n ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n θ ω) atTop
            (𝓝 (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0) θ))) ∧
        coordGradient (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0)) θ₀ = 0 ∧
        (coordHessian (glmPopulationLoss logisticBaseMeasure logisticStat P (X 0) (Y 0))
          θ₀).PosDef ∧
        (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree
          (fun η ↦ glmEmpiricalLoss logisticBaseMeasure logisticStat X Y n η ω) θ ≤ C) := by
  have hκ_cont : Continuous fun η : ℝ ↦ Real.log (1 + Real.exp η) :=
    (continuous_const.add Real.continuous_exp).log fun _ ↦
      (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hκ_deriv : HasDerivAt (fun η : ℝ ↦ Real.log (1 + Real.exp η)) (1 / 2) 0 :=
    (((Real.hasDerivAt_exp 0).const_add 1).log (by norm_num)).congr_deriv (by norm_num)
  obtain ⟨hP, hmap, hX_meas, hY_meas, hindep, hident, _, hgrad₀, hnondeg⟩ :=
    rademacherCoin_grad_zero logistic_glmCumulant hκ_cont hκ_deriv (fun k : Fin 2 ↦ (k : ℝ))
      measurable_from_top fun _ ↦ rfl
  let coin : Measure (Fin 2) := (1 / 2 : ℝ≥0) • (Measure.dirac 0 + Measure.dirac 1)
  have : IsProbabilityMeasure coin := isProb_coinFin2
  have hY_mem : ∀ (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2),
      ((ω i).2 : ℝ) = 0 ∨ ((ω i).2 : ℝ) = 1 := fun i ω ↦ by
    have hk : ∀ k : Fin 2, (k : ℝ) = 0 ∨ (k : ℝ) = 1 := fun k ↦ by fin_cases k <;> simp
    exact hk (ω i).2
  have hX3_int : ∀ j k l : Fin 2, Integrable (fun ω ↦ |(ω 0).1 j * (ω 0).1 k * (ω 0).1 l|)
      (Measure.infinitePi fun _ : ℕ ↦ rademacherSquareMeasure.prod coin) := fun j k l ↦ by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ |p.1 j * p.1 k * p.1 l| := by
      fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
      (by rw [hmap 0]; exact integrable_rademacherCoin coin _ hcont.aestronglyMeasurable)
  exact ⟨hP, logisticRegression_satisfies_altogether hY_mem hX_meas hY_meas hindep hident hgrad₀
    hX3_int hnondeg ⟨0, 1, one_pos, rfl⟩ (Metric.mem_ball_self one_pos)⟩

/-- Two-dimensional non-degenerate witness for Poisson regression (`X` planar Rademacher, `Y`
independent `{0, 1}` coin, target `θ₀ = 0`). -/
theorem poissonRegression_witness :
    let coin : Measure (Fin 2) := (1 / 2 : ℝ≥0) • (Measure.dirac 0 + Measure.dirac 1)
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) :=
      Measure.infinitePi fun _ : ℕ ↦ rademacherSquareMeasure.prod coin
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × Fin 2) → ℕ := fun i ω ↦ (ω i).2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let E := Metric.ball θ₀ 1
    IsProbabilityMeasure P ∧
      ∀ᵐ ω ∂P,
        (∀ n, Measurable (fun θ ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω)) ∧
        (∀ n, ContDiffOn ℝ 3
          (fun θ ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω) E) ∧
        (∀ n, ConvexOn ℝ Set.univ
          (fun θ ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω)) ∧
        (∀ θ ∈ Set.univ, Tendsto
          (fun n ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n θ ω) atTop
            (𝓝 (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0) θ))) ∧
        coordGradient (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0)) θ₀ = 0 ∧
        (coordHessian (glmPopulationLoss poissonBaseMeasure poissonStat P (X 0) (Y 0))
          θ₀).PosDef ∧
        (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree
          (fun η ↦ glmEmpiricalLoss poissonBaseMeasure poissonStat X Y n η ω) θ ≤ C) := by
  obtain ⟨hP, hmap, hX_meas, hY_meas, hindep, hident, hYX_int, hgrad₀, hnondeg⟩ :=
    rademacherCoin_grad_zero poisson_glmCumulant Real.continuous_exp
      (by simpa using Real.hasDerivAt_exp 0) (fun k : Fin 2 ↦ (k : ℕ)) measurable_from_top
      fun k ↦ by simp [poissonStat_apply]
  let coin : Measure (Fin 2) := (1 / 2 : ℝ≥0) • (Measure.dirac 0 + Measure.dirac 1)
  have : IsProbabilityMeasure coin := isProb_coinFin2
  have hexp_int : ∀ c : ℝ, 0 < c → Integrable (fun ω ↦ Real.exp (c * ‖(ω 0).1‖))
      (Measure.infinitePi fun _ : ℕ ↦ rademacherSquareMeasure.prod coin) := fun c _ ↦ by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ Real.exp (c * ‖p.1‖) := by
      fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
      (by rw [hmap 0]; exact integrable_rademacherCoin coin _ hcont.aestronglyMeasurable)
  exact ⟨hP, poissonRegression_satisfies_altogether hX_meas hY_meas hindep hident hgrad₀ hYX_int
    hexp_int hnondeg ⟨0, 1, one_pos, rfl⟩ (Metric.mem_ball_self one_pos)⟩

end Witnesses

end Papers.arxiv_1907_09611
