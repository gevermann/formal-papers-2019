module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1907_09611.SpinPseudolikelihood

/-!
# Gaussian Markov random fields and Bernstein–von Mises asymptotics

Formalization of §7.2 (`section:grf`, `theorem:grf`, `theorem:grf-ergodic`) of Jeffrey W. Miller,
*Asymptotic normality, concentration, and coverage of generalized posteriors* (`arXiv:1907.09611`,
v2), under standard Lean axioms: primitives (`grfBaseMeasure`, `grfStat`, `grfCovariates`,
`grfNeighborVec`, `grfMLE`), exponential-family identification (`grf_eq_linearRegression`,
`grf_pseudolikDomain`, `grf_pseudolikCumulant`, `grf_gaussianPDFReal_eq`,
`grf_pseudolikMeasure_injOn`), general and ergodic GMRF theorems (`grfSeq_satisfies_altogether`,
`grf_satisfies_altogether`, `grf_bvm_laplace_and_concentration`,
`grf_ergodic_satisfies_altogether`, `grf_ergodic_bvm_laplace_and_concentration`), and
`grf_rademacher_witness`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set

namespace Papers.arxiv_1907_09611

section L2OpBridge
open scoped Matrix.Norms.L2Operator
private lemma l2Op_integrable_of_entries {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM : ∀ r s : Fin D, Integrable (fun ω ↦ M ω r s) P) : Integrable M P := by
  rw [show M = fun ω ↦ ∑ r : Fin D, ∑ s : Fin D, M ω r s • Matrix.single r s (1 : ℝ) from by
    ext ω p q; simp [Matrix.single, Matrix.sum_apply, ite_and]]
  exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hM r s).smul_const _
end L2OpBridge

open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ProbabilityTheory
  RealInnerProductSpace Topology

/-! ### 1. GMRF primitives and neighbor-vector bridges -/

section GrfPrimitives

/-- Gaussian reference measure `𝓝(0, γ⁻¹)` on `ℝ` for Gaussian Markov random fields. -/
def grfBaseMeasure (γ : ℝ) : Measure ℝ := gaussianReal 0 (γ⁻¹).toNNReal
theorem grfBaseMeasure_def (γ : ℝ) : grfBaseMeasure γ = gaussianReal 0 (γ⁻¹).toNNReal := by rfl
@[simp, grind =] theorem grfBaseMeasure_apply (γ : ℝ) (B : Set ℝ) :
    grfBaseMeasure γ B = gaussianReal 0 (γ⁻¹).toNNReal B := by rfl

/-- Canonical sufficient statistic `s(y) = γ y` for Gaussian Markov random fields. -/
def grfStat (γ y : ℝ) : ℝ := γ * y
theorem grfStat_def (γ : ℝ) : grfStat γ = fun y ↦ γ * y := by rfl
@[simp, grind =] theorem grfStat_apply (γ y : ℝ) : grfStat γ y = γ * y := by rfl

/-- Neighborhood covariate map `φ_i(y) = (y_{nbr i r})_{r < D} ∈ ℝ^D` for a regular graph. -/
def grfCovariates {D : ℕ} (nbr : ℕ → Fin D → ℕ) (i : ℕ) (y : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun r ↦ y (nbr i r)
theorem grfCovariates_def {D : ℕ} (nbr : ℕ → Fin D → ℕ) (i : ℕ) (y : ℕ → ℝ) :
    grfCovariates nbr i y = WithLp.toLp 2 fun r ↦ y (nbr i r) := by rfl
@[simp, grind =] theorem grfCovariates_apply {D : ℕ} (nbr : ℕ → Fin D → ℕ) (i : ℕ)
    (y : ℕ → ℝ) (r : Fin D) : grfCovariates nbr i y r = y (nbr i r) := by rfl

/-- Random neighbor covariate vector `X_i(ω) = (Y_{nbr i r}(ω))_{r < D} ∈ ℝ^D`. -/
def grfNeighborVec {D : ℕ} {Ω : Type*} (nbr : ℕ → Fin D → ℕ) (Y : ℕ → Ω → ℝ) (i : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun r ↦ Y (nbr i r) ω
theorem grfNeighborVec_def {D : ℕ} {Ω : Type*} (nbr : ℕ → Fin D → ℕ) (Y : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) : grfNeighborVec nbr Y i ω = WithLp.toLp 2 fun r ↦ Y (nbr i r) ω := by rfl
@[simp, grind =] theorem grfNeighborVec_apply {D : ℕ} {Ω : Type*} (nbr : ℕ → Fin D → ℕ)
    (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) (r : Fin D) :
    grfNeighborVec nbr Y i ω r = Y (nbr i r) ω := by rfl

/-- Agreement between `grfNeighborVec` and `grfCovariates` applied to the sample path. -/
theorem grfNeighborVec_eq_grfCovariates {D : ℕ} {Ω : Type*} (nbr : ℕ → Fin D → ℕ)
    (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    grfNeighborVec nbr Y i ω = grfCovariates nbr i (fun k ↦ Y k ω) := by rfl

/-- On `ℤ^m` ordered by `v : ℕ ≃ (Fin m → ℤ)`, nearest-neighbor `grfNeighborVec` equals
`latticeNeighborVec v Y`. -/
theorem grfNeighborVec_lattice_eq {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ)) (Y : ℕ → Ω → ℝ) :
    grfNeighborVec (fun i r ↦ v.symm (v i + latticeUnitSteps m r)) Y =
      latticeNeighborVec v Y := by ext i ω r; rw [grfNeighborVec_apply, latticeNeighborVec_apply]

/-- Population pseudo-MLE `θ₀ = (𝔼[X₀ X₀ᵀ])⁻¹ 𝔼[Y₀ X₀]` for Gaussian Markov random fields. -/
def grfMLE {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (P : Measure Ω)
    (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → ℝ) : EuclideanSpace ℝ (Fin D) :=
  linearRegressionMLE P X₀ Y₀
theorem grfMLE_def {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (P : Measure Ω)
    (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → ℝ) :
    grfMLE P X₀ Y₀ = linearRegressionMLE P X₀ Y₀ := by rfl
@[simp, grind =] theorem grfMLE_apply {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (P : Measure Ω)
    (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → ℝ) (i : Fin D) :
    grfMLE P X₀ Y₀ i = linearRegressionMLE P X₀ Y₀ i := by rfl

end GrfPrimitives

/-! ### 2. Exponential-family identification and identifiability -/

section GrfExpFamily

private lemma measurable_grfStat (γ : ℝ) : Measurable (grfStat γ) := by
  rw [grfStat_def]; exact measurable_const.mul measurable_id

/-- Exact identification of the GMRF base measure and sufficient statistic at precision `γ > 0`
with Gaussian linear regression at standard deviation `σ = (Real.sqrt γ)⁻¹`. -/
theorem grf_eq_linearRegression {γ : ℝ} (hγ : 0 < γ) :
    grfBaseMeasure γ = linearRegressionBaseMeasure (Real.sqrt γ)⁻¹ ∧
      grfStat γ = linearRegressionStat (Real.sqrt γ)⁻¹ := by
  have hsq : ((Real.sqrt γ)⁻¹) ^ 2 = γ⁻¹ := by rw [inv_pow, Real.sq_sqrt hγ.le]
  refine ⟨by rw [grfBaseMeasure_def, linearRegressionBaseMeasure_def, hsq], ?_⟩
  rw [grfStat_def, linearRegressionStat_def]; ext y; rw [hsq, div_inv_eq_mul, mul_comm]

/-- The natural domain of the GMRF 1D exponential family is all of `ℝ`. -/
theorem grf_pseudolikDomain (γ : ℝ) :
    pseudolikDomain (grfBaseMeasure γ) (grfStat γ) = Set.univ := by
  ext η
  simp only [Set.mem_univ, iff_true, mem_pseudolikDomain_iff_integrable (measurable_grfStat γ)]
  have hint : Integrable (fun y ↦ Real.exp ((η * γ) * y)) (grfBaseMeasure γ) :=
    integrable_exp_mul_gaussianReal _
  refine ⟨?_, hint.congr (Eventually.of_forall fun y ↦ by simp only [grfStat_apply, mul_assoc])⟩
  rw [show (fun y ↦ ENNReal.ofReal (Real.exp (η * grfStat γ y))) =
      fun y ↦ ENNReal.ofReal (Real.exp ((η * γ) * y)) from
      funext fun y ↦ by rw [grfStat_apply, mul_assoc],
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  refine ne_of_gt (ENNReal.ofReal_pos.mpr ?_)
  have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := (γ⁻¹).toNNReal)) (η * γ)
  rw [mgf, ← grfBaseMeasure_def] at hmgf; simpa [id_def] using hmgf.symm ▸ Real.exp_pos _

/-- Closed-form cumulant generating function `κ(η) = (1 / 2) * γ * η ^ 2` for `γ > 0`. -/
theorem grf_pseudolikCumulant {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    pseudolikCumulant (grfBaseMeasure γ) (grfStat γ) η = (1 / 2 : ℝ) * γ * η ^ 2 := by
  have hmgf : ∫ y, Real.exp ((η * γ) * y) ∂gaussianReal 0 (γ⁻¹).toNNReal =
      Real.exp (0 * (η * γ) + ↑(γ⁻¹).toNNReal * (η * γ) ^ 2 / 2) := by
    simpa [mgf, id_def] using
      congrFun (mgf_id_gaussianReal (μ := 0) (v := (γ⁻¹).toNNReal)) (η * γ)
  rw [pseudolikCumulant_eq_log_integral (measurable_grfStat γ) η,
    show (fun y ↦ Real.exp (η * grfStat γ y)) = fun y ↦ Real.exp ((η * γ) * y) from
      funext fun y ↦ by rw [grfStat_apply, mul_assoc],
    grfBaseMeasure_def, hmgf, Real.log_exp, Real.coe_toNNReal _ (inv_pos.mpr hγ).le,
    zero_mul, zero_add]
  field_simp [hγ.ne']

/-- Factorization `𝒩(y | η, γ⁻¹) = q(y | η) * 𝒩(y | 0, γ⁻¹)` of the GMRF Gaussian conditional
density (`γ > 0`). -/
theorem grf_gaussianPDFReal_eq {γ : ℝ} (hγ : 0 < γ) (η y : ℝ) :
    gaussianPDFReal η (γ⁻¹).toNNReal y =
      pseudolikDensity (grfBaseMeasure γ) (grfStat γ) η y *
        gaussianPDFReal 0 (γ⁻¹).toNNReal y := by
  rw [pseudolikDensity_apply, grf_pseudolikCumulant hγ, grfStat_apply,
    gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  congr 2; rw [Real.coe_toNNReal _ (inv_pos.mpr hγ).le]; field_simp [hγ.ne']; ring

/-- Identifiability of `pseudolikMeasure (grfBaseMeasure γ) (grfStat γ)` on its natural domain
`Set.univ` (`γ > 0`). -/
theorem grf_pseudolikMeasure_injOn {γ : ℝ} (hγ : 0 < γ) :
    Set.InjOn (pseudolikMeasure (grfBaseMeasure γ) (grfStat γ))
      (pseudolikDomain (grfBaseMeasure γ) (grfStat γ)) := by
  have hv_ne : (γ⁻¹).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr hγ)).ne'
  have hg0' : grfBaseMeasure γ = volume.withDensity (gaussianPDF 0 (γ⁻¹).toNNReal) := by
    rw [grfBaseMeasure_def, gaussianReal_of_var_ne_zero (0 : ℝ) hv_ne]
  have hmeas_eq (η : ℝ) : pseudolikMeasure (grfBaseMeasure γ) (grfStat γ) η =
      gaussianReal η (γ⁻¹).toNNReal := by
    have hdens_m : Measurable fun y : ℝ ↦
        ENNReal.ofReal (pseudolikDensity (grfBaseMeasure γ) (grfStat γ) η y) := by
      simp_rw [pseudolikDensity_apply, grfStat_apply]; fun_prop
    rw [pseudolikMeasure_def, expFamilyMeasure_def, show (fun y ↦ ENNReal.ofReal
      (expFamilyDensity (grfBaseMeasure γ) (pseudolikCanonicalStat (grfStat γ))
        (EuclideanSpace.single 0 η) y)) = fun y ↦ ENNReal.ofReal
      (pseudolikDensity (grfBaseMeasure γ) (grfStat γ) η y) from
      funext fun y ↦ by rw [← pseudolikDensity_def]]
    nth_rw 1 [hg0']
    rw [gaussianReal_of_var_ne_zero η hv_ne,
      ← withDensity_mul _ (measurable_gaussianPDF 0 _) hdens_m]
    congr 1; ext y
    simp only [Pi.mul_apply, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1; rw [mul_comm, ← grf_gaussianPDFReal_eq hγ η y]
  intro η₁ _ η₂ _ h12; rw [hmeas_eq η₁, hmeas_eq η₂, gaussianReal_ext_iff] at h12; exact h12.1

end GrfExpFamily

/-! ### 3. Cumulant derivatives, population-loss calculus, and `theorem:grf` -/

section GrfTheorem

private lemma deriv_grf_cumulant {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    deriv (pseudolikCumulant (grfBaseMeasure γ) (grfStat γ)) η = γ * η := by
  rw [show pseudolikCumulant (grfBaseMeasure γ) (grfStat γ) = fun t ↦ (1 / 2 : ℝ) * γ * t ^ 2
    from funext (grf_pseudolikCumulant hγ)]
  exact (((hasDerivAt_pow 2 η).const_mul ((1 / 2 : ℝ) * γ)).congr_deriv (by ring)).deriv

private lemma deriv_two_grf_cumulant {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    deriv (deriv (pseudolikCumulant (grfBaseMeasure γ) (grfStat γ))) η = γ := by
  rw [show deriv (pseudolikCumulant (grfBaseMeasure γ) (grfStat γ)) = fun t ↦ γ * t
    from funext (deriv_grf_cumulant hγ)]
  exact (((hasDerivAt_id η).const_mul γ).congr_deriv (by ring)).deriv

private lemma deriv_three_grf_cumulant {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    deriv (deriv (deriv (pseudolikCumulant (grfBaseMeasure γ) (grfStat γ)))) η = 0 := by
  rw [show deriv (deriv (pseudolikCumulant (grfBaseMeasure γ) (grfStat γ))) = fun _ ↦ γ
    from funext (deriv_two_grf_cumulant hγ), deriv_const]

private lemma grf_hessianIntegrand_eq {Ω : Type*} {D : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin D)}
    {γ : ℝ} (hγ : 0 < γ) (θ₀ : EuclideanSpace ℝ (Fin D)) :
    (fun ω ↦ Matrix.of fun r t : Fin D ↦
      deriv (deriv (pseudolikCumulant (grfBaseMeasure γ) (grfStat γ))) ⟪θ₀, X₀ ω⟫_ℝ *
        X₀ ω r * X₀ ω t) = fun ω ↦ γ • Matrix.of fun r t : Fin D ↦ X₀ ω r * X₀ ω t := by
  ext ω r t; simp [deriv_two_grf_cumulant hγ, mul_assoc]

private def matEntryCLMGrf {D : ℕ} (r s : Fin D) : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A r s, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private lemma matEntryCLMGrf_apply {D : ℕ} (r s : Fin D) (A : Matrix (Fin D) (Fin D) ℝ) :
    matEntryCLMGrf r s A = A r s := rfl

private lemma sq_inner_eq_sum_grf {D : ℕ} (θ x : EuclideanSpace ℝ (Fin D)) :
    ⟪θ, x⟫_ℝ ^ 2 = ∑ r : Fin D, ∑ s : Fin D, (θ r * θ s) * (x r * x s) := by
  rw [show ⟪θ, x⟫_ℝ = ∑ r : Fin D, θ r * x r from by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm],
    sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    ring

private lemma grf_populationLoss_eq_glm {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    (P : Measure Ω) (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    pseudolikSeqPopulationLoss (grfBaseMeasure γ) (grfStat γ) P X₀ Y₀ =
      glmPopulationLoss (linearRegressionBaseMeasure (Real.sqrt γ)⁻¹)
        (linearRegressionStat (Real.sqrt γ)⁻¹) P X₀ Y₀ := by
  have hsq : ((Real.sqrt γ)⁻¹) ^ 2 = γ⁻¹ := by rw [inv_pow, Real.sq_sqrt hγ.le]
  ext θ; rw [pseudolikSeqPopulationLoss_apply, glmPopulationLoss_apply]; congr 2 with ω
  rw [log_pseudolikDensity, log_glmDensity, grf_pseudolikCumulant hγ,
    linearRegression_glmCumulant (inv_pos.mpr (Real.sqrt_pos.mpr hγ)),
    congrFun (grf_eq_linearRegression hγ).2 (Y₀ ω), hsq]; field_simp [hγ.ne']

private lemma grf_populationLoss_formula {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {Y₀ : Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hYX_int : Integrable (fun ω ↦ Y₀ ω • X₀ ω) P)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦ X₀ ω r * X₀ ω s) P) :
    pseudolikSeqPopulationLoss (grfBaseMeasure γ) (grfStat γ) P X₀ Y₀ =
      fun θ ↦ (1 / 2 : ℝ) * γ * (∑ r : Fin D, ∑ s : Fin D,
          (EuclideanSpace.proj (𝕜 := ℝ) r θ * EuclideanSpace.proj (𝕜 := ℝ) s θ) *
            (∫ ω, Matrix.of (fun r' s' : Fin D ↦ X₀ ω r' * X₀ ω s') ∂P) r s) -
        γ * ∑ r : Fin D, EuclideanSpace.proj (𝕜 := ℝ) r θ * (∫ ω, Y₀ ω • X₀ ω ∂P) r := by
  set M := ∫ ω, Matrix.of (fun r s : Fin D ↦ X₀ ω r * X₀ ω s) ∂P
  have hM_entry (r s : Fin D) : M r s = ∫ ω, X₀ ω r * X₀ ω s ∂P :=
    ((matEntryCLMGrf r s).integral_comp_comm hXX_int).symm
  have hM_int (r s : Fin D) : Integrable (fun ω ↦ X₀ ω r * X₀ ω s) P :=
    (matEntryCLMGrf r s).integrable_comp hXX_int
  ext θ
  have hlin_int : Integrable (fun ω ↦ γ * ⟪θ, Y₀ ω • X₀ ω⟫_ℝ) P :=
    ((innerSL ℝ θ).integrable_comp hYX_int).const_mul γ
  have hsum_int (r : Fin D) :
      Integrable (fun ω ↦ ∑ s : Fin D, (θ r * θ s) * (X₀ ω r * X₀ ω s)) P :=
    integrable_finsetSum _ fun s _ ↦ (hM_int r s).const_mul _
  have hpt_sq : (fun ω ↦ (1 / 2 : ℝ) * γ * ⟪θ, X₀ ω⟫_ℝ ^ 2) = fun ω ↦
      ((1 / 2 : ℝ) * γ) * ∑ r : Fin D, ∑ s : Fin D, (θ r * θ s) * (X₀ ω r * X₀ ω s) :=
    funext fun ω ↦ by rw [sq_inner_eq_sum_grf]
  rw [pseudolikSeqPopulationLoss_apply,
    show (fun ω ↦ Real.log (pseudolikDensity (grfBaseMeasure γ) (grfStat γ)
        ⟪θ, X₀ ω⟫_ℝ (Y₀ ω))) = fun ω ↦ γ * ⟪θ, Y₀ ω • X₀ ω⟫_ℝ -
        (1 / 2 : ℝ) * γ * ⟪θ, X₀ ω⟫_ℝ ^ 2 from funext fun ω ↦ by
      rw [log_pseudolikDensity, grf_pseudolikCumulant hγ, grfStat_apply,
        real_inner_smul_right]; ring,
    integral_sub hlin_int (hpt_sq ▸ (integrable_finsetSum _ fun r _ ↦ hsum_int r).const_mul _),
    integral_const_mul,
    show ∫ ω, ⟪θ, Y₀ ω • X₀ ω⟫_ℝ ∂P = ⟪θ, ∫ ω, Y₀ ω • X₀ ω ∂P⟫_ℝ from by
      simpa only [innerSL_apply_apply] using (innerSL ℝ θ).integral_comp_comm hYX_int,
    hpt_sq, integral_const_mul, integral_finsetSum _ fun r _ ↦ hsum_int r,
    neg_sub, PiLp.inner_apply]
  congr 2
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ (hM_int r s).const_mul _]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul, hM_entry]; rfl
  · exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]

private lemma grf_populationLoss_coordHessian {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {P : Measure Ω} {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {Y₀ : Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hYX_int : Integrable (fun ω ↦ Y₀ ω • X₀ ω) P)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦ X₀ ω r * X₀ ω s) P)
    (θ₀ : EuclideanSpace ℝ (Fin D)) :
    coordHessian (pseudolikSeqPopulationLoss (grfBaseMeasure γ) (grfStat γ) P X₀ Y₀) θ₀ =
      ∫ ω, Matrix.of (fun r t : Fin D ↦
        deriv (deriv (pseudolikCumulant (grfBaseMeasure γ) (grfStat γ))) ⟪θ₀, X₀ ω⟫_ℝ *
          X₀ ω r * X₀ ω t) ∂P := by
  set M := ∫ ω, Matrix.of (fun r s : Fin D ↦ X₀ ω r * X₀ ω s) ∂P
  set b := ∫ ω, Y₀ ω • X₀ ω ∂P
  let p : Fin D → EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := fun r ↦ EuclideanSpace.proj r
  have hM_entry (r s : Fin D) : M r s = ∫ ω, X₀ ω r * X₀ ω s ∂P :=
    ((matEntryCLMGrf r s).integral_comp_comm hXX_int).symm
  have hM_symm (r s : Fin D) : M r s = M s r := by
    rw [hM_entry, hM_entry]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hf_eq := grf_populationLoss_formula hγ hYX_int hXX_int
  have hd1 (t : Fin D) : TauCeti.coordinateDeriv [t]
      (pseudolikSeqPopulationLoss (grfBaseMeasure γ) (grfStat γ) P X₀ Y₀) =
      fun η ↦ γ * ∑ r : Fin D, M t r * p r η - γ * b t := by
    ext η
    have h1 : HasFDerivAt (fun ξ ↦ (1 / 2 : ℝ) * γ * ∑ r : Fin D, ∑ s : Fin D,
        (p r ξ * p s ξ) * M r s) (((1 / 2 : ℝ) * γ) • ∑ r : Fin D, ∑ s : Fin D,
        M r s • (p r η • p s + p s η • p r)) η :=
      (HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun s _ ↦
        (((p r).hasFDerivAt.mul (p s).hasFDerivAt).mul_const (M r s)).congr_fderiv
          (by ext v; simp [smul_comm (M r s)])).const_mul _
    have h2 : HasFDerivAt (fun ξ ↦ γ * ∑ r : Fin D, p r ξ * b r)
        (γ • ∑ r : Fin D, b r • p r) η :=
      (HasFDerivAt.fun_sum fun r _ ↦
        ((p r).hasFDerivAt.mul_const (b r)).congr_fderiv (by ext v; simp)).const_mul _
    have htot := h1.fun_sub h2; rw [← hf_eq] at htot
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, htot.fderiv]
    have hsingle (r : Fin D) : (EuclideanSpace.single t (1 : ℝ)).ofLp r =
        if r = t then 1 else 0 := PiLp.single_apply 2 ℝ t 1 r
    simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_eq_mul, p, EuclideanSpace.coe_proj, hsingle]
    have hs1 : ∑ r : Fin D, ∑ s : Fin D, M r s *
        (η r * (if s = t then (1 : ℝ) else 0) + η s * (if r = t then 1 else 0)) =
        2 * ∑ r : Fin D, M t r * η r := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r s ↦ if r = t then M r s * η s else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_congr rfl fun r _ ↦ by rw [hM_symm r t]]; ring
    rw [hs1, show ∑ r : Fin D, b r * (if r = t then (1 : ℝ) else 0) = b t by simp]; ring
  rw [grf_hessianIntegrand_eq hγ θ₀, integral_smul]
  ext r t; rw [coordHessian_apply, TauCeti.coordinateDeriv_cons, hd1 t]
  have hd2 : HasFDerivAt (fun η ↦ γ * ∑ s : Fin D, M t s * p s η - γ * b t)
      (γ • ∑ s : Fin D, M t s • p s) θ₀ :=
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun s _ ↦ ((p s).hasFDerivAt.const_mul
      (M t s)).congr_fderiv (by ext v; simp [smul_eq_mul])).const_mul γ).sub_const _
  rw [hd2.fderiv]
  have hsingle (s : Fin D) : (EuclideanSpace.single r (1 : ℝ)).ofLp s =
      if s = r then 1 else 0 := PiLp.single_apply 2 ℝ r 1 s
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, p,
    EuclideanSpace.coe_proj, hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, hM_symm t r]; rfl

/-- **General GMRF sequence BvM regularity**: for identically distributed `(X_i, Y_i)` with
sample-average SLLNs for `Y_i X_i` and `X_i X_iᵀ` and non-degenerate `X_0`, almost surely the
empirical GMRF loss satisfies `altogether_of_convex` on `E ∋ grfMLE P (X 0) (Y 0)`. -/
theorem grfSeq_satisfies_altogether {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hYX_int : Integrable (fun ω ↦ Y 0 ω • X 0 ω) P)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦ X 0 ω r * X 0 ω s) P)
    (havg_vec : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Y i ω • X i ω) atTop (𝓝 (∫ ω', Y 0 ω' • X 0 ω' ∂P)))
    (havg_mat : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.of fun r s : Fin D ↦ X i ω r * X i ω s)
      atTop (𝓝 (∫ ω', Matrix.of (fun r s : Fin D ↦ X 0 ω' r * X 0 ω' s) ∂P)))
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))} (hE_ball : ∃ c, ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : grfMLE P (X 0) (Y 0) ∈ E) :
    let f_n := pseudolikSeqEmpiricalLoss (grfBaseMeasure γ) (grfStat γ) X Y
    let f := pseudolikSeqPopulationLoss (grfBaseMeasure γ) (grfStat γ) P (X 0) (Y 0)
    let θ₀ := grfMLE P (X 0) (Y 0)
    ∀ᵐ ω ∂P, (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧ (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Set.univ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧ coordGradient f θ₀ = 0 ∧
      (coordHessian f θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) := by
  have _ := hX_meas; have _ := hY_meas; rcases hE_ball with ⟨c_E, r_E, hr_E, rfl⟩
  have hℰ_open : IsOpen (pseudolikDomain (grfBaseMeasure γ) (grfStat γ)) := by
    rw [grf_pseudolikDomain γ]; exact isOpen_univ
  have hΘ𝒳 : ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))), ∀ x ∈ Set.univ,
      ⟪θ, x⟫_ℝ ∈ pseudolikDomain (grfBaseMeasure γ) (grfStat γ) := fun _ _ _ _ ↦ by
    rw [grf_pseudolikDomain γ]; exact Set.mem_univ _
  have hf_conv : ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))), ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ pseudolikSeqEmpiricalLoss (grfBaseMeasure γ) (grfStat γ) X Y n θ ω)
        atTop (𝓝 (pseudolikSeqPopulationLoss (grfBaseMeasure γ) (grfStat γ) P (X 0) (Y 0) θ)) :=
    fun θ _ ↦ by
      let quad : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
        ∑ r : Fin D, ∑ s : Fin D, (θ r * θ s) • matEntryCLMGrf r s
      have hquad : ∀ A, quad A = ∑ r : Fin D, ∑ s : Fin D, (θ r * θ s) * A r s := fun A ↦ by
        simp [quad, smul_apply, smul_eq_mul, matEntryCLMGrf_apply]
      have hquad_int : quad (∫ ω', Matrix.of (fun r s : Fin D ↦ X 0 ω' r * X 0 ω' s) ∂P) =
          ∑ r : Fin D, ∑ s : Fin D,
            (EuclideanSpace.proj (𝕜 := ℝ) r θ * EuclideanSpace.proj (𝕜 := ℝ) s θ) *
            (∫ ω', Matrix.of (fun r' s' : Fin D ↦ X 0 ω' r' * X 0 ω' s') ∂P) r s := by
        rw [hquad]; rfl
      have hlin_int : (innerSL ℝ θ) (∫ ω', Y 0 ω' • X 0 ω' ∂P) =
          ∑ r : Fin D, EuclideanSpace.proj (𝕜 := ℝ) r θ * (∫ ω', Y 0 ω' • X 0 ω' ∂P) r := by
        rw [innerSL_apply_apply, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
      filter_upwards [havg_vec, havg_mat] with ω hvec hmat
      have hsub := ((quad.continuous.tendsto _).comp hmat).const_mul ((1 / 2 : ℝ) * γ) |>.sub
        (((innerSL ℝ θ).continuous.tendsto _).comp hvec |>.const_mul γ)
      rw [hquad_int, hlin_int,
        ← congrFun (grf_populationLoss_formula hγ hYX_int hXX_int) θ] at hsub
      refine hsub.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
      rw [pseudolikSeqEmpiricalLoss_eq_sub, map_smul, map_sum, map_smul, map_sum]
      simp only [smul_eq_mul, hquad, Matrix.of_apply, innerSL_apply_apply,
        real_inner_smul_right, grf_pseudolikCumulant hγ, grfStat_apply, sq_inner_eq_sum_grf,
        Finset.sum_sub_distrib, mul_sub]
      simp_rw [Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad₀ : coordGradient (pseudolikSeqPopulationLoss (grfBaseMeasure γ) (grfStat γ) P
      (X 0) (Y 0)) (grfMLE P (X 0) (Y 0)) = 0 := by
    rw [grf_populationLoss_eq_glm P (X 0) (Y 0) hγ, grfMLE_def]
    exact coordGradient_linearRegressionPopulationLoss_eq_zero
      (inv_pos.mpr (Real.sqrt_pos.mpr hγ)) hYX_int
      (l2Op_integrable_of_entries fun r s ↦ (matEntryCLMGrf r s).integrable_comp hXX_int)
      hX_nondeg
  have hH_int : Integrable (fun ω ↦ Matrix.of fun r t : Fin D ↦ deriv (deriv (pseudolikCumulant
      (grfBaseMeasure γ) (grfStat γ))) ⟪grfMLE P (X 0) (Y 0), X 0 ω⟫_ℝ * X 0 ω r * X 0 ω t) P :=
    (grf_hessianIntegrand_eq hγ (grfMLE P (X 0) (Y 0))).symm ▸ hXX_int.smul γ
  have hf3 : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ θ ∈ Metric.ball c_E r_E, frobeniusNormThree (fun η ↦
      pseudolikSeqEmpiricalLoss (grfBaseMeasure γ) (grfStat γ) X Y n η ω) θ ≤ C :=
    Eventually.of_forall fun ω ↦ ⟨0, fun n θ _ ↦ by
      have hc (r t u : Fin D) : TauCeti.coordinateDeriv [r, t, u]
          (fun η ↦ pseudolikSeqEmpiricalLoss (grfBaseMeasure γ) (grfStat γ) X Y n η ω) θ = 0 := by
        rw [coordinateDeriv_three_pseudolikSeqEmpiricalLoss (measurable_grfStat γ) hℰ_open
          (grf_pseudolikMeasure_injOn hγ) (fun _ _ ↦ Set.mem_univ _) isOpen_univ hΘ𝒳 n ω
          (Set.mem_univ θ) r t u]
        simp [deriv_three_grf_cumulant hγ]
      rw [frobeniusNormThree_apply]
      simp only [hc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero, le_refl]⟩
  exact (pseudolikSeq_satisfies_altogether (measurable_grfStat γ) hℰ_open
    (grf_pseudolikMeasure_injOn hγ) (fun _ _ ↦ Set.mem_univ _) hident isOpen_univ convex_univ hΘ𝒳
    hf_conv hθ₀_E hgrad₀ hH_int (grf_populationLoss_coordHessian hγ hYX_int hXX_int _) hX_nondeg
    (subset_univ _) hf3).mono fun _ hω ↦ hω.2

/-- **Gaussian Markov random field theorem**: specialization of `grfSeq_satisfies_altogether` to
graph neighborhood covariates `X_i = (Y_{nbr i r})_{r < D}`. -/
theorem grf_satisfies_altogether {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {nbr : ℕ → Fin D → ℕ} {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hY_meas : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (grfNeighborVec nbr Y i ω, Y i ω))
      (fun ω ↦ (grfNeighborVec nbr Y 0 ω, Y 0 ω)) P P)
    (hYX_int : Integrable (fun ω ↦ Y 0 ω • grfNeighborVec nbr Y 0 ω) P)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦
      grfNeighborVec nbr Y 0 ω r * grfNeighborVec nbr Y 0 ω s) P)
    (havg_vec : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Y i ω • grfNeighborVec nbr Y i ω)
      atTop (𝓝 (∫ ω', Y 0 ω' • grfNeighborVec nbr Y 0 ω' ∂P)))
    (havg_mat : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.of
        fun r s : Fin D ↦ grfNeighborVec nbr Y i ω r * grfNeighborVec nbr Y i ω s) atTop
      (𝓝 (∫ ω', Matrix.of (fun r s : Fin D ↦
        grfNeighborVec nbr Y 0 ω' r * grfNeighborVec nbr Y 0 ω' s) ∂P)))
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D),
      (∀ᵐ ω ∂P, ⟪a, grfNeighborVec nbr Y 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))} (hE_ball : ∃ c, ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : grfMLE P (grfNeighborVec nbr Y 0) (Y 0) ∈ E) :
    let f_n := pseudolikEmpiricalLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr) Y
    let f := pseudolikPopulationLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr) P Y
    let θ₀ := grfMLE P (grfNeighborVec nbr Y 0) (Y 0)
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧ (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Set.univ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧
      coordGradient f θ₀ = 0 ∧ (coordHessian f θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) := by
  have hX_meas (i : ℕ) : Measurable (grfNeighborVec nbr Y i) :=
    (WithLp.linearEquiv 2 ℝ (Fin D → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable.comp
      (Measurable.of_eval fun r ↦ hY_meas (nbr i r))
  have hemp (n θ ω) : pseudolikEmpiricalLoss (grfBaseMeasure γ) (grfStat γ)
      (grfCovariates nbr) Y n θ ω = pseudolikSeqEmpiricalLoss (grfBaseMeasure γ) (grfStat γ)
        (grfNeighborVec nbr Y) Y n θ ω := pseudolikEmpiricalLoss_def _ _ _ _ n θ ω
  have hpop : pseudolikPopulationLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr) P Y =
      pseudolikSeqPopulationLoss (grfBaseMeasure γ) (grfStat γ) P
        (grfNeighborVec nbr Y 0) (Y 0) :=
    funext fun θ ↦ pseudolikPopulationLoss_def _ _ _ _ _ θ
  simpa only [hemp, hpop] using grfSeq_satisfies_altogether hγ hX_meas hY_meas hident hYX_int
    hXX_int havg_vec havg_mat hX_nondeg hE_ball hθ₀_E

/-- Full Bernstein–von Mises, Laplace approximation, and concentration corollary for Gaussian
Markov random fields. -/
theorem grf_bvm_laplace_and_concentration {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {nbr : ℕ → Fin D → ℕ} {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hY_meas : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (grfNeighborVec nbr Y i ω, Y i ω))
      (fun ω ↦ (grfNeighborVec nbr Y 0 ω, Y 0 ω)) P P)
    (hYX_int : Integrable (fun ω ↦ Y 0 ω • grfNeighborVec nbr Y 0 ω) P)
    (hXX_int : Integrable (fun ω ↦ Matrix.of fun r s : Fin D ↦
      grfNeighborVec nbr Y 0 ω r * grfNeighborVec nbr Y 0 ω s) P)
    (havg_vec : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Y i ω • grfNeighborVec nbr Y i ω)
      atTop (𝓝 (∫ ω', Y 0 ω' • grfNeighborVec nbr Y 0 ω' ∂P)))
    (havg_mat : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.of
        fun r s : Fin D ↦ grfNeighborVec nbr Y i ω r * grfNeighborVec nbr Y i ω s) atTop
      (𝓝 (∫ ω', Matrix.of (fun r s : Fin D ↦
        grfNeighborVec nbr Y 0 ω' r * grfNeighborVec nbr Y 0 ω' s) ∂P)))
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D),
      (∀ᵐ ω ∂P, ⟪a, grfNeighborVec nbr Y 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin D))} (hE_ball : ∃ c, ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : grfMLE P (grfNeighborVec nbr Y 0) (Y 0) ∈ E)
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int1 : ∫ θ, π θ = 1) (hπ_cont : ContinuousAt π (grfMLE P (grfNeighborVec nbr Y 0) (Y 0)))
    (hπ_pos : 0 < π (grfMLE P (grfNeighborVec nbr Y 0) (Y 0))) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E (grfMLE P (grfNeighborVec nbr Y 0) (Y 0)) π
      (fun n θ ↦ pseudolikEmpiricalLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr)
        Y n θ ω)
      (pseudolikPopulationLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr) P Y) := by
  rcases hE_ball with ⟨c_E, r_E, hr_E, rfl⟩
  filter_upwards [grf_satisfies_altogether hγ hY_meas hident hYX_int hXX_int havg_vec havg_mat
    hX_nondeg ⟨c_E, r_E, hr_E, rfl⟩ hθ₀_E] with ω ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3⟩
  exact altogether_of_convex MeasurableSet.univ (subset_univ _) Metric.isOpen_ball
    Metric.isBounded_ball hθ₀_E hπ_meas (fun θ _ ↦ hπ_nn θ) (by simpa using hπ_int1) hπ_cont
    hπ_pos hmeas hcd hlim hpd hf3 hconv hgrad

end GrfTheorem

/-! ### 4. Ergodic lattice GMRF specialization and Rademacher witness -/

section GrfErgodicAndWitness

/-- **Ergodic lattice GMRF theorem**: for an `R`-monotone enumeration `v : ℕ ≃ (Fin m → ℤ)` of
`ℤ^m`, a field stationary under all coordinate shifts and ergodic under some shift with
`𝔼|Y_0|⁴ < ∞`, and non-degenerate `latticeNeighborVec v Y 0`, almost surely the empirical GMRF
loss satisfies all hypotheses of `altogether_of_convex`. -/
theorem grf_ergodic_satisfies_altogether {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hY_meas : ∀ i, Measurable (Y i))
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (hmom4 : Integrable (fun ω ↦ |Y 0 ω| ^ 4) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin (2 * m)),
      (∀ᵐ ω ∂P, ⟪a, latticeNeighborVec v Y 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin (2 * m)))} (hE_ball : ∃ c, ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : grfMLE P (latticeNeighborVec v Y 0) (Y 0) ∈ E) :
    let nbr : ℕ → Fin (2 * m) → ℕ := fun i r ↦ v.symm (v i + latticeUnitSteps m r)
    let f_n := pseudolikEmpiricalLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr) Y
    let f := pseudolikPopulationLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr) P Y
    let θ₀ := grfMLE P (latticeNeighborVec v Y 0) (Y 0)
    ∀ᵐ ω ∂P, (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧ (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Set.univ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧ coordGradient f θ₀ = 0 ∧
      (coordHessian f θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) := by
  obtain ⟨hident, hYX_int, hXX_int, havg_vec, havg_mat⟩ :=
    grf_ergodic_slln v hmono hY_meas hstat herg hmom4
  rw [← grfNeighborVec_lattice_eq v Y]
    at hident hYX_int hXX_int havg_vec havg_mat hX_nondeg hθ₀_E ⊢
  exact grf_satisfies_altogether hγ hY_meas hident hYX_int hXX_int havg_vec havg_mat hX_nondeg
    hE_ball hθ₀_E

/-- Full Bernstein–von Mises, Laplace approximation, and concentration corollary for stationary
ergodic Gaussian Markov random fields on `ℤ^m`. -/
theorem grf_ergodic_bvm_laplace_and_concentration {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hY_meas : ∀ i, Measurable (Y i))
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (hmom4 : Integrable (fun ω ↦ |Y 0 ω| ^ 4) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin (2 * m)),
      (∀ᵐ ω ∂P, ⟪a, latticeNeighborVec v Y 0 ω⟫_ℝ = 0) → a = 0)
    {E : Set (EuclideanSpace ℝ (Fin (2 * m)))} (hE_ball : ∃ c, ∃ r > 0, E = Metric.ball c r)
    (hθ₀_E : grfMLE P (latticeNeighborVec v Y 0) (Y 0) ∈ E)
    {π : EuclideanSpace ℝ (Fin (2 * m)) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π (grfMLE P (latticeNeighborVec v Y 0) (Y 0)))
    (hπ_pos : 0 < π (grfMLE P (latticeNeighborVec v Y 0) (Y 0))) :
    let nbr : ℕ → Fin (2 * m) → ℕ := fun i r ↦ v.symm (v i + latticeUnitSteps m r)
    ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E (grfMLE P (latticeNeighborVec v Y 0) (Y 0)) π
      (fun n θ ↦ pseudolikEmpiricalLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr)
        Y n θ ω)
      (pseudolikPopulationLoss (grfBaseMeasure γ) (grfStat γ) (grfCovariates nbr) P Y) := by
  obtain ⟨hident, hYX_int, hXX_int, havg_vec, havg_mat⟩ :=
    grf_ergodic_slln v hmono hY_meas hstat herg hmom4
  rw [← grfNeighborVec_lattice_eq v Y] at hident hYX_int hXX_int havg_vec havg_mat
  rw [← grfNeighborVec_lattice_eq v Y] at hX_nondeg hθ₀_E hπ_cont hπ_pos ⊢
  exact grf_bvm_laplace_and_concentration hγ hY_meas hident hYX_int hXX_int havg_vec havg_mat
    hX_nondeg hE_ball hθ₀_E hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos

/-- Concrete non-degenerate `ℤ¹` i.i.d. Rademacher witness inhabiting `grfMLE = 0`,
non-degeneracy, and `AltogetherAsymptotics` at `γ = 1`, `θ₀ = 0`, `E = ball 0 1`. -/
theorem grf_rademacher_witness :
    let v := z1ZigzagEquiv; let P := z1RademacherMeasure; let Y := z1RademacherProcess
    let nbr : ℕ → Fin 2 → ℕ := fun i r ↦ v.symm (v i + latticeUnitSteps 1 r)
    let E := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let π : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
    grfMLE P (latticeNeighborVec v Y 0) (Y 0) = 0 ∧ (∀ a : EuclideanSpace ℝ (Fin 2),
      (∀ᵐ ω ∂P, ⟪a, latticeNeighborVec v Y 0 ω⟫_ℝ = 0) → a = 0) ∧
      ∀ᵐ ω ∂P, AltogetherAsymptotics Set.univ E 0 π (fun n θ ↦ pseudolikEmpiricalLoss
        (grfBaseMeasure 1) (grfStat 1) (grfCovariates nbr) Y n θ ω)
        (pseudolikPopulationLoss (grfBaseMeasure 1) (grfStat 1) (grfCovariates nbr) P Y) := by
  let v := z1ZigzagEquiv; let P := z1RademacherMeasure; let Y := z1RademacherProcess
  obtain ⟨hY_meas, hspin, hstat, herg, _, hint2, hint_prod, hvec0, _⟩ := z1Rademacher_moments
  obtain ⟨hπ_meas, hπ_nn, hπ_int1, hπ_cont, hπ_pos, _⟩ := stdGaussianPrior_props 2
  have hmom4 : Integrable (fun ω ↦ |Y 0 ω| ^ 4) P := (integrable_const (1 : ℝ)).congr
    (Eventually.of_forall fun ω ↦ by
      dsimp only [Y]; rcases hspin 0 ω with h | h <;> rw [h] <;> norm_num)
  have hprod_int (i j : ℕ) : Integrable (fun ω ↦ Y i ω * Y j ω) P :=
    (integrable_const (1 : ℝ)).mono' ((hY_meas i).mul (hY_meas j)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Y]
        rcases hspin i ω with hi | hi <;> rcases hspin j ω with hj | hj <;>
          rw [hi, hj] <;> norm_num)
  have hvec_int0 : ∫ ω, Y 0 ω • latticeNeighborVec v Y 0 ω ∂P = 0 := by
    rw [show (fun ω ↦ Y 0 ω • latticeNeighborVec v Y 0 ω) = fun ω ↦
        (Y 0 ω * Y 1 ω) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (Y 0 ω * Y 2 ω) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by
        ext ω k; dsimp only [Y, v]
        rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hvec0]
        fin_cases k <;> simp [EuclideanSpace.single],
      integral_add ((hprod_int 0 1).smul_const _) ((hprod_int 0 2).smul_const _),
      integral_smul_const, integral_smul_const, hint_prod 0 1 (by decide),
      hint_prod 0 2 (by decide), zero_smul, zero_smul, add_zero]
  have hθ₀_eq : grfMLE P (latticeNeighborVec v Y 0) (Y 0) = 0 := by
    ext k; rw [grfMLE_apply, linearRegressionMLE_apply, hvec_int0]; simp
  have hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin 2),
      (∀ᵐ ω ∂P, ⟪a, latticeNeighborVec v Y 0 ω⟫_ℝ = 0) → a = 0 := fun a ha ↦ by
    have hsq_eq : (fun ω ↦ ⟪a, latticeNeighborVec v Y 0 ω⟫_ℝ ^ 2) = fun ω ↦
        a 0 ^ 2 * Y 1 ω ^ 2 + 2 * a 0 * a 1 * (Y 1 ω * Y 2 ω) + a 1 ^ 2 * Y 2 ω ^ 2 := by
      ext ω; dsimp only [Y, v]; rw [hvec0, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    have hsq_int_val : ∫ ω, ⟪a, latticeNeighborVec v Y 0 ω⟫_ℝ ^ 2 ∂P = a 0 ^ 2 + a 1 ^ 2 := by
      have hi1 : Integrable (fun ω ↦ a 0 ^ 2 * Y 1 ω ^ 2) P :=
        ((hprod_int 1 1).const_mul (a 0 ^ 2)).congr (Eventually.of_forall fun ω ↦ by ring)
      have hi2 := (hprod_int 1 2).const_mul (2 * a 0 * a 1)
      have hi3 : Integrable (fun ω ↦ a 1 ^ 2 * Y 2 ω ^ 2) P :=
        ((hprod_int 2 2).const_mul (a 1 ^ 2)).congr (Eventually.of_forall fun ω ↦ by ring)
      have hi12 : Integrable (fun ω ↦
          a 0 ^ 2 * Y 1 ω ^ 2 + 2 * a 0 * a 1 * (Y 1 ω * Y 2 ω)) P := hi1.add hi2
      rw [hsq_eq, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
        integral_const_mul, integral_const_mul, hint2 1, hint2 2, hint_prod 1 2 (by decide)]; ring
    have h0 : a 0 ^ 2 + a 1 ^ 2 = 0 := by
      rw [← hsq_int_val, integral_congr_ae (ha.mono fun ω hω ↦
        show ⟪a, latticeNeighborVec v Y 0 ω⟫_ℝ ^ 2 = (0 : ℝ) by simp [hω]), integral_zero]
    have ha01 : a 0 = 0 ∧ a 1 = 0 := ⟨by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)],
      by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]⟩
    ext k; fin_cases k <;> simp [ha01.1, ha01.2]
  have hbvm := grf_ergodic_bvm_laplace_and_concentration v monotone_z1ZigzagEquiv zero_lt_one
    hY_meas hstat herg hmom4 hX_nondeg ⟨0, 1, zero_lt_one, rfl⟩
    (by rw [hθ₀_eq]; exact Metric.mem_ball_self zero_lt_one)
    hπ_meas hπ_nn hπ_int1 (by rw [hθ₀_eq]; exact hπ_cont 0) (by rw [hθ₀_eq]; exact hπ_pos 0)
  rw [hθ₀_eq] at hbvm; exact ⟨hθ₀_eq, hX_nondeg, hbvm⟩

end GrfErgodicAndWitness

end Papers.arxiv_1907_09611
