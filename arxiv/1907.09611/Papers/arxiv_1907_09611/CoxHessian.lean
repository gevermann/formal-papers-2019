module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_1907_09611.CoxRiskTail
public import Papers.arxiv_1907_09611.DerivativeConvergence

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Survival-tilted Cox risk measure and positive-definite population Hessian

This module formalizes `lemma:cox-posdef` from Jeffrey W. Miller, *Asymptotic normality,
concentration, and coverage of generalized posteriors* (`arXiv:1907.09611`, v2). We realize the
survival-weighted covariate measure $\mu_y(A) = P(X \in A, Y \ge y)$ as `coxRiskMeasure`,
establish `P.map X ≪ coxRiskMeasure` under conditional survival positivity, derive $C^\infty$
regularity and uniform derivative bounds for $h_y(\theta) = \log \mathbb{E}[e^{\langle \theta,
X\rangle} \mathbf{1}_{Y \ge y}]$, prove strict positive definiteness of $h_y''(\theta)$, justify
differentiation under the expectation in $f(\theta) = \mathbb{E}[h_Y(\theta) Z] - \langle \theta,
\mathbb{E}[Z X]\rangle$, and conclude that `coordHessian (coxPopulationLoss P X Y Z) θ` is
positive definite for all $\theta \in \mathbb{R}^D$.

## Main declarations
* `coxRiskMeasure`, `expLaplace_coxRiskMeasure`,
  `mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk`: survival-restricted pushforward measure
  and identification of its exponential Laplace transform and cumulant generating function with
  `coxPopulationLogRisk`.
* `ae_condDistrib_pos_of_kernel`, `map_absolutelyContinuous_coxRiskMeasure_of_condDistrib_pos`,
  `map_absolutelyContinuous_coxRiskMeasure_of_mem`,
  `map_absolutelyContinuous_coxRiskMeasure_of_kernel`,
  `exists_kernel_pos_of_ae_condDistrib_pos`: a.e. conditional survival positivity,
  absolute continuity `P.map X ≪ coxRiskMeasure`, and construction of an everywhere-positive
  Markov disintegration kernel from a.e. conditional survival positivity.
* `contDiff_coxPopulationLogRisk`, `norm_fderiv_coxPopulationLogRisk_le`,
  `abs_coordinateDeriv_one_coxPopulationLogRisk_le`, `norm_fderiv_two_coxPopulationLogRisk_le`,
  `abs_coordinateDeriv_two_coxPopulationLogRisk_le`,
  `norm_fderiv_coordinateDeriv_one_coxPopulationLogRisk_le`: $C^\infty$ regularity and uniform
  first- and second-derivative bounds for $h_y$.
* `posDef_coordHessian_coxPopulationLogRisk`: positive definiteness of `coordHessian` of $h_y$.
* `hasFDerivAt_coxPopulationLoss`, `coordGradient_coxPopulationLoss`,
  `hasFDerivAt_fderiv_coxPopulationLoss`, `contDiff_coxPopulationLoss`,
  `coordHessian_coxPopulationLoss`: $C^2$ regularity, gradient, and Hessian integral formulas for
  `coxPopulationLoss`.
* `posDef_coordHessian_coxPopulationLoss_of_ac`, `posDef_coordHessian_coxPopulationLoss_of_ae`,
  `posDef_coordHessian_coxPopulationLoss`: global positive definiteness of
  `coordHessian (coxPopulationLoss P X Y Z) θ` (`lemma:cox-posdef`).

## Source correspondence
* `lemma:cox-posdef` (`arXiv:1907.09611v2`) — `coxRiskMeasure`,
  `map_absolutelyContinuous_coxRiskMeasure_of_mem`,
  `map_absolutelyContinuous_coxRiskMeasure_of_kernel`,
  `exists_kernel_pos_of_ae_condDistrib_pos`, `posDef_coordHessian_coxPopulationLogRisk`,
  `contDiff_coxPopulationLoss`, `coordHessian_coxPopulationLoss`,
  `posDef_coordHessian_coxPopulationLoss`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Survival-tilted Cox risk measure -/

section CoxRiskMeasure

/-- Survival-tilted covariate measure $\mu_y = (P|_{\{Y \ge y\}})_* X$ on $\mathbb{R}^D$, satisfying
$\mu_y(A) = P(X \in A, Y \ge y)$ for Borel sets $A \subseteq \mathbb{R}^D$. -/
def coxRiskMeasure {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin D)) (Y : Ω → ℝ) (y : ℝ) :
    Measure (EuclideanSpace ℝ (Fin D)) :=
  (P.restrict {ω | y ≤ Y ω}).map X

theorem coxRiskMeasure_def {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin D)) (Y : Ω → ℝ) (y : ℝ) :
    coxRiskMeasure P X Y y = (P.restrict {ω | y ≤ Y ω}).map X := by
  rfl

theorem coxRiskMeasure_apply {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → EuclideanSpace ℝ (Fin D)} (hX : Measurable X) (Y : Ω → ℝ) (y : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin D))} (hA : MeasurableSet A) :
    coxRiskMeasure P X Y y A = P (X ⁻¹' A ∩ {ω | y ≤ Y ω}) := by
  rw [coxRiskMeasure_def, Measure.map_apply hX hA, Measure.restrict_apply (hX hA)]

instance instIsFiniteMeasureCoxRiskMeasure {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ (Fin D)) (Y : Ω → ℝ)
    (y : ℝ) : IsFiniteMeasure (coxRiskMeasure P X Y y) := by
  rw [coxRiskMeasure_def]
  infer_instance

private lemma nullMeasurableSet_Ici_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (y : ℝ) : NullMeasurableSet {ω | y ≤ Y ω} P := by
  have heq : {ω | y ≤ Y ω} =ᵐ[P] {ω | y ≤ hY.mk Y ω} :=
    hY.ae_eq_mk.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  exact ((measurableSet_le measurable_const hY.measurable_mk).nullMeasurableSet).congr heq.symm

/-- Exponential Laplace transform of `coxRiskMeasure P X Y y` equals the population risk-set
integral $\int \exp\langle \theta, X(\omega)\rangle \mathbf{1}_{Y(\omega) \ge y}\,\mathrm{d}P$. -/
theorem expLaplace_coxRiskMeasure {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (y : ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    expLaplace (coxRiskMeasure P X Y y) θ =
      ∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P := by
  rw [expLaplace_eq_integral, coxRiskMeasure_def]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦ Real.exp ⟪θ, x⟫_ℝ := by fun_prop
  rw [integral_map hX.restrict hcont.aestronglyMeasurable]
  have hind : (fun ω ↦ if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) =
      {ω | y ≤ Y ω}.indicator (fun ω ↦ Real.exp ⟪θ, X ω⟫_ℝ) := by
    ext ω; simp [Set.indicator_apply]
  rw [hind, ← integral_indicator₀ (nullMeasurableSet_Ici_preimage hY y)]

/-- The cumulant generating function of `coxRiskMeasure P X Y y` coincides everywhere with
`coxPopulationLogRisk P X Y y`. -/
theorem mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk {D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (y : ℝ) :
    mvCgf (coxRiskMeasure P X Y y) = coxPopulationLogRisk P X Y y := by
  ext θ
  rw [mvCgf_eq_log_expLaplace, expLaplace_coxRiskMeasure hX hY y θ, coxPopulationLogRisk_apply]

/-- If the conditional survival probability $P(Y \ge y \mid X = x)$ is positive $P_X$-a.e., then
$P_X \ll \mu_y$. -/
theorem map_absolutelyContinuous_coxRiskMeasure_of_condDistrib_pos {D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ} (hX : Measurable X) (hY : AEMeasurable Y P)
    {y : ℝ} (hpos : ∀ᵐ x ∂(P.map X), 0 < ProbabilityTheory.condDistrib Y X P x (Set.Ici y)) :
    P.map X ≪ coxRiskMeasure P X Y y := by
  refine Measure.AbsolutelyContinuous.mk fun s hs_meas hs0 ↦ ?_
  rw [coxRiskMeasure_apply P hX Y y hs_meas] at hs0
  have hlint : ∫⁻ x in s, ProbabilityTheory.condDistrib Y X P x (Set.Ici y) ∂(P.map X) = 0 := by
    rw [setLIntegral_map hs_meas ((ProbabilityTheory.condDistrib Y X P).measurable_coe
      measurableSet_Ici) hX,
      ProbabilityTheory.setLIntegral_preimage_condDistrib hX hY measurableSet_Ici hs_meas]
    exact hs0
  have hae_zero : ∀ᵐ x ∂((P.map X).restrict s),
      ProbabilityTheory.condDistrib Y X P x (Set.Ici y) = 0 :=
    (lintegral_eq_zero_iff ((ProbabilityTheory.condDistrib Y X P).measurable_coe
      measurableSet_Ici)).mp hlint
  have hae_false : ∀ᵐ x ∂((P.map X).restrict s), False :=
    ((ae_restrict_of_ae hpos).and hae_zero).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2
  simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_false

/-- Convenience form of `map_absolutelyContinuous_coxRiskMeasure_of_condDistrib_pos` when
$X(\omega) \in \mathcal{X}$ everywhere and conditional survival is positive on $\mathcal{X}$. -/
theorem map_absolutelyContinuous_coxRiskMeasure_of_mem {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin D))} (hX : Measurable X) (hY : AEMeasurable Y P)
    (hX_mem : ∀ ω, X ω ∈ 𝒳) {y : ℝ}
    (hsurv : ∀ x ∈ 𝒳, 0 < ProbabilityTheory.condDistrib Y X P x (Set.Ici y)) :
    P.map X ≪ coxRiskMeasure P X Y y := by
  refine map_absolutelyContinuous_coxRiskMeasure_of_condDistrib_pos hX hY ?_
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin D) | ¬ 0 < ProbabilityTheory.condDistrib Y X P x (Set.Ici y)} :=
    (measurableSet_lt measurable_const
      ((ProbabilityTheory.condDistrib Y X P).measurable_coe measurableSet_Ici)).compl
  rw [ae_iff, Measure.map_apply hX hmeas]
  have hemp : X ⁻¹' {x : EuclideanSpace ℝ (Fin D) |
      ¬ 0 < ProbabilityTheory.condDistrib Y X P x (Set.Ici y)} = ∅ := by
    ext ω; simp [(hsurv (X ω) (hX_mem ω)).ne']
  rw [hemp, measure_empty]

/-- If `κ` is a regular conditional distribution kernel of `Y` given `X` that assigns positive
survival probability `κ x (Set.Ici y) > 0` for all `x ∈ 𝒳` where `X ω ∈ 𝒳` everywhere, then
`ProbabilityTheory.condDistrib Y X P x (Set.Ici y) > 0` holds `P.map X`-a.e., without requiring
`𝒳` to be measurable. -/
theorem ae_condDistrib_pos_of_kernel {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin D))} (hX : Measurable X) (hY : AEMeasurable Y P)
    (hX_mem : ∀ ω, X ω ∈ 𝒳) {y : ℝ}
    (κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin D)) ℝ) [IsFiniteKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    (hsurv : ∀ x ∈ 𝒳, 0 < κ x (Set.Ici y)) :
    ∀ᵐ x ∂(P.map X), 0 < ProbabilityTheory.condDistrib Y X P x (Set.Ici y) := by
  have hae : ProbabilityTheory.condDistrib Y X P =ᵐ[P.map X] κ :=
    ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY hκ
  have hκ_pos : ∀ᵐ x ∂(P.map X), 0 < κ x (Set.Ici y) := by
    have hmeas : MeasurableSet
        {x : EuclideanSpace ℝ (Fin D) | ¬ 0 < κ x (Set.Ici y)} :=
      (measurableSet_lt measurable_const (κ.measurable_coe measurableSet_Ici)).compl
    rw [ae_iff, Measure.map_apply hX hmeas]
    have hemp : X ⁻¹' {x : EuclideanSpace ℝ (Fin D) | ¬ 0 < κ x (Set.Ici y)} = ∅ := by
      ext ω
      simp [(hsurv (X ω) (hX_mem ω)).ne']
    rw [hemp, measure_empty]
  filter_upwards [hae, hκ_pos] with x hx_eq hx_pos
  rw [hx_eq]
  exact hx_pos

/-- Absolute continuity `P.map X ≪ coxRiskMeasure P X Y y` from a conditional distribution kernel
`κ` with positive survival probability on a set `𝒳` containing the range of `X`. -/
theorem map_absolutelyContinuous_coxRiskMeasure_of_kernel {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin D))} (hX : Measurable X) (hY : AEMeasurable Y P)
    (hX_mem : ∀ ω, X ω ∈ 𝒳) {y : ℝ}
    (κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin D)) ℝ) [IsFiniteKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    (hsurv : ∀ x ∈ 𝒳, 0 < κ x (Set.Ici y)) :
    P.map X ≪ coxRiskMeasure P X Y y :=
  map_absolutelyContinuous_coxRiskMeasure_of_condDistrib_pos hX hY
    (ae_condDistrib_pos_of_kernel hX hY hX_mem κ hκ hsurv)

/-- If `ProbabilityTheory.condDistrib Y X P x (Set.Ici y) > 0` holds `P.map X`-a.e. for every
`y ≥ 0`, then there exists a Markov kernel `κ` disintegrating `P.map (X, Y)` over `P.map X`
such that `κ x (Set.Ici y) > 0` for all `y ≥ 0` and all `x`. -/
theorem exists_kernel_pos_of_ae_condDistrib_pos {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hsurv : ∀ y ≥ 0, ∀ᵐ x ∂(P.map X),
      0 < ProbabilityTheory.condDistrib Y X P x (Set.Ici y)) :
    ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin D)) ℝ,
      ProbabilityTheory.IsMarkovKernel κ ∧
      P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ ∧
      ∀ y ≥ 0, ∀ x, 0 < κ x (Set.Ici y) := by
  classical
  let κ₀ := ProbabilityTheory.condDistrib Y X P
  let N : Set (EuclideanSpace ℝ (Fin D)) :=
    ⋃ n : ℕ, {x | ¬ 0 < κ₀ x (Set.Ici (n : ℝ))}
  have hN_meas : MeasurableSet N :=
    MeasurableSet.iUnion fun n ↦
      (measurableSet_lt measurable_const (κ₀.measurable_coe measurableSet_Ici)).compl
  have hN_null : (P.map X) N = 0 :=
    measure_iUnion_null fun n ↦ ae_iff.mp (hsurv (n : ℝ) (Nat.cast_nonneg n))
  have hY_pos : ∀ y ≥ 0, 0 < (P.map Y) (Set.Ici y) := by
    intro y hy
    rw [pos_iff_ne_zero]
    intro hzero
    have hlint : ∫⁻ x, κ₀ x (Set.Ici y) ∂(P.map X) = 0 := by
      rw [← setLIntegral_univ,
        setLIntegral_map MeasurableSet.univ (κ₀.measurable_coe measurableSet_Ici) hX,
        ProbabilityTheory.setLIntegral_preimage_condDistrib hX hY.aemeasurable
          measurableSet_Ici MeasurableSet.univ,
        Set.preimage_univ, Set.univ_inter, ← Measure.map_apply hY measurableSet_Ici]
      exact hzero
    have hae_zero : ∀ᵐ x ∂(P.map X), κ₀ x (Set.Ici y) = 0 :=
      (lintegral_eq_zero_iff (κ₀.measurable_coe measurableSet_Ici)).mp hlint
    have hae_false : ∀ᵐ x ∂(P.map X), False :=
      ((hsurv y hy).and hae_zero).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2
    have huniv : (P.map X) Set.univ = 0 := by simpa using ae_iff.mp hae_false
    exact one_ne_zero (measure_univ (μ := P.map X) ▸ huniv)
  let κ₁ := ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin D)) (P.map Y)
  let κ := ProbabilityTheory.Kernel.piecewise hN_meas κ₁ κ₀
  have hκ_ae : ⇑κ =ᵐ[P.map X] ⇑κ₀ := by
    have hN_ae : ∀ᵐ x ∂(P.map X), x ∉ N := ae_iff.mpr (by simpa using hN_null)
    refine hN_ae.mono fun x hx ↦ ?_
    dsimp [κ]
    rw [ProbabilityTheory.Kernel.piecewise_apply, ite_eq_right_iff]
    exact fun h ↦ absurd h hx
  refine ⟨κ, ProbabilityTheory.Kernel.IsMarkovKernel.piecewise, ?_, ?_⟩
  · exact (ProbabilityTheory.compProd_map_condDistrib hX.aemeasurable hY.aemeasurable).symm.trans
      (Measure.compProd_congr hκ_ae).symm
  · intro y hy x
    rw [ProbabilityTheory.Kernel.piecewise_apply]
    split_ifs with hx
    · rw [ProbabilityTheory.Kernel.const_apply]
      exact hY_pos y hy
    · obtain ⟨n, hn⟩ := exists_nat_ge y
      have hnpos : 0 < κ₀ x (Set.Ici (n : ℝ)) := by
        by_contra hnot
        exact hx (Set.mem_iUnion.mpr ⟨n, hnot⟩)
      exact hnpos.trans_le (measure_mono (Set.Ici_subset_Ici.mpr hn))

end CoxRiskMeasure

/-! ### 2. Domain, smoothness, derivative bounds, and positivity of `h_y''(θ)` -/

section PopulationLogRiskHessian

/-- Under bounded covariates $\|X(\omega)\| \le m$, the survival-tilted measure
`coxRiskMeasure P X Y y` is supported inside the closed ball of radius $m$. -/
theorem ae_norm_le_coxRiskMeasure {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ} (hX : AEMeasurable X P) {m : ℝ}
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (y : ℝ) :
    ∀ᵐ x ∂(coxRiskMeasure P X Y y), ‖x‖ ≤ m := by
  rw [ae_iff, coxRiskMeasure_def]
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin D) | ¬ ‖x‖ ≤ m} :=
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  rw [Measure.map_apply_of_aemeasurable hX.restrict hmeas]
  have hemp : X ⁻¹' {x : EuclideanSpace ℝ (Fin D) | ¬ ‖x‖ ≤ m} = ∅ := by
    ext ω; simp [hX_bdd ω]
  rw [hemp, measure_empty]

/-- If $1 - F(y) > 0$ under a continuous c.d.f. $F$, then `coxRiskMeasure P X Y y ≠ 0`. -/
theorem coxRiskMeasure_ne_zero_of_one_sub_cdf_pos {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {y : ℝ}
    (hy_pos : 0 < 1 - ProbabilityTheory.cdf (P.map Y) y) :
    coxRiskMeasure P X Y y ≠ 0 := by
  intro h0
  have heq : (coxRiskMeasure P X Y y).real Set.univ = 0 := by simp [h0]
  rw [coxRiskMeasure_def, Measure.real,
    Measure.map_apply_of_aemeasurable hX.restrict MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ] at heq
  have hy_real : P.real {ω | y ≤ Y ω} = 1 - ProbabilityTheory.cdf (P.map Y) y := by
    have hpre : {ω | y ≤ Y ω} = Y ⁻¹' Set.Ici y := rfl
    rw [Measure.real, hpre, ← Measure.map_apply_of_aemeasurable hY measurableSet_Ici]
    exact measure_Ici_eq_one_sub_cdf hF y
  rw [Measure.real] at hy_real
  linarith

/-- If `P.map X ≪ coxRiskMeasure P X Y y` on a probability space, then
`coxRiskMeasure P X Y y ≠ 0`. -/
theorem coxRiskMeasure_ne_zero_of_map_ac {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) {y : ℝ} (hac : P.map X ≪ coxRiskMeasure P X Y y) :
    coxRiskMeasure P X Y y ≠ 0 := by
  intro h0
  have huniv : (P.map X) Set.univ = 0 := hac (by simp [h0])
  rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
    measure_univ] at huniv
  exact one_ne_zero huniv

/-- Whenever `coxRiskMeasure P X Y y ≠ 0` and $\|X(\omega)\| \le m$, the cumulant domain of
`coxRiskMeasure P X Y y` is all of $\mathbb{R}^D$. -/
theorem cumulantDomain_coxRiskMeasure_eq_univ {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ}
    (hμ : coxRiskMeasure P X Y y ≠ 0) :
    cumulantDomain (coxRiskMeasure P X Y y) = Set.univ :=
  cumulantDomain_eq_univ_of_ae_norm_le hμ (ae_norm_le_coxRiskMeasure hX hX_bdd y)

/-- Under bounded covariates and `coxRiskMeasure P X Y y ≠ 0`, $h_y = \text{coxPopulationLogRisk}$
is smooth (`ContDiff ℝ ⊤`) on all of $\mathbb{R}^D$. -/
theorem contDiff_coxPopulationLogRisk {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ}
    (hμ : coxRiskMeasure P X Y y ≠ 0) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ ↦ coxPopulationLogRisk P X Y y θ) := by
  have hcd := contDiffOn_mvCgf_interior (k := (⊤ : WithTop ℕ∞))
    (coxRiskMeasure P X Y y)
  rw [cumulantDomain_coxRiskMeasure_eq_univ hX hX_bdd hμ, interior_univ, contDiffOn_univ,
    mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk hX hY y] at hcd
  exact hcd

private lemma ae_norm_le_mvTilt_coxRiskMeasure {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ} (hX : AEMeasurable X P)
    {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (y : ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    ∀ᵐ x ∂(mvTilt (coxRiskMeasure P X Y y) θ), ‖x‖ ≤ m := by
  rw [ae_iff, mvTilt_def]
  exact (tilted_absolutelyContinuous (coxRiskMeasure P X Y y) _)
    (ae_iff.mp (ae_norm_le_coxRiskMeasure hX hX_bdd y))

private lemma abs_inner_le_of_norm_le {D : ℕ} {m : ℝ} {v x : EuclideanSpace ℝ (Fin D)}
    (hx : ‖x‖ ≤ m) : |⟪v, x⟫_ℝ| ≤ m * ‖v‖ :=
  (abs_real_inner_le_norm v x).trans
    (by rw [mul_comm m]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg v))

/-- Uniform bound $\|D h_y(\theta)\| \le m$ on the first Fréchet derivative of $h_y$. -/
theorem norm_fderiv_coxPopulationLogRisk_le {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ} (hμ : coxRiskMeasure P X Y y ≠ 0)
    (θ : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (fun η ↦ coxPopulationLogRisk P X Y y η) θ‖ ≤ m := by
  have hθ_int : θ ∈ interior (cumulantDomain (coxRiskMeasure P X Y y)) := by
    rw [cumulantDomain_coxRiskMeasure_eq_univ hX hX_bdd hμ, interior_univ]; trivial
  have hprob : IsProbabilityMeasure (mvTilt (coxRiskMeasure P X Y y) θ) :=
    isProbabilityMeasure_mvTilt_of_mem_cumulantDomain (interior_subset hθ_int)
  have hae := ae_norm_le_mvTilt_coxRiskMeasure (Y := Y) hX hX_bdd y θ
  refine ContinuousLinearMap.opNorm_le_bound _ hm fun v ↦ ?_
  rw [← mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk hX hY y,
    fderiv_mvCgf_eq_integral hθ_int v]
  have hint : Integrable (fun x ↦ ⟪v, x⟫_ℝ) (mvTilt (coxRiskMeasure P X Y y) θ) :=
    (integrable_const (m * ‖v‖)).mono' (by fun_prop) (hae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact abs_inner_le_of_norm_le hx)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint.norm (integrable_const (m * ‖v‖)) (hae.mono fun x hx ↦ by
      dsimp only; rw [Real.norm_eq_abs]; exact abs_inner_le_of_norm_le hx)).trans_eq (by simp))

/-- Uniform bound $|\partial_j h_y(\theta)| \le m$ on each first coordinate partial derivative of
$h_y$. -/
theorem abs_coordinateDeriv_one_coxPopulationLogRisk_le {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ} (hμ : coxRiskMeasure P X Y y ≠ 0)
    (j : Fin D) (θ : EuclideanSpace ℝ (Fin D)) :
    |TauCeti.coordinateDeriv [j] (coxPopulationLogRisk P X Y y) θ| ≤ m := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, ← Real.norm_eq_abs]
  have hop :=
    (fderiv ℝ (coxPopulationLogRisk P X Y y) θ).le_opNorm (EuclideanSpace.single j (1 : ℝ))
  have hsingle : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin D))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hsingle, mul_one] at hop
  exact hop.trans (norm_fderiv_coxPopulationLogRisk_le hX hY hm hX_bdd hμ θ)

/-- Uniform bound $\|D^2 h_y(\theta)\| \le 2 m^2$ on the second Fréchet derivative of $h_y$. -/
theorem norm_fderiv_two_coxPopulationLogRisk_le {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ} (hμ : coxRiskMeasure P X Y y ≠ 0)
    (θ : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (fderiv ℝ (fun η ↦ coxPopulationLogRisk P X Y y η)) θ‖ ≤ 2 * m ^ 2 := by
  have hθ_int : θ ∈ interior (cumulantDomain (coxRiskMeasure P X Y y)) := by
    rw [cumulantDomain_coxRiskMeasure_eq_univ hX hX_bdd hμ, interior_univ]; trivial
  have hprob : IsProbabilityMeasure (mvTilt (coxRiskMeasure P X Y y) θ) :=
    isProbabilityMeasure_mvTilt_of_mem_cumulantDomain (interior_subset hθ_int)
  have hae := ae_norm_le_mvTilt_coxRiskMeasure (Y := Y) hX hX_bdd y θ
  have hLp_id := memLp_id_two_mvTilt hθ_int
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hLp_v : MemLp (fun x ↦ ⟪v, x⟫_ℝ) 2 (mvTilt (coxRiskMeasure P X Y y) θ) := by
    simpa [real_inner_comm] using (innerSL ℝ v).comp_memLp' hLp_id
  have hLp_w : MemLp (fun x ↦ ⟪w, x⟫_ℝ) 2 (mvTilt (coxRiskMeasure P X Y y) θ) := by
    simpa [real_inner_comm] using (innerSL ℝ w).comp_memLp' hLp_id
  rw [← mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk hX hY y,
    fderiv_two_mvCgf_eq_cov hθ_int v w, covariance_eq_sub hLp_v hLp_w, Real.norm_eq_abs]
  have hb_prod : |∫ x, ⟪v, x⟫_ℝ * ⟪w, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ)| ≤
      (m * ‖v‖) * (m * ‖w‖) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hLp_v.integrable_mul hLp_w).norm
        (integrable_const ((m * ‖v‖) * (m * ‖w‖)))
        (hae.mono fun x hx ↦ ?_)).trans_eq (by simp))
    dsimp only; rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (abs_inner_le_of_norm_le hx) (abs_inner_le_of_norm_le hx) (abs_nonneg _)
      (by positivity)
  have hb_one : ∀ u : EuclideanSpace ℝ (Fin D),
      |∫ x, ⟪u, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ)| ≤ m * ‖u‖ := fun u ↦ by
    rw [← fderiv_mvCgf_eq_integral hθ_int u,
      mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk hX hY y, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (coxPopulationLogRisk P X Y y) θ).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_coxPopulationLogRisk_le hX hY hm hX_bdd hμ θ)
        (norm_nonneg u))
  calc |∫ x, ⟪v, x⟫_ℝ * ⟪w, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ) -
          (∫ x, ⟪v, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ)) *
            ∫ x, ⟪w, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ)|
      ≤ |∫ x, ⟪v, x⟫_ℝ * ⟪w, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ)| +
          |(∫ x, ⟪v, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ)) *
            ∫ x, ⟪w, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ)| := abs_sub _ _
    _ ≤ (m * ‖v‖) * (m * ‖w‖) + (m * ‖v‖) * (m * ‖w‖) := by
        rw [abs_mul]
        exact add_le_add hb_prod (mul_le_mul (hb_one v) (hb_one w) (abs_nonneg _) (by positivity))
    _ = 2 * m ^ 2 * ‖v‖ * ‖w‖ := by ring

private lemma hasFDerivAt_coordinateDeriv_one {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ (fderiv ℝ f) θ) (j : Fin D) :
    HasFDerivAt (TauCeti.coordinateDeriv [j] f)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) θ)) θ := by
  have hfun : TauCeti.coordinateDeriv [j] f =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ f := by
    ext η; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp θ
    hf.hasFDerivAt

/-- Uniform bound $|\partial_{j,k} h_y(\theta)| \le 2 m^2$ on each second coordinate derivative of
$h_y$. -/
theorem abs_coordinateDeriv_two_coxPopulationLogRisk_le {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ} (hμ : coxRiskMeasure P X Y y ≠ 0)
    (j k : Fin D) (θ : EuclideanSpace ℝ (Fin D)) :
    |TauCeti.coordinateDeriv [j, k] (coxPopulationLogRisk P X Y y) θ| ≤ 2 * m ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (coxPopulationLogRisk P X Y y)) θ :=
    (((contDiff_coxPopulationLogRisk hX hY hX_bdd hμ).contDiffAt (x := θ)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.coordinateDeriv_cons, (hasFDerivAt_coordinateDeriv_one hdiff k).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ← Real.norm_eq_abs]
  have hsj : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin D))‖ = 1 := by
    simp [PiLp.norm_single]
  have hsk : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin D))‖ = 1 := by
    simp [PiLp.norm_single]
  have h1 := ((fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y y)) θ)
    (EuclideanSpace.single j 1)).le_opNorm (EuclideanSpace.single k 1)
  have h2 := (fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y y)) θ).le_opNorm
    (EuclideanSpace.single j 1)
  rw [hsk, mul_one] at h1
  rw [hsj, mul_one] at h2
  exact h1.trans (h2.trans (norm_fderiv_two_coxPopulationLogRisk_le hX hY hm hX_bdd hμ θ))

/-- Uniform operator-norm bound $\|D(\partial_j h_y)(\theta)\| \le 2 m^2$. -/
theorem norm_fderiv_coordinateDeriv_one_coxPopulationLogRisk_le {D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {m : ℝ} (hm : 0 ≤ m) (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ}
    (hμ : coxRiskMeasure P X Y y ≠ 0) (j : Fin D) (θ : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (fun η ↦ TauCeti.coordinateDeriv [j] (coxPopulationLogRisk P X Y y) η) θ‖ ≤
      2 * m ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (coxPopulationLogRisk P X Y y)) θ :=
    (((contDiff_coxPopulationLogRisk hX hY hX_bdd hμ).contDiffAt (x := θ)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [(hasFDerivAt_coordinateDeriv_one hdiff j).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply]
  have h1 := ((fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y y)) θ) v).le_opNorm
    (EuclideanSpace.single j 1)
  have hsj : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin D))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hsj, mul_one] at h1
  exact h1.trans (((fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y y)) θ).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_two_coxPopulationLogRisk_le hX hY hm hX_bdd hμ θ)
      (norm_nonneg v)))

/-- Mutual absolute continuity $P_X \ll P_\theta$ with respect to the exponentially tilted
survival measure whenever $P_X \ll \mu_y$ and $\theta \in \mathrm{mvIntegrableExpSet}\,\mu_y$. -/
theorem map_absolutelyContinuous_mvTilt_coxRiskMeasure {D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ} {y : ℝ}
    (hac : P.map X ≪ coxRiskMeasure P X Y y) {θ : EuclideanSpace ℝ (Fin D)}
    (hθ : θ ∈ mvIntegrableExpSet (coxRiskMeasure P X Y y)) :
    P.map X ≪ mvTilt (coxRiskMeasure P X Y y) θ :=
  hac.trans (absolutelyContinuous_tilted (mem_mvIntegrableExpSet_iff.mp hθ))

/-- Strict positivity of the second directional derivative $D^2 h_y(\theta)(a, a) > 0$ for all
$a \neq 0$, assuming $P_X \ll \mu_y$ and nondegeneracy $\mathrm{Var}(\langle a, X\rangle) > 0$.
-/
theorem fderiv_two_coxPopulationLogRisk_pos {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ}
    (hac : P.map X ≪ coxRiskMeasure P X Y y)
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X ω⟫_ℝ; P])
    (θ : EuclideanSpace ℝ (Fin D)) {a : EuclideanSpace ℝ (Fin D)} (ha : a ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y y)) θ a a := by
  have hθ_int : θ ∈ interior (cumulantDomain (coxRiskMeasure P X Y y)) := by
    rw [cumulantDomain_coxRiskMeasure_eq_univ hX hX_bdd (coxRiskMeasure_ne_zero_of_map_ac hX hac),
      interior_univ]
    trivial
  have hprob : IsProbabilityMeasure (mvTilt (coxRiskMeasure P X Y y) θ) :=
    isProbabilityMeasure_mvTilt_of_mem_cumulantDomain (interior_subset hθ_int)
  rw [← mvCgf_coxRiskMeasure_eq_coxPopulationLogRisk hX hY y,
    fderiv_two_mvCgf_self_eq_variance hθ_int a]
  by_contra hnotpos
  have hvar0 : Var[fun x ↦ ⟪a, x⟫_ℝ; mvTilt (coxRiskMeasure P X Y y) θ] = 0 :=
    le_antisymm (not_lt.mp hnotpos) (variance_nonneg _ _)
  have hLp_a : MemLp (fun x ↦ ⟪a, x⟫_ℝ) 2 (mvTilt (coxRiskMeasure P X Y y) θ) := by
    simpa [real_inner_comm] using (innerSL ℝ a).comp_memLp' (memLp_id_two_mvTilt hθ_int)
  set c : ℝ := ∫ x, ⟪a, x⟫_ℝ ∂(mvTilt (coxRiskMeasure P X Y y) θ)
  have hae_map : ∀ᵐ x ∂(P.map X), ⟪a, x⟫_ℝ = c := by
    have hae_tilted := ae_eq_integral_of_variance_eq_zero hLp_a hvar0
    rw [ae_iff] at hae_tilted ⊢
    exact map_absolutelyContinuous_mvTilt_coxRiskMeasure hac
      (interior_subset hθ_int).2 hae_tilted
  have hmeas_ne : MeasurableSet {x : EuclideanSpace ℝ (Fin D) | ¬ ⟪a, x⟫_ℝ = c} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  have hae_P : (fun ω ↦ ⟪a, X ω⟫_ℝ) =ᵐ[P] fun _ ↦ c := by
    rw [Filter.EventuallyEq, ae_iff]
    rw [ae_iff, Measure.map_apply_of_aemeasurable hX hmeas_ne] at hae_map
    exact hae_map
  have hvar_zero : Var[fun ω ↦ ⟪a, X ω⟫_ℝ; P] = 0 := by
    rw [variance_congr hae_P, variance_eq_integral aemeasurable_const]
    simp
  exact (hX_var a ha).ne' hvar_zero

/-- Quadratic form positivity $a^\top h_y''(\theta) a > 0$ for all $a \neq 0$. -/
theorem quadratic_coordHessian_coxPopulationLogRisk_pos {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ}
    (hac : P.map X ≪ coxRiskMeasure P X Y y)
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X ω⟫_ℝ; P])
    (θ : EuclideanSpace ℝ (Fin D)) {a : EuclideanSpace ℝ (Fin D)} (ha : a ≠ 0) :
    0 < star a.ofLp ⬝ᵥ ((coordHessian (coxPopulationLogRisk P X Y y) θ) *ᵥ a.ofLp) := by
  have hcd := ((contDiff_coxPopulationLogRisk hX hY hX_bdd
    (coxRiskMeasure_ne_zero_of_map_ac hX hac)).of_le
      (le_top : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt (x := θ)
  have hquad : star a.ofLp ⬝ᵥ ((coordHessian (coxPopulationLogRisk P X Y y) θ) *ᵥ a.ofLp) =
      ⟪a, (coordHessian (coxPopulationLogRisk P X Y y) θ).toEuclideanLin a⟫_ℝ := by
    simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hquad, inner_toEuclideanLin_coordHessian hcd a a]
  exact fderiv_two_coxPopulationLogRisk_pos hX hY hX_bdd hac hX_var θ ha

/-- Positive definiteness of `coordHessian (coxPopulationLogRisk P X Y y) θ`. -/
theorem posDef_coordHessian_coxPopulationLogRisk {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) {y : ℝ}
    (hac : P.map X ≪ coxRiskMeasure P X Y y)
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X ω⟫_ℝ; P])
    (θ : EuclideanSpace ℝ (Fin D)) :
    (coordHessian (coxPopulationLogRisk P X Y y) θ).PosDef := by
  have hcd := ((contDiff_coxPopulationLogRisk hX hY hX_bdd
    (coxRiskMeasure_ne_zero_of_map_ac hX hac)).of_le
      (le_top : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt (x := θ)
  exact (posDef_coordHessian_iff hcd).mpr fun a ha ↦
    fderiv_two_coxPopulationLogRisk_pos hX hY hX_bdd hac hX_var θ ha

end PopulationLogRiskHessian

/-! ### 3. Differentiation under the integral sign and `lemma:cox-posdef` -/

section PopulationLossHessian

private lemma integrable_coxPopulationLogRisk_mul {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) (θ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ coxPopulationLogRisk P X Y (Y ω) θ * Z ω) P := by
  have hsm : AEStronglyMeasurable (fun ω ↦ coxPopulationLogRisk P X Y (Y ω) θ * Z ω) P :=
    AEMeasurable.aestronglyMeasurable
      (AEMeasurable.mul ((measurable_coxPopulationLogRisk hX hY hX_bdd θ).comp_aemeasurable hY) hZ)
  have hbound_int : Integrable
      (fun ω ↦ m * ‖θ‖ + (-Real.log (1 - ProbabilityTheory.cdf (P.map Y) (Y ω)))) P :=
    (integrable_const (m * ‖θ‖)).add (integrable_neg_log_one_sub_cdf hY hF)
  refine hbound_int.mono' hsm ?_
  filter_upwards [ae_one_sub_cdf_pos hY hF] with ω hy_pos
  obtain ⟨hlo, hhi⟩ := coxPopulationLogRisk_bounds hX hY hF hX_bdd θ hy_pos
  have hlog_nonpos : Real.log (1 - ProbabilityTheory.cdf (P.map Y) (Y ω)) ≤ 0 :=
    Real.log_nonpos hy_pos.le (sub_le_self 1 (ProbabilityTheory.cdf_nonneg _ _))
  have habs_h : |coxPopulationLogRisk P X Y (Y ω) θ| ≤
      m * ‖θ‖ + (-Real.log (1 - ProbabilityTheory.cdf (P.map Y) (Y ω))) :=
    abs_le.mpr ⟨by linarith [mul_nonneg hm (norm_nonneg θ)],
      by linarith [mul_nonneg hm (norm_nonneg θ)]⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul habs_h (hZ_bdd ω) (abs_nonneg _)
    (add_nonneg (mul_nonneg hm (norm_nonneg θ)) (neg_nonneg.mpr hlog_nonpos))).trans_eq
    (mul_one _)

private lemma ae_coxRiskMeasure_ne_zero {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) :
    ∀ᵐ ω ∂P, coxRiskMeasure P X Y (Y ω) ≠ 0 :=
  (ae_one_sub_cdf_pos hY hF).mono fun _ hy_pos ↦
    coxRiskMeasure_ne_zero_of_one_sub_cdf_pos hX hY hF hy_pos

private lemma clm_eq_sum_proj_smulRight {D : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : EuclideanSpace ℝ (Fin D) →L[ℝ] F) :
    L = ∑ i : Fin D,
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).smulRight
        (L (EuclideanSpace.single i (1 : ℝ))) := by
  ext v
  have hv : v = ∑ i : Fin D, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin D) ℝ).sum_repr v).symm
  conv_lhs => rw [hv, map_sum]
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [ContinuousLinearMap.smulRight_apply]

private lemma aestronglyMeasurable_fderiv_of_aestronglyMeasurable {D : ℕ} {Ω F : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Ω → EuclideanSpace ℝ (Fin D) → F} {θ : EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ η, AEStronglyMeasurable (fun ω ↦ g ω η) P)
    (hg_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (g ω) θ) :
    AEStronglyMeasurable (fun ω ↦ fderiv ℝ (g ω) θ) P := by
  have heval : ∀ i : Fin D,
      AEStronglyMeasurable (fun ω ↦ fderiv ℝ (g ω) θ (EuclideanSpace.single i (1 : ℝ))) P := by
    intro i
    let e : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i (1 : ℝ)
    let seq : ℕ → Ω → F :=
      fun n ω ↦ ((n : ℝ) + 1) • (g ω (θ + ((n : ℝ) + 1)⁻¹ • e) - g ω θ)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq)
      (fun n ↦ ((hg_meas _).sub (hg_meas _)).const_smul _) ?_
    filter_upwards [hg_diff] with ω hω
    have hline : HasDerivAt (fun t : ℝ ↦ θ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
    have hω0 : HasFDerivAt (g ω) (fderiv ℝ (g ω) θ) (θ + (0 : ℝ) • e) := by
      simpa using hω.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ g ω (θ + t • e)) (fderiv ℝ (g ω) θ e) 0 :=
      hω0.comp_hasDerivAt 0 hline
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
    refine (hsl.comp ht).congr' (Eventually.of_forall fun n ↦ ?_)
    simp [seq, one_div]
  have heq : (fun ω ↦ fderiv ℝ (g ω) θ) = fun ω ↦ ∑ i : Fin D,
      ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin D)) F
        (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ (g ω) θ (EuclideanSpace.single i (1 : ℝ))) := by
    funext ω
    conv_lhs => rw [clm_eq_sum_proj_smulRight (fderiv ℝ (g ω) θ)]
    simp [ContinuousLinearMap.smulRightL_apply_apply]
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin D)) F
      (EuclideanSpace.proj (𝕜 := ℝ) i)).continuous.comp_aestronglyMeasurable (heval i)

private lemma aestronglyMeasurable_fderiv_coxPopulationLogRisk {D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ}
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (θ : EuclideanSpace ℝ (Fin D)) :
    AEStronglyMeasurable (fun ω ↦ fderiv ℝ (coxPopulationLogRisk P X Y (Y ω)) θ) P :=
  aestronglyMeasurable_fderiv_of_aestronglyMeasurable
    (fun η ↦ AEMeasurable.aestronglyMeasurable
      ((measurable_coxPopulationLogRisk hX hY hX_bdd η).comp_aemeasurable hY))
    ((ae_coxRiskMeasure_ne_zero hX hY hF).mono fun _ hμ ↦
      ((contDiff_coxPopulationLogRisk hX hY hX_bdd hμ).differentiable (by simp)).differentiableAt)

private lemma aestronglyMeasurable_fderiv_two_coxPopulationLogRisk {D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ}
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (θ : EuclideanSpace ℝ (Fin D)) :
    AEStronglyMeasurable (fun ω ↦ fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ) P :=
  aestronglyMeasurable_fderiv_of_aestronglyMeasurable
    (fun η ↦ aestronglyMeasurable_fderiv_coxPopulationLogRisk hX hY hF hX_bdd η)
    ((ae_coxRiskMeasure_ne_zero hX hY hF).mono fun _ hμ ↦
      (((contDiff_coxPopulationLogRisk hX hY hX_bdd hμ).contDiffAt (x := θ)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma integrable_smul_fderiv_coxPopulationLogRisk {D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) (θ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ Z ω • fderiv ℝ (coxPopulationLogRisk P X Y (Y ω)) θ) P := by
  refine (integrable_const m).mono'
    (hZ.aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_coxPopulationLogRisk hX hY hF hX_bdd θ))
    ?_
  filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (hZ_bdd ω) (norm_fderiv_coxPopulationLogRisk_le hX hY hm hX_bdd hμ θ)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma integrable_smul_fderiv_two_coxPopulationLogRisk {D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) (θ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ Z ω • fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ) P := by
  refine (integrable_const (2 * m ^ 2)).mono'
    (hZ.aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_two_coxPopulationLogRisk hX hY hF hX_bdd θ)) ?_
  filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (hZ_bdd ω) (norm_fderiv_two_coxPopulationLogRisk_le hX hY hm hX_bdd hμ θ)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- First Fréchet derivative of `coxPopulationLoss P X Y Z` under bounded covariates and
continuous survival c.d.f. -/
theorem hasFDerivAt_coxPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) (θ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (coxPopulationLoss P X Y Z)
      ((∫ ω, Z ω • fderiv ℝ (coxPopulationLogRisk P X Y (Y ω)) θ ∂P) -
        innerSL ℝ (∫ ω, Z ω • X ω ∂P)) θ := by
  let F : EuclideanSpace ℝ (Fin D) → Ω → ℝ := fun η ω ↦ coxPopulationLogRisk P X Y (Y ω) η * Z ω
  let F' : EuclideanSpace ℝ (Fin D) → Ω → (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :=
    fun η ω ↦ Z ω • fderiv ℝ (coxPopulationLogRisk P X Y (Y ω)) η
  have hF_meas : ∀ η, AEStronglyMeasurable (F η) P := fun η ↦
    (integrable_coxPopulationLogRisk_mul hX hY hZ hF hm hX_bdd hZ_bdd η).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))), ‖F' η ω‖ ≤ m := by
    filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ η _
    dsimp [F']
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hZ_bdd ω) (norm_fderiv_coxPopulationLogRisk_le hX hY hm hX_bdd hμ η)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_diff : ∀ᵐ ω ∂P, ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))),
      HasFDerivAt (F · ω) (F' η ω) η := by
    filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ η _
    have hd : HasFDerivAt (fun x ↦ coxPopulationLogRisk P X Y (Y ω) x)
        (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω)) η) η :=
      ((contDiff_coxPopulationLogRisk hX hY hX_bdd hμ).differentiable (by simp) η).hasFDerivAt
    exact hd.mul_const (Z ω)
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Eventually.of_forall hF_meas)
    (integrable_coxPopulationLogRisk_mul hX hY hZ hF hm hX_bdd hZ_bdd θ)
    (hZ.aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_coxPopulationLogRisk hX hY hF hX_bdd θ))
    h_bound (integrable_const m) h_diff
  let w : EuclideanSpace ℝ (Fin D) := ∫ ω, Z ω • X ω ∂P
  have hlin : HasFDerivAt (fun η ↦ ⟪η, w⟫_ℝ) (innerSL ℝ w) θ := by
    have heq : (fun η ↦ ⟪η, w⟫_ℝ) = ⇑(innerSL ℝ w) := funext fun η ↦ real_inner_comm w η
    rw [heq]; exact (innerSL ℝ w).hasFDerivAt
  have hloss : coxPopulationLoss P X Y Z = fun η ↦ (∫ ω, F η ω ∂P) - ⟪η, w⟫_ℝ := by
    funext η; rw [coxPopulationLoss_apply]
  rw [hloss]
  exact hint_deriv.sub hlin

/-- Coordinate gradient formula for `coxPopulationLoss P X Y Z`. -/
theorem coordGradient_coxPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) (θ : EuclideanSpace ℝ (Fin D))
    (j : Fin D) :
    TauCeti.coordinateDeriv [j] (coxPopulationLoss P X Y Z) θ =
      (∫ ω, TauCeti.coordinateDeriv [j] (coxPopulationLogRisk P X Y (Y ω)) θ * Z ω ∂P) -
        (∫ ω, Z ω • X ω ∂P) j := by
  have hfd := (hasFDerivAt_coxPopulationLoss hX hY hZ hF hm hX_bdd hZ_bdd θ).fderiv
  have hint_F' := integrable_smul_fderiv_coxPopulationLogRisk hX hY hZ hF hm hX_bdd hZ_bdd θ
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfd]
  simp only [sub_apply, innerSL_apply_apply,
    ContinuousLinearMap.integral_apply hint_F', smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul]
  congr 1
  congr 1 with ω
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, mul_comm]

/-- Second Fréchet derivative of `coxPopulationLoss P X Y Z`. -/
theorem hasFDerivAt_fderiv_coxPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) (θ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fderiv ℝ (coxPopulationLoss P X Y Z))
      (∫ ω, Z ω • fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ ∂P) θ := by
  let F : EuclideanSpace ℝ (Fin D) → Ω → (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :=
    fun η ω ↦ Z ω • fderiv ℝ (coxPopulationLogRisk P X Y (Y ω)) η
  let F' : EuclideanSpace ℝ (Fin D) → Ω →
      (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :=
    fun η ω ↦ Z ω • fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) η
  have hF_meas : ∀ η, AEStronglyMeasurable (F η) P := fun η ↦
    hZ.aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_coxPopulationLogRisk hX hY hF hX_bdd η)
  have h_bound : ∀ᵐ ω ∂P, ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))),
      ‖F' η ω‖ ≤ 2 * m ^ 2 := by
    filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ η _
    dsimp [F']
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hZ_bdd ω) (norm_fderiv_two_coxPopulationLogRisk_le hX hY hm hX_bdd hμ η)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_diff : ∀ᵐ ω ∂P, ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))),
      HasFDerivAt (F · ω) (F' η ω) η := by
    filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ η _
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) η :=
      (((contDiff_coxPopulationLogRisk hX hY hX_bdd hμ).contDiffAt (x := η)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact hd2.hasFDerivAt.const_smul (Z ω)
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Eventually.of_forall hF_meas)
    (integrable_smul_fderiv_coxPopulationLogRisk hX hY hZ hF hm hX_bdd hZ_bdd θ)
    (hZ.aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_two_coxPopulationLogRisk hX hY hF hX_bdd θ))
    h_bound (integrable_const (2 * m ^ 2)) h_diff
  have heq : fderiv ℝ (coxPopulationLoss P X Y Z) =
      fun η ↦ (∫ ω, F η ω ∂P) - innerSL ℝ (∫ ω, Z ω • X ω ∂P) := by
    funext η; exact (hasFDerivAt_coxPopulationLoss hX hY hZ hF hm hX_bdd hZ_bdd η).fderiv
  rw [heq]
  exact hint_deriv.sub_const _

/-- Global $C^2$ regularity of `coxPopulationLoss P X Y Z` under bounded covariates and
continuous survival c.d.f. -/
theorem contDiff_coxPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) :
    ContDiff ℝ 2 (coxPopulationLoss P X Y Z) := by
  have hd1 : Differentiable ℝ (coxPopulationLoss P X Y Z) := fun θ ↦
    (hasFDerivAt_coxPopulationLoss hX hY hZ hF hm hX_bdd hZ_bdd θ).differentiableAt
  have hd2 : Differentiable ℝ (fderiv ℝ (coxPopulationLoss P X Y Z)) := fun θ ↦
    (hasFDerivAt_fderiv_coxPopulationLoss hX hY hZ hF hm hX_bdd hZ_bdd θ).differentiableAt
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ (coxPopulationLoss P X Y Z))) := by
    have heq : fderiv ℝ (fderiv ℝ (coxPopulationLoss P X Y Z)) =
        fun θ ↦ ∫ ω, Z ω • fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ ∂P := by
      funext θ; exact (hasFDerivAt_fderiv_coxPopulationLoss hX hY hZ hF hm hX_bdd hZ_bdd θ).fderiv
    rw [heq, continuous_iff_continuousAt]; intro θ₀
    refine continuousAt_of_dominated (bound := fun _ ↦ 2 * m ^ 2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun η ↦ hZ.aestronglyMeasurable.smul
        (aestronglyMeasurable_fderiv_two_coxPopulationLogRisk hX hY hF hX_bdd η)
    · refine Eventually.of_forall fun η ↦ ?_
      filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hZ_bdd ω) (norm_fderiv_two_coxPopulationLogRisk_le hX hY hm hX_bdd hμ η)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ
      have hcd : ContDiff ℝ 2 (coxPopulationLogRisk P X Y (Y ω)) :=
        (contDiff_coxPopulationLogRisk hX hY hX_bdd hμ).of_le
          (le_top : (2 : WithTop ℕ∞) ≤ ⊤)
      have hc2 : Continuous (fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω)))) :=
        contDiff_zero.mp (contDiff_succ_iff_fderiv.mp (contDiff_succ_iff_fderiv.mp hcd).2.2).2.2
      exact ((continuous_const (y := Z ω)).smul hc2).continuousAt
  exact contDiff_succ_iff_fderiv.mpr ⟨hd1, fun h ↦ by simp at h,
    contDiff_one_iff_fderiv.mpr ⟨hd2, hcont2⟩⟩

/-- Second Fréchet derivative of `coxPopulationLoss P X Y Z` under the expectation sign. -/
theorem fderiv_two_coxPopulationLoss_apply {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) (θ v w : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (fderiv ℝ (coxPopulationLoss P X Y Z)) θ v w =
      ∫ ω, fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ v w * Z ω ∂P := by
  have hint := integrable_smul_fderiv_two_coxPopulationLogRisk hX hY hZ hF hm hX_bdd hZ_bdd θ
  have hint_v : Integrable
      (fun ω ↦ (Z ω • fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ) v) P :=
    (ContinuousLinearMap.apply ℝ _ v).integrable_comp hint
  rw [(hasFDerivAt_fderiv_coxPopulationLoss hX hY hZ hF hm hX_bdd hZ_bdd θ).fderiv,
    ContinuousLinearMap.integral_apply hint v, ContinuousLinearMap.integral_apply hint_v w]
  congr 1 with ω
  simp [smul_eq_mul, mul_comm]

/-- Coordinate Hessian formula $f''(\theta) = \mathbb{E}[h_Y''(\theta) Z]$. -/
theorem coordHessian_coxPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) {m : ℝ} (hm : 0 ≤ m)
    (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bdd : ∀ ω, |Z ω| ≤ 1) (θ : EuclideanSpace ℝ (Fin D))
    (j k : Fin D) :
    coordHessian (coxPopulationLoss P X Y Z) θ j k =
      ∫ ω, TauCeti.coordinateDeriv [j, k] (coxPopulationLogRisk P X Y (Y ω)) θ * Z ω ∂P := by
  have hhess : coordHessian (coxPopulationLoss P X Y Z) θ j k =
      fderiv ℝ (fderiv ℝ (coxPopulationLoss P X Y Z)) θ
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) := by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (coxPopulationLoss P X Y Z)) θ :=
      (hasFDerivAt_fderiv_coxPopulationLoss hX hY hZ hF hm hX_bdd hZ_bdd θ).differentiableAt
    rw [coordHessian_apply, TauCeti.coordinateDeriv_cons,
      (hasFDerivAt_coordinateDeriv_one hd2 k).fderiv]
    rfl
  rw [hhess, fderiv_two_coxPopulationLoss_apply hX hY hZ hF hm hX_bdd hZ_bdd]
  refine integral_congr_ae ?_
  filter_upwards [ae_coxRiskMeasure_ne_zero hX hY hF] with ω hμ
  have hij : fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) =
      TauCeti.coordinateDeriv [j, k] (coxPopulationLogRisk P X Y (Y ω)) θ := by
    have hd2_ω : DifferentiableAt ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ :=
      (((contDiff_coxPopulationLogRisk hX hY hX_bdd hμ).contDiffAt (x := θ)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.coordinateDeriv_cons, (hasFDerivAt_coordinateDeriv_one hd2_ω k).fderiv]
    rfl
  rw [hij]

/-- Helper variant of `posDef_coordHessian_coxPopulationLoss` assuming explicit survival
absolute continuity `∀ y ≥ 0, P.map X ≪ coxRiskMeasure P X Y y`. -/
theorem posDef_coordHessian_coxPopulationLoss_of_ac {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) (hZ_meas : AEMeasurable Z P)
    {m : ℝ} (hm : 0 ≤ m) (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hZ_bin : ∀ ω, Z ω = 0 ∨ Z ω = 1) (hF : Continuous (ProbabilityTheory.cdf (P.map Y)))
    (hZ1 : 0 < P {ω | Z ω = 1})
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X ω⟫_ℝ; P])
    (hsurv_ac : ∀ y ≥ 0, P.map X ≪ coxRiskMeasure P X Y y) (θ : EuclideanSpace ℝ (Fin D)) :
    (coordHessian (coxPopulationLoss P X Y Z) θ).PosDef := by
  have hZ_bdd : ∀ ω, |Z ω| ≤ 1 := fun ω ↦ by
    rcases hZ_bin ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcd := (contDiff_coxPopulationLoss hX_meas hY_meas hZ_meas hF hm hX_bdd hZ_bdd).contDiffAt
    (x := θ)
  refine (posDef_coordHessian_iff hcd).mpr fun a ha ↦ ?_
  rw [fderiv_two_coxPopulationLoss_apply hX_meas hY_meas hZ_meas hF hm hX_bdd hZ_bdd θ a a]
  let g : Ω → ℝ := fun ω ↦
    fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ a a * Z ω
  have hpos_ω : ∀ ω, 0 < fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ a a :=
    fun ω ↦ fderiv_two_coxPopulationLogRisk_pos hX_meas hY_meas hX_bdd
      (hsurv_ac (Y ω) (hY_nn ω)) hX_var θ ha
  have hnn : 0 ≤ᵐ[P] g := ae_of_all _ fun ω ↦ by
    have hZ_nn : 0 ≤ Z ω := by
      rcases hZ_bin ω with h0 | h1
      · simp [h0]
      · simp [h1]
    exact mul_nonneg (hpos_ω ω).le hZ_nn
  have hint_g : Integrable g P := by
    have hsm1 : AEStronglyMeasurable
        (fun ω ↦ fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ a a) P :=
      Continuous.comp_aestronglyMeasurable
        ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) a).continuous)
        (aestronglyMeasurable_fderiv_two_coxPopulationLogRisk hX_meas hY_meas hF hX_bdd θ)
    refine (integrable_const (2 * m ^ 2 * ‖a‖ * ‖a‖)).mono' (hsm1.mul hZ_meas.aestronglyMeasurable)
      ?_
    filter_upwards [ae_coxRiskMeasure_ne_zero hX_meas hY_meas hF] with ω hμ
    rw [Real.norm_eq_abs, abs_mul]
    have hb2 := norm_fderiv_two_coxPopulationLogRisk_le hX_meas hY_meas hm hX_bdd hμ θ
    have hfa : |fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ a a| ≤
        2 * m ^ 2 * ‖a‖ * ‖a‖ := by
      rw [← Real.norm_eq_abs]
      have h1 := ((fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ) a).le_opNorm a
      have h2 := (fderiv ℝ (fderiv ℝ (coxPopulationLogRisk P X Y (Y ω))) θ).le_opNorm a
      exact (h1.trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right hb2
        (norm_nonneg a))) (norm_nonneg a))).trans_eq (by ring)
    exact (mul_le_mul hfa (hZ_bdd ω) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint_g]
  refine hZ1.trans_le (measure_mono fun ω hZω ↦ ?_)
  change Z ω = 1 at hZω
  simp only [Function.mem_support, g, hZω, mul_one]
  exact (hpos_ω ω).ne'

/-- Helper variant of `posDef_coordHessian_coxPopulationLoss` assuming `P.map X`-a.e. conditional
survival positivity `∀ᵐ x ∂(P.map X), 0 < ProbabilityTheory.condDistrib Y X P x (Set.Ici y)`
for every `y ≥ 0`. -/
theorem posDef_coordHessian_coxPopulationLoss_of_ae {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin D))} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hZ_meas : Measurable Z) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hX_mem : ∀ ω, X ω ∈ 𝒳)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hZ_bin : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) (hZ1 : 0 < P {ω | Z ω = 1})
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X ω⟫_ℝ; P])
    (hsurv : ∀ y ≥ 0, ∀ᵐ x ∂(P.map X), 0 < ProbabilityTheory.condDistrib Y X P x (Set.Ici y))
    (θ : EuclideanSpace ℝ (Fin D)) :
    (coordHessian (coxPopulationLoss P X Y Z) θ).PosDef := by
  obtain ⟨C, hC⟩ := h𝒳_bdd.subset_closedBall 0
  have hX_norm : ∀ ω, ‖X ω‖ ≤ max C 0 := fun ω ↦ by
    have hmem : X ω ∈ Metric.closedBall 0 C := hC (hX_mem ω)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left C 0)
  exact posDef_coordHessian_coxPopulationLoss_of_ac hX_meas.aemeasurable hY_meas.aemeasurable
    hZ_meas.aemeasurable (le_max_right C 0) hX_norm hY_nn hZ_bin hF hZ1 hX_var
    (fun y hy ↦ map_absolutelyContinuous_coxRiskMeasure_of_condDistrib_pos hX_meas
      hY_meas.aemeasurable (hsurv y hy)) θ

/-- Positive definiteness of the population Cox Hessian (`lemma:cox-posdef`): under the
conditions of `theorem:cox`, `coordHessian (coxPopulationLoss P X Y Z) θ` is positive definite for
all $\theta \in \mathbb{R}^D$. -/
theorem posDef_coordHessian_coxPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin D))} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hZ_meas : Measurable Z) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hX_mem : ∀ ω, X ω ∈ 𝒳)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hZ_bin : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) (hZ1 : 0 < P {ω | Z ω = 1})
    (hX_var : ∀ a : EuclideanSpace ℝ (Fin D), a ≠ 0 → 0 < Var[fun ω ↦ ⟪a, X ω⟫_ℝ; P])
    (hsurv : ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin D)) ℝ,
      ProbabilityTheory.IsMarkovKernel κ ∧
      P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ ∧
      ∀ y ≥ 0, ∀ x ∈ 𝒳, 0 < κ x (Set.Ici y))
    (θ : EuclideanSpace ℝ (Fin D)) :
    (coordHessian (coxPopulationLoss P X Y Z) θ).PosDef := by
  obtain ⟨κ, hκ_markov, hκ_eq, hκ_surv⟩ := hsurv
  have : ProbabilityTheory.IsMarkovKernel κ := hκ_markov
  exact posDef_coordHessian_coxPopulationLoss_of_ae hX_meas hY_meas hZ_meas h𝒳_bdd hX_mem hY_nn
    hZ_bin hF hZ1 hX_var
    (fun y hy ↦ ae_condDistrib_pos_of_kernel hX_meas hY_meas.aemeasurable hX_mem κ hκ_eq
      (hκ_surv y hy))
    θ

end PopulationLossHessian

end Papers.arxiv_1907_09611
