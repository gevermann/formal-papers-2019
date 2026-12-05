module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Lockhart, Chandanie W.
   Navaratna, "On comparison of estimators for proportional error nonlinear regression models in
   the limit of small measurement error", arXiv:1911.09680v1, https://arxiv.org/abs/1911.09680.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_09680.VarianceComparison
public import Papers.arxiv_1911_09680.SmallSigmaExpansion
public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large-Sample Small-$\sigma$ Asymptotic Normality for ML, QL, WLS, and DWLS

This module formalizes Section 3 (Sections 3.1, 3.2, and 3.3) from Lockhart and
Navaratna (`arXiv:1911.09680v1`).

## Main declarations

* `mlJointAsymptoticNormality`, `mlMarginalThetaAsymptoticNormality`: Section 3.1 and Eq. (5),
  proving joint $(p + 1)$-dimensional asymptotic normality of
  $(\hat{\theta}, \hat{\sigma})$ with inverse Fisher information covariance
  $I(\theta, \sigma)^{-1}$ and marginal $p$-dimensional asymptotic normality of $\hat{\theta}$ with
  covariance $V_{\mathrm{ML}}(\hat{\theta}) = \sigma^2 [\mathbf{J}^T\mathbf{J} +
  2\sigma^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T]^{-1}$.
* `qlScoreVarGeneral_posSemidef`, `qlGeneralSandwichAsymptoticNormality`,
  `qlProportionalAsymptoticNormality`: Section 3.2, proving general heteroscedastic Huber
  sandwich multivariate Gaussian limits for the quasi-likelihood estimator and their simplification
  to $\mathcal{N}(0, \sigma^2 (\mathbf{J}^T\mathbf{J})^{-1})$ under proportional error variance
  $\mathrm{Var}(Y_i) = \sigma^2 f(x_i, \theta)^2$.
* `tendsto_wlsSecondOrderBias_drift`, `tendsto_dwlsSecondOrderBias_drift`,
  `wlsSmallSigmaAsymptoticNormality`, `dwlsSmallSigmaAsymptoticNormality`,
  `wlsSmallSigmaAsymptoticNormality_of_vanishing_weights`,
  `dwlsSmallSigmaAsymptoticNormality_of_vanishing_weights`: Section 3.3, proving that as
  $n \to \infty$ and $\sigma \to 0$ with $\sqrt{n}\sigma \to \delta$,
  $(\mathbf{J}^T\mathbf{J}/n)^{-1} \to \boldsymbol{\Sigma}$,
  $n^{-1}\sum J_i \to \boldsymbol{\Gamma}_1$,
  $n^{-1}\sum w_{1,i} J_i \to \boldsymbol{\Gamma}_2$, and
  $n^{-1}\sum w_{2,i} J_i \to \boldsymbol{\Gamma}_3$, the standardized estimators
  $\sqrt{n}(\hat{\theta} - \theta)/\sigma$ converge in distribution to
  $\mathcal{N}(\delta \boldsymbol{\Sigma}(\boldsymbol{\Gamma}_1 - \boldsymbol{\Gamma}_2 -
  \frac{1}{2}\boldsymbol{\Gamma}_3), \boldsymbol{\Sigma})$ for WLS and
  $\mathcal{N}(\delta \boldsymbol{\Sigma}(-2\boldsymbol{\Gamma}_1 + 2\boldsymbol{\Gamma}_2 -
  \frac{1}{2}\boldsymbol{\Gamma}_3), \boldsymbol{\Sigma})$ for DWLS, simplifying to
  $\mathcal{N}(\delta \boldsymbol{\Sigma}\boldsymbol{\Gamma}_1, \boldsymbol{\Sigma})$ and
  $\mathcal{N}(-2\delta \boldsymbol{\Sigma}\boldsymbol{\Gamma}_1, \boldsymbol{\Sigma})$ when
  $\boldsymbol{\Gamma}_2 = \boldsymbol{\Gamma}_3 = 0$.

## Source correspondence

From Lockhart and Navaratna (`arXiv:1911.09680v1`, `main.tex`):

- Section 3.1 & Eq. (5): `mlJointAsymptoticNormality`,
  `mlMarginalThetaAsymptoticNormality`.
- Section 3.2: `qlScoreVarGeneral_posSemidef`, `qlGeneralSandwichAsymptoticNormality`,
  `qlProportionalAsymptoticNormality`.
- Section 3.3: `tendsto_wlsSecondOrderBias_drift`, `tendsto_dwlsSecondOrderBias_drift`,
  `wlsSmallSigmaAsymptoticNormality`, `dwlsSmallSigmaAsymptoticNormality`,
  `wlsSmallSigmaAsymptoticNormality_of_vanishing_weights`,
  `dwlsSmallSigmaAsymptoticNormality_of_vanishing_weights`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Topology

namespace Papers.arxiv_1911_09680

/-! ### 1. Section 3.1: Joint and Marginal Asymptotic Normality of ML -/

section MaximumLikelihoodAsymptotics

variable {n p : ℕ} {ι Ω' Ω'' : Type*} {Ω : ι → Type*}
  [∀ m, MeasurableSpace (Ω m)] {P : (m : ι) → Measure (Ω m)}
  [∀ m, IsProbabilityMeasure (P m)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']

/-- Coordinate projection extracting the $\theta \in \mathbb{R}^p$ block from a joint
$(\theta, \sigma) \in \mathbb{R}^{p + 1}$ Euclidean vector. -/
noncomputable def projectThetaCoord (w : EuclideanSpace ℝ (Fin p ⊕ Unit)) :
    EuclideanSpace ℝ (Fin p) :=
  toLp 2 fun k ↦ w (Sum.inl k)

/-- **Section 3.1**: Joint $(p + 1)$-dimensional asymptotic normality of the maximum likelihood
estimator $(\hat{\theta}, \hat{\sigma})$ under Bartlett's information identity:
$r_m ((\hat{\theta}_m, \hat{\sigma}_m) - (\theta_0, \sigma_0)) \Rightarrow
\mathcal{N}(0, I(\theta_0, \sigma_0)^{-1})$. -/
theorem mlJointAsymptoticNormality {J : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (hJ : (Jᵀ * J).PosDef)
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Ψ : EuclideanSpace ℝ (Fin p ⊕ Unit) → EuclideanSpace ℝ (Fin p ⊕ Unit)}
    {Ψ_est : (m : ι) → Ω m → EuclideanSpace ℝ (Fin p ⊕ Unit) → EuclideanSpace ℝ (Fin p ⊕ Unit)}
    {est_hat : (m : ι) → Ω m → EuclideanSpace ℝ (Fin p ⊕ Unit)}
    {w₀ : EuclideanSpace ℝ (Fin p ⊕ Unit)}
    (hΨ0 : Ψ w₀ = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (mlFisherInfo J σ₀)) w₀)
    (hest_meas : ∀ m, AEMeasurable (est_hat m) (P m))
    (hest_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖est_hat m ω - w₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖r m • Ψ_est m ω (est_hat m ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real
      {ω | ε * ((r m)⁻¹ + ‖est_hat m ω - w₀‖) ≤
        ‖(Ψ_est m ω (est_hat m ω) - Ψ (est_hat m ω)) - (Ψ_est m ω w₀ - Ψ w₀)‖}) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin p ⊕ Unit)} {W : Ω'' → EuclideanSpace ℝ (Fin p ⊕ Unit)}
    (hCLT : TendstoInDistribution (fun m ω ↦ r m • Ψ_est m ω w₀) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (mlFisherInfo J σ₀)) P')
    (hW : HasLaw W (multivariateGaussian 0 (mlFisherInfo J σ₀)⁻¹) P'') :
    TendstoInDistribution (fun m ω ↦ r m • (est_hat m ω - w₀)) l W P P'' :=
  tendstoInDistribution_information_equality_multivariateGaussian
    (mlFisherInfo_posDef hn hσ₀ hJ) hr hΨ0 hΨ_deriv hest_meas hest_cons hZ_approx hequicont
    hCLT hZ hW

/-- **Section 3.1 & Eq. (5)**: Marginal $p$-dimensional asymptotic
normality of the maximum likelihood parameter estimator $\hat{\theta}$:
$r_m (\hat{\theta}_m - \theta_0) \Rightarrow \mathcal{N}(0, V_{\mathrm{ML}}(\hat{\theta}))$,
where $V_{\mathrm{ML}}(\hat{\theta}) = \sigma_0^2 [\mathbf{J}^T\mathbf{J} +
2\sigma_0^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T]^{-1}$. -/
theorem mlMarginalThetaAsymptoticNormality {J : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (hJ : (Jᵀ * J).PosDef)
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Ψ : EuclideanSpace ℝ (Fin p ⊕ Unit) → EuclideanSpace ℝ (Fin p ⊕ Unit)}
    {Ψ_est : (m : ι) → Ω m → EuclideanSpace ℝ (Fin p ⊕ Unit) → EuclideanSpace ℝ (Fin p ⊕ Unit)}
    {est_hat : (m : ι) → Ω m → EuclideanSpace ℝ (Fin p ⊕ Unit)}
    {w₀ : EuclideanSpace ℝ (Fin p ⊕ Unit)}
    (hΨ0 : Ψ w₀ = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (mlFisherInfo J σ₀)) w₀)
    (hest_meas : ∀ m, AEMeasurable (est_hat m) (P m))
    (hest_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖est_hat m ω - w₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖r m • Ψ_est m ω (est_hat m ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real
      {ω | ε * ((r m)⁻¹ + ‖est_hat m ω - w₀‖) ≤
        ‖(Ψ_est m ω (est_hat m ω) - Ψ (est_hat m ω)) - (Ψ_est m ω w₀ - Ψ w₀)‖}) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin p ⊕ Unit)} {W : Ω'' → EuclideanSpace ℝ (Fin p ⊕ Unit)}
    (hCLT : TendstoInDistribution (fun m ω ↦ r m • Ψ_est m ω w₀) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (mlFisherInfo J σ₀)) P')
    (hW : HasLaw W (multivariateGaussian 0 (mlFisherInfo J σ₀)⁻¹) P'') :
    TendstoInDistribution
      (fun m ω ↦ r m • (projectThetaCoord (est_hat m ω) - projectThetaCoord w₀))
      l (projectThetaCoord ∘ W) P P'' ∧
    HasLaw (projectThetaCoord ∘ W) (multivariateGaussian 0 (mlAsymptoticCov J σ₀)) P'' := by
  have hjoint := mlJointAsymptoticNormality hn hσ₀ hJ hr hΨ0 hΨ_deriv hest_meas hest_cons
    hZ_approx hequicont hCLT hZ hW
  have hproj_cont : Continuous (projectThetaCoord (p := p)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k ↦ (continuous_apply (Sum.inl k)).comp (PiLp.continuous_ofLp 2 _))
  have hcomp :
      (fun m ω ↦ projectThetaCoord (r m • (est_hat m ω - w₀))) =
        fun m ω ↦ r m • (projectThetaCoord (est_hat m ω) - projectThetaCoord w₀) := by
    ext m ω k
    simp [projectThetaCoord]
  have hdist :
      TendstoInDistribution
        (fun m ω ↦ r m • (projectThetaCoord (est_hat m ω) - projectThetaCoord w₀))
        l (projectThetaCoord ∘ W) P P'' := by
    rw [← hcomp]
    exact hjoint.continuous_comp (g := projectThetaCoord) hproj_cont
  have hI_psd : (mlFisherInfo J σ₀)⁻¹.PosSemidef :=
    (mlFisherInfo_posDef hn hσ₀ hJ).inv.posSemidef
  have hlaw_map :
      P''.map (projectThetaCoord ∘ W) = multivariateGaussian 0 (mlAsymptoticCov J σ₀) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hproj_cont.aemeasurable hW.aemeasurable,
      hW.map_eq]
    have hsub := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p ⊕ Unit)) hI_psd (Sum.inl : Fin p → Fin p ⊕ Unit)
    have hzero : (toLp 2 fun k : Fin p ↦ (0 : EuclideanSpace ℝ (Fin p ⊕ Unit)) (Sum.inl k)) =
        (0 : EuclideanSpace ℝ (Fin p)) := by
      ext k; simp
    have hblock :
        (mlFisherInfo J σ₀)⁻¹.submatrix Sum.inl Sum.inl = mlAsymptoticCov J σ₀ :=
      mlFisherInfo_inv_toBlocks₁₁_eq_mlAsymptoticCov hn hσ₀ hJ
    rw [hzero, hblock] at hsub
    exact hsub
  exact ⟨hdist, ⟨hproj_cont.aemeasurable.comp_aemeasurable hW.aemeasurable, hlaw_map⟩⟩

end MaximumLikelihoodAsymptotics

/-! ### 2. Section 3.2: Asymptotic Normality of the Quasi-Likelihood Estimator -/

section QuasiLikelihoodAsymptotics

variable {n p : ℕ} {ι Ω' Ω'' : Type*} {Ω : ι → Type*}
  [∀ m, MeasurableSpace (Ω m)] {P : (m : ι) → Measure (Ω m)}
  [∀ m, IsProbabilityMeasure (P m)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']

/-- Whenever the response variances $\mathrm{Var}(Y_i) \ge 0$, the quasi-likelihood score
variance matrix $\mathrm{Var}(H_n(\theta)) = \sum_{i=1}^n \frac{\mathrm{Var}(Y_i)}{f_i^2}
J_i J_i^T$ is symmetric positive semidefinite. -/
theorem qlScoreVarGeneral_posSemidef (J : Matrix (Fin n) (Fin p) ℝ) (fVal varY : Fin n → ℝ)
    (hvar : ∀ i : Fin n, 0 ≤ varY i) :
    (qlScoreVarGeneral J fVal varY).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext j k
    simp [qlScoreVarGeneral_def, Matrix.sum_apply, Matrix.vecMulVec, mul_comm]
  · rw [qlScoreVarGeneral_def]
    simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul, star_trivial,
      Finset.mul_sum, Finset.sum_mul]
    have hswap :
        ∑ i : Fin n, ∑ j : Fin p, ∑ k : Fin p,
            u j * ((varY i / fVal i ^ 2) * (J i j * J i k) * u k) =
          ∑ j : Fin p, ∑ k : Fin p, ∑ i : Fin n,
            u j * ((varY i / fVal i ^ 2) * (J i j * J i k) * u k) := by
      calc (∑ i : Fin n, ∑ j : Fin p, ∑ k : Fin p,
              u j * ((varY i / fVal i ^ 2) * (J i j * J i k) * u k))
          = ∑ j : Fin p, ∑ i : Fin n, ∑ k : Fin p,
              u j * ((varY i / fVal i ^ 2) * (J i j * J i k) * u k) := Finset.sum_comm
        _ = ∑ j : Fin p, ∑ k : Fin p, ∑ i : Fin n,
              u j * ((varY i / fVal i ^ 2) * (J i j * J i k) * u k) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    rw [← hswap]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hsq :
        ∑ j : Fin p, ∑ k : Fin p,
            u j * ((varY i / fVal i ^ 2) * (J i j * J i k) * u k) =
          (varY i / fVal i ^ 2) * (∑ j : Fin p, u j * J i j) ^ 2 := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsq]
    have hcoeff : 0 ≤ varY i / fVal i ^ 2 := div_nonneg (hvar i) (sq_nonneg _)
    exact mul_nonneg hcoeff (sq_nonneg _)

/-- **Section 3.2 (General heteroscedastic QL sandwich normality)**:
When $E[Y_i] = f(x_i, \theta_0)$ and $0 \le \mathrm{Var}(Y_i) < \infty$, the quasi-likelihood
estimator satisfies
$r_m (\hat{\theta}_m - \theta_0) \Rightarrow \mathcal{N}\!\left(0,\, (\mathbf{J}^T\mathbf{J})^{-1}
\left[\sum_{i=1}^n \frac{\mathrm{Var}(Y_i)}{f_i^2} J_i J_i^T\right]
(\mathbf{J}^T\mathbf{J})^{-1}\right)$. -/
theorem qlGeneralSandwichAsymptoticNormality {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : (Jᵀ * J).PosDef) {fVal varY : Fin n → ℝ} (hvar : ∀ i : Fin n, 0 ≤ varY i)
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Ψ_est : (m : ι) → Ω m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {θ_hat : (m : ι) → Ω m → EuclideanSpace ℝ (Fin p)}
    {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hΨ0 : Ψ θ₀ = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jᵀ * J)) θ₀)
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θ_hat m ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖r m • Ψ_est m ω (θ_hat m ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real
      {ω | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} {W : Ω'' → EuclideanSpace ℝ (Fin p)}
    (hCLT : TendstoInDistribution (fun m ω ↦ r m • Ψ_est m ω θ₀) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (qlScoreVarGeneral J fVal varY)) P')
    (hW : HasLaw W (multivariateGaussian 0 (qlHuberSandwichCovGeneral J fVal varY)) P'') :
    TendstoInDistribution (fun m ω ↦ r m • (θ_hat m ω - θ₀)) l W P P'' := by
  have hS_psd := qlScoreVarGeneral_posSemidef J fVal varY hvar
  have hV_unit : IsUnit (Jᵀ * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ.isUnit
  have hJ_symm : (Jᵀ * J).IsSymm := by
    ext j k
    simpa [star_trivial] using hJ.isHermitian.apply j k
  have hsymm : ((Jᵀ * J)⁻¹).transpose = (Jᵀ * J)⁻¹ := (Matrix.IsSymm.inv hJ_symm).eq
  have hcov :
      (Jᵀ * J)⁻¹ * qlScoreVarGeneral J fVal varY * (Jᵀ * J)⁻¹.transpose =
        qlHuberSandwichCovGeneral J fVal varY := by
    rw [qlHuberSandwichCovGeneral_def, hsymm]
  exact tendstoInDistribution_huber_sandwich_multivariateGaussian
    hV_unit hS_psd hr hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT hZ (hcov ▸ hW)

/-- **Section 3.2 (Proportional-error QL asymptotic normality)**:
Under the proportional-error variance model $\mathrm{Var}(Y_i) = \sigma_0^2 f(x_i, \theta_0)^2$,
the quasi-likelihood sandwich covariance simplifies to $\sigma_0^2 (\mathbf{J}^T\mathbf{J})^{-1}$,
yielding $r_m (\hat{\theta}_m - \theta_0) \Rightarrow
\mathcal{N}(0, \sigma_0^2 (\mathbf{J}^T\mathbf{J})^{-1})$. -/
theorem qlProportionalAsymptoticNormality {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : (Jᵀ * J).PosDef) {fVal varY : Fin n → ℝ} (hf : ∀ i : Fin n, fVal i ≠ 0)
    {σ₀ : ℝ} (hvar : ∀ i : Fin n, varY i = σ₀ ^ 2 * fVal i ^ 2)
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Ψ_est : (m : ι) → Ω m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {θ_hat : (m : ι) → Ω m → EuclideanSpace ℝ (Fin p)}
    {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hΨ0 : Ψ θ₀ = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jᵀ * J)) θ₀)
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θ_hat m ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖r m • Ψ_est m ω (θ_hat m ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real
      {ω | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} {W : Ω'' → EuclideanSpace ℝ (Fin p)}
    (hCLT : TendstoInDistribution (fun m ω ↦ r m • Ψ_est m ω θ₀) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (qlScoreVarGeneral J fVal varY)) P')
    (hW : HasLaw W (multivariateGaussian 0 (qlAsymptoticCov J σ₀)) P'') :
    TendstoInDistribution (fun m ω ↦ r m • (θ_hat m ω - θ₀)) l W P P'' := by
  have hvar_nonneg : ∀ i : Fin n, 0 ≤ varY i := fun i ↦ by
    rw [hvar i]; positivity
  have hcov : qlHuberSandwichCovGeneral J fVal varY = qlAsymptoticCov J σ₀ :=
    qlHuberSandwichCovGeneral_eq_qlAsymptoticCov hJ.isUnit hf σ₀ hvar
  exact qlGeneralSandwichAsymptoticNormality hJ hvar_nonneg hr hΨ0 hΨ_deriv hθ_meas hθ_cons
    hZ_approx hequicont hCLT hZ (hcov ▸ hW)

end QuasiLikelihoodAsymptotics

/-! ### 3. Section 3.3: Large-Sample Small-$\sigma$ Asymptotic Normality of WLS and DWLS -/

section SmallSigmaWlsDwlsAsymptotics

variable {p : ℕ} {Ω' : Type*} {Ω : ℕ → Type*}
  [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
  [∀ m, IsProbabilityMeasure (P m)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

private lemma inv_smul_matrix_eq {m : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin m) (Fin m) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv M hM]
  · have hdet : (c • M).det = 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact mul_eq_zero_of_right _ (by contrapose! hM; exact IsUnit.mk0 _ hM)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet]; simp),
      Matrix.nonsing_inv_apply_not_isUnit _ hM, smul_zero]

private lemma inv_gram_mulVec_sum_eq_scaled {n p : ℕ} (hn : 0 < n)
    (J : Matrix (Fin n) (Fin p) ℝ) (v : Fin n → Fin p → ℝ) :
    (Jᵀ * J)⁻¹ *ᵥ (∑ i : Fin n, v i) =
      ((n : ℝ)⁻¹ • (Jᵀ * J))⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ i : Fin n, v i) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [inv_smul_matrix_eq (inv_ne_zero hn_ne), inv_inv, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, mul_inv_cancel₀ hn_ne, one_smul]

private lemma tendsto_mulVec {p : ℕ} {M : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {v : ℕ → Fin p → ℝ} {S₀ : Matrix (Fin p) (Fin p) ℝ} {w₀ : Fin p → ℝ}
    (hM : Tendsto M atTop (𝓝 S₀)) (hv : Tendsto v atTop (𝓝 w₀)) :
    Tendsto (fun m ↦ M m *ᵥ v m) atTop (𝓝 (S₀ *ᵥ w₀)) := by
  rw [tendsto_pi_nhds] at hv ⊢
  intro j
  have hMj (k : Fin p) : Tendsto (fun m ↦ M m j k) atTop (𝓝 (S₀ j k)) :=
    ((continuous_apply k).continuousAt.comp
      (continuous_apply (A := fun _ : Fin p ↦ Fin p → ℝ) j).continuousAt).tendsto.comp hM
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  suffices ∀ s : Finset (Fin p),
      Tendsto (fun m ↦ ∑ k ∈ s, M m j k * v m k) atTop (𝓝 (∑ k ∈ s, S₀ j k * w₀ k)) from
    this Finset.univ
  intro s
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  simp only [Finset.sum_insert ha]
  exact ((hMj a).mul (hv a)).add ih

/-- **Section 3.3 deterministic bias limit for WLS**:
Under $\sqrt{n_m}\sigma_m \to \delta$, $(\mathbf{J}_m^T\mathbf{J}_m / n_m)^{-1} \to \Sigma$,
$n_m^{-1}\sum_i J_{m,i} \to \Gamma_1$, $n_m^{-1}\sum_i w_{1,m,i} J_{m,i} \to \Gamma_2$, and
$n_m^{-1}\sum_i w_{2,m,i} J_{m,i} \to \Gamma_3$, the scaled second-order WLS bias drift
$(\sqrt{n_m}\sigma_m)\, E[C_{2,m}^{\mathrm{WLS}}]$ converges to
$\delta \Sigma (\Gamma_1 - \Gamma_2 - \frac{1}{2}\Gamma_3)$. -/
theorem tendsto_wlsSecondOrderBias_drift {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    {σ : ℕ → ℝ} {J : (m : ℕ) → Matrix (Fin (n m)) (Fin p) ℝ}
    {K : (m : ℕ) → Fin (n m) → Matrix (Fin p) (Fin p) ℝ}
    {δ : ℝ} {S₀ : Matrix (Fin p) (Fin p) ℝ} {Γ₁ Γ₂ Γ₃ : Fin p → ℝ}
    (hδ : Tendsto (fun m ↦ Real.sqrt (n m) * σ m) atTop (𝓝 δ))
    (hS : Tendsto (fun m ↦ ((n m : ℝ)⁻¹ • ((J m)ᵀ * J m))⁻¹) atTop (𝓝 S₀))
    (hΓ₁ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), J m i) atTop (𝓝 Γ₁))
    (hΓ₂ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), leverageWeight (J m) i • J m i)
      atTop (𝓝 Γ₂))
    (hΓ₃ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)
      atTop (𝓝 Γ₃)) :
    Tendsto (fun m ↦
      (Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
        ((∑ i : Fin (n m), J m i) -
          (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
          (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)))
      atTop (𝓝 (δ • (S₀ *ᵥ (Γ₁ - Γ₂ - (1 / 2 : ℝ) • Γ₃)))) := by
  have hcomb :
      Tendsto (fun m ↦
        (n m : ℝ)⁻¹ • ((∑ i : Fin (n m), J m i) -
          (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
          (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))
        atTop (𝓝 (Γ₁ - Γ₂ - (1 / 2 : ℝ) • Γ₃)) := by
    have h1 := (hΓ₁.sub hΓ₂).sub (hΓ₃.const_smul (1 / 2 : ℝ))
    refine h1.congr fun m ↦ ?_
    simp only [smul_sub, smul_comm (n m : ℝ)⁻¹ (1 / 2 : ℝ)]
  have hrew :
      (fun m ↦
        (Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
          ((∑ i : Fin (n m), J m i) -
            (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
            (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))) =
      fun m ↦
        (Real.sqrt (n m) * σ m) •
          (((n m : ℝ)⁻¹ • ((J m)ᵀ * J m))⁻¹ *ᵥ
            ((n m : ℝ)⁻¹ • ((∑ i : Fin (n m), J m i) -
              (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
              (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))) := by
    refine funext fun m ↦ ?_
    have hn_ne : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn m).ne'
    rw [inv_smul_matrix_eq (inv_ne_zero hn_ne), inv_inv, Matrix.smul_mulVec, Matrix.mulVec_smul,
      ← smul_assoc, ← smul_assoc]
    congr 1
    simp only [smul_eq_mul]
    field_simp [hn_ne]
  rw [hrew]
  exact hδ.smul (tendsto_mulVec hS hcomb)

/-- **Section 3.3 deterministic bias limit for DWLS**:
Under $\sqrt{n_m}\sigma_m \to \delta$, $(\mathbf{J}_m^T\mathbf{J}_m / n_m)^{-1} \to \Sigma$,
$n_m^{-1}\sum_i J_{m,i} \to \Gamma_1$, $n_m^{-1}\sum_i w_{1,m,i} J_{m,i} \to \Gamma_2$, and
$n_m^{-1}\sum_i w_{2,m,i} J_{m,i} \to \Gamma_3$, the scaled second-order DWLS bias drift
$(\sqrt{n_m}\sigma_m)\, E[C_{2,m}^{\mathrm{DWLS}}]$ converges to
$\delta \Sigma (-2\Gamma_1 + 2\Gamma_2 - \frac{1}{2}\Gamma_3)$. -/
theorem tendsto_dwlsSecondOrderBias_drift {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    {σ : ℕ → ℝ} {J : (m : ℕ) → Matrix (Fin (n m)) (Fin p) ℝ}
    {K : (m : ℕ) → Fin (n m) → Matrix (Fin p) (Fin p) ℝ}
    {δ : ℝ} {S₀ : Matrix (Fin p) (Fin p) ℝ} {Γ₁ Γ₂ Γ₃ : Fin p → ℝ}
    (hδ : Tendsto (fun m ↦ Real.sqrt (n m) * σ m) atTop (𝓝 δ))
    (hS : Tendsto (fun m ↦ ((n m : ℝ)⁻¹ • ((J m)ᵀ * J m))⁻¹) atTop (𝓝 S₀))
    (hΓ₁ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), J m i) atTop (𝓝 Γ₁))
    (hΓ₂ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), leverageWeight (J m) i • J m i)
      atTop (𝓝 Γ₂))
    (hΓ₃ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)
      atTop (𝓝 Γ₃)) :
    Tendsto (fun m ↦
      (Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
        ((-2 : ℝ) • (∑ i : Fin (n m), J m i) +
          (2 : ℝ) • (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
          (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)))
      atTop (𝓝 (δ • (S₀ *ᵥ ((-2 : ℝ) • Γ₁ + (2 : ℝ) • Γ₂ - (1 / 2 : ℝ) • Γ₃)))) := by
  have hcomb :
      Tendsto (fun m ↦
        (n m : ℝ)⁻¹ • ((-2 : ℝ) • (∑ i : Fin (n m), J m i) +
          (2 : ℝ) • (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
          (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))
        atTop (𝓝 ((-2 : ℝ) • Γ₁ + (2 : ℝ) • Γ₂ - (1 / 2 : ℝ) • Γ₃)) := by
    have h1 := ((hΓ₁.const_smul (-2 : ℝ)).add (hΓ₂.const_smul (2 : ℝ))).sub
      (hΓ₃.const_smul (1 / 2 : ℝ))
    refine h1.congr fun m ↦ ?_
    simp only [smul_add, smul_sub, smul_comm (n m : ℝ)⁻¹]
  have hrew :
      (fun m ↦
        (Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
          ((-2 : ℝ) • (∑ i : Fin (n m), J m i) +
            (2 : ℝ) • (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
            (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))) =
      fun m ↦
        (Real.sqrt (n m) * σ m) •
          (((n m : ℝ)⁻¹ • ((J m)ᵀ * J m))⁻¹ *ᵥ
            ((n m : ℝ)⁻¹ • ((-2 : ℝ) • (∑ i : Fin (n m), J m i) +
              (2 : ℝ) • (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
              (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))) := by
    refine funext fun m ↦ ?_
    have hn_ne : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn m).ne'
    rw [inv_smul_matrix_eq (inv_ne_zero hn_ne), inv_inv, Matrix.smul_mulVec, Matrix.mulVec_smul,
      ← smul_assoc, ← smul_assoc]
    congr 1
    simp only [smul_eq_mul]
    field_simp [hn_ne]
  rw [hrew]
  exact hδ.smul (tendsto_mulVec hS hcomb)

/-- **Section 3.3 (Small-$\sigma$ large-sample asymptotic normality of WLS)**:
In the regime $n \to \infty$ and $\sigma \to 0$ with $\sqrt{n}\sigma \to \delta$,
$(\mathbf{J}^T\mathbf{J}/n)^{-1} \to \Sigma$, $n^{-1}\sum J_i \to \Gamma_1$,
$n^{-1}\sum w_{1,i} J_i \to \Gamma_2$, and $n^{-1}\sum w_{2,i} J_i \to \Gamma_3$, the
standardized weighted least squares estimator satisfies
$$\frac{\sqrt{n}(\hat{\theta}_{\mathrm{WLS}} - \theta_0)}{\sigma} \Rightarrow
\mathcal{N}\!\left(\delta \Sigma \left(\Gamma_1 - \Gamma_2 - \frac{1}{2}\Gamma_3\right),\,
\Sigma\right).$$ -/
theorem wlsSmallSigmaAsymptoticNormality {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    {σ : ℕ → ℝ} {J : (m : ℕ) → Matrix (Fin (n m)) (Fin p) ℝ}
    {K : (m : ℕ) → Fin (n m) → Matrix (Fin p) (Fin p) ℝ}
    {ε : (m : ℕ) → Fin (n m) → Ω m → ℝ}
    {θ_hat : (m : ℕ) → Ω m → Fin p → ℝ} {θ₀ : Fin p → ℝ}
    {δ : ℝ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS_psd : S₀.PosSemidef)
    {Γ₁ Γ₂ Γ₃ : Fin p → ℝ}
    (hδ : Tendsto (fun m ↦ Real.sqrt (n m) * σ m) atTop (𝓝 δ))
    (hS : Tendsto (fun m ↦ ((n m : ℝ)⁻¹ • ((J m)ᵀ * J m))⁻¹) atTop (𝓝 S₀))
    (hΓ₁ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), J m i) atTop (𝓝 Γ₁))
    (hΓ₂ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), leverageWeight (J m) i • J m i)
      atTop (𝓝 Γ₂))
    (hΓ₃ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)
      atTop (𝓝 Γ₃))
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hCLT_C1 : TendstoInDistribution
      (fun m ω ↦ toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S₀) P')
    (hhat_meas : ∀ m,
      AEMeasurable (fun ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀))) (P m))
    (hrem_op : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ (P m).real
      {ω | r ≤ dist
        (toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
        (toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) +
          toLp 2 ((Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
            ((∑ i : Fin (n m), J m i) -
              (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
              (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))))})
      atTop (𝓝 0)) :
    let μ : EuclideanSpace ℝ (Fin p) := toLp 2 (δ • (S₀ *ᵥ (Γ₁ - Γ₂ - (1 / 2 : ℝ) • Γ₃)))
    TendstoInDistribution
      (fun m ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
      atTop (fun ω' ↦ Z ω' + μ) P P' ∧
    HasLaw (fun ω' ↦ Z ω' + μ) (multivariateGaussian μ S₀) P' := by
  dsimp only
  let b : ℕ → EuclideanSpace ℝ (Fin p) := fun m ↦
    toLp 2 ((Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
      ((∑ i : Fin (n m), J m i) -
        (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
        (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)))
  let μ : EuclideanSpace ℝ (Fin p) := toLp 2 (δ • (S₀ *ᵥ (Γ₁ - Γ₂ - (1 / 2 : ℝ) • Γ₃)))
  have hb_tend : Tendsto b atTop (𝓝 μ) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp
      (tendsto_wlsSecondOrderBias_drift hn hδ hS hΓ₁ hΓ₂ hΓ₃)
  have hshift :
      TendstoInDistribution
        (fun m ω ↦ toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) + b m)
        atTop (fun ω' ↦ Z ω' + μ) P P' := by
    have hZμ := hCLT_C1.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin p) ↦ z + μ)
      (continuous_id.add continuous_const)
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hZμ
      (fun m ↦ (hCLT_C1.forall_aemeasurable m).add aemeasurable_const) fun r hr ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hb_tend) r hr] with m hm
    have hemp :
        {ω | r ≤ dist
          (toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) + b m)
          (toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) + μ)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        dist_add_left]
      exact hm
    simp only [Function.comp_apply]
    rw [hemp, measureReal_empty]
  have hmain :
      TendstoInDistribution
        (fun m ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
        atTop (fun ω' ↦ Z ω' + μ) P P' :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hshift hhat_meas hrem_op
  have hlaw_shift : HasLaw (fun ω' ↦ Z ω' + μ) (multivariateGaussian μ S₀) P' := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin p) ↦ μ + (1 : ℝ) • z) := by fun_prop
    have heq : (fun ω' ↦ Z ω' + μ) = (fun z ↦ μ + (1 : ℝ) • z) ∘ Z := by
      ext ω' k; simp [add_comm]
    rw [heq]
    refine ⟨hcont.aemeasurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hcont.aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS_psd μ 1]
    simp
  exact ⟨hmain, hlaw_shift⟩

/-- **Section 3.3 (Small-$\sigma$ large-sample asymptotic normality of DWLS)**:
In the regime $n \to \infty$ and $\sigma \to 0$ with $\sqrt{n}\sigma \to \delta$,
$(\mathbf{J}^T\mathbf{J}/n)^{-1} \to \Sigma$, $n^{-1}\sum J_i \to \Gamma_1$,
$n^{-1}\sum w_{1,i} J_i \to \Gamma_2$, and $n^{-1}\sum w_{2,i} J_i \to \Gamma_3$, the
standardized data-weighted least squares estimator satisfies
$$\frac{\sqrt{n}(\hat{\theta}_{\mathrm{DWLS}} - \theta_0)}{\sigma} \Rightarrow
\mathcal{N}\!\left(\delta \Sigma \left(-2\Gamma_1 + 2\Gamma_2 - \frac{1}{2}\Gamma_3\right),\,
\Sigma\right).$$ -/
theorem dwlsSmallSigmaAsymptoticNormality {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    {σ : ℕ → ℝ} {J : (m : ℕ) → Matrix (Fin (n m)) (Fin p) ℝ}
    {K : (m : ℕ) → Fin (n m) → Matrix (Fin p) (Fin p) ℝ}
    {ε : (m : ℕ) → Fin (n m) → Ω m → ℝ}
    {θ_hat : (m : ℕ) → Ω m → Fin p → ℝ} {θ₀ : Fin p → ℝ}
    {δ : ℝ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS_psd : S₀.PosSemidef)
    {Γ₁ Γ₂ Γ₃ : Fin p → ℝ}
    (hδ : Tendsto (fun m ↦ Real.sqrt (n m) * σ m) atTop (𝓝 δ))
    (hS : Tendsto (fun m ↦ ((n m : ℝ)⁻¹ • ((J m)ᵀ * J m))⁻¹) atTop (𝓝 S₀))
    (hΓ₁ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), J m i) atTop (𝓝 Γ₁))
    (hΓ₂ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), leverageWeight (J m) i • J m i)
      atTop (𝓝 Γ₂))
    (hΓ₃ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)
      atTop (𝓝 Γ₃))
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hCLT_C1 : TendstoInDistribution
      (fun m ω ↦ toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S₀) P')
    (hhat_meas : ∀ m,
      AEMeasurable (fun ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀))) (P m))
    (hrem_op : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ (P m).real
      {ω | r ≤ dist
        (toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
        (toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) +
          toLp 2 ((Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
            ((-2 : ℝ) • (∑ i : Fin (n m), J m i) +
              (2 : ℝ) • (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
              (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))))})
      atTop (𝓝 0)) :
    let μ : EuclideanSpace ℝ (Fin p) :=
      toLp 2 (δ • (S₀ *ᵥ ((-2 : ℝ) • Γ₁ + (2 : ℝ) • Γ₂ - (1 / 2 : ℝ) • Γ₃)))
    TendstoInDistribution
      (fun m ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
      atTop (fun ω' ↦ Z ω' + μ) P P' ∧
    HasLaw (fun ω' ↦ Z ω' + μ) (multivariateGaussian μ S₀) P' := by
  dsimp only
  let b : ℕ → EuclideanSpace ℝ (Fin p) := fun m ↦
    toLp 2 ((Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
      ((-2 : ℝ) • (∑ i : Fin (n m), J m i) +
        (2 : ℝ) • (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
        (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)))
  let μ : EuclideanSpace ℝ (Fin p) :=
    toLp 2 (δ • (S₀ *ᵥ ((-2 : ℝ) • Γ₁ + (2 : ℝ) • Γ₂ - (1 / 2 : ℝ) • Γ₃)))
  have hb_tend : Tendsto b atTop (𝓝 μ) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp
      (tendsto_dwlsSecondOrderBias_drift hn hδ hS hΓ₁ hΓ₂ hΓ₃)
  have hshift :
      TendstoInDistribution
        (fun m ω ↦ toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) + b m)
        atTop (fun ω' ↦ Z ω' + μ) P P' := by
    have hZμ := hCLT_C1.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin p) ↦ z + μ)
      (continuous_id.add continuous_const)
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hZμ
      (fun m ↦ (hCLT_C1.forall_aemeasurable m).add aemeasurable_const) fun r hr ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hb_tend) r hr] with m hm
    have hemp :
        {ω | r ≤ dist
          (toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) + b m)
          (toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) + μ)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        dist_add_left]
      exact hm
    simp only [Function.comp_apply]
    rw [hemp, measureReal_empty]
  have hmain :
      TendstoInDistribution
        (fun m ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
        atTop (fun ω' ↦ Z ω' + μ) P P' :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hshift hhat_meas hrem_op
  have hlaw_shift : HasLaw (fun ω' ↦ Z ω' + μ) (multivariateGaussian μ S₀) P' := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin p) ↦ μ + (1 : ℝ) • z) := by fun_prop
    have heq : (fun ω' ↦ Z ω' + μ) = (fun z ↦ μ + (1 : ℝ) • z) ∘ Z := by
      ext ω' k; simp [add_comm]
    rw [heq]
    refine ⟨hcont.aemeasurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hcont.aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS_psd μ 1]
    simp
  exact ⟨hmain, hlaw_shift⟩

/-- **Section 3.3 (Simplified WLS limit when $\Gamma_2 = \Gamma_3 = 0$)**:
When the leverage-weighted and curvature-weighted log-gradient averages vanish ($\Gamma_2 = 0$ and
$\Gamma_3 = 0$), the WLS asymptotic distribution simplifies to
$\frac{\sqrt{n}(\hat{\theta}_{\mathrm{WLS}} - \theta_0)}{\sigma} \Rightarrow
\mathcal{N}(\delta \Sigma \Gamma_1, \Sigma)$. -/
theorem wlsSmallSigmaAsymptoticNormality_of_vanishing_weights {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    {σ : ℕ → ℝ} {J : (m : ℕ) → Matrix (Fin (n m)) (Fin p) ℝ}
    {K : (m : ℕ) → Fin (n m) → Matrix (Fin p) (Fin p) ℝ}
    {ε : (m : ℕ) → Fin (n m) → Ω m → ℝ}
    {θ_hat : (m : ℕ) → Ω m → Fin p → ℝ} {θ₀ : Fin p → ℝ}
    {δ : ℝ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS_psd : S₀.PosSemidef) {Γ₁ : Fin p → ℝ}
    (hδ : Tendsto (fun m ↦ Real.sqrt (n m) * σ m) atTop (𝓝 δ))
    (hS : Tendsto (fun m ↦ ((n m : ℝ)⁻¹ • ((J m)ᵀ * J m))⁻¹) atTop (𝓝 S₀))
    (hΓ₁ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), J m i) atTop (𝓝 Γ₁))
    (hΓ₂ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), leverageWeight (J m) i • J m i)
      atTop (𝓝 0))
    (hΓ₃ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)
      atTop (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hCLT_C1 : TendstoInDistribution
      (fun m ω ↦ toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S₀) P')
    (hhat_meas : ∀ m,
      AEMeasurable (fun ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀))) (P m))
    (hrem_op : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ (P m).real
      {ω | r ≤ dist
        (toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
        (toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) +
          toLp 2 ((Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
            ((∑ i : Fin (n m), J m i) -
              (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
              (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))))})
      atTop (𝓝 0)) :
    let μ : EuclideanSpace ℝ (Fin p) := toLp 2 (δ • (S₀ *ᵥ Γ₁))
    TendstoInDistribution
      (fun m ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
      atTop (fun ω' ↦ Z ω' + μ) P P' ∧
    HasLaw (fun ω' ↦ Z ω' + μ) (multivariateGaussian μ S₀) P' := by
  have hmain := wlsSmallSigmaAsymptoticNormality hn hS_psd hδ hS hΓ₁ hΓ₂ hΓ₃ hCLT_C1 hZ
    hhat_meas hrem_op
  simpa only [sub_zero, smul_zero] using hmain

/-- **Section 3.3 (Simplified DWLS limit when $\Gamma_2 = \Gamma_3 = 0$)**:
When the leverage-weighted and curvature-weighted log-gradient averages vanish ($\Gamma_2 = 0$ and
$\Gamma_3 = 0$), the DWLS asymptotic distribution simplifies to
$\frac{\sqrt{n}(\hat{\theta}_{\mathrm{DWLS}} - \theta_0)}{\sigma} \Rightarrow
\mathcal{N}(-2\delta \Sigma \Gamma_1, \Sigma)$. -/
theorem dwlsSmallSigmaAsymptoticNormality_of_vanishing_weights {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    {σ : ℕ → ℝ} {J : (m : ℕ) → Matrix (Fin (n m)) (Fin p) ℝ}
    {K : (m : ℕ) → Fin (n m) → Matrix (Fin p) (Fin p) ℝ}
    {ε : (m : ℕ) → Fin (n m) → Ω m → ℝ}
    {θ_hat : (m : ℕ) → Ω m → Fin p → ℝ} {θ₀ : Fin p → ℝ}
    {δ : ℝ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS_psd : S₀.PosSemidef) {Γ₁ : Fin p → ℝ}
    (hδ : Tendsto (fun m ↦ Real.sqrt (n m) * σ m) atTop (𝓝 δ))
    (hS : Tendsto (fun m ↦ ((n m : ℝ)⁻¹ • ((J m)ᵀ * J m))⁻¹) atTop (𝓝 S₀))
    (hΓ₁ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), J m i) atTop (𝓝 Γ₁))
    (hΓ₂ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), leverageWeight (J m) i • J m i)
      atTop (𝓝 0))
    (hΓ₃ : Tendsto (fun m ↦ (n m : ℝ)⁻¹ • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i)
      atTop (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hCLT_C1 : TendstoInDistribution
      (fun m ω ↦ toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S₀) P')
    (hhat_meas : ∀ m,
      AEMeasurable (fun ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀))) (P m))
    (hrem_op : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ (P m).real
      {ω | r ≤ dist
        (toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
        (toLp 2 (Real.sqrt (n m) • olsFirstOrderStep (J m) (fun i ↦ ε m i ω)) +
          toLp 2 ((Real.sqrt (n m) * σ m) • (((J m)ᵀ * J m)⁻¹ *ᵥ
            ((-2 : ℝ) • (∑ i : Fin (n m), J m i) +
              (2 : ℝ) • (∑ i : Fin (n m), leverageWeight (J m) i • J m i) -
              (1 / 2 : ℝ) • ∑ i : Fin (n m), curvatureWeight (J m) (K m) i • J m i))))})
      atTop (𝓝 0)) :
    let μ : EuclideanSpace ℝ (Fin p) := toLp 2 ((-2 * δ) • (S₀ *ᵥ Γ₁))
    TendstoInDistribution
      (fun m ω ↦ toLp 2 ((Real.sqrt (n m) / σ m) • (θ_hat m ω - θ₀)))
      atTop (fun ω' ↦ Z ω' + μ) P P' ∧
    HasLaw (fun ω' ↦ Z ω' + μ) (multivariateGaussian μ S₀) P' := by
  have hmain := dwlsSmallSigmaAsymptoticNormality hn hS_psd hδ hS hΓ₁ hΓ₂ hΓ₃ hCLT_C1 hZ
    hhat_meas hrem_op
  have hμ :
      (toLp 2 (δ • (S₀ *ᵥ ((-2 : ℝ) • Γ₁ + (2 : ℝ) • (0 : Fin p → ℝ) -
        (1 / 2 : ℝ) • (0 : Fin p → ℝ)))) : EuclideanSpace ℝ (Fin p)) =
      toLp 2 ((-2 * δ) • (S₀ *ᵥ Γ₁)) := by
    ext k
    simp only [Pi.smul_apply, smul_zero, add_zero, sub_zero, smul_eq_mul,
      neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul, Pi.neg_apply]
    ring
  simpa only [hμ] using hmain

end SmallSigmaWlsDwlsAsymptotics

end Papers.arxiv_1911_09680
