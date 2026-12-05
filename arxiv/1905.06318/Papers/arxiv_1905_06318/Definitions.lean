module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Tveten, "Which principal components
   are most sensitive to distributional changes?", arXiv:1905.06318 (v1),
   https://arxiv.org/abs/1905.06318. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Score.GaussianHellinger
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Problem Formulation, Projection Sensitivity, and Bivariate PCA Setup

Formalizes the general $D$-dimensional projection sensitivity framework and the bivariate ($D = 2$)
pre- and post-change Gaussian model from Section 2 and Appendix A of Martin Tveten, *Which
principal components are most sensitive to distributional changes?* (`arXiv:1905.06318v1`).

## Main declarations

- `Papers.arxiv_1905_06318.projectionMarginal`: marginal univariate Gaussian distribution
  $\mathcal{N}(\mathbf{v}^\top \boldsymbol{\mu}, \mathbf{v}^\top \boldsymbol{\Sigma} \mathbf{v})$
  of an orthogonal projection $\mathbf{v}^\top \mathbf{x}$.
- `Papers.arxiv_1905_06318.projectionSensitivitySq`,
  `Papers.arxiv_1905_06318.projectionSensitivity`: squared Hellinger distance $H^2(p, q)$ and
  Hellinger sensitivity $H(p, q) \in [0, 1]$ between pre- and post-change marginal projections
  (Definition 1).
- `Papers.arxiv_1905_06318.projectionSensitivity_unit_var_inv`: variance-inversion symmetry
  between $1 \to a^2$ and $1 \to a^{-2}$ along unit projections (Remark (i)).
- `Papers.arxiv_1905_06318.bivariatePreCov`, `Papers.arxiv_1905_06318.bivariatePostCov`,
  `Papers.arxiv_1905_06318.bivariatePostMean`: bivariate covariance matrices
  $\boldsymbol{\Sigma}_0$, $\boldsymbol{\Sigma}_1$ and changed mean $\boldsymbol{\mu}_1$
  under Equation (1).
- `Papers.arxiv_1905_06318.bivariatePrincipalEigval`,
  `Papers.arxiv_1905_06318.bivariateMinorEigval`,
  `Papers.arxiv_1905_06318.bivariatePrincipalEigvec`,
  `Papers.arxiv_1905_06318.bivariateMinorEigvec`: ordered normalized eigensystem
  $\{\lambda_1, \mathbf{v}_1\}$, $\{\lambda_2, \mathbf{v}_2\}$ with $\lambda_1 \ge \lambda_2$
  (Equation (2)).
- `Papers.arxiv_1905_06318.bivariatePrincipalSensitivity`,
  `Papers.arxiv_1905_06318.bivariateMinorSensitivity`: sensitivities $H_1$ and $H_2$ of the
  principal and minor projections, together with exact variance and mean projection formulas
  (Equations (3)–(5)).

## Source correspondence

- `2d_theory_arxiv1.tex` (`arXiv:1905.06318v1`):
  - Section 2 (lines 130–200): `bivariatePreCov`, `bivariatePostCov`, `bivariatePostMean`,
    `posDef_bivariatePreCov`, `posDef_bivariatePostCov`.
  - Definition 1 (lines 174–182): `projectionMarginal`, `projectionSensitivitySq`,
    `projectionSensitivity`.
  - Remarks (i)–(ii) (lines 186–200): `projectionSensitivity_nonneg`,
    `projectionSensitivity_le_one`, `projectionSensitivity_unit_var_inv`.
  - Equations (2)–(5) (lines 302–348): `bivariatePrincipalEigval`, `bivariateMinorEigval`,
    `bivariatePrincipalEigvec`, `bivariateMinorEigvec`, `inner_principalEigvec_postCov`,
    `inner_minorEigvec_postCov`, `inner_principalEigvec_postMean_sq`,
    `inner_minorEigvec_postMean_sq`.

## Formalization notes

- In `arXiv:1905.06318v1` (`2d_theory_arxiv1.tex`, lines 339–348), substituting $|\rho|$ for $\rho$
  leaves the ordered projection variances $o_1^2, c_1^2, o_2^2, c_2^2$ invariant for all
  $\rho \in (-1, 1) \setminus \{0\}$, whereas for $\rho < 0$ the ordered eigenvectors
  $\mathbf{v}_1 = 2^{-1/2}(-1, 1)^\top$ and $\mathbf{v}_2 = 2^{-1/2}(1, 1)^\top$ swap the
  post-change mean projections $m_1$ and $m_2$. Here `inner_principalEigvec_postMean_sq` and
  `inner_minorEigvec_postMean_sq` record the exact sign-dependent formulas for all $\rho \ne 0$.
-/

public section

namespace Papers.arxiv_1905_06318

open MeasureTheory ProbabilityTheory InformationTheory NNReal
open scoped RealInnerProductSpace

/-! ### General $D$-Dimensional Projection Sensitivity -/

section GeneralSensitivity

/-- Quadratic form `⟪v, S.toEuclideanLin v⟫` expanded as a double finite sum. -/
theorem inner_toEuclideanLin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, S.toEuclideanLin v⟫ = ∑ i : ι, ∑ j : ι, v.ofLp i * S i j * v.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (S.toLpLin 2 2 v).ofLp ⬝ᵥ star v.ofLp = _
  rw [Matrix.toLpLin_apply]
  simp only [star_trivial, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Nonnegativity of `⟪v, S.toEuclideanLin v⟫` for a positive semidefinite real matrix `S`. -/
theorem quadraticForm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, S.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_sum]
  have h := hS.2 (Finsupp.equivFunOnFinite.symm v.ofLp)
  rw [Finsupp.sum_fintype _ _ (fun i ↦ by simp)] at h
  simpa [Finsupp.sum_fintype] using h

/-- Strict positivity of `⟪v, S.toEuclideanLin v⟫` for a positive definite real matrix `S` and
nonzero vector `v`. -/
theorem quadraticForm_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : 0 < ⟪v, S.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_sum]
  have hv_supp : Finsupp.equivFunOnFinite.symm v.ofLp ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hi := DFunLike.congr_fun h0 i
    simpa using hi
  have h := hS.2 hv_supp
  rw [Finsupp.sum_fintype _ _ (fun i ↦ by simp)] at h
  simpa [Finsupp.sum_fintype] using h

/-- Marginal univariate normal distribution $\mathcal{N}(\mathbf{v}^\top \boldsymbol{\mu},
\mathbf{v}^\top \boldsymbol{\Sigma} \mathbf{v})$ of the orthogonal projection
$\mathbf{v}^\top \mathbf{x}$ for $\mathbf{x} \sim \mathcal{N}(\boldsymbol{\mu},
\boldsymbol{\Sigma})$. -/
noncomputable def projectionMarginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : Measure ℝ :=
  gaussianReal ⟪v, μ⟫ (Real.toNNReal ⟪v, S.toEuclideanLin v⟫)

/-- Definitional unfolding of `projectionMarginal`. -/
theorem projectionMarginal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    projectionMarginal μ S v =
      gaussianReal ⟪v, μ⟫ (Real.toNNReal ⟪v, S.toEuclideanLin v⟫) := by
  unfold projectionMarginal; rfl

/-- Squared Hellinger distance $H^2(p, q)$ between the pre-change marginal projection
$\mathcal{N}(\mathbf{v}^\top \boldsymbol{\mu}_0, \mathbf{v}^\top \boldsymbol{\Sigma}_0 \mathbf{v})$
and post-change marginal projection
$\mathcal{N}(\mathbf{v}^\top \boldsymbol{\mu}_1,
\mathbf{v}^\top \boldsymbol{\Sigma}_1 \mathbf{v})$. -/
noncomputable def projectionSensitivitySq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    (S₁ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  sqHellingerDist (projectionMarginal μ₀ S₀ v) (projectionMarginal μ₁ S₁ v)

/-- Definitional unfolding of `projectionSensitivitySq`. -/
theorem projectionSensitivitySq_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    (S₁ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    projectionSensitivitySq μ₀ S₀ μ₁ S₁ v =
      sqHellingerDist (projectionMarginal μ₀ S₀ v) (projectionMarginal μ₁ S₁ v) := by
  unfold projectionSensitivitySq; rfl

/-- Sensitivity $H(p, q) = \sqrt{H^2(p, q)}$ of the projection along $\mathbf{v}$ from
$(\boldsymbol{\mu}_0, \boldsymbol{\Sigma}_0)$ to $(\boldsymbol{\mu}_1, \boldsymbol{\Sigma}_1)$. -/
noncomputable def projectionSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    (S₁ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (projectionSensitivitySq μ₀ S₀ μ₁ S₁ v)

/-- Definitional unfolding of `projectionSensitivity`. -/
theorem projectionSensitivity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    (S₁ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    projectionSensitivity μ₀ S₀ μ₁ S₁ v =
      Real.sqrt (projectionSensitivitySq μ₀ S₀ μ₁ S₁ v) := by
  unfold projectionSensitivity; rfl

/-- Projection sensitivity is always nonnegative. -/
theorem projectionSensitivity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    (S₁ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    0 ≤ projectionSensitivity μ₀ S₀ μ₁ S₁ v :=
  Real.sqrt_nonneg _

/-- Projection sensitivity takes values in $[0, 1]$ (Remark (i)). -/
theorem projectionSensitivity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    (S₁ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    projectionSensitivity μ₀ S₀ μ₁ S₁ v ≤ 1 := by
  rw [projectionSensitivity_def, projectionSensitivitySq_def, projectionMarginal_def,
    projectionMarginal_def]
  exact Real.sqrt_le_one.mpr (sqHellingerDist_le_one _ _)

/-- Squaring `projectionSensitivity` recovers `projectionSensitivitySq`. -/
@[simp]
theorem sq_projectionSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    (S₁ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    projectionSensitivity μ₀ S₀ μ₁ S₁ v ^ 2 =
      projectionSensitivitySq μ₀ S₀ μ₁ S₁ v :=
  Real.sq_sqrt (sqHellingerDist_nonneg _ _)

/-- Closed-form evaluation of `projectionSensitivitySq` when both projected variances are
strictly positive. -/
theorem projectionSensitivitySq_eq_closed_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    (S₁ : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (hv₀ : 0 < ⟪v, S₀.toEuclideanLin v⟫)
    (hv₁ : 0 < ⟪v, S₁.toEuclideanLin v⟫) :
    projectionSensitivitySq μ₀ S₀ μ₁ S₁ v =
      1 - Real.sqrt (2 * Real.sqrt (⟪v, S₀.toEuclideanLin v⟫ * ⟪v, S₁.toEuclideanLin v⟫) /
          (⟪v, S₀.toEuclideanLin v⟫ + ⟪v, S₁.toEuclideanLin v⟫)) *
        Real.exp (-((⟪v, μ₀⟫ - ⟪v, μ₁⟫) ^ 2 /
          (4 * (⟪v, S₀.toEuclideanLin v⟫ + ⟪v, S₁.toEuclideanLin v⟫)))) := by
  rw [projectionSensitivitySq_def, projectionMarginal_def, projectionMarginal_def]
  have hne₀ : Real.toNNReal ⟪v, S₀.toEuclideanLin v⟫ ≠ 0 :=
    (Real.toNNReal_pos.mpr hv₀).ne'
  have hne₁ : Real.toNNReal ⟪v, S₁.toEuclideanLin v⟫ ≠ 0 :=
    (Real.toNNReal_pos.mpr hv₁).ne'
  rw [sqHellingerDist_gaussianReal _ _ hne₀ hne₁,
    Real.coe_toNNReal _ hv₀.le, Real.coe_toNNReal _ hv₁.le]

/-- Variance-inversion symmetry along any unit vector `v` (`‖v‖ = 1`): scaling the isotropic
covariance from `1` to `a • 1` yields the same projection sensitivity as scaling from `1` to
`a⁻¹ • 1` for any `a > 0` (Remark (i)). -/
theorem projectionSensitivity_unit_var_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) {a : ℝ} (ha : 0 < a) :
    projectionSensitivity μ 1 μ (a • (1 : Matrix ι ι ℝ)) v =
      projectionSensitivity μ 1 μ (a⁻¹ • (1 : Matrix ι ι ℝ)) v := by
  have h_one : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
    ext i
    change ((1 : Matrix ι ι ℝ).toLpLin 2 2 v).ofLp i = v.ofLp i
    rw [Matrix.toLpLin_apply]
    simp
  have hv_inner : ⟪v, (1 : Matrix ι ι ℝ).toEuclideanLin v⟫ = 1 := by
    rw [h_one, real_inner_self_eq_norm_sq, hv, one_pow]
  have h_smul : ∀ c : ℝ, ⟪v, (c • (1 : Matrix ι ι ℝ)).toEuclideanLin v⟫ = c := fun c ↦ by
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, hv_inner, mul_one]
  simp_rw [projectionSensitivity_def, projectionSensitivitySq_def, projectionMarginal_def,
    hv_inner, h_smul a, h_smul a⁻¹, Real.toNNReal_one]
  have ha_nn : Real.toNNReal a ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  have hainv_eq : Real.toNNReal a⁻¹ = (Real.toNNReal a)⁻¹ := Real.toNNReal_inv
  rw [hainv_eq, sqHellingerDist_gaussianReal_unit_inv _ ha_nn]

end GeneralSensitivity

/-! ### Bivariate ($D = 2$) Pre- and Post-Change Model and Eigensystem -/

section BivariateModel

/-- Pre-change bivariate correlation matrix $\boldsymbol{\Sigma}_0 = \begin{pmatrix} 1 & \rho \\
\rho & 1 \end{pmatrix}$. -/
def bivariatePreCov (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Entry evaluation for `bivariatePreCov`. -/
@[simp]
theorem bivariatePreCov_apply (ρ : ℝ) (i j : Fin 2) :
    bivariatePreCov ρ i j = if i = j then 1 else ρ := by
  unfold bivariatePreCov; rfl

/-- Post-change bivariate covariance matrix
$\boldsymbol{\Sigma}_1 = \begin{pmatrix} a_{11}^2 & a_{11} a_{22} a_{12} \rho \\
a_{11} a_{22} a_{12} \rho & a_{22}^2 \end{pmatrix}$. -/
def bivariatePostCov (ρ a₁₁ a₁₂ a₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a₁₁ ^ 2
    | 1, 1 => a₂₂ ^ 2
    | _, _ => a₁₁ * a₂₂ * a₁₂ * ρ

/-- Entry evaluation for `bivariatePostCov`. -/
@[simp]
theorem bivariatePostCov_apply (ρ a₁₁ a₁₂ a₂₂ : ℝ) (i j : Fin 2) :
    bivariatePostCov ρ a₁₁ a₁₂ a₂₂ i j =
      match i.1, j.1 with
      | 0, 0 => a₁₁ ^ 2
      | 1, 1 => a₂₂ ^ 2
      | _, _ => a₁₁ * a₂₂ * a₁₂ * ρ := by
  unfold bivariatePostCov; rfl

/-- Post-change bivariate mean vector $\boldsymbol{\mu}_1 = (\mu_1, \mu_2)^\top$. -/
def bivariatePostMean (μ₁ μ₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then μ₁ else μ₂)

/-- Coordinate evaluation for `bivariatePostMean`. -/
@[simp]
theorem bivariatePostMean_apply (μ₁ μ₂ : ℝ) (i : Fin 2) :
    (bivariatePostMean μ₁ μ₂).ofLp i = if i.1 = 0 then μ₁ else μ₂ := by
  unfold bivariatePostMean; rfl

/-- Pre-change correlation matrix $\boldsymbol{\Sigma}_0(\rho)$ is positive definite whenever
$-1 < \rho < 1$. -/
theorem posDef_bivariatePreCov {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (bivariatePreCov ρ).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, bivariatePreCov_apply, bivariatePreCov_apply]
    fin_cases i <;> fin_cases j <;> simp
  · suffices 0 < x 0 * x 0 + x 0 * ρ * x 1 + (x 1 * ρ * x 0 + x 1 * x 1) by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two, bivariatePreCov_apply]
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hx_ne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · linarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]
    have hexp : x 0 * x 0 + x 0 * ρ * x 1 + (x 1 * ρ * x 0 + x 1 * x 1) =
        x 0 ^ 2 + 2 * ρ * x 0 * x 1 + x 1 ^ 2 := by ring
    rw [hexp]
    by_cases hρ0 : 0 ≤ ρ
    · have : x 0 ^ 2 + 2 * ρ * x 0 * x 1 + x 1 ^ 2 =
          (1 - ρ) * (x 0 ^ 2 + x 1 ^ 2) + ρ * (x 0 + x 1) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (x 0 + x 1)]
    · push Not at hρ0
      have : x 0 ^ 2 + 2 * ρ * x 0 * x 1 + x 1 ^ 2 =
          (1 + ρ) * (x 0 ^ 2 + x 1 ^ 2) + (-ρ) * (x 0 - x 1) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (x 0 - x 1)]

/-- Post-change covariance matrix $\boldsymbol{\Sigma}_1(\rho, a_{11}, a_{12}, a_{22})$ is
positive definite whenever $a_{11}, a_{22} > 0$ and $-1 < a_{12}\rho < 1$. -/
theorem posDef_bivariatePostCov {ρ a₁₁ a₁₂ a₂₂ : ℝ} (ha₁₁ : 0 < a₁₁) (ha₂₂ : 0 < a₂₂)
    (h1 : -1 < a₁₂ * ρ) (h2 : a₁₂ * ρ < 1) :
    (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, bivariatePostCov_apply, bivariatePostCov_apply]
    fin_cases i <;> fin_cases j <;> simp
  · suffices 0 < x 0 * a₁₁ ^ 2 * x 0 + x 0 * (a₁₁ * a₂₂ * a₁₂ * ρ) * x 1 +
        (x 1 * (a₁₁ * a₂₂ * a₁₂ * ρ) * x 0 + x 1 * a₂₂ ^ 2 * x 1) by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two, bivariatePostCov_apply]
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    let u₀ : ℝ := a₁₁ * x 0
    let u₁ : ℝ := a₂₂ * x 1
    have hu_ne : u₀ ≠ 0 ∨ u₁ ≠ 0 := by
      rcases hx_ne with h0 | h1
      · exact Or.inl (mul_ne_zero ha₁₁.ne' h0)
      · exact Or.inr (mul_ne_zero ha₂₂.ne' h1)
    have hsq_pos : 0 < u₀ ^ 2 + u₁ ^ 2 := by
      rcases hu_ne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg u₁]
      · linarith [sq_nonneg u₀, sq_pos_of_ne_zero h1]
    have hexp :
        x 0 * a₁₁ ^ 2 * x 0 + x 0 * (a₁₁ * a₂₂ * a₁₂ * ρ) * x 1 +
          (x 1 * (a₁₁ * a₂₂ * a₁₂ * ρ) * x 0 + x 1 * a₂₂ ^ 2 * x 1) =
        u₀ ^ 2 + 2 * (a₁₂ * ρ) * u₀ * u₁ + u₁ ^ 2 := by
      dsimp only [u₀, u₁]
      ring
    rw [hexp]
    by_cases hρ0 : 0 ≤ a₁₂ * ρ
    · have : u₀ ^ 2 + 2 * (a₁₂ * ρ) * u₀ * u₁ + u₁ ^ 2 =
          (1 - a₁₂ * ρ) * (u₀ ^ 2 + u₁ ^ 2) + (a₁₂ * ρ) * (u₀ + u₁) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (u₀ + u₁)]
    · push Not at hρ0
      have : u₀ ^ 2 + 2 * (a₁₂ * ρ) * u₀ * u₁ + u₁ ^ 2 =
          (1 + a₁₂ * ρ) * (u₀ ^ 2 + u₁ ^ 2) + (-(a₁₂ * ρ)) * (u₀ - u₁) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (u₀ - u₁)]

/-- Unit vector $2^{-1/2}(1, 1)^\top$ corresponding to eigenvalue $1 + \rho$. -/
noncomputable def bivariatePlusVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (Real.sqrt 2)⁻¹)

/-- Coordinate evaluation for `bivariatePlusVec`. -/
@[simp]
theorem bivariatePlusVec_apply (i : Fin 2) :
    bivariatePlusVec.ofLp i = (Real.sqrt 2)⁻¹ := by
  unfold bivariatePlusVec; rfl

/-- Unit vector $2^{-1/2}(-1, 1)^\top$ corresponding to eigenvalue $1 - \rho$. -/
noncomputable def bivariateMinusVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹)

/-- Coordinate evaluation for `bivariateMinusVec`. -/
@[simp]
theorem bivariateMinusVec_apply (i : Fin 2) :
    bivariateMinusVec.ofLp i = if i.1 = 0 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹ := by
  unfold bivariateMinusVec; rfl

/-- Larger eigenvalue $\lambda_1 = 1 + |\rho|$ of `bivariatePreCov ρ`. -/
def bivariatePrincipalEigval (ρ : ℝ) : ℝ := 1 + |ρ|

/-- Definitional unfolding of `bivariatePrincipalEigval`. -/
theorem bivariatePrincipalEigval_def (ρ : ℝ) : bivariatePrincipalEigval ρ = 1 + |ρ| := by
  unfold bivariatePrincipalEigval; rfl

/-- Smaller eigenvalue $\lambda_2 = 1 - |\rho|$ of `bivariatePreCov ρ`. -/
def bivariateMinorEigval (ρ : ℝ) : ℝ := 1 - |ρ|

/-- Definitional unfolding of `bivariateMinorEigval`. -/
theorem bivariateMinorEigval_def (ρ : ℝ) : bivariateMinorEigval ρ = 1 - |ρ| := by
  unfold bivariateMinorEigval; rfl

/-- Normalized principal eigenvector $\mathbf{v}_1$ of `bivariatePreCov ρ` ordered so that
$\lambda_1 \ge \lambda_2$: equals $2^{-1/2}(1, 1)^\top$ for $\rho \ge 0$ and
$2^{-1/2}(-1, 1)^\top$ for $\rho < 0$. -/
noncomputable def bivariatePrincipalEigvec (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if 0 ≤ ρ then bivariatePlusVec else bivariateMinusVec

/-- Normalized minor eigenvector $\mathbf{v}_2$ of `bivariatePreCov ρ` ordered so that
$\lambda_1 \ge \lambda_2$: equals $2^{-1/2}(-1, 1)^\top$ for $\rho \ge 0$ and
$2^{-1/2}(1, 1)^\top$ for $\rho < 0$. -/
noncomputable def bivariateMinorEigvec (ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if 0 ≤ ρ then bivariateMinusVec else bivariatePlusVec

/-- `bivariatePlusVec` has Euclidean norm $1$. -/
theorem norm_bivariatePlusVec : ‖bivariatePlusVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, star_trivial, bivariatePlusVec_apply, dotProduct]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  linarith [h2]

/-- `bivariateMinusVec` has Euclidean norm $1$. -/
theorem norm_bivariateMinusVec : ‖bivariateMinusVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, bivariateMinusVec_apply, dotProduct]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  linarith [h2]

/-- `bivariatePrincipalEigvec ρ` is a unit vector. -/
theorem norm_bivariatePrincipalEigvec (ρ : ℝ) : ‖bivariatePrincipalEigvec ρ‖ = 1 := by
  unfold bivariatePrincipalEigvec
  split_ifs
  · exact norm_bivariatePlusVec
  · exact norm_bivariateMinusVec

/-- `bivariateMinorEigvec ρ` is a unit vector. -/
theorem norm_bivariateMinorEigvec (ρ : ℝ) : ‖bivariateMinorEigvec ρ‖ = 1 := by
  unfold bivariateMinorEigvec
  split_ifs
  · exact norm_bivariateMinusVec
  · exact norm_bivariatePlusVec

/-- The principal and minor eigenvectors are orthogonal. -/
theorem inner_bivariatePrincipalEigvec_minorEigvec (ρ : ℝ) :
    ⟪bivariatePrincipalEigvec ρ, bivariateMinorEigvec ρ⟫ = 0 := by
  unfold bivariatePrincipalEigvec bivariateMinorEigvec
  split_ifs <;> rw [EuclideanSpace.inner_eq_star_dotProduct] <;>
    simp [Fin.sum_univ_two, dotProduct]

/-- Eigenvalue ordering $\lambda_2 \le \lambda_1$. -/
theorem bivariateMinorEigval_le_principalEigval (ρ : ℝ) :
    bivariateMinorEigval ρ ≤ bivariatePrincipalEigval ρ := by
  rw [bivariateMinorEigval_def, bivariatePrincipalEigval_def]
  linarith [abs_nonneg ρ]

/-- Strict eigenvalue ordering $\lambda_2 < \lambda_1$ whenever $\rho \ne 0$. -/
theorem bivariateMinorEigval_lt_principalEigval {ρ : ℝ} (hρ : ρ ≠ 0) :
    bivariateMinorEigval ρ < bivariatePrincipalEigval ρ := by
  rw [bivariateMinorEigval_def, bivariatePrincipalEigval_def]
  linarith [abs_pos.mpr hρ]

/-- Eigenvector equation $\boldsymbol{\Sigma}_0(\rho) \mathbf{v}_1 = \lambda_1 \mathbf{v}_1$. -/
theorem toEuclideanLin_bivariatePreCov_principalEigvec (ρ : ℝ) :
    (bivariatePreCov ρ).toEuclideanLin (bivariatePrincipalEigvec ρ) =
      bivariatePrincipalEigval ρ • bivariatePrincipalEigvec ρ := by
  ext i
  change ((bivariatePreCov ρ).toLpLin 2 2 (bivariatePrincipalEigvec ρ)).ofLp i = _
  rw [Matrix.toLpLin_apply]
  unfold bivariatePrincipalEigvec bivariatePrincipalEigval
  split_ifs with hρ
  · rw [abs_of_nonneg hρ]
    fin_cases i <;> simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct] <;> ring
  · push Not at hρ
    rw [abs_of_neg hρ]
    fin_cases i <;> simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct] <;> ring

/-- Eigenvector equation $\boldsymbol{\Sigma}_0(\rho) \mathbf{v}_2 = \lambda_2 \mathbf{v}_2$. -/
theorem toEuclideanLin_bivariatePreCov_minorEigvec (ρ : ℝ) :
    (bivariatePreCov ρ).toEuclideanLin (bivariateMinorEigvec ρ) =
      bivariateMinorEigval ρ • bivariateMinorEigvec ρ := by
  ext i
  change ((bivariatePreCov ρ).toLpLin 2 2 (bivariateMinorEigvec ρ)).ofLp i = _
  rw [Matrix.toLpLin_apply]
  unfold bivariateMinorEigvec bivariateMinorEigval
  split_ifs with hρ
  · rw [abs_of_nonneg hρ]
    fin_cases i <;> simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct] <;> ring
  · push Not at hρ
    rw [abs_of_neg hρ]
    fin_cases i <;> simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct] <;> ring

/-- Pre-change variance along the principal axis: $o_1^2 = 1 + |\rho|$. -/
theorem inner_principalEigvec_preCov (ρ : ℝ) :
    ⟪bivariatePrincipalEigvec ρ, (bivariatePreCov ρ).toEuclideanLin (bivariatePrincipalEigvec ρ)⟫ =
      1 + |ρ| := by
  rw [toEuclideanLin_bivariatePreCov_principalEigvec, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_bivariatePrincipalEigvec, one_pow, mul_one,
    bivariatePrincipalEigval_def]

/-- Pre-change variance along the minor axis: $o_2^2 = 1 - |\rho|$. -/
theorem inner_minorEigvec_preCov (ρ : ℝ) :
    ⟪bivariateMinorEigvec ρ, (bivariatePreCov ρ).toEuclideanLin (bivariateMinorEigvec ρ)⟫ =
      1 - |ρ| := by
  rw [toEuclideanLin_bivariatePreCov_minorEigvec, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_bivariateMinorEigvec, one_pow, mul_one,
    bivariateMinorEigval_def]

/-- Post-change variance along the principal axis:
$c_1^2 = \frac{1}{2}a_{11}^2 + \frac{1}{2}a_{22}^2 + a_{11}a_{22}a_{12}|\rho|$. -/
theorem inner_principalEigvec_postCov (ρ a₁₁ a₁₂ a₂₂ : ℝ) :
    ⟪bivariatePrincipalEigvec ρ,
      (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).toEuclideanLin (bivariatePrincipalEigvec ρ)⟫ =
      (1 / 2) * a₁₁ ^ 2 + (1 / 2) * a₂₂ ^ 2 + a₁₁ * a₂₂ * a₁₂ * |ρ| := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change ⟪bivariatePrincipalEigvec ρ,
      (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).toLpLin 2 2 (bivariatePrincipalEigvec ρ)⟫ = _
  rw [Matrix.toLpLin_apply]
  unfold bivariatePrincipalEigvec
  split_ifs with hρ
  · rw [abs_of_nonneg hρ, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    field_simp
    rw [h2]
    ring
  · push Not at hρ
    rw [abs_of_neg hρ, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    field_simp
    rw [h2]
    ring

/-- Post-change variance along the minor axis:
$c_2^2 = \frac{1}{2}a_{11}^2 + \frac{1}{2}a_{22}^2 - a_{11}a_{22}a_{12}|\rho|$. -/
theorem inner_minorEigvec_postCov (ρ a₁₁ a₁₂ a₂₂ : ℝ) :
    ⟪bivariateMinorEigvec ρ,
      (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).toEuclideanLin (bivariateMinorEigvec ρ)⟫ =
      (1 / 2) * a₁₁ ^ 2 + (1 / 2) * a₂₂ ^ 2 - a₁₁ * a₂₂ * a₁₂ * |ρ| := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change ⟪bivariateMinorEigvec ρ,
      (bivariatePostCov ρ a₁₁ a₁₂ a₂₂).toLpLin 2 2 (bivariateMinorEigvec ρ)⟫ = _
  rw [Matrix.toLpLin_apply]
  unfold bivariateMinorEigvec
  split_ifs with hρ
  · rw [abs_of_nonneg hρ, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    field_simp
    rw [h2]
    ring
  · push Not at hρ
    rw [abs_of_neg hρ, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    field_simp
    rw [h2]
    ring

/-- Squared post-change mean projection along the principal axis:
$m_1^2 = \frac{1}{2}(\mu_1 + \mathrm{sign}(\rho)\mu_2)^2$ for $\rho \ne 0$. -/
theorem inner_principalEigvec_postMean_sq {ρ : ℝ} (hρ : ρ ≠ 0) (μ₁ μ₂ : ℝ) :
    ⟪bivariatePrincipalEigvec ρ, bivariatePostMean μ₁ μ₂⟫ ^ 2 =
      (1 / 2) * (μ₁ + Real.sign ρ * μ₂) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold bivariatePrincipalEigvec
  split_ifs with hρ_pos
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ_pos hρ.symm
    rw [Real.sign_of_pos hpos, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct]
    field_simp
    rw [h2]
    ring
  · push Not at hρ_pos
    rw [Real.sign_of_neg hρ_pos, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct]
    field_simp
    rw [h2]
    ring

/-- Squared post-change mean projection along the minor axis:
$m_2^2 = \frac{1}{2}(\mu_1 - \mathrm{sign}(\rho)\mu_2)^2$ for $\rho \ne 0$. -/
theorem inner_minorEigvec_postMean_sq {ρ : ℝ} (hρ : ρ ≠ 0) (μ₁ μ₂ : ℝ) :
    ⟪bivariateMinorEigvec ρ, bivariatePostMean μ₁ μ₂⟫ ^ 2 =
      (1 / 2) * (μ₁ - Real.sign ρ * μ₂) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold bivariateMinorEigvec
  split_ifs with hρ_pos
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ_pos hρ.symm
    rw [Real.sign_of_pos hpos, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct]
    field_simp
    rw [h2]
    ring
  · push Not at hρ_pos
    rw [Real.sign_of_neg hρ_pos, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct]
    field_simp
    rw [h2]
    ring

/-- Sensitivity $H_1(\boldsymbol{\Sigma}_0, \boldsymbol{\mu}_1, \boldsymbol{\Sigma}_1)$ of the
principal projection $\mathbf{v}_1^\top \mathbf{x}$. -/
noncomputable def bivariatePrincipalSensitivity (ρ μ₁ μ₂ a₁₁ a₁₂ a₂₂ : ℝ) : ℝ :=
  projectionSensitivity 0 (bivariatePreCov ρ)
    (bivariatePostMean μ₁ μ₂) (bivariatePostCov ρ a₁₁ a₁₂ a₂₂) (bivariatePrincipalEigvec ρ)

/-- Definitional unfolding of `bivariatePrincipalSensitivity`. -/
theorem bivariatePrincipalSensitivity_def (ρ μ₁ μ₂ a₁₁ a₁₂ a₂₂ : ℝ) :
    bivariatePrincipalSensitivity ρ μ₁ μ₂ a₁₁ a₁₂ a₂₂ =
      projectionSensitivity 0 (bivariatePreCov ρ)
        (bivariatePostMean μ₁ μ₂) (bivariatePostCov ρ a₁₁ a₁₂ a₂₂)
        (bivariatePrincipalEigvec ρ) := by
  unfold bivariatePrincipalSensitivity; rfl

/-- Sensitivity $H_2(\boldsymbol{\Sigma}_0, \boldsymbol{\mu}_1, \boldsymbol{\Sigma}_1)$ of the
minor projection $\mathbf{v}_2^\top \mathbf{x}$. -/
noncomputable def bivariateMinorSensitivity (ρ μ₁ μ₂ a₁₁ a₁₂ a₂₂ : ℝ) : ℝ :=
  projectionSensitivity 0 (bivariatePreCov ρ)
    (bivariatePostMean μ₁ μ₂) (bivariatePostCov ρ a₁₁ a₁₂ a₂₂) (bivariateMinorEigvec ρ)

/-- Definitional unfolding of `bivariateMinorSensitivity`. -/
theorem bivariateMinorSensitivity_def (ρ μ₁ μ₂ a₁₁ a₁₂ a₂₂ : ℝ) :
    bivariateMinorSensitivity ρ μ₁ μ₂ a₁₁ a₁₂ a₂₂ =
      projectionSensitivity 0 (bivariatePreCov ρ)
        (bivariatePostMean μ₁ μ₂) (bivariatePostCov ρ a₁₁ a₁₂ a₂₂)
        (bivariateMinorEigvec ρ) := by
  unfold bivariateMinorSensitivity; rfl

end BivariateModel

end Papers.arxiv_1905_06318
