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

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Proportional Error Nonlinear Regression Model and Estimating Equations

This module formalizes Section 2, the invariance properties of Section 6,
and the saturating exponential response model of Section 4
from Lockhart and Navaratna (`arXiv:1911.09680v1`).

## Main declarations

* `proportionalResponse`: proportional error model $y_i = f(x_i, \theta_0)(1 + \sigma \epsilon_i)$.
* `normalProportionalLogLik`: normal log-likelihood $l(\theta, \sigma)$ and its score equations.
* `mlEstimatingEq`, `qlEstimatingEq`, `wlsEstimatingEq`, `dwlsEstimatingEq`: estimating
  functions for Maximum Likelihood (ML), Quasi-Likelihood (QL), Weighted Least Squares (WLS), and
  Data Weighted Least Squares (DWLS).
* `logGrad`, `logJacobian`, `logHessian`, `leverageWeight`, `curvatureWeight`: normalized
  logarithmic gradient $J_i = \nabla f_0 / f_0$, design matrix $\mathbf{J}$, normalized Hessian
  $K_i = H_0 / f_0$, leverage weights $w_{1,i}$, and curvature weights $w_{2,i}$.
* `sum_leverageWeight_eq_card`: trace identity $\sum_{i=1}^n w_{1,i} = p$ when
  $\mathbf{J}^T\mathbf{J}$ is invertible.
* `qlTwoSegmentEstimatingEq`, `qlEstimatingEq_reparam`, `wlsEstimatingEq_reparam`: two-segment
  variance-scaling and reparametrization-invariance properties.
* `saturatingExpResponse`, `saturatingExp_intended_domain_posDef`: concrete non-degenerate
  instantiation on the saturating exponential dose-response curve.

## Source correspondence

From Lockhart and Navaratna (`arXiv:1911.09680v1`, `main.tex`):

- Section 2 (Eqs. (1)–(4)): `proportionalResponse`, `normalProportionalLogLik`,
  `mlEstimatingEq_eq_zero_iff_score_eq_zero`, `qlEstimatingEq`, `wlsEstimatingEq`,
  `dwlsEstimatingEq`.
- Section 2.2: `logGrad`, `logJacobian`, `logHessian`, `leverageWeight`,
  `curvatureWeight`, `sum_leverageWeight_eq_card`.
- Section 4: `saturatingExpResponse`,
  `saturatingExp_intended_domain_posDef`.
- Section 6: `qlTwoSegmentEstimatingEq`,
  `qlTwoSegmentEstimatingEq_eq_zero_iff_of_common_sigma`,
  `qlEstimatingEq_reparam`, `wlsEstimatingEq_reparam`.
-/

@[expose] public section

open Filter Matrix
open scoped BigOperators

namespace Papers.arxiv_1911_09680

section ModelAndEquations

variable {n p : ℕ} {α : Type*}

/-- Proportional error nonlinear regression model $y_i = f(x_i, \theta_0)(1 + \sigma \epsilon_i)$
from Section 2. -/
def proportionalResponse (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (θ₀ : Fin p → ℝ) (σ : ℝ) (ε : Fin n → ℝ) (i : Fin n) : ℝ :=
  f (x i) θ₀ * (1 + σ * ε i)

theorem proportionalResponse_def (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (θ₀ : Fin p → ℝ) (σ : ℝ) (ε : Fin n → ℝ) (i : Fin n) :
    proportionalResponse f x θ₀ σ ε i = f (x i) θ₀ * (1 + σ * ε i) := by
  unfold proportionalResponse; rfl

/-- Parameter gradient $\nabla_\theta f(x, \theta) \in \mathbb{R}^p$ extracted via `fderiv`. -/
noncomputable def paramGrad (f : α → (Fin p → ℝ) → ℝ) (a : α) (θ : Fin p → ℝ) : Fin p → ℝ :=
  fun k ↦ fderiv ℝ (f a) θ (Pi.single k 1)

theorem paramGrad_apply (f : α → (Fin p → ℝ) → ℝ) (a : α) (θ : Fin p → ℝ) (k : Fin p) :
    paramGrad f a θ k = fderiv ℝ (f a) θ (Pi.single k 1) := by
  unfold paramGrad; rfl

/-- Parameter Hessian matrix
$H(x, \theta) = \partial^2 f(x, \theta)/\partial \theta \partial \theta^T$. -/
noncomputable def paramHessian (f : α → (Fin p → ℝ) → ℝ) (a : α) (θ : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ fderiv ℝ (fun θ' ↦ paramGrad f a θ' j) θ (Pi.single k 1)

theorem paramHessian_apply (f : α → (Fin p → ℝ) → ℝ) (a : α) (θ : Fin p → ℝ) (j k : Fin p) :
    paramHessian f a θ j k = fderiv ℝ (fun θ' ↦ paramGrad f a θ' j) θ (Pi.single k 1) := by
  unfold paramHessian; rfl

/-- Normal proportional-error log-likelihood (up to the additive constant $-\frac{n}{2}\log(2\pi)$)
for $Y_i \sim \mathcal{N}(f(x_i, \theta), \sigma^2 f(x_i, \theta)^2)$ with $\sigma > 0$ and
$f(x_i, \theta) \ne 0$. -/
noncomputable def normalProportionalLogLik (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) : ℝ :=
  -(n : ℝ) * Real.log σ - ∑ i : Fin n, Real.log |f (x i) θ| -
    (1 / (2 * σ ^ 2)) * ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2

/-- Maximum likelihood score with respect to $\sigma$:
$\partial l / \partial \sigma = -n/\sigma + \sigma^{-3} \sum_{i=1}^n (y_i - f_i)^2 / f_i^2$. -/
noncomputable def mlScoreSigma (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) : ℝ :=
  -(n : ℝ) / σ + (1 / σ ^ 3) * ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2

theorem mlScoreSigma_def (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) :
    mlScoreSigma f x y θ σ =
      -(n : ℝ) / σ + (1 / σ ^ 3) * ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2 := by
  unfold mlScoreSigma; rfl

/-- Maximum likelihood score with respect to $\theta$:
$\partial l / \partial \theta = -\sum \frac{\nabla f_i}{f_i}
+ \sigma^{-2}\sum \frac{y_i - f_i}{f_i^2}\nabla f_i
+ \sigma^{-2}\sum \frac{(y_i - f_i)^2}{f_i^3}\nabla f_i$. -/
noncomputable def mlScoreTheta (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) (k : Fin p) : ℝ :=
  -(∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) +
    (1 / σ ^ 2) * ∑ i : Fin n, (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k +
    (1 / σ ^ 2) * ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k

theorem mlScoreTheta_def (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) (k : Fin p) :
    mlScoreTheta f x y θ σ k =
      -(∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) +
        (1 / σ ^ 2) * ∑ i : Fin n,
          (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k +
        (1 / σ ^ 2) * ∑ i : Fin n,
          (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k := by
  unfold mlScoreTheta; rfl

/-- Profiled Maximum Likelihood (ML) estimating function (Eq. (1)). -/
noncomputable def mlEstimatingEq (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (k : Fin p) : ℝ :=
  ((1 / (n : ℝ)) * ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2) *
      (∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) -
    (∑ i : Fin n, (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k) -
    (∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k)

/-- Quasi-Likelihood (QL) estimating function (Eq. (2)). -/
noncomputable def qlEstimatingEq (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (k : Fin p) : ℝ :=
  ∑ i : Fin n, (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k

/-- Weighted Least Squares (WLS) estimating function (Eq. (3)). -/
noncomputable def wlsEstimatingEq (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (k : Fin p) : ℝ :=
  (∑ i : Fin n, (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k) +
    (∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k)

/-- Data Weighted Least Squares (DWLS) estimating function (Eq. (4)). -/
noncomputable def dwlsEstimatingEq (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (k : Fin p) : ℝ :=
  ∑ i : Fin n, (y i - f (x i) θ) / y i ^ 2 * paramGrad f (x i) θ k

/-- Eliminating $\hat{\sigma}^2 = \frac{1}{n}\sum (y_i - \hat{f}_i)^2 / \hat{f}_i^2$ from the joint
normal score system $(\partial l/\partial \theta, \partial l/\partial \sigma) = (0, 0)$ yields
the profiled ML estimating equation (Eq. (1)). -/
theorem mlEstimatingEq_eq_zero_iff_score_eq_zero (hn : 0 < n)
    (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α) (y : Fin n → ℝ)
    (θ : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (mlScoreSigma f x y θ σ = 0 ∧ ∀ k, mlScoreTheta f x y θ σ k = 0) ↔
      (σ ^ 2 = (1 / (n : ℝ)) * ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2 ∧
        ∀ k, mlEstimatingEq f x y θ k = 0) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hsig : mlScoreSigma f x y θ σ = 0 ↔
      σ ^ 2 = (1 / (n : ℝ)) * ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2 := by
    unfold mlScoreSigma
    set S := ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2
    constructor
    · intro h
      have h1 : (n : ℝ) / σ = (1 / σ ^ 3) * S := by
        have h' : -(n : ℝ) / σ = -((n : ℝ) / σ) := neg_div σ (n : ℝ)
        linarith
      have h2 : (n : ℝ) * σ ^ 2 = S := by
        calc (n : ℝ) * σ ^ 2 = ((n : ℝ) / σ) * σ ^ 3 := by field_simp [hσ_ne]
          _ = ((1 / σ ^ 3) * S) * σ ^ 3 := by rw [h1]
          _ = S := by field_simp [hσ_ne]
      calc σ ^ 2 = ((n : ℝ) * σ ^ 2) / (n : ℝ) := by field_simp [hn_ne]
        _ = S / (n : ℝ) := by rw [h2]
        _ = (1 / (n : ℝ)) * S := by ring
    · intro h
      have h2 : (n : ℝ) * σ ^ 2 = S := by
        calc (n : ℝ) * σ ^ 2 = (n : ℝ) * ((1 / (n : ℝ)) * S) := by rw [h]
          _ = S := by field_simp [hn_ne]
      rw [← h2]
      field_simp [hσ_ne]
      ring
  refine ⟨fun ⟨hs, ht⟩ ↦ ?_, fun ⟨hs, ht⟩ ↦ ?_⟩
  · have hσ2 := hsig.mp hs
    refine ⟨hσ2, fun k ↦ ?_⟩
    have htk := ht k
    unfold mlScoreTheta at htk
    unfold mlEstimatingEq
    rw [← hσ2]
    have hmul : σ ^ 2 * (-(∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) +
          (1 / σ ^ 2) * ∑ i : Fin n,
            (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k +
          (1 / σ ^ 2) * ∑ i : Fin n,
            (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k) = 0 := by
      rw [htk, mul_zero]
    have hsimp :
        -(σ ^ 2 * ∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) +
          (∑ i : Fin n, (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k) +
          (∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k) = 0 := by
      calc _ = σ ^ 2 * (-(∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) +
              (1 / σ ^ 2) * ∑ i : Fin n,
                (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k +
              (1 / σ ^ 2) * ∑ i : Fin n,
                (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k) := by
            field_simp [hσ_ne]
        _ = 0 := hmul
    linarith
  · refine ⟨hsig.mpr hs, fun k ↦ ?_⟩
    have htk := ht k
    unfold mlEstimatingEq at htk
    rw [← hs] at htk
    unfold mlScoreTheta
    have hmul :
        σ ^ 2 * (-(∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) +
          (1 / σ ^ 2) * ∑ i : Fin n,
            (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k +
          (1 / σ ^ 2) * ∑ i : Fin n,
            (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k) = 0 := by
      calc _ = -(σ ^ 2 * ∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) +
              (∑ i : Fin n, (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k) +
              (∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k) := by
            field_simp [hσ_ne]
        _ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hσ_ne)

/-- Algebraic decomposition linking the ML estimating function to the WLS estimating function:
$\mathrm{ML}(\theta) = \hat{\sigma}^2(\theta) \sum \frac{\nabla f_i}{f_i}
- \mathrm{WLS}(\theta)$. -/
theorem mlEstimatingEq_eq_sub_wlsEstimatingEq (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (k : Fin p) :
    mlEstimatingEq f x y θ k =
      ((1 / (n : ℝ)) * ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2) *
        (∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ) -
        wlsEstimatingEq f x y θ k := by
  unfold mlEstimatingEq wlsEstimatingEq
  ring

/-- Algebraic decomposition linking the WLS estimating function to the QL estimating function:
$\mathrm{WLS}(\theta) = \mathrm{QL}(\theta) + \sum \frac{(y_i - f_i)^2}{f_i^3} \nabla f_i$. -/
theorem wlsEstimatingEq_eq_qlEstimatingEq_add (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (k : Fin p) :
    wlsEstimatingEq f x y θ k =
      qlEstimatingEq f x y θ k +
        ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k := by
  unfold wlsEstimatingEq qlEstimatingEq; rfl

/-- Normalized logarithmic gradient $J_i = \nabla f(x_i, \theta_0) / f(x_i, \theta_0)$
from Section 2. -/
noncomputable def logGrad (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (θ₀ : Fin p → ℝ) (i : Fin n) (k : Fin p) : ℝ :=
  paramGrad f (x i) θ₀ k / f (x i) θ₀

theorem logGrad_def (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (θ₀ : Fin p → ℝ) (i : Fin n) (k : Fin p) :
    logGrad f x θ₀ i k = paramGrad f (x i) θ₀ k / f (x i) θ₀ := by
  unfold logGrad; rfl

/-- Normalized $n \times p$ logarithmic Jacobian matrix $\mathbf{J}$ whose $i$-th row is $J_i^T$. -/
noncomputable def logJacobian (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (θ₀ : Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i k ↦ logGrad f x θ₀ i k

theorem logJacobian_apply (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (θ₀ : Fin p → ℝ) (i : Fin n) (k : Fin p) :
    logJacobian f x θ₀ i k = logGrad f x θ₀ i k := by
  unfold logJacobian; rfl

/-- Normalized $p \times p$ Hessian matrix $K_i = H(x_i, \theta_0) / f(x_i, \theta_0)$. -/
noncomputable def logHessian (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (θ₀ : Fin p → ℝ) (i : Fin n) : Matrix (Fin p) (Fin p) ℝ :=
  (f (x i) θ₀)⁻¹ • paramHessian f (x i) θ₀

/-- Leverage weight $w_{1,i} = \mathrm{tr}\{J_i J_i^T (\mathbf{J}^T \mathbf{J})^{-1}\}$
from Section 2.2. -/
noncomputable def leverageWeight (J : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : ℝ :=
  Matrix.trace (Matrix.vecMulVec (J i) (J i) * (Jᵀ * J)⁻¹)

/-- Curvature weight $w_{2,i} = \mathrm{tr}\{K_i (\mathbf{J}^T \mathbf{J})^{-1}\}$
from Section 2.2. -/
noncomputable def curvatureWeight (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (i : Fin n) : ℝ :=
  Matrix.trace (K i * (Jᵀ * J)⁻¹)

theorem leverageWeight_eq_quadratic (J : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    leverageWeight J i = dotProduct (J i) ((Jᵀ * J)⁻¹ *ᵥ J i) := by
  unfold leverageWeight Matrix.trace Matrix.vecMulVec Matrix.mulVec dotProduct
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem curvatureWeight_eq_sum (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (i : Fin n) :
    curvatureWeight J K i = ∑ a : Fin p, ∑ b : Fin p, K i a b * (Jᵀ * J)⁻¹ b a := by
  unfold curvatureWeight Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]

/-- The sum of the leverage weights equals the parameter dimension $p$ whenever
$\mathbf{J}^T \mathbf{J}$ is invertible: $\sum_{i=1}^n w_{1,i} = \mathrm{tr}(P) = p$. -/
theorem sum_leverageWeight_eq_card {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J)) :
    ∑ i : Fin n, leverageWeight J i = (p : ℝ) := by
  have hsum : ∑ i : Fin n, Matrix.vecMulVec (J i) (J i) = Jᵀ * J := by
    ext j k
    simp [Matrix.sum_apply, Matrix.vecMulVec, Matrix.mul_apply]
  have hlin : ∑ i : Fin n, leverageWeight J i =
      Matrix.trace ((∑ i : Fin n, Matrix.vecMulVec (J i) (J i)) * (Jᵀ * J)⁻¹) := by
    unfold leverageWeight
    rw [Finset.sum_mul, ← Matrix.trace_sum]
  rw [hlin, hsum, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ),
    Matrix.trace_one, Fintype.card_fin]

end ModelAndEquations

section InvarianceRemarks

variable {n p : ℕ} {α : Type*}

/-- Multi-segment quasi-likelihood estimating function with segment-specific relative errors
$\sigma_1, \sigma_2$ from Section 6. When $\sigma_1 = \sigma_2 = \sigma \ne 0$,
setting this to zero is equivalent to the unweighted combined QL estimating equation. -/
noncomputable def qlTwoSegmentEstimatingEq (f₁ f₂ : α → (Fin p → ℝ) → ℝ)
    (x₁ : Fin n → α) (y₁ : Fin n → ℝ) (x₂ : Fin n → α) (y₂ : Fin n → ℝ)
    (σ₁ σ₂ : ℝ) (θ : Fin p → ℝ) (k : Fin p) : ℝ :=
  (1 / σ₁ ^ 2) * qlEstimatingEq f₁ x₁ y₁ θ k + (1 / σ₂ ^ 2) * qlEstimatingEq f₂ x₂ y₂ θ k

theorem qlTwoSegmentEstimatingEq_eq_zero_iff_of_common_sigma
    (f₁ f₂ : α → (Fin p → ℝ) → ℝ)
    (x₁ : Fin n → α) (y₁ : Fin n → ℝ) (x₂ : Fin n → α) (y₂ : Fin n → ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (θ : Fin p → ℝ) (k : Fin p) :
    qlTwoSegmentEstimatingEq f₁ f₂ x₁ y₁ x₂ y₂ σ σ θ k = 0 ↔
      qlEstimatingEq f₁ x₁ y₁ θ k + qlEstimatingEq f₂ x₂ y₂ θ k = 0 := by
  unfold qlTwoSegmentEstimatingEq
  have hfac : (1 / σ ^ 2) * qlEstimatingEq f₁ x₁ y₁ θ k +
      (1 / σ ^ 2) * qlEstimatingEq f₂ x₂ y₂ θ k =
      (1 / σ ^ 2) * (qlEstimatingEq f₁ x₁ y₁ θ k + qlEstimatingEq f₂ x₂ y₂ θ k) := by ring
  rw [hfac, mul_eq_zero]
  simp [hσ]

/-- Section 6: Under a smooth reparametrization $\theta = \phi(\eta)$ with
Jacobian matrix $D\phi(\eta)$, the QL estimating equation transforms covariantly by $D\phi(\eta)^T$,
so its critical points are invariant under invertible reparametrizations. -/
theorem qlEstimatingEq_reparam (f : α → (Fin p → ℝ) → ℝ) (φ : (Fin p → ℝ) → (Fin p → ℝ))
    (x : Fin n → α) (y : Fin n → ℝ) (η : Fin p → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f (x i)) (φ η))
    (hφ : DifferentiableAt ℝ φ η) (j : Fin p) :
    qlEstimatingEq (fun a u ↦ f a (φ u)) x y η j =
      ∑ k : Fin p, fderiv ℝ φ η (Pi.single j 1) k * qlEstimatingEq f x y (φ η) k := by
  unfold qlEstimatingEq paramGrad
  have hchain (i : Fin n) :
      fderiv ℝ (fun u ↦ f (x i) (φ u)) η (Pi.single j 1) =
        ∑ k : Fin p, fderiv ℝ φ η (Pi.single j 1) k * fderiv ℝ (f (x i)) (φ η) (Pi.single k 1) := by
    have hcomp : fderiv ℝ (fun u ↦ f (x i) (φ u)) η =
        (fderiv ℝ (f (x i)) (φ η)).comp (fderiv ℝ φ η) :=
      fderiv_comp η (hf i) hφ
    rw [hcomp, ContinuousLinearMap.comp_apply]
    set v : Fin p → ℝ := fderiv ℝ φ η (Pi.single j 1)
    have hv : v = ∑ k : Fin p, v k • Pi.single k 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  simp_rw [hchain, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Section 6: Under a smooth reparametrization $\theta = \phi(\eta)$, the
WLS estimating equation transforms covariantly by $D\phi(\eta)^T$, so WLS estimates are invariant
under invertible reparametrizations. -/
theorem wlsEstimatingEq_reparam (f : α → (Fin p → ℝ) → ℝ) (φ : (Fin p → ℝ) → (Fin p → ℝ))
    (x : Fin n → α) (y : Fin n → ℝ) (η : Fin p → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f (x i)) (φ η))
    (hφ : DifferentiableAt ℝ φ η) (j : Fin p) :
    wlsEstimatingEq (fun a u ↦ f a (φ u)) x y η j =
      ∑ k : Fin p, fderiv ℝ φ η (Pi.single j 1) k * wlsEstimatingEq f x y (φ η) k := by
  unfold wlsEstimatingEq paramGrad
  have hchain (i : Fin n) :
      fderiv ℝ (fun u ↦ f (x i) (φ u)) η (Pi.single j 1) =
        ∑ k : Fin p, fderiv ℝ φ η (Pi.single j 1) k * fderiv ℝ (f (x i)) (φ η) (Pi.single k 1) := by
    have hcomp : fderiv ℝ (fun u ↦ f (x i) (φ u)) η =
        (fderiv ℝ (f (x i)) (φ η)).comp (fderiv ℝ φ η) :=
      fderiv_comp η (hf i) hφ
    rw [hcomp, ContinuousLinearMap.comp_apply]
    set v : Fin p → ℝ := fderiv ℝ φ η (Pi.single j 1)
    have hv : v = ∑ k : Fin p, v k • Pi.single k 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  simp_rw [hchain, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end InvarianceRemarks

section SaturatingExponentialModel

/-- Saturating exponential dose-response model
$f(x, (\alpha_1, \alpha_2, \alpha_3)) = \alpha_1 (1 - \exp(-(x + \alpha_2)/\alpha_3))$
used in Section 4 and Section 5. -/
noncomputable def saturatingExpResponse (x : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  θ 0 * (1 - Real.exp (-(x + θ 1) / θ 2))

theorem saturatingExpResponse_pos {x : ℝ} {θ : Fin 3 → ℝ}
    (h0 : 0 < θ 0) (h2 : 0 < θ 2) (hx : 0 < x + θ 1) :
    0 < saturatingExpResponse x θ := by
  unfold saturatingExpResponse
  have hneg : -(x + θ 1) / θ 2 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hx) h2
  have hexp : Real.exp (-(x + θ 1) / θ 2) < 1 := Real.exp_lt_one_iff.mpr hneg
  exact mul_pos h0 (sub_pos.mpr hexp)

/-- Concrete non-degenerate intended-domain witness: for the saturating exponential curve with
$\theta = (1, 1, 1)$ at doses $x = (0, 1, 2)$, the normalized Jacobian $\mathbf{J}$ has full
column rank and $\mathbf{J}^T \mathbf{J}$ is symmetric positive definite (`Matrix.PosDef`). -/
theorem saturatingExp_intended_domain_posDef :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let θ : Fin 3 → ℝ := ![1, 1, 1]
    let J : Matrix (Fin 3) (Fin 3) ℝ := logJacobian saturatingExpResponse x θ
    (∀ i, 0 < saturatingExpResponse (x i) θ) ∧ (Jᵀ * J).PosDef := by
  intro x θ J
  have hx0 : 0 < saturatingExpResponse (x 0) θ := by
    apply saturatingExpResponse_pos <;> simp [x, θ]
  have hx1 : 0 < saturatingExpResponse (x 1) θ := by
    apply saturatingExpResponse_pos <;> simp [x, θ]
  have hx2 : 0 < saturatingExpResponse (x 2) θ := by
    apply saturatingExpResponse_pos
    · simp [θ]
    · simp [θ]
    · simp [x, θ]; norm_num
  refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩
  suffices hinj : ∀ u v : Fin 3 → ℝ, J *ᵥ u = J *ᵥ v → u = v by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_conjTranspose_mul_self J) ?_
    intro u hu
    have hJu : J *ᵥ u ≠ 0 := fun h ↦ hu (hinj u 0 (h.trans (Matrix.mulVec_zero J).symm))
    have hquad : star u ⬝ᵥ (Jᵀ * J) *ᵥ u = ∑ i : Fin 3, (J *ᵥ u) i ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [hquad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hJu
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  intro u v huv
  have hderiv (a : ℝ) :
      ∀ k : Fin 3, paramGrad saturatingExpResponse a θ k =
        match k with
        | 0 => 1 - Real.exp (-(a + 1))
        | 1 => Real.exp (-(a + 1))
        | 2 => -(a + 1) * Real.exp (-(a + 1)) := by
    intro k
    have hline : HasDerivAt (fun t : ℝ ↦ saturatingExpResponse a (θ + t • Pi.single k 1))
        (match k with
        | 0 => 1 - Real.exp (-(a + 1))
        | 1 => Real.exp (-(a + 1))
        | 2 => -(a + 1) * Real.exp (-(a + 1))) 0 := by
      fin_cases k <;> dsimp only
      · change HasDerivAt (fun t : ℝ ↦ saturatingExpResponse a (θ + t • Pi.single 0 1)) _ 0
        have hsimp : (fun t : ℝ ↦ saturatingExpResponse a (θ + t • Pi.single 0 1)) =
            fun t : ℝ ↦ (1 + t) * (1 - Real.exp (-(a + 1))) := by
          ext t; simp [saturatingExpResponse, θ]
        rw [hsimp]
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (1 - Real.exp (-(a + 1)))
      · change HasDerivAt (fun t : ℝ ↦ saturatingExpResponse a (θ + t • Pi.single 1 1)) _ 0
        have hsimp : (fun t : ℝ ↦ saturatingExpResponse a (θ + t • Pi.single 1 1)) =
            fun t : ℝ ↦ 1 - Real.exp (-(a + 1 + t)) := by
          ext t; simp [saturatingExpResponse, θ]; ring_nf
        rw [hsimp]
        have h1 : HasDerivAt (fun t : ℝ ↦ -(a + 1 + t)) (-1) 0 := by
          convert ((hasDerivAt_id (0 : ℝ)).const_add (a + 1)).neg using 1
          ext t; simp
        convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp using 1
        simp
      · change HasDerivAt (fun t : ℝ ↦ saturatingExpResponse a (θ + t • Pi.single 2 1)) _ 0
        have hsimp : (fun t : ℝ ↦ saturatingExpResponse a (θ + t • Pi.single 2 1)) =
            fun t : ℝ ↦ 1 - Real.exp (-(a + 1) / (1 + t)) := by
          ext t; simp [saturatingExpResponse, θ]
        rw [hsimp]
        have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 0 := by
          convert (hasDerivAt_id (0 : ℝ)).const_add 1 using 1
          ext t; simp
        have hdiv : HasDerivAt (fun t : ℝ ↦ -(a + 1) / (1 + t)) ((a + 1) / (1 + 0) ^ 2) 0 := by
          convert (hasDerivAt_const (0 : ℝ) (-(a + 1))).div hd (by norm_num) using 1
          ring
        have hexp := hdiv.exp
        have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp
        convert hsub using 1
        simp; ring
    have hdiff : DifferentiableAt ℝ (saturatingExpResponse a) θ := by
      unfold saturatingExpResponse
      have h0 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 0) θ :=
        differentiableAt_pi.mp differentiableAt_id 0
      have h1 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ -(a + u 1)) θ :=
        ((differentiableAt_pi.mp differentiableAt_id 1).const_add a).neg
      have h2 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 2) θ :=
        differentiableAt_pi.mp differentiableAt_id 2
      have hne2 : (fun u : Fin 3 → ℝ ↦ u 2) θ ≠ 0 := by simp [θ]
      have hdiv : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ -(a + u 1) / u 2) θ := by
        convert h1.mul (h2.inv hne2) using 1
        ext u; simp [div_eq_mul_inv]
      exact h0.mul ((differentiableAt_const 1).sub hdiv.exp)
    have hcomp : HasDerivAt (fun t : ℝ ↦ saturatingExpResponse a (θ + t • Pi.single k 1))
        (fderiv ℝ (saturatingExpResponse a) θ (Pi.single k 1)) 0 := by
      have hline' : HasDerivAt (fun t : ℝ ↦ θ + t • Pi.single k 1) (Pi.single k 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1)).const_add θ
      have hf0 : HasFDerivAt (saturatingExpResponse a)
          (fderiv ℝ (saturatingExpResponse a) θ) (θ + (0 : ℝ) • Pi.single k 1) := by
        simpa using hdiff.hasFDerivAt
      exact hf0.comp_hasDerivAt 0 hline'
    exact hcomp.unique hline
  have hrow (i : Fin 3) (k : Fin 3) :
      J i k * saturatingExpResponse (x i) θ = paramGrad saturatingExpResponse (x i) θ k := by
    have hne : saturatingExpResponse (x i) θ ≠ 0 := by
      fin_cases i
      · exact hx0.ne'
      · exact hx1.ne'
      · exact hx2.ne'
    simp [J, logJacobian, logGrad, div_mul_cancel₀ _ hne]
  have heq (i : Fin 3) : (J *ᵥ u) i * saturatingExpResponse (x i) θ =
      (J *ᵥ v) i * saturatingExpResponse (x i) θ := by
    rw [congr_fun huv i]
  have hlin (i : Fin 3) :
      ∑ k : Fin 3, paramGrad saturatingExpResponse (x i) θ k * u k =
        ∑ k : Fin 3, paramGrad saturatingExpResponse (x i) θ k * v k := by
    have h1 : (J *ᵥ u) i * saturatingExpResponse (x i) θ =
        ∑ k : Fin 3, paramGrad saturatingExpResponse (x i) θ k * u k := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hrow i k]; ring
    have h2 : (J *ᵥ v) i * saturatingExpResponse (x i) θ =
        ∑ k : Fin 3, paramGrad saturatingExpResponse (x i) θ k * v k := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hrow i k]; ring
    rw [← h1, ← h2, heq i]
  have hd0 : (1 - Real.exp (-1)) * (u 0 - v 0) + Real.exp (-1) * (u 1 - v 1) -
      Real.exp (-1) * (u 2 - v 2) = 0 := by
    have h := hlin 0
    have hx_0 : x 0 = 0 := rfl
    simp only [Fin.sum_univ_three, hx_0] at h
    rw [hderiv 0 0, hderiv 0 1, hderiv 0 2] at h
    simp only [zero_add] at h
    linarith
  have hd1 : (1 - Real.exp (-2)) * (u 0 - v 0) + Real.exp (-2) * (u 1 - v 1) -
      2 * Real.exp (-2) * (u 2 - v 2) = 0 := by
    have h := hlin 1
    have hx_1 : x 1 = 1 := rfl
    simp only [Fin.sum_univ_three, hx_1] at h
    rw [hderiv 1 0, hderiv 1 1, hderiv 1 2] at h
    norm_num at h
    linarith
  have hd2 : (1 - Real.exp (-3)) * (u 0 - v 0) + Real.exp (-3) * (u 1 - v 1) -
      3 * Real.exp (-3) * (u 2 - v 2) = 0 := by
    have h := hlin 2
    have hx_2 : x 2 = 2 := rfl
    simp only [Fin.sum_univ_three, hx_2] at h
    rw [hderiv 2 0, hderiv 2 1, hderiv 2 2] at h
    norm_num at h
    linarith
  have he1 : (Real.exp 1 - 1) * (u 0 - v 0) + (u 1 - v 1) - (u 2 - v 2) = 0 := by
    have hmul : Real.exp 1 * ((1 - Real.exp (-1)) * (u 0 - v 0) + Real.exp (-1) * (u 1 - v 1) -
        Real.exp (-1) * (u 2 - v 2)) = 0 := by rw [hd0, mul_zero]
    have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hdist : Real.exp 1 * ((1 - Real.exp (-1)) * (u 0 - v 0) + Real.exp (-1) * (u 1 - v 1) -
        Real.exp (-1) * (u 2 - v 2)) =
        (Real.exp 1 - Real.exp 1 * Real.exp (-1)) * (u 0 - v 0) +
          (Real.exp 1 * Real.exp (-1)) * (u 1 - v 1) -
          (Real.exp 1 * Real.exp (-1)) * (u 2 - v 2) := by ring
    rw [hdist, hexp1] at hmul
    linarith
  have he2 : (Real.exp 2 - 1) * (u 0 - v 0) + (u 1 - v 1) - 2 * (u 2 - v 2) = 0 := by
    have hmul : Real.exp 2 * ((1 - Real.exp (-2)) * (u 0 - v 0) + Real.exp (-2) * (u 1 - v 1) -
        2 * Real.exp (-2) * (u 2 - v 2)) = 0 := by rw [hd1, mul_zero]
    have hexp2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
    have hdist : Real.exp 2 * ((1 - Real.exp (-2)) * (u 0 - v 0) + Real.exp (-2) * (u 1 - v 1) -
        2 * Real.exp (-2) * (u 2 - v 2)) =
        (Real.exp 2 - Real.exp 2 * Real.exp (-2)) * (u 0 - v 0) +
          (Real.exp 2 * Real.exp (-2)) * (u 1 - v 1) -
          2 * (Real.exp 2 * Real.exp (-2)) * (u 2 - v 2) := by ring
    rw [hdist, hexp2] at hmul
    linarith
  have he3 : (Real.exp 3 - 1) * (u 0 - v 0) + (u 1 - v 1) - 3 * (u 2 - v 2) = 0 := by
    have hmul : Real.exp 3 * ((1 - Real.exp (-3)) * (u 0 - v 0) + Real.exp (-3) * (u 1 - v 1) -
        3 * Real.exp (-3) * (u 2 - v 2)) = 0 := by rw [hd2, mul_zero]
    have hexp3 : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; simp
    have hdist : Real.exp 3 * ((1 - Real.exp (-3)) * (u 0 - v 0) + Real.exp (-3) * (u 1 - v 1) -
        3 * Real.exp (-3) * (u 2 - v 2)) =
        (Real.exp 3 - Real.exp 3 * Real.exp (-3)) * (u 0 - v 0) +
          (Real.exp 3 * Real.exp (-3)) * (u 1 - v 1) -
          3 * (Real.exp 3 * Real.exp (-3)) * (u 2 - v 2) := by ring
    rw [hdist, hexp3] at hmul
    linarith
  have hsecond : (Real.exp 3 - 2 * Real.exp 2 + Real.exp 1) * (u 0 - v 0) = 0 := by
    linarith
  have hpos_coeff : 0 < Real.exp 3 - 2 * Real.exp 2 + Real.exp 1 := by
    have hsq : Real.exp 3 - 2 * Real.exp 2 + Real.exp 1 = Real.exp 1 * (Real.exp 1 - 1) ^ 2 := by
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2, h3]; ring
    rw [hsq]
    exact mul_pos (Real.exp_pos 1)
      (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)))
  have hu0_sub : u 0 - v 0 = 0 := (mul_eq_zero.mp hsecond).resolve_left hpos_coeff.ne'
  rw [hu0_sub, mul_zero, zero_add] at he1 he2
  have hu2_sub : u 2 - v 2 = 0 := by linarith
  have hu1_sub : u 1 - v 1 = 0 := by linarith
  ext k
  fin_cases k
  · exact sub_eq_zero.mp hu0_sub
  · exact sub_eq_zero.mp hu1_sub
  · exact sub_eq_zero.mp hu2_sub

end SaturatingExponentialModel

end Papers.arxiv_1911_09680
