module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. V. Castelani, R. Lopes, W. V. I.
   Shirabayashi, F. N. C. Sobral, "A robust method based on LOVO functions for solving least
   squares problems", arXiv:1911.13078, https://arxiv.org/abs/1911.13078. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.Basic
public import PaperLib.Optimization.NonlinearProgramming.LowerOrderValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# LOVO Least-Squares Problem Setup, Active Sets, and Levenberg–Marquardt Model

Formalization of the Lower Order-Value Optimization (LOVO) least-squares problem setup,
combinatorial equivalence, active index sets, regularized Gauss–Newton quadratic model,
damped normal equations, step acceptance ratio, and Lipschitz-gradient bounded-level-set
assumptions from Sections 1–2 of Castelani–Lopes–Shirabayashi–Sobral (`arXiv:1911.13078`).

## Main declarations

- **Objectives & active sets**: `Papers.arxiv_1911_13078.modelResidual`,
  `Papers.arxiv_1911_13078.residualSq`, `Papers.arxiv_1911_13078.lovoLeastSquaresObj`,
  `Papers.arxiv_1911_13078.subsetResidualObj`, `Papers.arxiv_1911_13078.combLeastSquaresObj`,
  `Papers.arxiv_1911_13078.lovoLeastSquaresObj_eq_combLeastSquaresObj`,
  `Papers.arxiv_1911_13078.lovoLeastSquaresObj_card`,
  `Papers.arxiv_1911_13078.minimalSubsetFamily`.
- **Jacobians & gradients**: `Papers.arxiv_1911_13078.jacobianMatrix`,
  `Papers.arxiv_1911_13078.subsetJacobian`, `Papers.arxiv_1911_13078.subsetJacobianCLM`,
  `Papers.arxiv_1911_13078.hasGradientAt_subsetResidualObj`,
  `Papers.arxiv_1911_13078.gradient_subsetResidualObj`.
- **Quadratic model, LM step & ratio**: `Papers.arxiv_1911_13078.lovoQuadModel`,
  `Papers.arxiv_1911_13078.lovoQuadModel_zero_eq_combLeastSquaresObj`,
  `Papers.arxiv_1911_13078.lovoLMStep`, `Papers.arxiv_1911_13078.isMinOn_lovoQuadModel_iff`,
  `Papers.arxiv_1911_13078.lovoRatio`.
- **Standing smoothness & compactness assumption**:
  `Papers.arxiv_1911_13078.HasLipschitzGradLevelSet`,
  `Papers.arxiv_1911_13078.isCompact_lovoLeastSquaresLevelSet`,
  `Papers.arxiv_1911_13078.exists_jacobian_norm_bound_on_levelSet`,
  `Papers.arxiv_1911_13078.exists_uniform_lipschitz_grad_on_levelSet`.

## Source correspondence

- `clss.tex`:
  - Section 1, equations `\eqref{eq:lovo_order}`–`\eqref{eq:lovo_pro1}` and
    `\eqref{eq:lovo_main}`: `modelResidual`, `residualSq`, `lovoLeastSquaresObj`.
  - Section 2, equations `\eqref{eq:lovo_fun_2}`,
    `\eqref{eq:lovo_fun_3}`, `\eqref{eq: lovo_fun_F}`, Definition (`clss.tex:274-277`),
    equations `\eqref{eq:alt_direc}`, `\eqref{eq:rho}`, and Assumption `\ref{hip:lips-cont-lovo}`:
    `subsetResidualObj`, `combLeastSquaresObj`, `minimalSubsetFamily`, `lovoQuadModel`,
    `lovoLMStep`, `lovoRatio`, and `HasLipschitzGradLevelSet`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped Topology RealInnerProductSpace

namespace Optimization
export PaperLib.Optimization (
  subsampledVec subsampledVec_apply subsampledMatrix subsampledMatrix_apply
  lmGrad lmGrad_def lmGrad_apply hasGradientAt_half_norm_sq
  lmQuadModel lmQuadModel_zero lmQuadModel_def isMinOn_lmQuadModel_iff
  lmQuadModel_zero_sub_lmStep lmQuadModel_lmStep_lt_zero
  lmStep lmMatrix lmMatrix_mulVec_lmStep lmStep_eq_of_mulVec
  lmMatrix_dotProduct_mulVec dotProduct_lmGrad_lmStep_eq)
end Optimization

namespace Papers.arxiv_1911_13078

/-! ### 1. Residual Maps and LOVO Objectives -/

section Objectives

variable {m n r : ℕ}

/-- Data-fitting residual vector `F(x) = (y_i - φ(x, t_i))_{i=1}^r` for a parametric model
`φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ` and dataset `(t, y)`. -/
def modelResidual (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : Fin r → EuclideanSpace ℝ (Fin m)) (y : Fin r → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦ y i - φ x (t i)

/-- Definitional formula for `modelResidual`. -/
theorem modelResidual_def (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : Fin r → EuclideanSpace ℝ (Fin m)) (y : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    modelResidual φ t y x = WithLp.toLp 2 fun i ↦ y i - φ x (t i) := by rfl

/-- Coordinate evaluation of `modelResidual`. -/
@[simp, grind =]
theorem modelResidual_apply (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : Fin r → EuclideanSpace ℝ (Fin m)) (y : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin r) :
    modelResidual φ t y x i = y i - φ x (t i) := by rfl

/-- Least-squares component residual `R_i(x) = (1 / 2) * (F_i(x))^2`. -/
noncomputable def residualSq (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (i : Fin r) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (F x i) ^ 2

/-- Definitional formula for `residualSq`. -/
theorem residualSq_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (i : Fin r) (x : EuclideanSpace ℝ (Fin n)) :
    residualSq F i x = (1 / 2 : ℝ) * (F x i) ^ 2 := by rfl

/-- Coordinate evaluation of `residualSq`. -/
@[simp, grind =]
theorem residualSq_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (i : Fin r) (x : EuclideanSpace ℝ (Fin n)) :
    residualSq F i x = (1 / 2 : ℝ) * (F x i) ^ 2 := by rfl

/-- Every squared residual component `residualSq F i x` is nonnegative. -/
theorem residualSq_nonneg (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (i : Fin r) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ residualSq F i x := by
  rw [residualSq_apply]
  positivity

/-- Continuity of each component residual `residualSq F i` when `F` is continuous. -/
theorem continuous_residualSq {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    (hF : Continuous F) (i : Fin r) : Continuous (residualSq F i) := by
  have hi : Continuous (fun x ↦ F x i) := (EuclideanSpace.proj i).continuous.comp hF
  have hfn : residualSq F i = fun x ↦ (1 / 2 : ℝ) * (F x i) ^ 2 := funext (residualSq_apply F i)
  rw [hfn]
  fun_prop

/-- Ordered LOVO least-squares objective `S_p(x) = ∑_{k=1}^p R_{i_k(x)}(x)`. -/
noncomputable def lovoLeastSquaresObj (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.lovoObj (residualSq F) p x

/-- Definitional formula for `lovoLeastSquaresObj`. -/
theorem lovoLeastSquaresObj_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    lovoLeastSquaresObj F p x = Optimization.lovoObj (residualSq F) p x := by rfl

/-- Subset objective `f_C(x) = ∑ i ∈ C, R_i(x)` for a subset `C : Finset (Fin r)`. -/
noncomputable def subsetResidualObj (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.subsetValueSum (fun i ↦ residualSq F i x) C

/-- Definitional formula for `subsetResidualObj`. -/
theorem subsetResidualObj_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    subsetResidualObj F C x = ∑ i ∈ C, (1 / 2 : ℝ) * (F x i) ^ 2 := by
  rw [subsetResidualObj, Optimization.subsetValueSum_def]
  rfl

/-- Nonnegativity of `subsetResidualObj F C x`. -/
theorem subsetResidualObj_nonneg (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ subsetResidualObj F C x := by
  rw [subsetResidualObj_def]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- Restricted residual vector `F_C(x) : C → ℝ` on subset `C`. -/
def subsetResidualVec (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) : C → ℝ :=
  Optimization.subsampledVec (F x).ofLp C

/-- Definitional formula for `subsetResidualVec`. -/
theorem subsetResidualVec_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    subsetResidualVec F C x = Optimization.subsampledVec (F x).ofLp C := by rfl

/-- Coordinate evaluation of `subsetResidualVec`. -/
@[simp, grind =]
theorem subsetResidualVec_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (i : C) :
    subsetResidualVec F C x i = F x i.1 := by rfl

/-- Expression `f_C(x) = (1 / 2) * ‖WithLp.toLp 2 (F_C(x))‖^2`. -/
theorem subsetResidualObj_eq_half_norm_sq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    subsetResidualObj F C x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (subsetResidualVec F C x)‖ ^ 2 := by
  rw [subsetResidualObj_def, EuclideanSpace.real_norm_sq_eq]
  simp only [subsetResidualVec_apply]
  rw [← Finset.mul_sum]
  congr 1
  exact (Finset.sum_coe_sort C fun i ↦ (F x i) ^ 2).symm

/-- Dot-product form `f_C(x) = (1 / 2) * (F_C(x) ⬝ᵥ F_C(x))`. -/
theorem subsetResidualObj_eq_half_dotProduct
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    subsetResidualObj F C x =
      (1 / 2 : ℝ) * (subsetResidualVec F C x ⬝ᵥ subsetResidualVec F C x) := by
  rw [subsetResidualObj_eq_half_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

/-- Continuity of `subsetResidualObj F C` when `F` is continuous. -/
theorem continuous_subsetResidualObj {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    (hF : Continuous F) (C : Finset (Fin r)) : Continuous (subsetResidualObj F C) := by
  have hfn : subsetResidualObj F C = fun x ↦ ∑ i ∈ C, residualSq F i x := by
    ext x
    rw [subsetResidualObj_def]
    rfl
  rw [hfn]
  have hrc : ∀ i, Continuous (residualSq F i) := continuous_residualSq hF
  fun_prop

/-- Combinatorial LOVO objective `f_{min}(x) = min_{|C| = p} f_C(x)`. -/
noncomputable def combLeastSquaresObj (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.lovoCombObj (residualSq F) p x

/-- Definitional formula for `combLeastSquaresObj`. -/
theorem combLeastSquaresObj_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    combLeastSquaresObj F p x = Optimization.lovoCombObj (residualSq F) p x := by rfl

/-- Equivalence `S_p(x) = f_{min}(x)` whenever `p ≤ r`. -/
theorem lovoLeastSquaresObj_eq_combLeastSquaresObj
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) {p : ℕ} (hp : p ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) :
    lovoLeastSquaresObj F p x = combLeastSquaresObj F p x := by
  rw [lovoLeastSquaresObj_def, combLeastSquaresObj_def]
  exact Optimization.lovoObj_eq_lovoCombObj (residualSq F) (by simpa using hp) x

/-- Classical least-squares specialization (`p = r`): `S_r(x) = (1 / 2) * ‖F x‖ ^ 2`. -/
theorem lovoLeastSquaresObj_card
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) :
    lovoLeastSquaresObj F r x = (1 / 2 : ℝ) * ‖F x‖ ^ 2 := by
  rw [lovoLeastSquaresObj_def, Optimization.lovoObj_def,
    Optimization.orderValueSum_of_card_le _ (by simp),
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [residualSq_apply]

/-- Upper bound `f_{min}(x) ≤ f_C(x)` for every `p`-subset `C`. -/
theorem combLeastSquaresObj_le_subsetResidualObj
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) {p : ℕ} (hp : p ≤ r)
    {C : Finset (Fin r)} (hC : C ∈ (Finset.univ : Finset (Fin r)).powersetCard p)
    (x : EuclideanSpace ℝ (Fin n)) :
    combLeastSquaresObj F p x ≤ subsetResidualObj F C x := by
  rw [combLeastSquaresObj_def, subsetResidualObj_def]
  exact Optimization.lovoCombObj_le_sum (residualSq F) (by simpa using hp) hC x

/-- Nonnegativity of `combLeastSquaresObj F p x`. -/
theorem combLeastSquaresObj_nonneg (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ combLeastSquaresObj F p x := by
  rw [combLeastSquaresObj_def]
  exact Optimization.lovoCombObj_nonneg (residualSq_nonneg F) p x

/-- Continuity of `combLeastSquaresObj F p` when `F` is continuous. -/
theorem continuous_combLeastSquaresObj {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    (hF : Continuous F) (p : ℕ) : Continuous (combLeastSquaresObj F p) := by
  have hfn : combLeastSquaresObj F p = Optimization.lovoCombObj (residualSq F) p := by
    ext x
    rw [combLeastSquaresObj_def]
  rw [hfn]
  exact Optimization.continuous_lovoCombObj (continuous_residualSq hF) p

/-- Continuity of `lovoLeastSquaresObj F p` when `F` is continuous (`p ≤ r`). -/
theorem continuous_lovoLeastSquaresObj {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    (hF : Continuous F) {p : ℕ} (hp : p ≤ r) :
    Continuous (lovoLeastSquaresObj F p) := by
  have heq : lovoLeastSquaresObj F p = combLeastSquaresObj F p :=
    funext (lovoLeastSquaresObj_eq_combLeastSquaresObj F hp)
  rw [heq]
  exact continuous_combLeastSquaresObj hF p

/-- Minimal active index-subset family `I_{min}(x)` at `x`. -/
noncomputable def minimalSubsetFamily (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Finset (Finset (Fin r)) :=
  Optimization.lovoMinimalSet (residualSq F) p x

/-- Membership characterization for `minimalSubsetFamily`. -/
@[simp, grind =]
theorem mem_minimalSubsetFamily_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    {p : ℕ} {x : EuclideanSpace ℝ (Fin n)} {C : Finset (Fin r)} :
    C ∈ minimalSubsetFamily F p x ↔
      C ∈ (Finset.univ : Finset (Fin r)).powersetCard p ∧
        combLeastSquaresObj F p x = subsetResidualObj F C x := by
  rw [minimalSubsetFamily, Optimization.mem_lovoMinimalSet_iff, combLeastSquaresObj_def,
    subsetResidualObj_def]
  rfl

/-- Nonemptiness of `I_{min}(x)` whenever `p ≤ r`. -/
theorem minimalSubsetFamily_nonempty (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    {p : ℕ} (hp : p ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    (minimalSubsetFamily F p x).Nonempty := by
  rw [minimalSubsetFamily]
  exact Optimization.lovoMinimalSet_nonempty (residualSq F) (by simpa using hp) x

/-- Compactness of a bounded level set `C(x₀)` for continuous `F`. -/
theorem isCompact_lovoLeastSquaresLevelSet
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} (hF : Continuous F)
    {p : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded (Optimization.lovoLevelSet (residualSq F) p x₀)) :
    IsCompact (Optimization.lovoLevelSet (residualSq F) p x₀) :=
  Optimization.isCompact_lovoLevelSet (continuous_residualSq hF) hbdd

end Objectives

/-! ### 2. Jacobians, Subset Gradients, Quadratic Models, and LM Steps -/

section JacobiansAndLM

variable {n r : ℕ}

/-- Full Jacobian matrix `J(x) ∈ ℝ^{r × n}` of `F : ℝⁿ → ℝʳ` with respect to standard bases. -/
noncomputable def jacobianMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin r) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin r) ℝ).toBasis (fderiv ℝ F x).toLinearMap

/-- Definitional formula for `jacobianMatrix`. -/
theorem jacobianMatrix_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin r) ℝ).toBasis (fderiv ℝ F x).toLinearMap := by rfl

/-- Subset Jacobian matrix `J_C(x) ∈ ℝ^{C × n}` obtained by restricting rows to `C`. -/
noncomputable def subsetJacobian (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) : Matrix C (Fin n) ℝ :=
  Optimization.subsampledMatrix (jacobianMatrix F x) C

/-- Definitional formula for `subsetJacobian`. -/
theorem subsetJacobian_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    subsetJacobian F C x = Optimization.subsampledMatrix (jacobianMatrix F x) C := by rfl

/-- Subset Jacobian as a continuous linear map
`EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ C`. -/
noncomputable def subsetJacobianCLM (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ C :=
  (Matrix.toEuclideanLin (subsetJacobian F C x)).toContinuousLinearMap

/-- Definitional formula for `subsetJacobianCLM`. -/
theorem subsetJacobianCLM_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    subsetJacobianCLM F C x =
      (Matrix.toEuclideanLin (subsetJacobian F C x)).toContinuousLinearMap := by rfl

/-- Action of `subsetJacobianCLM` in coordinates. -/
theorem subsetJacobianCLM_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x d : EuclideanSpace ℝ (Fin n)) :
    (subsetJacobianCLM F C x d).ofLp = subsetJacobian F C x *ᵥ d.ofLp := by
  rw [subsetJacobianCLM_def]
  simp [Matrix.toLpLin_apply]

private noncomputable def projSubsetCLM (C : Finset (Fin r)) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ C :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (Optimization.subsampledVec y.ofLp C)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma norm_projSubsetCLM_le (C : Finset (Fin r)) (y : EuclideanSpace ℝ (Fin r)) :
    ‖projSubsetCLM C y‖ ≤ ‖y‖ := by
  have hsq : ‖projSubsetCLM C y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hcoe :
        (∑ i : C, ((projSubsetCLM C y).ofLp i) ^ 2) = ∑ i ∈ C, (y.ofLp i) ^ 2 := by
      have hterm : ∀ i : C, (projSubsetCLM C y).ofLp i = y.ofLp i.1 := fun i ↦ by
        change Optimization.subsampledVec y.ofLp C i = y.ofLp i.1
        rw [Optimization.subsampledVec_apply]
      simp_rw [hterm]
      exact Finset.sum_coe_sort C fun i ↦ (y.ofLp i) ^ 2
    rw [hcoe]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (y.ofLp i)
  nlinarith [norm_nonneg (projSubsetCLM C y), norm_nonneg y]

private lemma subsetJacobianCLM_eq_comp_fderiv
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    subsetJacobianCLM F C x = (projSubsetCLM C).comp (fderiv ℝ F x) := by
  ext d i
  rw [ContinuousLinearMap.comp_apply]
  have hd_expand : d = ∑ j : Fin n, d.ofLp j • EuclideanSpace.basisFun (Fin n) ℝ j := by
    simpa [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr d).symm
  have h1 :
      (subsetJacobianCLM F C x d).ofLp i =
        ∑ j : Fin n, subsetJacobian F C x i j * d.ofLp j := by
    rw [subsetJacobianCLM_apply]
    simp [Matrix.mulVec, dotProduct]
  have h2 :
      ((projSubsetCLM C) (fderiv ℝ F x d)).ofLp i =
        ∑ j : Fin n,
          (fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i.1 * d.ofLp j := by
    have hP_eval :
        ((projSubsetCLM C) (fderiv ℝ F x d)).ofLp i =
          EuclideanSpace.proj i.1 (fderiv ℝ F x d) := rfl
    rw [hP_eval]
    conv_lhs => rw [hd_expand, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [subsetJacobian_def, Optimization.subsampledMatrix_apply, jacobianMatrix_def,
    LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
  rfl

/-- Operator-norm bound `‖subsetJacobianCLM F C x‖ ≤ ‖fderiv ℝ F x‖`. -/
theorem norm_subsetJacobianCLM_le_fderiv
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖subsetJacobianCLM F C x‖ ≤ ‖fderiv ℝ F x‖ := by
  rw [subsetJacobianCLM_eq_comp_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun d ↦ ?_
  calc
    ‖(projSubsetCLM C) (fderiv ℝ F x d)‖ ≤ ‖fderiv ℝ F x d‖ := norm_projSubsetCLM_le C _
    _ ≤ ‖fderiv ℝ F x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _

/-- Matrix-gradient vector `lmGrad J_C(x) F_C(x) = J_C(x)ᵀ *ᵥ F_C(x)`. -/
noncomputable def lovoLMGrad (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  Optimization.lmGrad (subsetJacobian F C x) (subsetResidualVec F C x)

/-- Definitional formula for `lovoLMGrad`. -/
theorem lovoLMGrad_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) :
    lovoLMGrad F C x =
      Optimization.lmGrad (subsetJacobian F C x) (subsetResidualVec F C x) := by rfl

/-- Exact gradient theorem: whenever `F` is differentiable at `x`, `subsetResidualObj F C` has
gradient `WithLp.toLp 2 (J_C(x)ᵀ *ᵥ F_C(x))` at `x`. -/
theorem hasGradientAt_subsetResidualObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (C : Finset (Fin r)) :
    HasGradientAt (subsetResidualObj F C) (WithLp.toLp 2 (lovoLMGrad F C x)) x := by
  let P := projSubsetCLM C
  have hcomp : HasFDerivAt (fun z ↦ P (F z)) (P.comp (fderiv ℝ F x)) x :=
    P.hasFDerivAt.comp x hF.hasFDerivAt
  have hJ :
      subsetJacobian F C x =
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun C ℝ).toBasis (P.comp (fderiv ℝ F x)).toLinearMap := by
    ext i j
    rw [subsetJacobian_def, Optimization.subsampledMatrix_apply, jacobianMatrix_def]
    simp_rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
    rfl
  have hgrad := Optimization.hasGradientAt_half_norm_sq hcomp hJ
  have heq : (fun z ↦ (1 / 2 : ℝ) * ‖P (F z)‖ ^ 2) = subsetResidualObj F C := by
    ext z
    rw [subsetResidualObj_eq_half_norm_sq]
    congr 1
  have hp_vec : (P (F x)).ofLp = subsetResidualVec F C x := by
    ext i
    rfl
  rw [heq, hp_vec] at hgrad
  simpa only [lovoLMGrad_def, Optimization.lmGrad_def] using hgrad

/-- Value of `gradient (subsetResidualObj F C) x` when `F` is differentiable at `x`. -/
theorem gradient_subsetResidualObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (C : Finset (Fin r)) :
    gradient (subsetResidualObj F C) x = WithLp.toLp 2 (lovoLMGrad F C x) :=
  (hasGradientAt_subsetResidualObj hF C).gradient

/-- Continuity of `x ↦ gradient (subsetResidualObj F C) x` when `F` is `C¹`. -/
theorem continuous_gradient_subsetResidualObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} (hF : ContDiff ℝ 1 F)
    (C : Finset (Fin r)) : Continuous (gradient (subsetResidualObj F C)) := by
  have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hFc : Continuous F := hF.continuous
  have hdiff : ∀ x, DifferentiableAt ℝ F x := fun x ↦ hF.differentiable one_ne_zero x
  have heq : gradient (subsetResidualObj F C) = fun x ↦ WithLp.toLp 2 (lovoLMGrad F C x) :=
    funext fun x ↦ gradient_subsetResidualObj (hdiff x) C
  rw [heq]
  have hlin : Continuous (fun x ↦ lovoLMGrad F C x) := by
    rw [continuous_pi_iff]
    intro j
    have hcoord : (fun x ↦ lovoLMGrad F C x j) =
        fun x ↦ ∑ i : C, (fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i.1 *
          F x i.1 := by
      ext x
      rw [lovoLMGrad_def, Optimization.lmGrad_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [subsetJacobian_def, Optimization.subsampledMatrix_apply, jacobianMatrix_def,
        LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
      rfl
    rw [hcoord]
    have hterm : ∀ i : C, Continuous (fun x ↦
        (fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i.1 * F x i.1) := fun i ↦ by
      have hJ : Continuous (fun x ↦
          (fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ j)).ofLp i.1) :=
        (EuclideanSpace.proj i.1).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin r))
            (EuclideanSpace.basisFun (Fin n) ℝ j)).continuous.comp hfd)
      have hFi : Continuous (fun x ↦ F x i.1) := (EuclideanSpace.proj i.1).continuous.comp hFc
      exact hJ.mul hFi
    fun_prop
  exact (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.continuous_of_finiteDimensional.comp hlin

/-- Levenberg–Marquardt quadratic model `m_{k,C}(d) = (1/2)‖F_C(x) + J_C(x) d‖² + (γ/2)‖d‖²`. -/
noncomputable def lovoQuadModel (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.lmQuadModel (subsetJacobian F C x) (subsetResidualVec F C x) γ d.ofLp

/-- Definitional formula for `lovoQuadModel`. -/
theorem lovoQuadModel_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    lovoQuadModel F C x γ d =
      Optimization.lmQuadModel (subsetJacobian F C x) (subsetResidualVec F C x) γ d.ofLp := by
  rfl

/-- At `d = 0`, `lovoQuadModel F C x γ 0 = subsetResidualObj F C x`. -/
@[simp, grind =]
theorem lovoQuadModel_zero (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    lovoQuadModel F C x γ 0 = subsetResidualObj F C x := by
  rw [lovoQuadModel_def, subsetResidualObj_eq_half_dotProduct]
  simp [Optimization.lmQuadModel_zero]

/-- For `C ∈ I_{min}(x)`, `m_{k,C}(0) = f_{min}(x)`. -/
theorem lovoQuadModel_zero_eq_combLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {C : Finset (Fin r)}
    (hC : C ∈ minimalSubsetFamily F p x) (γ : ℝ) :
    lovoQuadModel F C x γ 0 = combLeastSquaresObj F p x := by
  rw [lovoQuadModel_zero, (mem_minimalSubsetFamily_iff F).mp hC |>.2]

/-- Expanded norm form of `lovoQuadModel`. -/
theorem lovoQuadModel_eq_half_norm_sq (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    lovoQuadModel F C x γ d =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (subsetResidualVec F C x) + subsetJacobianCLM F C x d‖ ^ 2 +
        (γ / 2) * ‖d‖ ^ 2 := by
  rw [lovoQuadModel_def, Optimization.lmQuadModel_def, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have h1 :
      ‖WithLp.toLp 2 (subsetResidualVec F C x) + subsetJacobianCLM F C x d‖ ^ 2 =
        (subsetResidualVec F C x + subsetJacobian F C x *ᵥ d.ofLp) ⬝ᵥ
          (subsetResidualVec F C x + subsetJacobian F C x *ᵥ d.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.add_apply, dotProduct, pow_two]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [subsetJacobianCLM_apply]
    rfl
  rw [EuclideanSpace.real_norm_sq_eq] at h1
  rw [h1]
  congr 2
  simp only [dotProduct, pow_two]

/-- Levenberg–Marquardt search direction `d_k` solving `(J_C(x)ᵀ J_C(x) + γ I) d = -∇ f_C(x)`. -/
noncomputable def lovoLMStep (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ)

/-- Definitional formula for `lovoLMStep`. -/
theorem lovoLMStep_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    lovoLMStep F C x γ =
      WithLp.toLp 2
        (Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ) := by rfl

/-- When `0 < γ`, `lovoLMStep` solves the damped normal equation
`(J_C(x)ᵀ J_C(x) + γ I) d = -∇ f_C(x)`. -/
theorem lovoLMMatrix_mulVec_lovoLMStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    Optimization.lmMatrix (subsetJacobian F C x) γ *ᵥ (lovoLMStep F C x γ).ofLp =
      -(lovoLMGrad F C x) := by
  rw [lovoLMStep_def, WithLp.ofLp_toLp, lovoLMGrad_def, Optimization.lmGrad_def]
  exact Optimization.lmMatrix_mulVec_lmStep _ _ hγ

/-- Uniqueness of the solution to `(J_C(x)ᵀ J_C(x) + γ I) d = -∇ f_C(x)` when `0 < γ`. -/
theorem lovoLMStep_eq_of_mulVec
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {C : Finset (Fin r)} {x d : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hd : Optimization.lmMatrix (subsetJacobian F C x) γ *ᵥ d.ofLp = -(lovoLMGrad F C x)) :
    d = lovoLMStep F C x γ := by
  ext i
  rw [lovoLMStep_def, WithLp.ofLp_toLp]
  exact congrFun (Optimization.lmStep_eq_of_mulVec hγ hd) i

/-- Equivalence: `d` minimizes `lovoQuadModel F C x γ` on `ℝⁿ` iff `d = lovoLMStep F C x γ`. -/
theorem isMinOn_lovoQuadModel_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (d : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (lovoQuadModel F C x γ) Set.univ d ↔ d = lovoLMStep F C x γ := by
  have heq :
      IsMinOn (lovoQuadModel F C x γ) Set.univ d ↔
        IsMinOn (Optimization.lmQuadModel (subsetJacobian F C x) (subsetResidualVec F C x) γ)
          Set.univ d.ofLp := by
    constructor
    · intro h w _
      simpa [lovoQuadModel_def] using h (Set.mem_univ (WithLp.toLp 2 w))
    · intro h w _
      exact h (Set.mem_univ w.ofLp)
  rw [heq, Optimization.isMinOn_lmQuadModel_iff _ _ hγ, lovoLMStep_def]
  constructor
  · intro h; ext i; exact congrFun h i
  · intro h; exact congrArg WithLp.ofLp h

/-- Global optimality inequality for `lovoLMStep` on `lovoQuadModel F C x γ`. -/
theorem lovoQuadModel_lovoLMStep_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (d : EuclideanSpace ℝ (Fin n)) :
    lovoQuadModel F C x γ (lovoLMStep F C x γ) ≤ lovoQuadModel F C x γ d :=
  ((isMinOn_lovoQuadModel_iff F C x hγ _).mpr rfl) (Set.mem_univ d)

/-- Exact predicted decrease `m_{k,C}(0) - m_{k,C}(d_k)` at `d_k = lovoLMStep`. -/
theorem lovoQuadModel_zero_sub_lovoLMStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (lovoLMStep F C x γ) =
      (1 / 2 : ℝ) *
        (‖subsetJacobianCLM F C x (lovoLMStep F C x γ)‖ ^ 2 + γ * ‖lovoLMStep F C x γ‖ ^ 2) := by
  conv_lhs =>
    rw [lovoQuadModel_def, lovoQuadModel_def]
    change Optimization.lmQuadModel (subsetJacobian F C x) (subsetResidualVec F C x) γ 0 -
      Optimization.lmQuadModel (subsetJacobian F C x) (subsetResidualVec F C x) γ
        (lovoLMStep F C x γ).ofLp
    rw [lovoLMStep_def, WithLp.ofLp_toLp, Optimization.lmQuadModel_zero_sub_lmStep _ _ hγ,
      Optimization.lmMatrix_dotProduct_mulVec]
  have h1 :
      (subsetJacobian F C x *ᵥ
          Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ) ⬝ᵥ
        (subsetJacobian F C x *ᵥ
          Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ) =
        ‖subsetJacobianCLM F C x (lovoLMStep F C x γ)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, subsetJacobianCLM_apply, lovoLMStep_def, WithLp.ofLp_toLp]
    simp [dotProduct, pow_two]
  have h2 :
      Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ ⬝ᵥ
        Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ =
        ‖lovoLMStep F C x γ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, lovoLMStep_def, WithLp.ofLp_toLp]
    simp [dotProduct, pow_two]
  rw [h1, h2]

/-- Predicted decrease formula `-(∇ f_C(x) ⬝ d_k) = 2 * (m_{k,C}(0) - m_{k,C}(d_k))`. -/
theorem neg_inner_lovoLMGrad_lovoLMStep_eq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    -⟪WithLp.toLp 2 (lovoLMGrad F C x), lovoLMStep F C x γ⟫ =
      ‖subsetJacobianCLM F C x (lovoLMStep F C x γ)‖ ^ 2 + γ * ‖lovoLMStep F C x γ‖ ^ 2 := by
  conv_lhs =>
    rw [lovoLMGrad_def, Optimization.lmGrad_def, lovoLMStep_def, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct_comm, Optimization.dotProduct_lmGrad_lmStep_eq _ _ hγ]
  have h1 :
      (subsetJacobian F C x *ᵥ
          Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ) ⬝ᵥ
        (subsetJacobian F C x *ᵥ
          Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ) =
        ‖subsetJacobianCLM F C x (lovoLMStep F C x γ)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, subsetJacobianCLM_apply, lovoLMStep_def, WithLp.ofLp_toLp]
    simp [dotProduct, pow_two]
  have h2 :
      Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ ⬝ᵥ
        Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ =
        ‖lovoLMStep F C x γ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, lovoLMStep_def, WithLp.ofLp_toLp]
    simp [dotProduct, pow_two]
  rw [h1, h2]

/-- Step-length upper bound `‖d‖ ≤ ‖∇ f_C(x)‖ / γ` for `d = lovoLMStep F C x γ`. -/
theorem norm_lovoLMStep_le
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    ‖lovoLMStep F C x γ‖ ≤ ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ / γ := by
  have h1 : γ * ‖lovoLMStep F C x γ‖ ^ 2 ≤
      -⟪WithLp.toLp 2 (lovoLMGrad F C x), lovoLMStep F C x γ⟫ := by
    rw [neg_inner_lovoLMGrad_lovoLMStep_eq F C x hγ]
    linarith [sq_nonneg ‖subsetJacobianCLM F C x (lovoLMStep F C x γ)‖]
  have hcs :
      -⟪WithLp.toLp 2 (lovoLMGrad F C x), lovoLMStep F C x γ⟫ ≤
        ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ * ‖lovoLMStep F C x γ‖ := by
    have h := abs_real_inner_le_norm (WithLp.toLp 2 (lovoLMGrad F C x)) (lovoLMStep F C x γ)
    exact (neg_le_abs _).trans h
  have hmul : γ * ‖lovoLMStep F C x γ‖ ^ 2 ≤
      ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ * ‖lovoLMStep F C x γ‖ := h1.trans hcs
  by_cases hd0 : ‖lovoLMStep F C x γ‖ = 0
  · rw [hd0]
    exact div_nonneg (norm_nonneg _) hγ.le
  · have hdpos : 0 < ‖lovoLMStep F C x γ‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    have hlin : γ * ‖lovoLMStep F C x γ‖ ≤ ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ := by
      nlinarith
    exact (le_div_iff₀ hγ).mpr (by linarith)

/-- Strict positivity of predicted decrease when `0 < γ` and `lovoLMGrad F C x ≠ 0`. -/
theorem lovoQuadModel_zero_sub_lovoLMStep_pos
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (hgrad : lovoLMGrad F C x ≠ 0) :
    0 < lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (lovoLMStep F C x γ) := by
  rw [lovoQuadModel_def, lovoQuadModel_def, sub_pos]
  change Optimization.lmQuadModel _ _ γ (lovoLMStep F C x γ).ofLp <
      Optimization.lmQuadModel _ _ γ 0
  rw [lovoLMStep_def, WithLp.ofLp_toLp, Optimization.lmQuadModel_lmStep_lt_zero _ _ hγ]
  simpa [lovoLMGrad_def, Optimization.lmGrad_def] using hgrad

/-- Trust-region-style step acceptance ratio `(f_min(x) - f_min(x + d)) / (m(0) - m(d))`. -/
noncomputable def lovoRatio (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : ℝ :=
  (combLeastSquaresObj F p x - combLeastSquaresObj F p (x + lovoLMStep F C x γ)) /
    (lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (lovoLMStep F C x γ))

/-- Definitional formula for `lovoRatio`. -/
theorem lovoRatio_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    lovoRatio F p C x γ =
      (combLeastSquaresObj F p x - combLeastSquaresObj F p (x + lovoLMStep F C x γ)) /
        (lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (lovoLMStep F C x γ)) := by rfl

end JacobiansAndLM

/-! ### 3. Standing Smoothness and Compact Level-Set Assumptions -/

section Assumptions

variable {n r : ℕ}

/-- Standing smoothness and boundedness assumptions on `F : ℝⁿ → ℝʳ` and `x₀`: `F` is `C¹`,
the sublevel set `C(x₀)` is bounded, and every subset objective `f_C` (`|C| = p`) has a Lipschitz
continuous gradient on an open neighborhood `U` of `C(x₀)`. -/
def HasLipschitzGradLevelSet (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 F ∧
    Bornology.IsBounded (Optimization.lovoLevelSet (residualSq F) p x₀) ∧
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧
      Optimization.lovoLevelSet (residualSq F) p x₀ ⊆ U ∧
      ∀ C ∈ (Finset.univ : Finset (Fin r)).powersetCard p,
        ∃ L : ℝ, 0 < L ∧ ∀ y ∈ U, ∀ z ∈ U,
          ‖gradient (subsetResidualObj F C) y - gradient (subsetResidualObj F C) z‖ ≤ L * ‖y - z‖

/-- Definitional unfolding of `HasLipschitzGradLevelSet`. -/
theorem hasLipschitzGradLevelSet_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasLipschitzGradLevelSet F p x₀ =
      (ContDiff ℝ 1 F ∧
        Bornology.IsBounded (Optimization.lovoLevelSet (residualSq F) p x₀) ∧
        ∃ U : Set (EuclideanSpace ℝ (Fin n)),
          IsOpen U ∧
          Optimization.lovoLevelSet (residualSq F) p x₀ ⊆ U ∧
          ∀ C ∈ (Finset.univ : Finset (Fin r)).powersetCard p,
            ∃ L : ℝ, 0 < L ∧ ∀ y ∈ U, ∀ z ∈ U,
              ‖gradient (subsetResidualObj F C) y - gradient (subsetResidualObj F C) z‖ ≤
                L * ‖y - z‖) := by rfl

/-- Characterization of `HasLipschitzGradLevelSet`. -/
@[simp, grind =]
theorem hasLipschitzGradLevelSet_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasLipschitzGradLevelSet F p x₀ ↔
      ContDiff ℝ 1 F ∧
        Bornology.IsBounded (Optimization.lovoLevelSet (residualSq F) p x₀) ∧
        ∃ U : Set (EuclideanSpace ℝ (Fin n)),
          IsOpen U ∧
          Optimization.lovoLevelSet (residualSq F) p x₀ ⊆ U ∧
          ∀ C ∈ (Finset.univ : Finset (Fin r)).powersetCard p,
            ∃ L : ℝ, 0 < L ∧ ∀ y ∈ U, ∀ z ∈ U,
              ‖gradient (subsetResidualObj F C) y - gradient (subsetResidualObj F C) z‖ ≤
                L * ‖y - z‖ := by rfl

/-- Under `HasLipschitzGradLevelSet`, the level set `C(x₀)` is compact and `‖fderiv ℝ F x‖`
(hence every `‖subsetJacobianCLM F C x‖`) is uniformly bounded on `C(x₀)`. -/
theorem exists_jacobian_norm_bound_on_levelSet
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasLipschitzGradLevelSet F p x₀) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Optimization.lovoLevelSet (residualSq F) p x₀,
        ∀ C : Finset (Fin r), ‖subsetJacobianCLM F C x‖ ≤ M := by
  rw [hasLipschitzGradLevelSet_iff] at h
  obtain ⟨hC1, hbdd, _⟩ := h
  have hcomp : IsCompact (Optimization.lovoLevelSet (residualSq F) p x₀) :=
    isCompact_lovoLeastSquaresLevelSet hC1.continuous hbdd
  have hne : (Optimization.lovoLevelSet (residualSq F) p x₀).Nonempty :=
    ⟨x₀, Optimization.self_mem_lovoLevelSet _ _ _⟩
  have hcont : Continuous (fun x ↦ ‖fderiv ℝ F x‖) :=
    (hC1.continuous_fderiv one_ne_zero).norm
  obtain ⟨xm, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨‖fderiv ℝ F xm‖, norm_nonneg _, fun x hx C ↦ ?_⟩
  exact (norm_subsetJacobianCLM_le_fderiv F C x).trans (hmax hx)

/-- Under `HasLipschitzGradLevelSet`, there is a uniform positive Lipschitz constant `L` for
all gradients `∇ f_C` (`|C| = p`) on the open neighborhood `U` containing `C(x₀)`. -/
theorem exists_uniform_lipschitz_grad_on_levelSet
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasLipschitzGradLevelSet F p x₀) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ Optimization.lovoLevelSet (residualSq F) p x₀ ⊆ U ∧
      ∃ L : ℝ, 0 < L ∧
        ∀ C ∈ (Finset.univ : Finset (Fin r)).powersetCard p, ∀ y ∈ U, ∀ z ∈ U,
          ‖gradient (subsetResidualObj F C) y - gradient (subsetResidualObj F C) z‖ ≤
            L * ‖y - z‖ := by
  rw [hasLipschitzGradLevelSet_iff] at h
  obtain ⟨_, _, U, hU_open, hU_sub, hLip⟩ := h
  classical
  let S := (Finset.univ : Finset (Fin r)).powersetCard p
  choose L_of hL_of using hLip
  let L : ℝ :=
    if hne : S.Nonempty then max 1 (S.sup' hne fun C ↦ if hC : C ∈ S then L_of C hC else 0)
    else 1
  have hL_pos : 0 < L := by
    by_cases hne : S.Nonempty
    · simp only [L, hne, ↓reduceDIte]
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · simp only [L, hne, ↓reduceDIte]
      exact zero_lt_one
  refine ⟨U, hU_open, hU_sub, L, hL_pos, fun C hC y hy z hz ↦ ?_⟩
  have hne : S.Nonempty := ⟨C, hC⟩
  have hLC : L_of C hC ≤ L := by
    simp only [L, hne, ↓reduceDIte]
    refine le_trans ?_ (le_max_right _ _)
    have hsup := Finset.le_sup' (fun D ↦ if hD : D ∈ S then L_of D hD else 0) hC
    simpa only [S, hC, ↓reduceDIte] using hsup
  exact (hL_of C hC).2 y hy z hz |>.trans (mul_le_mul_of_nonneg_right hLC (norm_nonneg _))

end Assumptions

end Papers.arxiv_1911_13078
