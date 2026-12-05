module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Nassar, "A Practical Scheme for
   Two-Party Private Linear Least Squares", arXiv:1901.09281, https://arxiv.org/abs/1901.09281.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import PaperLib.LinearAlgebra.Matrix.BorderedGram
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Least Squares, Gradient Descent, Partitioning, and Fixed-Point Encoding

This module formalizes the linear algebra, optimization, fixed-point encoding, and related-work
algebraic identities from Mohamed Nassar, *"A Practical Scheme for Two-Party Private Linear Least
Squares"* (`arXiv:1901.09281`, Sections I, II, III, and V):

* **Section II (`main.tex:88-103`)**: Graepel et al.'s linear means classifier score function, a
  counterexample to the literal division-free expression on `main.tex:100` (which omits a factor of
  `2` on `m₁ m₂ x`), and the corrected sign-preserving division-free identity.
* **Section III.A (`main.tex:124-137`)**: The least-squares objective
  `J(θ) = (1 / 2) ‖X θ - y‖₂²`, its quadratic expansion (`main.tex:128-131`), its exact Euclidean
  gradient `∇J(θ) = Xᵀ X θ - Xᵀ y` (`main.tex:134`), and the normal-equation equivalence and unique
  global minimizer `θ* = (Xᵀ X)⁻¹ Xᵀ y` (`Matrix.lsCoeffs` from
  `PaperLib.LinearAlgebra.Matrix.BorderedGram`) under full column rank (`main.tex:135-136`).
* **Sections I & III.B (`main.tex:52, 139-147`)**: Gradient descent iteration over any commutative
  ring (`gdStep`, `gdIter`), specialization to `θ_{k+1} = θ_k - (α / m) (Xᵀ (X θ_k - y))`, and
  geometric convergence to `Matrix.lsCoeffs X y` for small learning rates.
* **Section V (`main.tex:230-256, 345-348`)**: Horizontal data partitioning
  (`Xᵀ X = X₁ᵀ X₁ + X₂ᵀ X₂`, `Xᵀ Y = X₁ᵀ Y₁ + X₂ᵀ Y₂`), fixed-point encoding/decoding with a
  counterexample to the strict bound `|r' - r| < 10⁻ˢ / 2` at half-integers (`main.tex:251`), the
  sharp bound `|r' - r| ≤ 10⁻ˢ / 2`, scaling-factor compatibility (`2 s₁ + s₂`), and the
  underdetermined final-step equation system (`finrank_finalStepUnknowns`,
  `finrank_finalStepEquations`: `n² + 2n` real unknowns in `n` equations).

## Main definitions

* `Papers.arxiv_1901_09281.linearMeansScore`,
  `Papers.arxiv_1901_09281.linearMeansDivisionFree`: linear means classifier score and its
  division-free integer polynomial form.
* `Papers.arxiv_1901_09281.leastSquaresLoss`, `Papers.arxiv_1901_09281.leastSquaresGrad`:
  least-squares objective and gradient.
* `Papers.arxiv_1901_09281.gdStep`, `Papers.arxiv_1901_09281.gdIter`: gradient descent step and
  `k`-step iterate over an arbitrary commutative ring.
* `Papers.arxiv_1901_09281.fixedPointEncode`, `Papers.arxiv_1901_09281.fixedPointDecode`:
  base-10 fixed-point rounding and decoding.
* `Papers.arxiv_1901_09281.finalStepEq`: final-iteration equation relating `(θ_{N-1}, A₁, b₁)`
  to `θ_N`.

## Main results

* `Papers.arxiv_1901_09281.linearMeans_divisionFree_literal_ne`,
  `Papers.arxiv_1901_09281.linearMeans_divisionFree_eq`: counterexample to the literal RHS on
  `main.tex:100` and exact corrected identity.
* `Papers.arxiv_1901_09281.leastSquaresLoss_expand`,
  `Papers.arxiv_1901_09281.hasGradientAt_leastSquaresLoss`,
  `Papers.arxiv_1901_09281.normalEquations_iff_eq_lsCoeffs`,
  `Papers.arxiv_1901_09281.lsCoeffs_isStrictGlobalMin`: normal equations and unique global
  optimality under full column rank.
* `Papers.arxiv_1901_09281.gdIter_tendsto_lsCoeffs`: convergence of gradient descent to the exact
  normal-equation solution.
* `Papers.arxiv_1901_09281.fromRows_transpose_mul_self`,
  `Papers.arxiv_1901_09281.fromRows_transpose_mulVec_sumElim`: horizontal partitioning identities.
* `Papers.arxiv_1901_09281.fixedPoint_strict_error_false`,
  `Papers.arxiv_1901_09281.fixedPoint_abs_error_le`,
  `Papers.arxiv_1901_09281.fixedPoint_gradient_scaling`: fixed-point error analysis and scaling
  compatibility.
* `Papers.arxiv_1901_09281.finalStepEq_exists_unique_b₁`,
  `Papers.arxiv_1901_09281.finrank_finalStepUnknowns`: underdeterminedness of the end-of-protocol
  equation system (`n² + 2n` real unknowns vs. `n` equations).
-/

public section

namespace Papers.arxiv_1901_09281

open Matrix

/-! ### Section II: Linear Means Classifier (`main.tex:88-103`) -/

section LinearMeans

variable {n : Type*} [Fintype n]

/-- Weight vector `θ = S₁ / m₁ - S₂ / m₂` of the linear means classifier (`main.tex:91`). -/
noncomputable def linearMeansTheta (S₁ S₂ : n → ℝ) (m₁ m₂ : ℝ) : n → ℝ :=
  (m₁⁻¹) • S₁ - (m₂⁻¹) • S₂

/-- Offset `c = θᵀ (M₁ + M₂) / 2` of the linear means classifier (`main.tex:92`). -/
noncomputable def linearMeansOffset (S₁ S₂ : n → ℝ) (m₁ m₂ : ℝ) : ℝ :=
  linearMeansTheta S₁ S₂ m₁ m₂ ⬝ᵥ (((2 : ℝ)⁻¹) • ((m₁⁻¹) • S₁ + (m₂⁻¹) • S₂))

/-- Score function `A(θ, c, x) = θᵀ x - c` of the linear means classifier (`main.tex:95`). -/
noncomputable def linearMeansScore (S₁ S₂ : n → ℝ) (m₁ m₂ : ℝ) (x : n → ℝ) : ℝ :=
  linearMeansTheta S₁ S₂ m₁ m₂ ⬝ᵥ x - linearMeansOffset S₁ S₂ m₁ m₂

/-- Corrected division-free polynomial score
`(m₂ S₁ - m₁ S₂)ᵀ (2 m₁ m₂ x - m₂ S₁ - m₁ S₂)` obtained by multiplying `A(θ, c, x)` by
`2 m₁² m₂²` (`main.tex:99-100`, restoring the omitted factor of `2` on `m₁ m₂ x`). -/
def linearMeansDivisionFree (S₁ S₂ : n → ℝ) (m₁ m₂ : ℝ) (x : n → ℝ) : ℝ :=
  (m₂ • S₁ - m₁ • S₂) ⬝ᵥ ((2 * m₁ * m₂) • x - m₂ • S₁ - m₁ • S₂)

/-- Literal RHS printed on `main.tex:100`: `(m₂ S₁ - m₁ S₂)ᵀ (m₁ m₂ x - m₂ S₁ - m₁ S₂)`. -/
def linearMeansDivisionFreeLiteral (S₁ S₂ : n → ℝ) (m₁ m₂ : ℝ) (x : n → ℝ) : ℝ :=
  (m₂ • S₁ - m₁ • S₂) ⬝ᵥ ((m₁ * m₂) • x - m₂ • S₁ - m₁ • S₂)

/-- Counterexample showing that the literal RHS printed on `main.tex:100` omits a factor of `2` on
`m₁ m₂ x`: for `n = 1`, `m₁ = m₂ = 1`, `S₁ = (1)`, `S₂ = (0)`, `x = (1)`, the LHS evaluates to `1`
whereas the literal RHS evaluates to `0`. -/
theorem linearMeans_divisionFree_literal_ne :
    let S₁ : Fin 1 → ℝ := fun _ ↦ 1
    let S₂ : Fin 1 → ℝ := fun _ ↦ 0
    let x : Fin 1 → ℝ := fun _ ↦ 1
    2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * linearMeansScore S₁ S₂ 1 1 x ≠
      linearMeansDivisionFreeLiteral S₁ S₂ 1 1 x := by
  simp only [linearMeansScore, linearMeansOffset, linearMeansTheta,
    linearMeansDivisionFreeLiteral, dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  norm_num

/-- Corrected division-free identity (`main.tex:99-100`): for nonzero class counts `m₁, m₂`,
multiplying `linearMeansScore` by `2 m₁² m₂²` yields `linearMeansDivisionFree`. -/
theorem linearMeans_divisionFree_eq (S₁ S₂ : n → ℝ) {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (x : n → ℝ) :
    2 * m₁ ^ 2 * m₂ ^ 2 * linearMeansScore S₁ S₂ m₁ m₂ x =
      linearMeansDivisionFree S₁ S₂ m₁ m₂ x := by
  simp only [linearMeansScore, linearMeansOffset, linearMeansTheta, linearMeansDivisionFree,
    dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hm₁, hm₂]
  ring

/-- For positive class counts `m₁, m₂ > 0`, the corrected division-free score has the same strict
positivity as `linearMeansScore`. -/
theorem linearMeans_divisionFree_pos_iff (S₁ S₂ : n → ℝ) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (x : n → ℝ) :
    0 < linearMeansDivisionFree S₁ S₂ m₁ m₂ x ↔ 0 < linearMeansScore S₁ S₂ m₁ m₂ x := by
  rw [← linearMeans_divisionFree_eq S₁ S₂ hm₁.ne' hm₂.ne' x]
  have hpos : 0 < 2 * m₁ ^ 2 * m₂ ^ 2 := by positivity
  exact mul_pos_iff_of_pos_left hpos

/-- For positive class counts `m₁, m₂ > 0`, the corrected division-free score has the same strict
negativity as `linearMeansScore`. -/
theorem linearMeans_divisionFree_neg_iff (S₁ S₂ : n → ℝ) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (x : n → ℝ) :
    linearMeansDivisionFree S₁ S₂ m₁ m₂ x < 0 ↔ linearMeansScore S₁ S₂ m₁ m₂ x < 0 := by
  rw [← linearMeans_divisionFree_eq S₁ S₂ hm₁.ne' hm₂.ne' x]
  have hpos : 0 < 2 * m₁ ^ 2 * m₂ ^ 2 := by positivity
  constructor <;> intro h <;> nlinarith

end LinearMeans

/-! ### Section III.A: Linear Least Squares & Normal Equations (`main.tex:124-137`) -/

section NormalEquations

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Least-squares objective `J(θ) = (1 / 2) ‖X θ - y‖₂²` (`main.tex:125, 128`). -/
noncomputable def leastSquaresLoss (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (X *ᵥ θ - y)‖ ^ 2

/-- Least-squares gradient `∇J(θ) = Xᵀ X θ - Xᵀ y` (`main.tex:134`). -/
def leastSquaresGrad (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) : n → ℝ :=
  (Xᵀ * X) *ᵥ θ - Xᵀ *ᵥ y

/-- Equivalent factored form `∇J(θ) = Xᵀ (X θ - y)` (`main.tex:134, 147`). -/
theorem leastSquaresGrad_eq (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) :
    leastSquaresGrad X y θ = Xᵀ *ᵥ (X *ᵥ θ - y) := by
  rw [leastSquaresGrad, mulVec_sub, mulVec_mulVec]

/-- Squared Euclidean norm expressed as a dot product. -/
private theorem sq_norm_toLp_two (v : m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  simp only [sq]

/-- `J(θ) = (1 / 2) (X θ - y)ᵀ (X θ - y)` (`main.tex:129`). -/
theorem leastSquaresLoss_eq_dotProduct (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) :
    leastSquaresLoss X y θ = (1 / 2 : ℝ) * ((X *ᵥ θ - y) ⬝ᵥ (X *ᵥ θ - y)) := by
  rw [leastSquaresLoss, sq_norm_toLp_two]

/-- Quadratic expansion `J(θ) = (1 / 2) (θᵀ Xᵀ X θ - 2 yᵀ X θ + yᵀ y)` (`main.tex:128-131`). -/
theorem leastSquaresLoss_expand (X : Matrix m n ℝ) (y : m → ℝ) (θ : n → ℝ) :
    leastSquaresLoss X y θ =
      (1 / 2 : ℝ) * (θ ⬝ᵥ ((Xᵀ * X) *ᵥ θ) - 2 * (y ⬝ᵥ (X *ᵥ θ)) + y ⬝ᵥ y) := by
  rw [leastSquaresLoss_eq_dotProduct]
  congr 1
  have h1 : (X *ᵥ θ) ⬝ᵥ (X *ᵥ θ) = θ ⬝ᵥ ((Xᵀ * X) *ᵥ θ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have h2 : (X *ᵥ θ) ⬝ᵥ y = y ⬝ᵥ (X *ᵥ θ) := dotProduct_comm _ _
  simp only [sub_dotProduct, dotProduct_sub, h1, h2]
  ring

/-- The Euclidean gradient of `θ ↦ J(θ)` is `Xᵀ X θ - Xᵀ y` (`main.tex:134`). -/
theorem hasGradientAt_leastSquaresLoss (X : Matrix m n ℝ) (y : m → ℝ)
    (θ : EuclideanSpace ℝ n) :
    HasGradientAt (fun w : EuclideanSpace ℝ n ↦ leastSquaresLoss X y w.ofLp)
      (WithLp.toLp 2 (leastSquaresGrad X y θ.ofLp)) θ := by
  let A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 (X *ᵥ w.ofLp)
        map_add' := fun u v ↦ by
          ext i
          simp [mulVec_add]
        map_smul' := fun c u ↦ by
          ext i
          simp [mulVec_smul] })
  let g : EuclideanSpace ℝ n → EuclideanSpace ℝ m := fun w ↦ A w - WithLp.toLp 2 y
  have hg : HasFDerivAt g A θ := (A.hasFDerivAt).sub_const (WithLp.toLp 2 y)
  have hinner : HasFDerivAt (fun w : EuclideanSpace ℝ n ↦ inner ℝ (g w) (g w))
      ((2 : ℝ) • ((innerSL ℝ (g θ)).comp A)) θ := by
    have h := hg.inner ℝ hg
    convert h using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      real_inner_comm (A v) (g θ)]
    ring
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ n ↦ (1 / 2 : ℝ) * inner ℝ (g w) (g w))
      ((1 / 2 : ℝ) • ((2 : ℝ) • ((innerSL ℝ (g θ)).comp A))) θ :=
    hinner.const_mul (1 / 2 : ℝ)
  have hfun : (fun w : EuclideanSpace ℝ n ↦ leastSquaresLoss X y w.ofLp) =
      (fun w : EuclideanSpace ℝ n ↦ (1 / 2 : ℝ) * inner ℝ (g w) (g w)) := by
    funext w
    rw [leastSquaresLoss, real_inner_self_eq_norm_sq]
    rfl
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, g, A,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hsub : (WithLp.toLp 2 (X *ᵥ θ.ofLp) - WithLp.toLp 2 y).ofLp = X *ᵥ θ.ofLp - y := rfl
  rw [hsub, leastSquaresGrad_eq, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm (X *ᵥ h.ofLp)]
  ring

/-- Completing the square around any solution `θ₀` of the normal equations `Xᵀ X θ₀ = Xᵀ y`. -/
theorem leastSquaresLoss_eq_add_sq_of_normal (X : Matrix m n ℝ) (y : m → ℝ) {θ₀ : n → ℝ}
    (hθ₀ : leastSquaresGrad X y θ₀ = 0) (θ : n → ℝ) :
    leastSquaresLoss X y θ =
      leastSquaresLoss X y θ₀ + (1 / 2 : ℝ) * ‖WithLp.toLp 2 (X *ᵥ (θ - θ₀))‖ ^ 2 := by
  rw [leastSquaresLoss_eq_dotProduct, leastSquaresLoss_eq_dotProduct, sq_norm_toLp_two]
  have hdecomp : X *ᵥ θ - y = (X *ᵥ θ₀ - y) + X *ᵥ (θ - θ₀) := by
    rw [mulVec_sub]
    abel
  have horth : (X *ᵥ θ₀ - y) ⬝ᵥ (X *ᵥ (θ - θ₀)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← leastSquaresGrad_eq, hθ₀, zero_dotProduct]
  rw [hdecomp, add_dotProduct, dotProduct_add, dotProduct_add, horth,
    dotProduct_comm (X *ᵥ (θ - θ₀)) (X *ᵥ θ₀ - y), horth]
  ring

/-- Under full column rank, the normal-equation solution `θ* = (Xᵀ X)⁻¹ Xᵀ y` (`Matrix.lsCoeffs`)
satisfies `∇J(θ*) = 0` (`main.tex:135-136`). -/
theorem leastSquaresGrad_lsCoeffs [DecidableEq n] {X : Matrix m n ℝ}
    (hfull : LinearIndependent ℝ (fun j : n ↦ fun i : m ↦ X i j)) (y : m → ℝ) :
    leastSquaresGrad X y (Matrix.lsCoeffs X y) = 0 := by
  have hpd : (Matrix.colGram X).PosDef := (Matrix.colGram_posDef_iff_linearIndependent X).2 hfull
  rw [leastSquaresGrad, ← Matrix.colGram_def, Matrix.colGram_mulVec_lsCoeffs hpd y, sub_self]

/-- Under full column rank, `θ` solves the normal equations `Xᵀ X θ - Xᵀ y = 0` if and only if
`θ = (Xᵀ X)⁻¹ Xᵀ y` (`main.tex:135-136`). -/
theorem normalEquations_iff_eq_lsCoeffs [DecidableEq n] {X : Matrix m n ℝ}
    (hfull : LinearIndependent ℝ (fun j : n ↦ fun i : m ↦ X i j)) (y : m → ℝ) (θ : n → ℝ) :
    leastSquaresGrad X y θ = 0 ↔ θ = Matrix.lsCoeffs X y := by
  constructor
  · intro hgrad
    have hpd : (Matrix.colGram X).PosDef := (Matrix.colGram_posDef_iff_linearIndependent X).2 hfull
    have hdet : IsUnit (Matrix.colGram X).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    have heq : Matrix.colGram X *ᵥ θ = Xᵀ *ᵥ y := by
      rw [Matrix.colGram_def]
      exact sub_eq_zero.mp hgrad
    rw [Matrix.lsCoeffs_def, ← heq, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · rintro rfl
    exact leastSquaresGrad_lsCoeffs hfull y

/-- Under full column rank, `θ* = (Xᵀ X)⁻¹ Xᵀ y` globally minimizes `J(θ)` (`main.tex:125, 136`). -/
theorem lsCoeffs_isGlobalMin [DecidableEq n] {X : Matrix m n ℝ}
    (hfull : LinearIndependent ℝ (fun j : n ↦ fun i : m ↦ X i j)) (y : m → ℝ) (θ : n → ℝ) :
    leastSquaresLoss X y (Matrix.lsCoeffs X y) ≤ leastSquaresLoss X y θ := by
  rw [leastSquaresLoss_eq_add_sq_of_normal X y (leastSquaresGrad_lsCoeffs hfull y) θ]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (X *ᵥ (θ - Matrix.lsCoeffs X y))‖ ^ 2 := by
    positivity
  linarith

/-- Under full column rank, `θ* = (Xᵀ X)⁻¹ Xᵀ y` is the unique strict global minimizer of
`J(θ)`. -/
theorem lsCoeffs_isStrictGlobalMin [DecidableEq n] {X : Matrix m n ℝ}
    (hfull : LinearIndependent ℝ (fun j : n ↦ fun i : m ↦ X i j)) (y : m → ℝ) {θ : n → ℝ}
    (hne : θ ≠ Matrix.lsCoeffs X y) :
    leastSquaresLoss X y (Matrix.lsCoeffs X y) < leastSquaresLoss X y θ := by
  rw [leastSquaresLoss_eq_add_sq_of_normal X y (leastSquaresGrad_lsCoeffs hfull y) θ]
  have hdiff : θ - Matrix.lsCoeffs X y ≠ 0 := sub_ne_zero.mpr hne
  have hpd : (Matrix.colGram X).PosDef := (Matrix.colGram_posDef_iff_linearIndependent X).2 hfull
  have hpos : 0 < (X *ᵥ (θ - Matrix.lsCoeffs X y)) ⬝ᵥ (X *ᵥ (θ - Matrix.lsCoeffs X y)) := by
    rw [← Matrix.dotProduct_colGram_mulVec]
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos hdiff
  rw [sq_norm_toLp_two]
  linarith

end NormalEquations

/-! ### Sections I & III.B: Gradient Descent and Convergence (`main.tex:52, 139-147`) -/

section GradientDescent

/-- One gradient descent update `θ ↦ θ - η (A θ - b)` over an arbitrary commutative ring `R`,
matching `main.tex:147` and `main.tex:227` with `A = Xᵀ X`, `b = Xᵀ y`, and `η = α / m`. -/
def gdStep {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A : Matrix n n R) (b : n → R) (η : R) (θ : n → R) : n → R :=
  θ - η • (A *ᵥ θ - b)

/-- Algebraic expansion of one gradient descent update `gdStep A b η θ = θ - η • (A *ᵥ θ - b)`. -/
theorem gdStep_eq {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A : Matrix n n R) (b : n → R) (η : R) (θ : n → R) :
    gdStep A b η θ = θ - η • (A *ᵥ θ - b) := by rfl

/-- `k`-th gradient descent iterate starting from `θ₀`. -/
def gdIter {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A : Matrix n n R) (b : n → R) (η : R) (θ₀ : n → R) : ℕ → (n → R)
  | 0 => θ₀
  | k + 1 => gdStep A b η (gdIter A b η θ₀ k)

@[simp]
theorem gdIter_zero {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A : Matrix n n R) (b : n → R) (η : R) (θ₀ : n → R) :
    gdIter A b η θ₀ 0 = θ₀ := by rfl

@[simp]
theorem gdIter_succ {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A : Matrix n n R) (b : n → R) (η : R) (θ₀ : n → R) (k : ℕ) :
    gdIter A b η θ₀ (k + 1) = gdStep A b η (gdIter A b η θ₀ k) := by rfl

/-- Exact match with the paper's real gradient descent update
`θ_{i+1} = θ_i - (α / m) (Xᵀ (X θ_i - y))` (`main.tex:147`). -/
theorem gdStep_real_eq {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (y : m → ℝ) (α mVal : ℝ) (θ : n → ℝ) :
    gdStep (Xᵀ * X) (Xᵀ *ᵥ y) (α / mVal) θ = θ - (α / mVal) • (Xᵀ *ᵥ (X *ᵥ θ - y)) := by
  rw [gdStep, mulVec_sub, mulVec_mulVec]

/-- Error recursion around any normal-equation solution `θ*` (`A θ* = b`):
`θ_k - θ* = (I - η A)^k (θ₀ - θ*)`. -/
theorem gdIter_sub_fixedPoint {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (b : n → R) (η : R) (θ₀ θstar : n → R) (hstar : A *ᵥ θstar = b) (k : ℕ) :
    gdIter A b η θ₀ k - θstar = ((1 - η • A) ^ k) *ᵥ (θ₀ - θstar) := by
  induction k with
  | zero =>
    simp [gdIter]
  | succ k ih =>
    rw [gdIter_succ, gdStep, pow_succ', ← mulVec_mulVec, ← ih]
    have hstep :
        (gdIter A b η θ₀ k - η • (A *ᵥ gdIter A b η θ₀ k - b)) - θstar =
          (gdIter A b η θ₀ k - θstar) - η • (A *ᵥ (gdIter A b η θ₀ k - θstar)) := by
      rw [mulVec_sub, hstar]
      abel
    rw [hstep, sub_mulVec, one_mulVec, smul_mulVec]

/-- Spectral contraction of `(1 - η (Xᵀ X))^k` in the eigenvector basis of `Xᵀ X`. -/
private theorem gdIter_error_norm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X : Matrix m n ℝ} (hfull : LinearIndependent ℝ (fun j : n ↦ fun i : m ↦ X i j))
    (y : m → ℝ) {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hspec : ∀ j : n, |1 - η * (Matrix.isHermitian_colGram X).eigenvalues j| ≤ ρ)
    (θ₀ : n → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ k - Matrix.lsCoeffs X y)‖ ≤
      ρ ^ k * ‖WithLp.toLp 2 (θ₀ - Matrix.lsCoeffs X y)‖ := by
  have hpd : (Matrix.colGram X).PosDef := (Matrix.colGram_posDef_iff_linearIndependent X).2 hfull
  have hH : (Matrix.colGram X).IsHermitian := Matrix.isHermitian_colGram X
  let eb := hH.eigenvectorBasis
  have hstar : (Xᵀ * X) *ᵥ Matrix.lsCoeffs X y = Xᵀ *ᵥ y := by
    rw [← Matrix.colGram_def]
    exact Matrix.colGram_mulVec_lsCoeffs hpd y
  have hcoord : ∀ (t : ℕ) (j : n),
      inner ℝ (eb j) (WithLp.toLp 2 (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y)) =
        (1 - η * hH.eigenvalues j) ^ t *
          inner ℝ (eb j) (WithLp.toLp 2 (θ₀ - Matrix.lsCoeffs X y)) := by
    intro t j
    induction t with
    | zero =>
      simp [gdIter]
    | succ t iht =>
      have hstep :
          gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ (t + 1) - Matrix.lsCoeffs X y =
            (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y) -
              η • (Matrix.colGram X *ᵥ
                (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y)) := by
        rw [gdIter_succ, gdStep, Matrix.colGram_def, mulVec_sub, hstar]
        abel
      have heig : Matrix.colGram X *ᵥ (eb j).ofLp = hH.eigenvalues j • (eb j).ofLp :=
        hH.mulVec_eigenvectorBasis j
      have hsymm : (Matrix.colGram X)ᵀ = Matrix.colGram X := Matrix.isSymm_colGram X
      have hvecMul : (eb j).ofLp ᵥ* Matrix.colGram X = hH.eigenvalues j • (eb j).ofLp := by
        rw [← Matrix.mulVec_transpose, hsymm, heig]
      have hinner :
          inner ℝ (eb j) (WithLp.toLp 2 (Matrix.colGram X *ᵥ
            (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y))) =
          hH.eigenvalues j *
            inner ℝ (eb j) (WithLp.toLp 2
              (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change (Matrix.colGram X *ᵥ (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y)) ⬝ᵥ
            (eb j).ofLp =
          hH.eigenvalues j *
            ((gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y) ⬝ᵥ (eb j).ofLp)
        rw [dotProduct_comm, dotProduct_mulVec, hvecMul, smul_dotProduct, smul_eq_mul,
          dotProduct_comm]
      have hsub :
          WithLp.toLp 2 (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ (t + 1) - Matrix.lsCoeffs X y) =
            WithLp.toLp 2 (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y) -
              η • WithLp.toLp 2 (Matrix.colGram X *ᵥ
                (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ t - Matrix.lsCoeffs X y)) := by
        rw [hstep]
        rfl
      rw [hsub, inner_sub_right, inner_smul_right, hinner, iht, pow_succ']
      ring
  have hsq :
      ‖WithLp.toLp 2 (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ k - Matrix.lsCoeffs X y)‖ ^ 2 ≤
        (ρ ^ k * ‖WithLp.toLp 2 (θ₀ - Matrix.lsCoeffs X y)‖) ^ 2 := by
    rw [mul_pow, ← eb.sum_sq_norm_inner_right, ← eb.sum_sq_norm_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcoord k j, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, abs_pow]
    have hpow : |1 - η * hH.eigenvalues j| ^ k ≤ ρ ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (hspec j) k
    have hpow_sq : (|1 - η * hH.eigenvalues j| ^ k) ^ 2 ≤ (ρ ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow 2
    exact mul_le_mul_of_nonneg_right hpow_sq (sq_nonneg _)
  exact le_of_sq_le_sq hsq (by positivity)

/-- Convergence of gradient descent (`main.tex:52, 139-147`): when `X` has full column rank and the
effective step size `η = α / m` satisfies `0 < η` and `η * λ_j < 2` for every eigenvalue `λ_j` of
`Xᵀ X`, the gradient descent iterates converge to the exact normal-equation solution
`Matrix.lsCoeffs X y = (Xᵀ X)⁻¹ Xᵀ y`. -/
theorem gdIter_tendsto_lsCoeffs {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X : Matrix m n ℝ} (hfull : LinearIndependent ℝ (fun j : n ↦ fun i : m ↦ X i j))
    (y : m → ℝ) {η : ℝ} (hη : 0 < η)
    (hstep : ∀ j : n, η * (Matrix.isHermitian_colGram X).eigenvalues j < 2) (θ₀ : n → ℝ) :
    Filter.Tendsto (fun k ↦ gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ k)
      Filter.atTop (nhds (Matrix.lsCoeffs X y)) := by
  have hpd : (Matrix.colGram X).PosDef := (Matrix.colGram_posDef_iff_linearIndependent X).2 hfull
  have hH : (Matrix.colGram X).IsHermitian := Matrix.isHermitian_colGram X
  let c : n → ℝ := fun j ↦ |1 - η * hH.eigenvalues j|
  have hc_lt : ∀ j : n, c j < 1 := by
    intro j
    have hne : (hH.eigenvectorBasis j).ofLp ≠ 0 := by
      intro h0
      have hnorm := hH.eigenvectorBasis.orthonormal.1 j
      have hz : hH.eigenvectorBasis j = 0 := by
        ext i
        exact congrFun h0 i
      rw [hz, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hdot_pos := hpd.dotProduct_mulVec_pos hne
    rw [star_trivial, hH.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul] at hdot_pos
    have hunit : (hH.eigenvectorBasis j).ofLp ⬝ᵥ (hH.eigenvectorBasis j).ofLp = 1 := by
      rw [← sq_norm_toLp_two, show WithLp.toLp 2 (hH.eigenvectorBasis j).ofLp =
        hH.eigenvectorBasis j from rfl, hH.eigenvectorBasis.orthonormal.1 j, one_pow]
    rw [hunit, mul_one] at hdot_pos
    have hmul_pos : 0 < η * hH.eigenvalues j := mul_pos hη hdot_pos
    have hmul_lt : η * hH.eigenvalues j < 2 := hstep j
    rw [abs_lt]
    constructor <;> linarith
  by_cases hne : Nonempty n
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
    let ρ : ℝ := c j₀
    have hρ_nonneg : 0 ≤ ρ := abs_nonneg _
    have hρ_lt : ρ < 1 := hc_lt j₀
    have hspec : ∀ j : n, |1 - η * hH.eigenvalues j| ≤ ρ := fun j ↦ hj₀ j (Finset.mem_univ j)
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow0 : Filter.Tendsto (fun k ↦ ρ ^ k * ‖WithLp.toLp 2 (θ₀ - Matrix.lsCoeffs X y)‖)
        Filter.atTop (nhds (0 * ‖WithLp.toLp 2 (θ₀ - Matrix.lsCoeffs X y)‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).mul_const _
    rw [zero_mul] at hpow0
    filter_upwards [(Metric.tendsto_nhds.mp hpow0) ε hε] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    have hcomp :
        dist (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ k i) (Matrix.lsCoeffs X y i) ≤
          ‖WithLp.toLp 2 (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ k - Matrix.lsCoeffs X y)‖ := by
      rw [Real.dist_eq]
      exact PiLp.norm_apply_le (WithLp.toLp 2 (gdIter (Xᵀ * X) (Xᵀ *ᵥ y) η θ₀ k -
        Matrix.lsCoeffs X y)) i
    exact lt_of_le_of_lt (hcomp.trans (gdIter_error_norm_le hfull y hρ_nonneg hspec θ₀ k)) hk
  · rw [tendsto_pi_nhds]
    intro i
    exact (hne ⟨i⟩).elim

end GradientDescent

/-! ### Section V: Horizontal Data Partitioning (`main.tex:230-245`) -/

section Partitioning

/-- Transpose of a row-partitioned matrix is column-partitioned. -/
private theorem transpose_fromRows {R : Type*} {m₁ m₂ n : Type*}
    (X₁ : Matrix m₁ n R) (X₂ : Matrix m₂ n R) :
    (Matrix.fromRows X₁ X₂)ᵀ = Matrix.fromCols X₁ᵀ X₂ᵀ := by
  ext i (j | j) <;> rfl

/-- Horizontal partitioning of the Gram matrix `Xᵀ X = X₁ᵀ X₁ + X₂ᵀ X₂` (`main.tex:233-238`). -/
theorem fromRows_transpose_mul_self {R : Type*} [Semiring R]
    {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (X₁ : Matrix m₁ n R) (X₂ : Matrix m₂ n R) :
    (Matrix.fromRows X₁ X₂)ᵀ * Matrix.fromRows X₁ X₂ = X₁ᵀ * X₁ + X₂ᵀ * X₂ := by
  rw [transpose_fromRows, Matrix.fromCols_mul_fromRows]

/-- Horizontal partitioning of the right-hand side `Xᵀ Y = X₁ᵀ Y₁ + X₂ᵀ Y₂` (`main.tex:239-244`). -/
theorem fromRows_transpose_mulVec_sumElim {R : Type*} [Semiring R]
    {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (X₁ : Matrix m₁ n R) (X₂ : Matrix m₂ n R) (Y₁ : m₁ → R) (Y₂ : m₂ → R) :
    (Matrix.fromRows X₁ X₂)ᵀ *ᵥ Sum.elim Y₁ Y₂ = X₁ᵀ *ᵥ Y₁ + X₂ᵀ *ᵥ Y₂ := by
  rw [transpose_fromRows, Matrix.fromCols_mulVec_sumElim]

end Partitioning

/-! ### Section V: Fixed-Point Encoding & Scaling Compatibility (`main.tex:247-256`) -/

section FixedPoint

/-- Base-10 fixed-point encoder `t = round(r * 10^s)` (`main.tex:249`). -/
noncomputable def fixedPointEncode (s : ℕ) (r : ℝ) : ℤ :=
  round (r * (10 : ℝ) ^ s)

/-- Base-10 fixed-point decoder `r' = t * 10^{-s}` (`main.tex:251`). -/
noncomputable def fixedPointDecode (s : ℕ) (t : ℤ) : ℝ :=
  (t : ℝ) * (10 : ℝ) ^ (-(s : ℤ))

/-- Sharp absolute encoding error bound `|r' - r| ≤ 10^{-s} / 2` (repairing the strict `<` printed
on `main.tex:251`). -/
theorem fixedPoint_abs_error_le (s : ℕ) (r : ℝ) :
    |fixedPointDecode s (fixedPointEncode s r) - r| ≤ (10 : ℝ) ^ (-(s : ℤ)) / 2 := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ s := by positivity
  have hpow : (10 : ℝ) ^ (-(s : ℤ)) = ((10 : ℝ) ^ s)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  have hrew : fixedPointDecode s (fixedPointEncode s r) - r =
      ((round (r * (10 : ℝ) ^ s) : ℝ) - r * (10 : ℝ) ^ s) * ((10 : ℝ) ^ s)⁻¹ := by
    rw [fixedPointDecode, fixedPointEncode, hpow, sub_mul, mul_assoc,
      mul_inv_cancel₀ h10pos.ne', mul_one]
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr h10pos), abs_sub_comm, hpow, div_eq_mul_inv,
    mul_comm ((10 : ℝ) ^ s)⁻¹]
  have hhalf : (2 : ℝ)⁻¹ = 1 / 2 := (one_div 2).symm
  rw [hhalf]
  exact mul_le_mul_of_nonneg_right (abs_sub_round (r * (10 : ℝ) ^ s)) (by positivity)

/-- Counterexample showing the strict inequality `|r' - r| < 10^{-s} / 2` printed on `main.tex:251`
fails at half-integers for every scaling factor `s : ℕ`: at `r = 10^{-s} / 2`, every integer
encoding `t : ℤ` has decoding error at least `10^{-s} / 2`. -/
theorem fixedPoint_strict_error_false (s : ℕ) :
    ∃ r : ℝ, ∀ t : ℤ, ¬ |fixedPointDecode s t - r| < (10 : ℝ) ^ (-(s : ℤ)) / 2 := by
  refine ⟨(10 : ℝ) ^ (-(s : ℤ)) / 2, fun t ↦ not_lt.mpr ?_⟩
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ (-(s : ℤ)) := by positivity
  have hrew : fixedPointDecode s t - (10 : ℝ) ^ (-(s : ℤ)) / 2 =
      ((t : ℝ) - 1 / 2) * (10 : ℝ) ^ (-(s : ℤ)) := by
    rw [fixedPointDecode]
    ring
  rw [hrew, abs_mul, abs_of_pos h10pos, div_eq_mul_inv, mul_comm ((10 : ℝ) ^ (-(s : ℤ)))]
  refine mul_le_mul_of_nonneg_right ?_ h10pos.le
  rcases le_or_gt t 0 with ht | ht
  · have ht' : (t : ℝ) ≤ 0 := by exact_mod_cast ht
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr ht
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Away from half-integers (`r * 10^s ≠ k + 1/2` for all `k : ℤ`), the strict inequality
`|r' - r| < 10^{-s} / 2` holds. -/
theorem fixedPoint_abs_error_lt_of_not_halfInt (s : ℕ) (r : ℝ)
    (hnot : ∀ k : ℤ, r * (10 : ℝ) ^ s ≠ (k : ℝ) + 1 / 2) :
    |fixedPointDecode s (fixedPointEncode s r) - r| < (10 : ℝ) ^ (-(s : ℤ)) / 2 := by
  have hle := fixedPoint_abs_error_le s r
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ s := by positivity
  have hpow : (10 : ℝ) ^ (-(s : ℤ)) = ((10 : ℝ) ^ s)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  have hrew : fixedPointDecode s (fixedPointEncode s r) - r =
      ((round (r * (10 : ℝ) ^ s) : ℝ) - r * (10 : ℝ) ^ s) * ((10 : ℝ) ^ s)⁻¹ := by
    rw [fixedPointDecode, fixedPointEncode, hpow, sub_mul, mul_assoc,
      mul_inv_cancel₀ h10pos.ne', mul_one]
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr h10pos), hpow, div_eq_mul_inv,
    mul_comm ((10 : ℝ) ^ s)⁻¹] at heq
  have habs : |(round (r * (10 : ℝ) ^ s) : ℝ) - r * (10 : ℝ) ^ s| = 1 / 2 := by
    have := mul_right_cancel₀ (inv_ne_zero h10pos.ne') heq
    simpa [one_div] using this
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs with hpos | hneg
  · exact hnot (round (r * (10 : ℝ) ^ s) - 1) (by push_cast; linarith)
  · exact hnot (round (r * (10 : ℝ) ^ s)) (by linarith)

/-- Scaling-factor compatibility (`main.tex:252-255`): scaling `X` by `10^{s₁}`, `θ` by `10^{s₂}`,
and `Y` by `10^{s₁ + s₂}` scales the gradient `Xᵀ X θ - Xᵀ Y` by `10^{2 s₁ + s₂}`. -/
theorem fixedPoint_gradient_scaling {m n : Type*} [Fintype m] [Fintype n]
    (s₁ s₂ : ℕ) (X : Matrix m n ℝ) (Y : m → ℝ) (θ : n → ℝ) :
    let Xs : Matrix m n ℝ := ((10 : ℝ) ^ s₁) • X
    let θs : n → ℝ := ((10 : ℝ) ^ s₂) • θ
    let Ys : m → ℝ := ((10 : ℝ) ^ (s₁ + s₂)) • Y
    (Xsᵀ * Xs) *ᵥ θs - Xsᵀ *ᵥ Ys =
      ((10 : ℝ) ^ (2 * s₁ + s₂)) • ((Xᵀ * X) *ᵥ θ - Xᵀ *ᵥ Y) := by
  dsimp only
  have h1 : (((10 : ℝ) ^ s₁ • X)ᵀ * ((10 : ℝ) ^ s₁ • X)) *ᵥ ((10 : ℝ) ^ s₂ • θ) =
      ((10 : ℝ) ^ (2 * s₁ + s₂)) • ((Xᵀ * X) *ᵥ θ) := by
    rw [transpose_smul, smul_mul, Matrix.mul_smul, smul_mulVec, smul_mulVec, mulVec_smul,
      smul_smul, smul_smul]
    congr 1
    rw [two_mul, pow_add, pow_add]
  have h2 : (((10 : ℝ) ^ s₁ • X)ᵀ) *ᵥ ((10 : ℝ) ^ (s₁ + s₂) • Y) =
      ((10 : ℝ) ^ (2 * s₁ + s₂)) • (Xᵀ *ᵥ Y) := by
    rw [transpose_smul, smul_mulVec, mulVec_smul, smul_smul, ← pow_add]
    congr 2
    omega
  rw [h1, h2, smul_sub]

/-- Decoding the scaled gradient `10^{2 s₁ + s₂} (Xᵀ X θ - Xᵀ Y)` by multiplying by
`10^{-(2 s₁ + s₂)}` recovers `Xᵀ X θ - Xᵀ Y` identically (`main.tex:255`). -/
theorem fixedPoint_gradient_scaling_decode {m n : Type*} [Fintype m] [Fintype n]
    (s₁ s₂ : ℕ) (X : Matrix m n ℝ) (Y : m → ℝ) (θ : n → ℝ) :
    let Xs : Matrix m n ℝ := ((10 : ℝ) ^ s₁) • X
    let θs : n → ℝ := ((10 : ℝ) ^ s₂) • θ
    let Ys : m → ℝ := ((10 : ℝ) ^ (s₁ + s₂)) • Y
    ((10 : ℝ) ^ (-(2 * s₁ + s₂ : ℤ))) • ((Xsᵀ * Xs) *ᵥ θs - Xsᵀ *ᵥ Ys) =
      (Xᵀ * X) *ᵥ θ - Xᵀ *ᵥ Y := by
  dsimp only
  rw [fixedPoint_gradient_scaling s₁ s₂ X Y θ, smul_smul]
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  have hcancel : (10 : ℝ) ^ (-(2 * s₁ + s₂ : ℤ)) * (10 : ℝ) ^ (2 * s₁ + s₂) = 1 := by
    rw [← zpow_natCast (10 : ℝ), ← zpow_add₀ h10]
    norm_num
  rw [hcancel, one_smul]

end FixedPoint

/-! ### Section V: End-of-Protocol Equation System (`main.tex:345-348`) -/

section EndOfProtocolSystem

/-- Final-iteration equation known to Alice after learning `θ_N` (`main.tex:347`):
`θ_N = θ_{N-1} - (α / m) ((A₁ + A₂) θ_{N-1} - (b₁ + b₂))`, where `A₁ = X₁ᵀ X₁`, `b₁ = X₁ᵀ Y₁`,
and `θ_{N-1}` are unknown to Alice. -/
def finalStepEq {n : Type*} [Fintype n]
    (A₂ : Matrix n n ℝ) (b₂ θN : n → ℝ) (α mVal : ℝ)
    (θPrev : n → ℝ) (A₁ : Matrix n n ℝ) (b₁ : n → ℝ) : Prop :=
  θN = θPrev - (α / mVal) • ((A₁ + A₂) *ᵥ θPrev - (b₁ + b₂))

/-- Real vector-space dimension of Alice's unknowns `(θ_{N-1}, X₁ᵀ X₁, X₁ᵀ Y₁)` is `n² + 2n`
(`main.tex:345-346`). -/
theorem finrank_finalStepUnknowns (n : ℕ) :
    Module.finrank ℝ ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) = n ^ 2 + 2 * n := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin]
  ring

/-- Real vector-space dimension of the equation space `ℝⁿ` is `n` (`main.tex:346`). -/
theorem finrank_finalStepEquations (n : ℕ) :
    Module.finrank ℝ (Fin n → ℝ) = n := by
  rw [Module.finrank_pi, Fintype.card_fin]

/-- Underdeterminedness of `main.tex:347`: whenever `α ≠ 0` and `mVal ≠ 0`, for EVERY choice of
`θPrev` and EVERY choice of `A₁` (symmetric or otherwise), there exists a unique `b₁` solving the
final-iteration equation. Hence `θ_N` never uniquely determines `(A₁, b₁)` for `n ≥ 1`. -/
theorem finalStepEq_exists_unique_b₁ {n : Type*} [Fintype n]
    (A₂ : Matrix n n ℝ) (b₂ θN : n → ℝ) {α mVal : ℝ} (hα : α ≠ 0) (hm : mVal ≠ 0)
    (θPrev : n → ℝ) (A₁ : Matrix n n ℝ) :
    ∃! b₁ : n → ℝ, finalStepEq A₂ b₂ θN α mVal θPrev A₁ b₁ := by
  have hη : α / mVal ≠ 0 := div_ne_zero hα hm
  refine ⟨(mVal / α) • (θN - θPrev) + (A₁ + A₂) *ᵥ θPrev - b₂, ?_, ?_⟩
  · unfold finalStepEq
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hα, hm]
    ring
  · intro b₁ hb₁
    unfold finalStepEq at hb₁
    ext i
    have hi := congrFun hb₁ i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hα, hm]
    have hhi : (α / mVal) * (((A₁ + A₂) *ᵥ θPrev) i - (b₁ i + b₂ i)) = θPrev i - θN i := by
      linarith
    have hmul := congrArg (· * mVal) hhi
    have hcancel : (α / mVal) * (((A₁ + A₂) *ᵥ θPrev) i - (b₁ i + b₂ i)) * mVal =
        α * (((A₁ + A₂) *ᵥ θPrev) i - (b₁ i + b₂ i)) := by
      field_simp [hm]
    rw [hcancel] at hmul
    linarith

end EndOfProtocolSystem

end Papers.arxiv_1901_09281
