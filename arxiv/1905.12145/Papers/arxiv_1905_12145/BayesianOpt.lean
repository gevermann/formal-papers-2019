module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Stefanie Jegelka, "Optimal
   approximation for unconstrained non-submodular minimization", arXiv:1905.12145 (v4),
   https://arxiv.org/abs/1905.12145. Original paper copyright (c) 2019-2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_12145.ColumnSelection

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured Batch Bayesian Optimization: Variance Reduction

This module formalizes Gaussian process posterior covariance, posterior variance, and the
variance reduction acquisition function, together with its reduction to noisy column subset
selection and `(β, β)`-weak DR-modularity from Section 4.2 (`applications.tex:97-134`) and
Appendix C.2 (`appendix.tex:408-416`) of El Halabi and Jegelka (`arXiv:1905.12145 (v4)`), under
standard Lean axioms.

## Main declarations

* `kernelSubmatrix`, `kernelCrossVec`, `posteriorCov`, `posteriorVar`, `varianceReduction`:
  Gaussian process posterior covariance `k_S(x_i, x_j)`, posterior variance `σ_S^2(x_i)`, and
  variance reduction `G(S) = ∑ i, (K i i - σ_S^2(x_i))` (`applications.tex:105-117`).
* `posDef_kernelSubmatrix_add_sq`, `isUnit_kernelSubmatrix_add_sq`: positive definiteness and
  invertibility of `K_S + σ ^ 2 • I` for positive-definite kernels `K`.
* `posDefSqrt`, `posDefSqrt_transpose`, `posDefSqrt_mul_self`, `posDefSqrt_posDef`,
  `eigenvalues₀_zero_posDefSqrt_sq`, `eigenvalues₀_last_posDefSqrt_sq`: symmetric
  positive-definite square root `K^{1/2}` and extreme eigenvalue identities.
* `kernelVarLoss`, `posteriorVar_sub_eq_kernelVarLoss_sub_sInf`,
  `varianceReduction_eq_two_mul_colSelGain`: reduction of variance reduction to noisy column
  subset selection via `A = K^{1/2}` (`appendix.tex:408-416`).
* `cor_var_red_col_sel`, `prop_var_red_wdr_mod`: monotonicity and `(β, β)`-weak DR-modularity of
  `varianceReduction K σ` with `β = λ_min(K) ^ 2 / (λ_max(K) * (λ_min(K) + σ ^ 2))`, strictly
  sharpening Proposition 6 (`applications.tex:119-122`) and Corollary 3 (`appendix.tex:408-416`),
  which state `(λ_min(K) / (σ ^ 2 + λ_min(K))) ^ 2 * (λ_min(K) / λ_max(K))`.
* `prop_var_red_wdr_mod_fin2_check`: concrete `2 × 2` symmetric positive-definite kernel sanity
  check verifying positive definiteness, exact extreme eigenvalues, and nontriviality of the
  marginal reduction and weak DR-modularity conclusion.

## Source correspondence

* `applications.tex:105-117`: `kernelSubmatrix`, `kernelCrossVec`, `posteriorCov`,
  `posteriorVar`, `varianceReduction`.
* Appendix C.2, Corollary 3 (`appendix.tex:408-416`): `posDefSqrt`, `kernelVarLoss`,
  `varianceReduction_eq_two_mul_colSelGain`, `cor_var_red_col_sel`.
* Section 4.2, Proposition 6 (`applications.tex:119-122`): `prop_var_red_wdr_mod`.
-/

public section

namespace Papers.arxiv_1905_12145

open scoped InnerProductSpace Matrix

/-! ### 1. Gaussian Process Posterior Covariance, Variance, and Variance Reduction -/

section GaussianProcessVarianceReduction

/-- Principal submatrix `K_S = [K i j]_{i, j ∈ S}` of a kernel matrix `K : Matrix V V ℝ`. -/
def kernelSubmatrix {V : Type*} (K : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  K.submatrix Subtype.val Subtype.val

theorem kernelSubmatrix_def {V : Type*} (K : Matrix V V ℝ) (S : Finset V) :
    kernelSubmatrix K S = K.submatrix Subtype.val Subtype.val := by rfl

@[simp]
theorem kernelSubmatrix_apply {V : Type*} (K : Matrix V V ℝ) (S : Finset V) (i j : S) :
    kernelSubmatrix K S i j = K i.1 j.1 := by rfl

/-- Cross-covariance vector `k_S(x_i) = [K j i]_{j ∈ S}` restricted to the subset `S`. -/
def kernelCrossVec {V : Type*} (K : Matrix V V ℝ) (S : Finset V) (i : V) : S → ℝ :=
  fun j ↦ K j.1 i

theorem kernelCrossVec_def {V : Type*} (K : Matrix V V ℝ) (S : Finset V) (i : V) :
    kernelCrossVec K S i = fun j ↦ K j.1 i := by rfl

@[simp]
theorem kernelCrossVec_apply {V : Type*} (K : Matrix V V ℝ) (S : Finset V) (i : V) (j : S) :
    kernelCrossVec K S i j = K j.1 i := by rfl

/-- Gaussian process posterior covariance
`k_S(x_i, x_j) = K i j - k_S(x_i)ᵀ (K_S + σ ^ 2 I)⁻¹ k_S(x_j)` given observations on `S`
with observation noise variance `σ ^ 2`. -/
noncomputable def posteriorCov {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ)
    (S : Finset V) (i j : V) : ℝ :=
  K i j -
    dotProduct (kernelCrossVec K S i)
      ((kernelSubmatrix K S + σ ^ 2 • (1 : Matrix S S ℝ))⁻¹.mulVec (kernelCrossVec K S j))

theorem posteriorCov_def {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ)
    (S : Finset V) :
    posteriorCov K σ S = fun i j ↦ K i j -
      dotProduct (kernelCrossVec K S i)
        ((kernelSubmatrix K S + σ ^ 2 • (1 : Matrix S S ℝ))⁻¹.mulVec
          (kernelCrossVec K S j)) := by rfl

theorem posteriorCov_apply {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ)
    (S : Finset V) (i j : V) :
    posteriorCov K σ S i j = K i j -
      dotProduct (kernelCrossVec K S i)
        ((kernelSubmatrix K S + σ ^ 2 • (1 : Matrix S S ℝ))⁻¹.mulVec
          (kernelCrossVec K S j)) := by rfl

@[simp]
theorem posteriorCov_empty {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ) (i j : V) :
    posteriorCov K σ ∅ i j = K i j := by
  rw [posteriorCov_apply]; simp [dotProduct]

/-- Gaussian process posterior variance `σ_S^2(x_i) = k_S(x_i, x_i)` given observations on
`S`. -/
noncomputable def posteriorVar {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ)
    (S : Finset V) (i : V) : ℝ :=
  posteriorCov K σ S i i

theorem posteriorVar_def {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ)
    (S : Finset V) :
    posteriorVar K σ S = fun i ↦ posteriorCov K σ S i i := by rfl

theorem posteriorVar_apply {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ)
    (S : Finset V) (i : V) :
    posteriorVar K σ S i = posteriorCov K σ S i i := by rfl

@[simp]
theorem posteriorVar_empty {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (σ : ℝ) (i : V) :
    posteriorVar K σ ∅ i = K i i := by
  rw [posteriorVar_apply, posteriorCov_empty]

/-- Variance reduction acquisition function `G(S) = ∑ i, (K i i - posteriorVar K σ S i)`
measuring the total reduction in posterior variance across `V`. -/
noncomputable def varianceReduction {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) : ℝ :=
  ∑ i : V, (K i i - posteriorVar K σ S i)

theorem varianceReduction_def {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℝ) (σ : ℝ) :
    varianceReduction K σ = fun S ↦ ∑ i : V, (K i i - posteriorVar K σ S i) := by rfl

theorem varianceReduction_apply {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℝ) (σ : ℝ) (S : Finset V) :
    varianceReduction K σ S = ∑ i : V, (K i i - posteriorVar K σ S i) := by rfl

@[simp]
theorem varianceReduction_empty {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℝ) (σ : ℝ) :
    varianceReduction K σ ∅ = 0 := by
  simp [varianceReduction_apply]

/-- For a positive-definite kernel matrix `K`, the regularized principal submatrix
`K_S + σ ^ 2 • 1` is positive definite for every `σ : ℝ` and `S : Finset V`. -/
theorem posDef_kernelSubmatrix_add_sq {V : Type*} [DecidableEq V] {K : Matrix V V ℝ}
    (hK : K.PosDef) (σ : ℝ) (S : Finset V) :
    (kernelSubmatrix K S + σ ^ 2 • (1 : Matrix S S ℝ)).PosDef :=
  (hK.submatrix Subtype.val_injective).add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- For a positive-definite kernel matrix `K`, the regularized principal submatrix
`K_S + σ ^ 2 • 1` is invertible for every `σ : ℝ` and `S : Finset V`. -/
theorem isUnit_kernelSubmatrix_add_sq {V : Type*} [DecidableEq V] {K : Matrix V V ℝ}
    (hK : K.PosDef) (σ : ℝ) (S : Finset V) :
    IsUnit (kernelSubmatrix K S + σ ^ 2 • (1 : Matrix S S ℝ)) :=
  (posDef_kernelSubmatrix_add_sq hK σ S).isUnit

end GaussianProcessVarianceReduction

/-! ### 2. Symmetric Positive-Definite Square Root `K^{1/2}` and Extreme Eigenvalues -/

section PosDefSqrt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric positive-definite square root `K^{1/2} = U * diagonal (fun i ↦ √(λ_i)) * Uᵀ` of a
real symmetric positive-definite matrix `K`, constructed from its spectral diagonalization. -/
noncomputable def posDefSqrt {K : Matrix V V ℝ} (hK : K.PosDef) : Matrix V V ℝ :=
  let U : Matrix V V ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  let d : V → ℝ := fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i)
  U * Matrix.diagonal d * Uᵀ

theorem posDefSqrt_def {K : Matrix V V ℝ} (hK : K.PosDef) :
    posDefSqrt hK =
      (hK.isHermitian.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i)) *
        (hK.isHermitian.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  rfl

/-- `posDefSqrt hK` is symmetric (`(posDefSqrt hK)ᵀ = posDefSqrt hK`). -/
theorem posDefSqrt_transpose {K : Matrix V V ℝ} (hK : K.PosDef) :
    (posDefSqrt hK)ᵀ = posDefSqrt hK := by
  rw [posDefSqrt_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `posDefSqrt hK` is Hermitian. -/
theorem posDefSqrt_isHermitian {K : Matrix V V ℝ} (hK : K.PosDef) :
    (posDefSqrt hK).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact posDefSqrt_transpose hK

/-- Squaring `posDefSqrt hK` recovers `K`: `posDefSqrt hK * posDefSqrt hK = K`. -/
theorem posDefSqrt_mul_self {K : Matrix V V ℝ} (hK : K.PosDef) :
    posDefSqrt hK * posDefSqrt hK = K := by
  set U : Matrix V V ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  set d : V → ℝ := fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, hstar] using Unitary.coe_star_mul_self hK.isHermitian.eigenvectorUnitary
  have hd_sq : Matrix.diagonal d * Matrix.diagonal d =
      Matrix.diagonal hK.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal
      (funext fun i ↦ Real.mul_self_sqrt (hK.eigenvalues_pos i).le)
  have hspec : U * Matrix.diagonal hK.isHermitian.eigenvalues * Uᵀ = K := by
    have h := hK.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa only [U, hstar, RCLike.ofReal_real_eq_id, Function.id_comp] using h.symm
  rw [posDefSqrt_def]
  calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
      = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
        rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hK.isHermitian.eigenvalues * Uᵀ := by rw [hd_sq]
    _ = K := hspec

/-- `posDefSqrt hK` is positive definite. -/
theorem posDefSqrt_posDef {K : Matrix V V ℝ} (hK : K.PosDef) :
    (posDefSqrt hK).PosDef := by
  set U : Matrix V V ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
  have hD : (Matrix.diagonal (fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hK.eigenvalues_pos i)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUUt : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, hstar] using
      Unitary.coe_mul_star_self hK.isHermitian.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, Unitary.coe_star, hstar] using
      Unitary.coe_star_mul_self hK.isHermitian.eigenvectorUnitary
  rw [posDefSqrt_def, ← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff ⟨⟨U, Uᵀ, hUUt, hUtU⟩, rfl⟩).mpr hD

/-- For `A = posDefSqrt hK`, `⟪A x, A y⟫ = ⟪x, K y⟫` for all `x, y : EuclideanSpace ℝ V`. -/
theorem inner_toEuclideanLin_posDefSqrt {K : Matrix V V ℝ} (hK : K.PosDef)
    (x y : EuclideanSpace ℝ V) :
    ⟪(posDefSqrt hK).toEuclideanLin x, (posDefSqrt hK).toEuclideanLin y⟫_ℝ =
      ⟪x, K.toEuclideanLin y⟫_ℝ := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (posDefSqrt_isHermitian hK)
  rw [hsym x ((posDefSqrt hK).toEuclideanLin y)]
  have hcomp : (posDefSqrt hK).toEuclideanLin ((posDefSqrt hK).toEuclideanLin y) =
      K.toEuclideanLin y := by
    ext r
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      posDefSqrt_mul_self hK]
  rw [hcomp]

/-- For `A = posDefSqrt hK`, `‖A x‖ ^ 2 = ⟪x, K x⟫` for all `x : EuclideanSpace ℝ V`. -/
theorem norm_toEuclideanLin_posDefSqrt_sq {K : Matrix V V ℝ} (hK : K.PosDef)
    (x : EuclideanSpace ℝ V) :
    ‖(posDefSqrt hK).toEuclideanLin x‖ ^ 2 = ⟪x, K.toEuclideanLin x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_posDefSqrt]

private lemma exists_eigenvalue_eq_eigenvalues₀ {B : Matrix V V ℝ} (hH : B.IsHermitian)
    (k : Fin (Fintype.card V)) :
    ∃ j : V, hH.eigenvalues j = hH.eigenvalues₀ k := by
  have hmem : (RCLike.ofReal (hH.eigenvalues₀ k) : ℝ) ∈ B.charpoly.roots := by
    rw [hH.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
  rw [hH.roots_charpoly_eq_eigenvalues] at hmem
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  exact ⟨j, by simpa using hj⟩

private lemma posDef_eigenvalues₀_pos {B : Matrix V V ℝ} (hB : B.PosDef)
    (k : Fin (Fintype.card V)) :
    0 < hB.isHermitian.eigenvalues₀ k := by
  obtain ⟨j, hj⟩ := exists_eigenvalue_eq_eigenvalues₀ hB.isHermitian k
  rw [← hj]
  exact hB.eigenvalues_pos j

private lemma exists_unit_eigenvector_eigenvalues₀ {B : Matrix V V ℝ} (hH : B.IsHermitian)
    (k : Fin (Fintype.card V)) :
    ∃ v : EuclideanSpace ℝ V, ‖v‖ = 1 ∧ B.toEuclideanLin v = (hH.eigenvalues₀ k) • v := by
  obtain ⟨j, hj_eq⟩ := exists_eigenvalue_eq_eigenvalues₀ hH k
  refine ⟨hH.eigenvectorBasis j, hH.eigenvectorBasis.norm_eq_one j, ?_⟩
  ext r
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hj_eq, PiLp.smul_apply,
    Pi.smul_apply, smul_eq_mul] using congrFun (hH.mulVec_eigenvectorBasis j) r

/-- The largest eigenvalue of `posDefSqrt hK` squares to the largest eigenvalue of `K`. -/
theorem eigenvalues₀_zero_posDefSqrt_sq {K : Matrix V V ℝ} [Nonempty V] (hK : K.PosDef) :
    ((posDefSqrt_posDef hK).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 =
      hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  set A := posDefSqrt hK
  set hA := posDefSqrt_posDef hK
  set lamMaxK := hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMaxA := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_norm, hv_eig⟩ :=
      exists_unit_eigenvector_eigenvalues₀ hA.isHermitian ⟨0, Fintype.card_pos⟩
    have hnormA : ‖A.toEuclideanLin v‖ ^ 2 = lamMaxA ^ 2 := by
      rw [hv_eig, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
    have hray := (hK.isHermitian.rayleigh_sandwich_toEuclideanLin v).2
    rwa [hv_norm, one_pow, mul_one, ← norm_toEuclideanLin_posDefSqrt_sq hK v, hnormA] at hray
  · obtain ⟨u, hu_norm, hu_eig⟩ :=
      exists_unit_eigenvector_eigenvalues₀ hK.isHermitian ⟨0, Fintype.card_pos⟩
    have hquadK : ⟪u, K.toEuclideanLin u⟫_ℝ = lamMaxK := by
      rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hsand := (hA.posSemidef.norm_toEuclideanLin_sandwich u).2
    rw [hu_norm, mul_one] at hsand
    have hsq := mul_self_le_mul_self (norm_nonneg _) hsand
    rwa [← sq, ← sq, norm_toEuclideanLin_posDefSqrt_sq hK u, hquadK] at hsq

/-- The smallest eigenvalue of `posDefSqrt hK` squares to the smallest eigenvalue of `K`. -/
theorem eigenvalues₀_last_posDefSqrt_sq {K : Matrix V V ℝ} [Nonempty V] (hK : K.PosDef) :
    ((posDefSqrt_posDef hK).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2 =
      hK.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set A := posDefSqrt hK
  set hA := posDefSqrt_posDef hK
  let idx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMinK := hK.isHermitian.eigenvalues₀ idx
  set lamMinA := hA.isHermitian.eigenvalues₀ idx
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_eigenvalues₀ hK.isHermitian idx
    have hquadK : ⟪u, K.toEuclideanLin u⟫_ℝ = lamMinK := by
      rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hsand := (hA.posSemidef.norm_toEuclideanLin_sandwich u).1
    rw [hu_norm, mul_one] at hsand
    have hsq := mul_self_le_mul_self (posDef_eigenvalues₀_pos hA idx).le hsand
    rwa [← sq, ← sq, norm_toEuclideanLin_posDefSqrt_sq hK u, hquadK] at hsq
  · obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_eigenvalues₀ hA.isHermitian idx
    have hnormA : ‖A.toEuclideanLin v‖ ^ 2 = lamMinA ^ 2 := by
      rw [hv_eig, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
    have hray := (hK.isHermitian.rayleigh_sandwich_toEuclideanLin v).1
    rwa [hv_norm, one_pow, mul_one, ← norm_toEuclideanLin_posDefSqrt_sq hK v, hnormA] at hray

end PosDefSqrt

/-! ### 3. Reduction to Noisy Column Subset Selection and Weak DR-Modularity -/

section VarianceReductionWDR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unhalved regularized least-squares objective
`ℓ_i(z) = ‖a_i - A z‖ ^ 2 + σ ^ 2 * ‖z‖ ^ 2` matching the Gaussian process variance reduction
formulation. -/
noncomputable def kernelVarLoss (A : Matrix V V ℝ) (i : V) (σ : ℝ)
    (z : EuclideanSpace ℝ V) : ℝ :=
  ‖matrixCol A i - A.toEuclideanLin z‖ ^ 2 + σ ^ 2 * ‖z‖ ^ 2

theorem kernelVarLoss_def (A : Matrix V V ℝ) (i : V) (σ : ℝ) :
    kernelVarLoss A i σ =
      fun z ↦ ‖matrixCol A i - A.toEuclideanLin z‖ ^ 2 + σ ^ 2 * ‖z‖ ^ 2 := by
  rfl

@[simp]
theorem kernelVarLoss_apply (A : Matrix V V ℝ) (i : V) (σ : ℝ) (z : EuclideanSpace ℝ V) :
    kernelVarLoss A i σ z = ‖matrixCol A i - A.toEuclideanLin z‖ ^ 2 + σ ^ 2 * ‖z‖ ^ 2 := by
  rfl

/-- `kernelVarLoss A i σ z` is twice `ridgeLoss A (matrixCol A i) σ z`. -/
theorem kernelVarLoss_eq_two_mul_ridgeLoss (A : Matrix V V ℝ) (i : V) (σ : ℝ)
    (z : EuclideanSpace ℝ V) :
    kernelVarLoss A i σ z = 2 * ridgeLoss A (matrixCol A i) σ z := by
  rw [kernelVarLoss_apply, ridgeLoss_apply]
  ring

/-- The support-restricted infimum of `kernelVarLoss A i σ` equals twice the support-restricted
minimum of `ridgeLoss A (matrixCol A i) σ`. -/
theorem sInf_kernelVarLoss_eq (A : Matrix V V ℝ) (i : V) (σ : ℝ) (S : Finset V) :
    sInf (kernelVarLoss A i σ '' {z | ∀ j, j ∉ S → z j = 0}) =
      2 * ridgeLoss A (matrixCol A i) σ (ridgeMinimizer A (matrixCol A i) σ S) := by
  set zMin := ridgeMinimizer A (matrixCol A i) σ S
  have hzMin_mem : zMin ∈ {z : EuclideanSpace ℝ V | ∀ j, j ∉ S → z j = 0} :=
    fun j hj ↦ ridgeMinimizer_eq_zero_of_notMem A (matrixCol A i) σ S hj
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨zMin, hzMin_mem, kernelVarLoss_eq_two_mul_ridgeLoss A i σ zMin⟩
    rintro _ ⟨z, -, rfl⟩
    rw [kernelVarLoss_eq_two_mul_ridgeLoss]
    exact mul_nonneg (by norm_num) (ridgeLoss_nonneg A (matrixCol A i) σ z)
  · refine le_csInf ⟨_, ⟨zMin, hzMin_mem, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [kernelVarLoss_eq_two_mul_ridgeLoss]
    exact mul_le_mul_of_nonneg_left (ridgeLoss_ridgeMinimizer_le A (matrixCol A i) σ S hz)
      (by norm_num)

/-- Support-restricted drop of `kernelVarLoss A i σ` equals
`2 * ridgeLossGain A (matrixCol A i) σ S`. -/
theorem kernelVarLoss_sub_sInf_eq_two_mul_ridgeLossGain (A : Matrix V V ℝ) (i : V) (σ : ℝ)
    (S : Finset V) :
    kernelVarLoss A i σ 0 - sInf (kernelVarLoss A i σ '' {z | ∀ j, j ∉ S → z j = 0}) =
      2 * ridgeLossGain A (matrixCol A i) σ S := by
  rw [kernelVarLoss_eq_two_mul_ridgeLoss, sInf_kernelVarLoss_eq,
    ridgeLossGain_eq_sub_ridgeMinimizer]
  ring

private lemma inner_single_toEuclideanLin_eq_apply {B : Matrix V V ℝ} (j : V)
    (y : EuclideanSpace ℝ V) :
    ⟪WithLp.toLp 2 (Pi.single j (1 : ℝ)), B.toEuclideanLin y⟫_ℝ = (B.toEuclideanLin y) j := by
  simpa [EuclideanSpace.single] using
    EuclideanSpace.inner_single_left (𝕜 := ℝ) j (1 : ℝ) (B.toEuclideanLin y)

private lemma inner_single_K_single {K : Matrix V V ℝ} (i j : V) :
    ⟪WithLp.toLp 2 (Pi.single j (1 : ℝ)),
        K.toEuclideanLin (WithLp.toLp 2 (Pi.single i (1 : ℝ)))⟫_ℝ = K j i := by
  rw [inner_single_toEuclideanLin_eq_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

omit [DecidableEq V] in
private lemma sum_univ_eq_sum_coe_of_zero_outside (S : Finset V) (g : V → ℝ)
    (hg : ∀ l, l ∉ S → g l = 0) :
    ∑ l : V, g l = ∑ l : S, g l.1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : V ↦ l ∈ S)]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : V ↦ ¬ l ∈ S), g l = 0 :=
    Finset.sum_eq_zero fun l hl ↦ hg l (Finset.mem_filter.mp hl).2
  rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact (Finset.sum_attach S g).symm

/-- Termwise identity relating posterior variance reduction at point `i` to the noisy column
selection ridge gain for `A = posDefSqrt hK`. -/
theorem posteriorVar_sub_eq_two_mul_ridgeLossGain {K : Matrix V V ℝ} (hK : K.PosDef) (σ : ℝ)
    (S : Finset V) (i : V) :
    K i i - posteriorVar K σ S i =
      2 * ridgeLossGain (posDefSqrt hK) (matrixCol (posDefSqrt hK) i) σ S := by
  set A := posDefSqrt hK
  set hA := posDefSqrt_posDef hK
  set MS : Matrix S S ℝ := kernelSubmatrix K S + σ ^ 2 • (1 : Matrix S S ℝ)
  set kS : S → ℝ := kernelCrossVec K S i
  set uS : S → ℝ := MS⁻¹.mulVec kS
  set zS : EuclideanSpace ℝ V := WithLp.toLp 2 (fun j : V ↦ if hj : j ∈ S then uS ⟨j, hj⟩ else 0)
  have hMS_unit : IsUnit MS := isUnit_kernelSubmatrix_add_sq hK σ S
  have hMS_mul : MS.mulVec uS = kS := by
    let _ := hMS_unit.invertible
    calc MS.mulVec uS = (MS * MS⁻¹).mulVec kS := Matrix.mulVec_mulVec kS MS MS⁻¹
      _ = kS := by rw [Matrix.mul_inv_of_invertible MS, Matrix.one_mulVec]
  have hzS_supp : ∀ j, j ∉ S → zS j = 0 := fun j hj ↦ by simp [zS, hj]
  have hK_mulVec_zS : ∀ j : V, (K.toEuclideanLin zS) j = ∑ l : S, K j l.1 * uS l := by
    intro j
    have h1 : (K.toEuclideanLin zS) j = ∑ l : V, K j l * zS l := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [h1, sum_univ_eq_sum_coe_of_zero_outside S (fun l ↦ K j l * zS l)
      (fun l hl ↦ by simp [hzS_supp l hl])]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [zS, l.2]
  have hzS_norm_eq : ∀ j ∈ S,
      ⟪A.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)),
        matrixCol A i - A.toEuclideanLin zS⟫_ℝ = σ ^ 2 * zS j := by
    intro j hj
    set ej : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single j 1)
    set ei : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single i 1)
    rw [matrixCol_apply_vec, inner_sub_right, inner_toEuclideanLin_posDefSqrt hK ej ei,
      inner_toEuclideanLin_posDefSqrt hK ej zS, inner_single_K_single i j,
      inner_single_toEuclideanLin_eq_apply, hK_mulVec_zS j]
    have hrow := congrFun hMS_mul ⟨j, hj⟩
    have h1 : (MS.mulVec uS) ⟨j, hj⟩ = (∑ l : S, K j l.1 * uS l) + σ ^ 2 * uS ⟨j, hj⟩ := by
      simp only [MS, Matrix.mulVec, dotProduct, Matrix.add_apply, kernelSubmatrix_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hk : kS ⟨j, hj⟩ = K j i := kernelCrossVec_apply K S i ⟨j, hj⟩
    have hzSj : zS j = uS ⟨j, hj⟩ := by simp [zS, hj]
    rw [hzSj]
    linarith
  have hzS_min : zS = ridgeMinimizer A (matrixCol A i) σ S :=
    eq_ridgeMinimizer_of_normal_eq_of_posDef hA (matrixCol A i) σ hzS_supp hzS_norm_eq
  have hcol_norm : ‖matrixCol A i‖ ^ 2 = K i i := by
    rw [matrixCol_apply_vec, norm_toEuclideanLin_posDefSqrt_sq hK]
    exact inner_single_K_single i i
  have hinner_col_zS : ⟪matrixCol A i, A.toEuclideanLin zS⟫_ℝ = dotProduct kS uS := by
    rw [matrixCol_apply_vec, inner_toEuclideanLin_posDefSqrt hK _ zS,
      inner_single_toEuclideanLin_eq_apply, hK_mulVec_zS i]
    have hKsymm : Kᵀ = K := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hKil : K i l.1 = K l.1 i := congrFun (congrFun hKsymm l.1) i
    rw [hKil]; rfl
  have hzS_quad : ‖A.toEuclideanLin zS‖ ^ 2 + σ ^ 2 * ‖zS‖ ^ 2 = dotProduct kS uS := by
    rw [norm_toEuclideanLin_posDefSqrt_sq hK zS]
    have hquadK :
        ⟪zS, K.toEuclideanLin zS⟫_ℝ = dotProduct uS ((kernelSubmatrix K S).mulVec uS) := by
      rw [PiLp.inner_apply, sum_univ_eq_sum_coe_of_zero_outside S
        (fun j ↦ ⟪zS j, (K.toEuclideanLin zS) j⟫_ℝ) (fun j hj ↦ by simp [hzS_supp j hj]),
        dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, show zS j.1 = uS j by simp [zS, j.2],
        hK_mulVec_zS j.1]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have hnormzS : ‖zS‖ ^ 2 = dotProduct uS uS := by
      rw [EuclideanSpace.real_norm_sq_eq, sum_univ_eq_sum_coe_of_zero_outside S
        (fun j ↦ (zS j) ^ 2) (fun j hj ↦ by simp [hzS_supp j hj]), dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [show zS j.1 = uS j by simp [zS, j.2], sq]
    rw [hquadK, hnormzS, dotProduct_comm kS uS, ← hMS_mul]
    simp [MS, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [posteriorVar_apply, posteriorCov_apply, ridgeLossGain_eq_sub_ridgeMinimizer, ← hzS_min,
    ridgeLoss_zero, ridgeLoss_apply]
  have h1 : ‖matrixCol A i - A.toEuclideanLin zS‖ ^ 2 =
      K i i - 2 * dotProduct kS uS + ‖A.toEuclideanLin zS‖ ^ 2 := by
    rw [norm_sub_sq_real, hcol_norm, hinner_col_zS]
  linarith

/-- Termwise identity equating `K i i - posteriorVar K σ S i` with the drop in `kernelVarLoss`. -/
theorem posteriorVar_sub_eq_kernelVarLoss_sub_sInf {K : Matrix V V ℝ} (hK : K.PosDef) (σ : ℝ)
    (S : Finset V) (i : V) :
    K i i - posteriorVar K σ S i =
      kernelVarLoss (posDefSqrt hK) i σ 0 -
        sInf (kernelVarLoss (posDefSqrt hK) i σ '' {z | ∀ j, j ∉ S → z j = 0}) := by
  rw [posteriorVar_sub_eq_two_mul_ridgeLossGain hK σ S i,
    kernelVarLoss_sub_sInf_eq_two_mul_ridgeLossGain]

/-- `varianceReduction K σ S` equals twice the noisy column subset selection objective
`colSelGain (posDefSqrt hK) σ S`. -/
theorem varianceReduction_eq_two_mul_colSelGain {K : Matrix V V ℝ} (hK : K.PosDef) (σ : ℝ)
    (S : Finset V) :
    varianceReduction K σ S = 2 * colSelGain (posDefSqrt hK) σ S := by
  rw [varianceReduction_apply, colSelGain_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ posteriorVar_sub_eq_two_mul_ridgeLossGain hK σ S i

/-- `varianceReduction K σ S` equals the sum over `i : V` of the support-restricted drops of
`kernelVarLoss (posDefSqrt hK) i σ`. -/
theorem varianceReduction_eq_sum_kernelVarLoss {K : Matrix V V ℝ} (hK : K.PosDef) (σ : ℝ)
    (S : Finset V) :
    varianceReduction K σ S =
      ∑ i : V, (kernelVarLoss (posDefSqrt hK) i σ 0 -
        sInf (kernelVarLoss (posDefSqrt hK) i σ '' {z | ∀ j, j ∉ S → z j = 0})) := by
  rw [varianceReduction_apply]
  exact Finset.sum_congr rfl fun i _ ↦ posteriorVar_sub_eq_kernelVarLoss_sub_sInf hK σ S i

/-- Reduction of Gaussian process variance reduction to noisy column subset selection via
`K^{1/2}`: `varianceReduction K σ` equals the support-restricted drop of `kernelVarLoss` summed
over `V`, and is monotone and `(β, β)`-weakly DR-modular with
`β = λ_min(K) ^ 2 / (λ_max(K) * (σ ^ 2 + λ_min(K)))`. -/
theorem cor_var_red_col_sel {K : Matrix V V ℝ} [Nonempty V] (hK : K.PosDef) (σ : ℝ) :
    let lamMax := hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMin := hK.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let β := lamMin ^ 2 / (lamMax * (σ ^ 2 + lamMin))
    (∀ S : Finset V, varianceReduction K σ S =
      ∑ i : V, (kernelVarLoss (posDefSqrt hK) i σ 0 -
        sInf (kernelVarLoss (posDefSqrt hK) i σ '' {z | ∀ j, j ∉ S → z j = 0}))) ∧
      Monotone (varianceReduction K σ) ∧
      IsWeaklyDRModular (varianceReduction K σ) β β := by
  dsimp only
  set A := posDefSqrt hK
  set hA := posDefSqrt_posDef hK
  obtain ⟨hmono, hwdr, -⟩ := prop_col_sel_wdr_mod_repaired hA σ
  set lamMaxA := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMinA := hA.isHermitian.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hβ_eq :
      lamMinA ^ 4 / (lamMaxA ^ 2 * (lamMinA ^ 2 + σ ^ 2)) =
        (hK.isHermitian.eigenvalues₀
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2 /
          (hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
            (σ ^ 2 + hK.isHermitian.eigenvalues₀
              ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
    have h4 : lamMinA ^ 4 = (lamMinA ^ 2) ^ 2 := by ring
    rw [h4, eigenvalues₀_zero_posDefSqrt_sq hK, eigenvalues₀_last_posDefSqrt_sq hK,
      add_comm (σ ^ 2)]
  have hfun : varianceReduction K σ = fun S ↦ 2 * colSelGain A σ S :=
    funext (varianceReduction_eq_two_mul_colSelGain hK σ)
  refine ⟨fun S ↦ varianceReduction_eq_sum_kernelVarLoss hK σ S, ?_, ?_⟩
  · intro S₁ S₂ hS
    rw [varianceReduction_eq_two_mul_colSelGain hK σ S₁,
      varianceReduction_eq_two_mul_colSelGain hK σ S₂]
    exact mul_le_mul_of_nonneg_left (hmono hS) (by norm_num)
  · rw [hfun, ← hβ_eq]
    exact hwdr.smul_pos (by norm_num)

/-- For any symmetric positive-definite kernel matrix `K` and noise parameter `σ : ℝ`,
`varianceReduction K σ` is normalized (`G(∅) = 0`), non-decreasing, and `(β, β)`-weakly
DR-modular with `β = λ_min(K) ^ 2 / (λ_max(K) * (λ_min(K) + σ ^ 2))`. -/
theorem prop_var_red_wdr_mod {K : Matrix V V ℝ} [Nonempty V] (hK : K.PosDef) (σ : ℝ) :
    let lamMax := hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamMin := hK.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let β := lamMin ^ 2 / (lamMax * (lamMin + σ ^ 2))
    varianceReduction K σ ∅ = 0 ∧
      Monotone (varianceReduction K σ) ∧
      IsWeaklyDRModular (varianceReduction K σ) β β := by
  dsimp only
  obtain ⟨-, hmono, hwdr⟩ := cor_var_red_col_sel hK σ
  rw [add_comm (σ ^ 2)] at hwdr
  exact ⟨varianceReduction_empty K σ, hmono, hwdr⟩

end VarianceReductionWDR

/-! ### 4. Concrete Intended-Domain Sanity Check on `Fin 2` -/

section SanityCheck

private def sanityKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]

private lemma sanityKernel_isHermitian : sanityKernel.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sanityKernel]

private lemma sanityKernel_posDef : sanityKernel.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos sanityKernel_isHermitian fun x hx ↦ ?_
  have hval : star x ⬝ᵥ sanityKernel *ᵥ x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sanityKernel,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rw [hval]
  rcases hne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma sanityKernel_eigenvalues :
    sanityKernel_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 3 ∧
      sanityKernel_posDef.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 := by
  set hH := sanityKernel_posDef.isHermitian
  have hsand : ∀ x : EuclideanSpace ℝ (Fin 2),
      1 * ‖x‖ ^ 2 ≤ ⟪x, sanityKernel.toEuclideanLin x⟫_ℝ ∧
        ⟪x, sanityKernel.toEuclideanLin x⟫_ℝ ≤ 3 * ‖x‖ ^ 2 := by
    intro x
    have hq : ⟪x, sanityKernel.toEuclideanLin x⟫_ℝ =
        2 * (x 0) ^ 2 + 2 * x 0 * x 1 + 2 * (x 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [sanityKernel, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    rw [hq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact ⟨by nlinarith [sq_nonneg (x 0 + x 1)], by nlinarith [sq_nonneg (x 0 - x 1)]⟩
  have heig_bounds : ∀ j : Fin 2, 1 ≤ hH.eigenvalues j ∧ hH.eigenvalues j ≤ 3 := by
    intro j
    have heq : hH.eigenvalues j =
        ⟪hH.eigenvectorBasis j, sanityKernel.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℝ := by
      rw [hH.eigenvalues_eq j]
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct_comm]
    obtain ⟨hlo, hhi⟩ := hsand (hH.eigenvectorBasis j)
    rw [hH.eigenvectorBasis.norm_eq_one j, one_pow, ← heq] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  let idx0 : Fin (Fintype.card (Fin 2)) := ⟨0, Fintype.card_pos⟩
  let idx1 : Fin (Fintype.card (Fin 2)) :=
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨j0, hj0⟩ := exists_eigenvalue_eq_eigenvalues₀ hH idx0
  obtain ⟨j1, hj1⟩ := exists_eigenvalue_eq_eigenvalues₀ hH idx1
  have hmax_le : hH.eigenvalues₀ idx0 ≤ 3 := hj0 ▸ (heig_bounds j0).2
  have hmin_ge : 1 ≤ hH.eigenvalues₀ idx1 := hj1 ▸ (heig_bounds j1).1
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hu_norm : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [u]
  have hv_norm : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [v]
  have hu_quad : ⟪u, sanityKernel.toEuclideanLin u⟫_ℝ = 6 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, sanityKernel, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hv_quad : ⟪v, sanityKernel.toEuclideanLin v⟫_ℝ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [v, sanityKernel, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hmax_ge : 3 ≤ hH.eigenvalues₀ idx0 := by
    have hhi := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq u
    rw [hu_norm, hu_quad] at hhi
    linarith
  have hmin_le : hH.eigenvalues₀ idx1 ≤ 1 := by
    have hlo := hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
    rw [hv_norm, hv_quad] at hlo
    linarith
  exact ⟨le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge⟩

private lemma mulVec_inv_eq_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) {v w : α → ℝ} (hmul : M.mulVec w = v) :
    M⁻¹.mulVec v = w := by
  let _ := hM.invertible
  calc M⁻¹.mulVec v = M⁻¹.mulVec (M.mulVec w) := by rw [hmul]
    _ = (M⁻¹ * M).mulVec w := Matrix.mulVec_mulVec w M⁻¹ M
    _ = (1 : Matrix α α ℝ).mulVec w := by rw [Matrix.inv_mul_of_invertible M]
    _ = w := Matrix.one_mulVec w

private lemma sum_singleton_zero_fin2 (f : ↥({0} : Finset (Fin 2)) → ℝ) :
    ∑ x : ↥({0} : Finset (Fin 2)), f x = f ⟨0, Finset.mem_singleton_self 0⟩ := by
  rw [Finset.sum_eq_single ⟨0, Finset.mem_singleton_self 0⟩]
  · intro ⟨k, hk⟩ _ hne; exact False.elim (hne (Subtype.ext (Finset.mem_singleton.mp hk)))
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma sum_univ_fin2_subtype (f : ↥(Finset.univ : Finset (Fin 2)) → ℝ) :
    ∑ x : ↥(Finset.univ : Finset (Fin 2)), f x =
      f ⟨0, Finset.mem_univ 0⟩ + f ⟨1, Finset.mem_univ 1⟩ := by
  have heq : ∑ x : ↥(Finset.univ : Finset (Fin 2)), f x =
      ∑ i : Fin 2, f ⟨i, Finset.mem_univ i⟩ :=
    Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Fin 2 ↦ Finset.mem_univ _))
      f (fun i ↦ f ⟨i, Finset.mem_univ i⟩) (fun _ ↦ rfl)
  rw [heq, Fin.sum_univ_two]

private lemma fin2_varianceReduction_eq (S : Finset (Fin 2)) (v0 v1 : S → ℝ)
    (hv0 : (kernelSubmatrix sanityKernel S + (1 : ℝ) ^ 2 • (1 : Matrix S S ℝ)).mulVec v0 =
      kernelCrossVec sanityKernel S 0)
    (hv1 : (kernelSubmatrix sanityKernel S + (1 : ℝ) ^ 2 • (1 : Matrix S S ℝ)).mulVec v1 =
      kernelCrossVec sanityKernel S 1) :
    varianceReduction sanityKernel 1 S =
      dotProduct (kernelCrossVec sanityKernel S 0) v0 +
        dotProduct (kernelCrossVec sanityKernel S 1) v1 := by
  have hM := isUnit_kernelSubmatrix_add_sq sanityKernel_posDef 1 S
  rw [varianceReduction_apply, Fin.sum_univ_two, posteriorVar_apply, posteriorVar_apply,
    posteriorCov_apply, posteriorCov_apply,
    mulVec_inv_eq_of_isUnit hM hv0, mulVec_inv_eq_of_isUnit hM hv1]
  ring

/-- Concrete intended-domain sanity check on `Fin 2`: the symmetric kernel `[[2, 1], [1, 2]]`
with `σ = 1` is positive definite, has extreme eigenvalues `3` and `1` (giving `β = 1 / 6`),
satisfies `varianceReduction K 1 ∅ = 0`, `varianceReduction K 1 {0} = 5 / 3`,
`varianceReduction K 1 Finset.univ = 11 / 4`, and exhibits monotonicity and nontrivial
`(1 / 6, 1 / 6)`-weak DR-modularity. -/
theorem prop_var_red_wdr_mod_fin2_check :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    ∃ hK : K.PosDef,
      let lamMax := hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
      let lamMin := hK.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let β := lamMin ^ 2 / (lamMax * (lamMin + (1 : ℝ) ^ 2))
      lamMax = 3 ∧ lamMin = 1 ∧ β = 1 / 6 ∧
        varianceReduction K 1 ∅ = 0 ∧
        varianceReduction K 1 {0} = 5 / 3 ∧
        varianceReduction K 1 Finset.univ = 11 / 4 ∧
        Monotone (varianceReduction K 1) ∧
        IsWeaklyDRModular (varianceReduction K 1) β β := by
  refine ⟨sanityKernel_posDef, ?_⟩
  dsimp only
  obtain ⟨hmax, hmin⟩ := sanityKernel_eigenvalues
  obtain ⟨h0, hmono, hwdr⟩ := prop_var_red_wdr_mod sanityKernel_posDef 1
  have hβ :
      (sanityKernel_posDef.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2 /
        (sanityKernel_posDef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          (sanityKernel_posDef.isHermitian.eigenvalues₀
              ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
            (1 : ℝ) ^ 2)) = 1 / 6 := by
    rw [hmax, hmin]; norm_num
  have hS0 : varianceReduction sanityKernel 1 {0} = 5 / 3 := by
    let v0 : ↥({0} : Finset (Fin 2)) → ℝ := fun _ ↦ 2 / 3
    let v1 : ↥({0} : Finset (Fin 2)) → ℝ := fun _ ↦ 1 / 3
    have hv0 : (kernelSubmatrix sanityKernel {0} +
        (1 : ℝ) ^ 2 • (1 : Matrix _ _ ℝ)).mulVec v0 = kernelCrossVec sanityKernel {0} 0 := by
      ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj
      change (∑ x : ↥({0} : Finset (Fin 2)), _ * v0 x) = _
      rw [sum_singleton_zero_fin2]; simp [v0, sanityKernel]; norm_num
    have hv1 : (kernelSubmatrix sanityKernel {0} +
        (1 : ℝ) ^ 2 • (1 : Matrix _ _ ℝ)).mulVec v1 = kernelCrossVec sanityKernel {0} 1 := by
      ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj
      change (∑ x : ↥({0} : Finset (Fin 2)), _ * v1 x) = _
      rw [sum_singleton_zero_fin2]; simp [v1, sanityKernel]; norm_num
    rw [fin2_varianceReduction_eq {0} v0 v1 hv0 hv1, dotProduct, dotProduct,
      sum_singleton_zero_fin2, sum_singleton_zero_fin2]
    simp [v0, v1, sanityKernel]; norm_num
  have hSuniv : varianceReduction sanityKernel 1 Finset.univ = 11 / 4 := by
    let S : Finset (Fin 2) := Finset.univ
    let w0 : S → ℝ := fun j ↦ if j.1 = 0 then 5 / 8 else 1 / 8
    let w1 : S → ℝ := fun j ↦ if j.1 = 0 then 1 / 8 else 5 / 8
    have hw0 : (kernelSubmatrix sanityKernel S +
        (1 : ℝ) ^ 2 • (1 : Matrix _ _ ℝ)).mulVec w0 = kernelCrossVec sanityKernel S 0 := by
      ext ⟨j, hj⟩; change (∑ x : S, _ * w0 x) = _
      rw [sum_univ_fin2_subtype]; fin_cases j <;> (simp [w0, sanityKernel]; norm_num)
    have hw1 : (kernelSubmatrix sanityKernel S +
        (1 : ℝ) ^ 2 • (1 : Matrix _ _ ℝ)).mulVec w1 = kernelCrossVec sanityKernel S 1 := by
      ext ⟨j, hj⟩; change (∑ x : S, _ * w1 x) = _
      rw [sum_univ_fin2_subtype]; fin_cases j <;> (simp [w1, sanityKernel]; norm_num)
    rw [fin2_varianceReduction_eq S w0 w1 hw0 hw1, dotProduct, dotProduct,
      sum_univ_fin2_subtype, sum_univ_fin2_subtype]
    simp [w0, w1, sanityKernel]; norm_num
  exact ⟨hmax, hmin, hβ, h0, hS0, hSuniv, hmono, hwdr⟩

end SanityCheck

end Papers.arxiv_1905_12145
