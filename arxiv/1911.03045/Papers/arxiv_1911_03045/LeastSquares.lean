module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Joshi, Paul T. Brown, Stephen
   Joe, "On approximating the shape of one dimensional functions", arXiv:1911.03045v1,
   https://arxiv.org/abs/1911.03045. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_03045.Defs

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Weighted and Ordinary Least Squares Polynomial Equivalence and Interpolation

Formalization of Section 2 of Chaitanya Joshi, Paul T. Brown, and Stephen Joe, *On approximating
the shape of one dimensional functions* (`arXiv:1911.03045v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1911_03045.smul_kronecker`, `Papers.arxiv_1911_03045.kronecker_smul`,
  `Papers.arxiv_1911_03045.mul_kronecker_mul`,
  `Papers.arxiv_1911_03045.inv_kronecker_of_isUnit`,
  `Papers.arxiv_1911_03045.transpose_kronecker`: Kronecker product algebraic identities
  (scalar multiplication, mixed product, nonsingular inverse, and transposition).
* `Papers.arxiv_1911_03045.onesColVec`, `Papers.arxiv_1911_03045.allOnesMatrix`,
  `Papers.arxiv_1911_03045.blockDesignMatrix`, `Papers.arxiv_1911_03045.blockWeightMatrix`:
  block Vandermonde design matrix $\underline{M} = M \otimes \mathbf{1}_{m \times 1}$ and block
  diagonal weight matrix $\underline{W} = W \otimes I_m$.
* `Papers.arxiv_1911_03045.transpose_blockDesignMatrix_mul_blockDesignMatrix`,
  `transpose_blockDesignMatrix_mul_blockWeightMatrix_mul_blockDesignMatrix`,
  `Papers.arxiv_1911_03045.isUnit_det_olsNormalMatrix`,
  `Papers.arxiv_1911_03045.isUnit_det_wlsNormalMatrix`,
  `Papers.arxiv_1911_03045.olsHatMatrix_eq`, `Papers.arxiv_1911_03045.wlsHatMatrix_eq`:
  normal matrix Kronecker factorizations, nonsingularity under distinct nodes and positive
  multiplicities/weights, and hat-matrix reduction to $\frac{1}{m}(I_n \otimes J_m)$.
* `Papers.arxiv_1911_03045.olsCoeffVec`, `Papers.arxiv_1911_03045.wlsCoeffVec`,
  `Papers.arxiv_1911_03045.olsFittedVec`, `Papers.arxiv_1911_03045.wlsFittedVec`,
  `Papers.arxiv_1911_03045.olsPoly`, `Papers.arxiv_1911_03045.wlsPoly`:
  ordinary and weighted least squares coefficient vectors, fitted response vectors, and degree
  $\le n - 1$ regression polynomials.
* `Papers.arxiv_1911_03045.wlsCoeffVec_eq_olsCoeffVec`,
  `Papers.arxiv_1911_03045.wlsPoly_eq_olsPoly`,
  `Papers.arxiv_1911_03045.wlsFittedVec_eq_olsFittedVec`:
  equivalence of weighted and ordinary least squares polynomials and fitted values when weights
  are constant within each coordinate fiber.
* `Papers.arxiv_1911_03045.eval_olsPoly_eq_mean`,
  `Papers.arxiv_1911_03045.eval_olsPoly_eq_pointwiseMean`,
  `Papers.arxiv_1911_03045.olsPoly_eq_lagrange_interpolate_pointwiseMean`,
  `Papers.arxiv_1911_03045.eval_olsPoly_eq_nodalReconstruct_pointwiseMean`:
  exact interpolation of fiber pointwise means $\hat{f}_j(z_k)$ and identity with the Lagrange
  interpolating polynomial.
* `Papers.arxiv_1911_03045.eval_partitionOlsPoly_eq_partitionMean`,
  `Papers.arxiv_1911_03045.partitionOlsPoly_eq_lagrange_interpolate_partitionMean`,
  `Papers.arxiv_1911_03045.eval_partitionOlsPoly_eq_nodalReconstruct_partitionMean`:
  partitioned least squares interpolation of bin means $\tilde{f}_{j,k}$ at left bin endpoints
  and identity with the Lagrange interpolating polynomial.

## Source correspondence

* Section 2, Lemma 1 (`Paper_Joshi_Brown_Joe_Arxiv.tex`, lines 377--399):
  `smul_kronecker`, `kronecker_smul`, `mul_kronecker_mul`, `inv_kronecker_of_isUnit`,
  `transpose_kronecker`.
* Section 2, block design and weight matrices (`Paper_Joshi_Brown_Joe_Arxiv.tex`, lines 334--373):
  `onesColVec`, `allOnesMatrix`, `blockDesignMatrix`, `blockWeightMatrix`,
  `transpose_blockDesignMatrix_mul_blockDesignMatrix`,
  `transpose_blockDesignMatrix_mul_blockWeightMatrix_mul_blockDesignMatrix`.
* Section 2, Theorem 2.2 (lines 403--438):
  `olsHatMatrix_eq`, `wlsHatMatrix_eq`, `wlsCoeffVec_eq_olsCoeffVec`, `wlsPoly_eq_olsPoly`,
  `wlsFittedVec_eq_olsFittedVec`.
* Section 2, Theorem 2.3 (lines 442--472):
  `eval_olsPoly_eq_mean`, `eval_olsPoly_eq_pointwiseMean`,
  `olsPoly_eq_lagrange_interpolate_pointwiseMean`,
  `eval_olsPoly_eq_nodalReconstruct_pointwiseMean`.
* Section 2, Theorem 2.4 (lines 509--513):
  `eval_partitionOlsPoly_eq_partitionMean`,
  `partitionOlsPoly_eq_lagrange_interpolate_partitionMean`,
  `eval_partitionOlsPoly_eq_nodalReconstruct_partitionMean`.
-/

@[expose] public section

open Polynomial Matrix PaperLib
open scoped BigOperators Kronecker

namespace Papers.arxiv_1911_03045

/-! ### 1. Kronecker Product Properties -/

section KroneckerProperties

/-- Left scalar compatibility of the Kronecker product: `(c • A) ⊗ₖ B = c • (A ⊗ₖ B)`. -/
theorem smul_kronecker {l m n p R : Type*} [CommRing R] (c : R)
    (A : Matrix l m R) (B : Matrix n p R) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) :=
  Matrix.smul_kronecker c A B

/-- Right scalar compatibility of the Kronecker product: `A ⊗ₖ (c • B) = c • (A ⊗ₖ B)`. -/
theorem kronecker_smul {l m n p R : Type*} [CommRing R] (c : R)
    (A : Matrix l m R) (B : Matrix n p R) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) :=
  Matrix.kronecker_smul c A B

/-- Combined scalar compatibility of the Kronecker product:
`(c • A) ⊗ₖ B = A ⊗ₖ (c • B)` and both equal `c • (A ⊗ₖ B)`. -/
theorem smul_kronecker_eq_kronecker_smul {l m n p R : Type*} [CommRing R] (c : R)
    (A : Matrix l m R) (B : Matrix n p R) :
    (c • A) ⊗ₖ B = A ⊗ₖ (c • B) ∧ A ⊗ₖ (c • B) = c • (A ⊗ₖ B) :=
  ⟨by rw [Matrix.smul_kronecker, Matrix.kronecker_smul], Matrix.kronecker_smul c A B⟩

/-- Mixed-product property of the Kronecker product: `(A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D)`. -/
theorem mul_kronecker_mul {l m n p q r R : Type*} [CommRing R] [Fintype m] [Fintype p]
    (A : Matrix l m R) (B : Matrix n p R) (C : Matrix m q R) (D : Matrix p r R) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

/-- Inverse property of the Kronecker product for nonsingular square matrices over a commutative
ring: `A ⊗ₖ B` has unit determinant and `(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹`. -/
theorem inv_kronecker_of_isUnit {m n R : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix n n R} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    IsUnit (A ⊗ₖ B).det ∧ (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  have hAB : IsUnit (A ⊗ₖ B).det := Matrix.isUnit_det_kronecker hA hB
  have hinv := Matrix.mul_nonsing_inv_kronecker hA hB
  refine ⟨hAB, ?_⟩
  calc (A ⊗ₖ B)⁻¹
      = 1 * (A ⊗ₖ B)⁻¹ := (Matrix.one_mul _).symm
    _ = ((A⁻¹ ⊗ₖ B⁻¹) * (A ⊗ₖ B)) * (A ⊗ₖ B)⁻¹ := by rw [hinv.2]
    _ = (A⁻¹ ⊗ₖ B⁻¹) * ((A ⊗ₖ B) * (A ⊗ₖ B)⁻¹) := Matrix.mul_assoc _ _ _
    _ = A⁻¹ ⊗ₖ B⁻¹ := by rw [Matrix.mul_nonsing_inv _ hAB, Matrix.mul_one]

/-- Transposition property of the Kronecker product: `(A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ`. -/
theorem transpose_kronecker {l m n p R : Type*} [CommRing R]
    (A : Matrix l m R) (B : Matrix n p R) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

end KroneckerProperties

/-! ### 2. Block Vandermonde Design Matrix and Block Weight Matrix -/

section BlockMatrices

/-- Column vector $\mathbf{1}_{m \times 1}$ of all ones in $\mathbb{R}^{m \times 1}$. -/
def onesColVec (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem onesColVec_def (m : ℕ) :
    onesColVec m = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem onesColVec_apply (m : ℕ) (r : Fin m) (c : Fin 1) :
    onesColVec m r c = 1 := rfl

/-- Square all-ones matrix $J_m = \mathbf{1}_{m \times 1}\mathbf{1}_{m \times 1}^T$ in
$\mathbb{R}^{m \times m}$. -/
def allOnesMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (m : ℕ) :
    allOnesMatrix m = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem allOnesMatrix_apply (m : ℕ) (r r' : Fin m) :
    allOnesMatrix m r r' = 1 := rfl

/-- Inner product identity $\mathbf{1}_{m \times 1}^T \mathbf{1}_{m \times 1} = m I_1$. -/
theorem transpose_onesColVec_mul_onesColVec (m : ℕ) :
    (onesColVec m)ᵀ * onesColVec m = (m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]

/-- Outer product identity $\mathbf{1}_{m \times 1} \mathbf{1}_{m \times 1}^T = J_m$. -/
theorem onesColVec_mul_transpose_onesColVec (m : ℕ) :
    onesColVec m * (onesColVec m)ᵀ = allOnesMatrix m := by
  ext r r'
  simp [Matrix.mul_apply]

/-- Block Vandermonde design matrix $\underline{M} = M \otimes \mathbf{1}_{m \times 1}$ of size
$(n m) \times n$ for abscissa nodes `z : Fin n → ℝ` repeated with multiplicity `m`. -/
def blockDesignMatrix {n : ℕ} (z : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin n × Fin m) (Fin n × Fin 1) ℝ :=
  Matrix.vandermonde z ⊗ₖ onesColVec m

theorem blockDesignMatrix_def {n : ℕ} (z : Fin n → ℝ) (m : ℕ) :
    blockDesignMatrix z m = Matrix.vandermonde z ⊗ₖ onesColVec m := rfl

@[simp, grind =]
theorem blockDesignMatrix_apply {n : ℕ} (z : Fin n → ℝ) (m : ℕ)
    (row : Fin n × Fin m) (col : Fin n × Fin 1) :
    blockDesignMatrix z m row col = z row.1 ^ col.1.val := by
  simp [blockDesignMatrix_def, Matrix.kroneckerMap_apply, Matrix.vandermonde_apply]

/-- Block diagonal weight matrix $\underline{W} = W \otimes I_m$ assigning weight `w k` to all
`m` observations in the `k`-th abscissa fiber. -/
def blockWeightMatrix {n : ℕ} (w : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.diagonal w ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)

theorem blockWeightMatrix_def {n : ℕ} (w : Fin n → ℝ) (m : ℕ) :
    blockWeightMatrix w m = Matrix.diagonal w ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := rfl

@[simp, grind =]
theorem blockWeightMatrix_apply {n : ℕ} (w : Fin n → ℝ) (m : ℕ)
    (row col : Fin n × Fin m) :
    blockWeightMatrix w m row col = if row = col then w row.1 else 0 := by
  rcases row with ⟨k, r⟩
  rcases col with ⟨k', r'⟩
  simp only [blockWeightMatrix_def, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k = k' <;> by_cases hr : r = r' <;> simp [hk, hr]

/-- Kronecker factorization of the ordinary least squares normal matrix:
$\underline{M}^T \underline{M} = (M^T M) \otimes (m I_1)$. -/
theorem transpose_blockDesignMatrix_mul_blockDesignMatrix {n : ℕ} (z : Fin n → ℝ) (m : ℕ) :
    (blockDesignMatrix z m)ᵀ * blockDesignMatrix z m =
      ((Matrix.vandermonde z)ᵀ * Matrix.vandermonde z) ⊗ₖ
        ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [blockDesignMatrix_def, transpose_kronecker, mul_kronecker_mul,
    transpose_onesColVec_mul_onesColVec]

/-- Kronecker factorization of the weighted least squares normal matrix:
$\underline{M}^T \underline{W} \underline{M} = (M^T W M) \otimes (m I_1)$. -/
theorem transpose_blockDesignMatrix_mul_blockWeightMatrix_mul_blockDesignMatrix
    {n : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ) (m : ℕ) :
    (blockDesignMatrix z m)ᵀ * blockWeightMatrix w m * blockDesignMatrix z m =
      ((Matrix.vandermonde z)ᵀ * Matrix.diagonal w * Matrix.vandermonde z) ⊗ₖ
        ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [blockDesignMatrix_def, blockWeightMatrix_def, transpose_kronecker,
    mul_kronecker_mul, mul_kronecker_mul, Matrix.mul_one,
    transpose_onesColVec_mul_onesColVec]

/-- The square Vandermonde matrix `Matrix.vandermonde z` has unit determinant whenever the
abscissas `z : Fin n → ℝ` are pairwise distinct. -/
theorem isUnit_det_vandermonde {n : ℕ} {z : Fin n → ℝ} (hz : Function.Injective z) :
    IsUnit (Matrix.vandermonde z).det := by
  rw [Matrix.det_vandermonde]
  refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  exact sub_ne_zero.mpr fun hzj ↦ hij (hz hzj.symm)

private theorem isUnit_det_mul_inv {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    IsUnit (A * B).det ∧ (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hAB : IsUnit (A * B).det := by
    rw [Matrix.det_mul]
    exact hA.mul hB
  refine ⟨hAB, ?_⟩
  calc (A * B)⁻¹
      = 1 * (A * B)⁻¹ := (Matrix.one_mul _).symm
    _ = ((B⁻¹ * A⁻¹) * (A * B)) * (A * B)⁻¹ := by
          have h1 : (B⁻¹ * A⁻¹) * (A * B) = 1 := by
            calc (B⁻¹ * A⁻¹) * (A * B)
                = B⁻¹ * (A⁻¹ * A) * B := by simp only [Matrix.mul_assoc]
              _ = B⁻¹ * 1 * B := by rw [Matrix.nonsing_inv_mul A hA]
              _ = B⁻¹ * B := by rw [Matrix.mul_one]
              _ = 1 := Matrix.nonsing_inv_mul B hB
          rw [h1]
    _ = (B⁻¹ * A⁻¹) * ((A * B) * (A * B)⁻¹) := Matrix.mul_assoc _ _ _
    _ = B⁻¹ * A⁻¹ := by rw [Matrix.mul_nonsing_inv _ hAB, Matrix.mul_one]

private theorem isUnit_det_smul_one_fin_one {m : ℕ} (hm : 1 ≤ m) :
    IsUnit ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
  rw [Matrix.det_fin_one]
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
  exact Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm))

private theorem inv_smul_one_fin_one {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hdet := isUnit_det_smul_one_fin_one hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hmul : ((1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_mul_cancel hm_ne,
      one_smul, Matrix.mul_one]
  calc ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹
      = 1 * ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ := (Matrix.one_mul _).symm
    _ = (((1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) *
          ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ := by rw [hmul]
    _ = ((1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            ((m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) := Matrix.mul_assoc _ _ _
    _ = (1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Nonsingularity of the OLS normal matrix $\underline{M}^T \underline{M}$ when `z` is
injective and `1 ≤ m`. -/
theorem isUnit_det_olsNormalMatrix {n m : ℕ} {z : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) :
    IsUnit ((blockDesignMatrix z m)ᵀ * blockDesignMatrix z m).det := by
  rw [transpose_blockDesignMatrix_mul_blockDesignMatrix]
  have hV := isUnit_det_vandermonde hz
  have hVtV : IsUnit ((Matrix.vandermonde z)ᵀ * Matrix.vandermonde z).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact hV.mul hV
  exact Matrix.isUnit_det_kronecker hVtV (isUnit_det_smul_one_fin_one hm)

/-- Nonsingularity of the WLS normal matrix $\underline{M}^T \underline{W} \underline{M}$ when
`z` is injective, `1 ≤ m`, and all fiber weights `w k` are nonzero. -/
theorem isUnit_det_wlsNormalMatrix {n m : ℕ} {z w : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) (hw : ∀ k : Fin n, w k ≠ 0) :
    IsUnit ((blockDesignMatrix z m)ᵀ * blockWeightMatrix w m * blockDesignMatrix z m).det := by
  rw [transpose_blockDesignMatrix_mul_blockWeightMatrix_mul_blockDesignMatrix]
  have hV := isUnit_det_vandermonde hz
  have hW : IsUnit (Matrix.diagonal w).det := by
    rw [Matrix.det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hw k)
  have hVtWV : IsUnit ((Matrix.vandermonde z)ᵀ * Matrix.diagonal w * Matrix.vandermonde z).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hV.mul hW).mul hV
  exact Matrix.isUnit_det_kronecker hVtWV (isUnit_det_smul_one_fin_one hm)

/-- Closed-form Kronecker reduction of the OLS hat matrix:
$\underline{M}(\underline{M}^T \underline{M})^{-1} \underline{M}^T =
\frac{1}{m}(I_n \otimes J_m)$. -/
theorem olsHatMatrix_eq {n m : ℕ} {z : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) :
    blockDesignMatrix z m *
        ((blockDesignMatrix z m)ᵀ * blockDesignMatrix z m)⁻¹ *
        (blockDesignMatrix z m)ᵀ =
      (1 / (m : ℝ)) • ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ allOnesMatrix m) := by
  set V := Matrix.vandermonde z
  have hV : IsUnit V.det := isUnit_det_vandermonde hz
  have hVt : IsUnit Vᵀ.det := by rw [Matrix.det_transpose]; exact hV
  have hVtV := isUnit_det_mul_inv hVt hV
  have hM := isUnit_det_smul_one_fin_one hm
  have hKron := inv_kronecker_of_isUnit hVtV.1 hM
  rw [transpose_blockDesignMatrix_mul_blockDesignMatrix, hKron.2, hVtV.2, inv_smul_one_fin_one hm,
    blockDesignMatrix_def, transpose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
  have hLeft : V * (V⁻¹ * (Vᵀ)⁻¹) * Vᵀ = 1 := by
    calc V * (V⁻¹ * (Vᵀ)⁻¹) * Vᵀ
        = (V * V⁻¹) * ((Vᵀ)⁻¹ * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.mul_nonsing_inv V hV, Matrix.nonsing_inv_mul Vᵀ hVt]
      _ = 1 := Matrix.mul_one 1
  have hRight : onesColVec m * ((1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      (onesColVec m)ᵀ = (1 / (m : ℝ)) • allOnesMatrix m := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, onesColVec_mul_transpose_onesColVec]
  rw [hLeft, hRight, Matrix.kronecker_smul]

/-- Closed-form Kronecker reduction of the WLS hat matrix:
$\underline{M}(\underline{M}^T \underline{W} \underline{M})^{-1} \underline{M}^T \underline{W} =
\frac{1}{m}(I_n \otimes J_m)$. -/
theorem wlsHatMatrix_eq {n m : ℕ} {z w : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) (hw : ∀ k : Fin n, w k ≠ 0) :
    blockDesignMatrix z m *
        ((blockDesignMatrix z m)ᵀ * blockWeightMatrix w m * blockDesignMatrix z m)⁻¹ *
        (blockDesignMatrix z m)ᵀ * blockWeightMatrix w m =
      (1 / (m : ℝ)) • ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ allOnesMatrix m) := by
  set V := Matrix.vandermonde z
  set W := Matrix.diagonal w
  have hV : IsUnit V.det := isUnit_det_vandermonde hz
  have hVt : IsUnit Vᵀ.det := by rw [Matrix.det_transpose]; exact hV
  have hW : IsUnit W.det := by
    rw [Matrix.det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hw k)
  have hVtW := isUnit_det_mul_inv hVt hW
  have hVtWV := isUnit_det_mul_inv hVtW.1 hV
  have hM := isUnit_det_smul_one_fin_one hm
  have hKron := inv_kronecker_of_isUnit hVtWV.1 hM
  rw [transpose_blockDesignMatrix_mul_blockWeightMatrix_mul_blockDesignMatrix, hKron.2, hVtWV.2,
    hVtW.2, inv_smul_one_fin_one hm, blockDesignMatrix_def, blockWeightMatrix_def,
    transpose_kronecker, mul_kronecker_mul, mul_kronecker_mul, mul_kronecker_mul, Matrix.mul_one]
  have hLeft : V * (V⁻¹ * (W⁻¹ * (Vᵀ)⁻¹)) * Vᵀ * W = 1 := by
    calc V * (V⁻¹ * (W⁻¹ * (Vᵀ)⁻¹)) * Vᵀ * W
        = (V * V⁻¹) * W⁻¹ * ((Vᵀ)⁻¹ * Vᵀ) * W := by simp only [Matrix.mul_assoc]
      _ = 1 * W⁻¹ * 1 * W := by rw [Matrix.mul_nonsing_inv V hV, Matrix.nonsing_inv_mul Vᵀ hVt]
      _ = W⁻¹ * W := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul W hW
  have hRight : onesColVec m * ((1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      (onesColVec m)ᵀ = (1 / (m : ℝ)) • allOnesMatrix m := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, onesColVec_mul_transpose_onesColVec]
  rw [hLeft, hRight, Matrix.kronecker_smul]

end BlockMatrices

/-! ### 3. Least Squares Coefficient Vectors, Fitted Vectors, and Polynomials -/

section LeastSquaresDefinitions

/-- Ordinary least squares coefficient vector
$\hat{\boldsymbol{\beta}}_{OLS} =
(\underline{M}^T \underline{M})^{-1} \underline{M}^T \boldsymbol{y}$ in $\mathbb{R}^n$. -/
noncomputable def olsCoeffVec {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ) : Fin n → ℝ :=
  fun p ↦ (((blockDesignMatrix z m)ᵀ * blockDesignMatrix z m)⁻¹ *
    (blockDesignMatrix z m)ᵀ).mulVec y (p, 0)

theorem olsCoeffVec_def {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    olsCoeffVec z y = fun p ↦ (((blockDesignMatrix z m)ᵀ * blockDesignMatrix z m)⁻¹ *
      (blockDesignMatrix z m)ᵀ).mulVec y (p, 0) := rfl

/-- Weighted least squares coefficient vector
$\hat{\boldsymbol{\beta}}_{WLS} =
(\underline{M}^T \underline{W} \underline{M})^{-1} \underline{M}^T \underline{W} \boldsymbol{y}$
in $\mathbb{R}^n$. -/
noncomputable def wlsCoeffVec {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ)
    (y : Fin n × Fin m → ℝ) : Fin n → ℝ :=
  fun p ↦ (((blockDesignMatrix z m)ᵀ * blockWeightMatrix w m * blockDesignMatrix z m)⁻¹ *
    (blockDesignMatrix z m)ᵀ * blockWeightMatrix w m).mulVec y (p, 0)

theorem wlsCoeffVec_def {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    wlsCoeffVec z w y = fun p ↦
      (((blockDesignMatrix z m)ᵀ * blockWeightMatrix w m * blockDesignMatrix z m)⁻¹ *
        (blockDesignMatrix z m)ᵀ * blockWeightMatrix w m).mulVec y (p, 0) := rfl

/-- Ordinary least squares fitted response vector
$\underline{\hat{f}^{LS}} = \underline{M} \hat{\boldsymbol{\beta}}_{OLS}$. -/
noncomputable def olsFittedVec {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    Fin n × Fin m → ℝ :=
  (blockDesignMatrix z m).mulVec fun q : Fin n × Fin 1 ↦ olsCoeffVec z y q.1

theorem olsFittedVec_def {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    olsFittedVec z y =
      (blockDesignMatrix z m).mulVec fun q : Fin n × Fin 1 ↦ olsCoeffVec z y q.1 := rfl

/-- Weighted least squares fitted response vector
$\underline{\hat{f}^{WLS}} = \underline{M} \hat{\boldsymbol{\beta}}_{WLS}$. -/
noncomputable def wlsFittedVec {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ)
    (y : Fin n × Fin m → ℝ) : Fin n × Fin m → ℝ :=
  (blockDesignMatrix z m).mulVec fun q : Fin n × Fin 1 ↦ wlsCoeffVec z w y q.1

theorem wlsFittedVec_def {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    wlsFittedVec z w y =
      (blockDesignMatrix z m).mulVec fun q : Fin n × Fin 1 ↦ wlsCoeffVec z w y q.1 := rfl

/-- Ordinary least squares polynomial
$\hat{f}^{LS}(x) = \sum_{p=0}^{n-1} (\hat{\boldsymbol{\beta}}_{OLS})_p x^p$ of degree at most
$n - 1$. -/
noncomputable def olsPoly {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ) : ℝ[X] :=
  ∑ p : Fin n, Polynomial.monomial p.val (olsCoeffVec z y p)

theorem olsPoly_def {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    olsPoly z y = ∑ p : Fin n, Polynomial.monomial p.val (olsCoeffVec z y p) := rfl

/-- Weighted least squares polynomial
$\hat{f}^{WLS}(x) = \sum_{p=0}^{n-1} (\hat{\boldsymbol{\beta}}_{WLS})_p x^p$ of degree at most
$n - 1$. -/
noncomputable def wlsPoly {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ)
    (y : Fin n × Fin m → ℝ) : ℝ[X] :=
  ∑ p : Fin n, Polynomial.monomial p.val (wlsCoeffVec z w y p)

theorem wlsPoly_def {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    wlsPoly z w y = ∑ p : Fin n, Polynomial.monomial p.val (wlsCoeffVec z w y p) := rfl

@[simp, grind =]
theorem eval_olsPoly {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ) (x : ℝ) :
    (olsPoly z y).eval x = ∑ p : Fin n, olsCoeffVec z y p * x ^ p.val := by
  simp [olsPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

@[simp, grind =]
theorem eval_wlsPoly {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ)
    (y : Fin n × Fin m → ℝ) (x : ℝ) :
    (wlsPoly z w y).eval x = ∑ p : Fin n, wlsCoeffVec z w y p * x ^ p.val := by
  simp [wlsPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- The OLS polynomial `olsPoly z y` has degree strictly less than `n`. -/
theorem degree_olsPoly_lt {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    (olsPoly z y).degree < n := by
  rw [olsPoly_def]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun p _ ↦ ?_
  exact lt_of_le_of_lt (Polynomial.degree_monomial_le p.val _) (WithBot.coe_lt_coe.mpr p.isLt)

/-- The WLS polynomial `wlsPoly z w y` has degree strictly less than `n`. -/
theorem degree_wlsPoly_lt {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ) (y : Fin n × Fin m → ℝ) :
    (wlsPoly z w y).degree < n := by
  rw [wlsPoly_def]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun p _ ↦ ?_
  exact lt_of_le_of_lt (Polynomial.degree_monomial_le p.val _) (WithBot.coe_lt_coe.mpr p.isLt)

/-- Evaluating `olsPoly z y` at node `z k` recovers the fitted response
`olsFittedVec z y (k, r)`. -/
theorem eval_olsPoly_node_eq_olsFittedVec {n m : ℕ} (z : Fin n → ℝ) (y : Fin n × Fin m → ℝ)
    (k : Fin n) (r : Fin m) :
    (olsPoly z y).eval (z k) = olsFittedVec z y (k, r) := by
  rw [eval_olsPoly, olsFittedVec_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [mul_comm]

/-- Evaluating `wlsPoly z w y` at node `z k` recovers the fitted response
`wlsFittedVec z w y (k, r)`. -/
theorem eval_wlsPoly_node_eq_wlsFittedVec {n m : ℕ} (z : Fin n → ℝ) (w : Fin n → ℝ)
    (y : Fin n × Fin m → ℝ) (k : Fin n) (r : Fin m) :
    (wlsPoly z w y).eval (z k) = wlsFittedVec z w y (k, r) := by
  rw [eval_wlsPoly, wlsFittedVec_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [mul_comm]

end LeastSquaresDefinitions

/-! ### 4. Theorem 2.2: Equivalence of Weighted and Ordinary Least Squares -/

section WlsOlsEquivalence

/-- Pseudoinverse Kronecker identity for OLS:
$(\underline{M}^T \underline{M})^{-1} \underline{M}^T =
M^{-1} \otimes (\frac{1}{m}\mathbf{1}_{m \times 1}^T)$. -/
theorem olsPseudoinverse_eq {n m : ℕ} {z : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) :
    ((blockDesignMatrix z m)ᵀ * blockDesignMatrix z m)⁻¹ * (blockDesignMatrix z m)ᵀ =
      (Matrix.vandermonde z)⁻¹ ⊗ₖ ((1 / (m : ℝ)) • (onesColVec m)ᵀ) := by
  set V := Matrix.vandermonde z
  have hV : IsUnit V.det := isUnit_det_vandermonde hz
  have hVt : IsUnit Vᵀ.det := by rw [Matrix.det_transpose]; exact hV
  have hVtV := isUnit_det_mul_inv hVt hV
  have hM := isUnit_det_smul_one_fin_one hm
  have hKron := inv_kronecker_of_isUnit hVtV.1 hM
  rw [transpose_blockDesignMatrix_mul_blockDesignMatrix, hKron.2, hVtV.2, inv_smul_one_fin_one hm,
    blockDesignMatrix_def, transpose_kronecker, mul_kronecker_mul]
  have hLeft : V⁻¹ * (Vᵀ)⁻¹ * Vᵀ = V⁻¹ := by
    calc V⁻¹ * (Vᵀ)⁻¹ * Vᵀ
        = V⁻¹ * ((Vᵀ)⁻¹ * Vᵀ) := Matrix.mul_assoc _ _ _
      _ = V⁻¹ * 1 := by rw [Matrix.nonsing_inv_mul Vᵀ hVt]
      _ = V⁻¹ := Matrix.mul_one _
  have hRight : ((1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (onesColVec m)ᵀ =
      (1 / (m : ℝ)) • (onesColVec m)ᵀ := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hLeft, hRight]

/-- Pseudoinverse Kronecker identity for WLS:
$(\underline{M}^T \underline{W} \underline{M})^{-1} \underline{M}^T \underline{W} =
M^{-1} \otimes (\frac{1}{m}\mathbf{1}_{m \times 1}^T)$. -/
theorem wlsPseudoinverse_eq {n m : ℕ} {z w : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) (hw : ∀ k : Fin n, w k ≠ 0) :
    ((blockDesignMatrix z m)ᵀ * blockWeightMatrix w m * blockDesignMatrix z m)⁻¹ *
        (blockDesignMatrix z m)ᵀ * blockWeightMatrix w m =
      (Matrix.vandermonde z)⁻¹ ⊗ₖ ((1 / (m : ℝ)) • (onesColVec m)ᵀ) := by
  set V := Matrix.vandermonde z
  set W := Matrix.diagonal w
  have hV : IsUnit V.det := isUnit_det_vandermonde hz
  have hVt : IsUnit Vᵀ.det := by rw [Matrix.det_transpose]; exact hV
  have hW : IsUnit W.det := by
    rw [Matrix.det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hw k)
  have hVtW := isUnit_det_mul_inv hVt hW
  have hVtWV := isUnit_det_mul_inv hVtW.1 hV
  have hM := isUnit_det_smul_one_fin_one hm
  have hKron := inv_kronecker_of_isUnit hVtWV.1 hM
  rw [transpose_blockDesignMatrix_mul_blockWeightMatrix_mul_blockDesignMatrix, hKron.2, hVtWV.2,
    hVtW.2, inv_smul_one_fin_one hm, blockDesignMatrix_def, blockWeightMatrix_def,
    transpose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
  have hLeft : V⁻¹ * (W⁻¹ * (Vᵀ)⁻¹) * Vᵀ * W = V⁻¹ := by
    calc V⁻¹ * (W⁻¹ * (Vᵀ)⁻¹) * Vᵀ * W
        = V⁻¹ * W⁻¹ * ((Vᵀ)⁻¹ * Vᵀ) * W := by simp only [Matrix.mul_assoc]
      _ = V⁻¹ * W⁻¹ * 1 * W := by rw [Matrix.nonsing_inv_mul Vᵀ hVt]
      _ = V⁻¹ * (W⁻¹ * W) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = V⁻¹ * 1 := by rw [Matrix.nonsing_inv_mul W hW]
      _ = V⁻¹ := Matrix.mul_one _
  have hRight : ((1 / (m : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (onesColVec m)ᵀ *
      (1 : Matrix (Fin m) (Fin m) ℝ) = (1 / (m : ℝ)) • (onesColVec m)ᵀ := by
    rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [hLeft, hRight]

/-- **Theorem 2.2 (Coefficient equivalence)**: Under distinct abscissa nodes `z`, positive
fiber multiplicity `1 ≤ m`, and positive fiber weights `∀ k, 0 < w k`, the weighted and ordinary
least squares coefficient vectors coincide and equal the inverse Vandermonde transform of the
fiber means. -/
theorem wlsCoeffVec_eq_olsCoeffVec {n m : ℕ} {z w : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) (hw : ∀ k : Fin n, 0 < w k)
    (y : Fin n × Fin m → ℝ) :
    wlsCoeffVec z w y = olsCoeffVec z y ∧
      olsCoeffVec z y =
        (Matrix.vandermonde z)⁻¹.mulVec fun k : Fin n ↦ (1 / (m : ℝ)) * ∑ r : Fin m, y (k, r) := by
  have hw_ne : ∀ k : Fin n, w k ≠ 0 := fun k ↦ (hw k).ne'
  have h_eq : wlsCoeffVec z w y = olsCoeffVec z y := by
    rw [wlsCoeffVec_def, olsCoeffVec_def, wlsPseudoinverse_eq hz hm hw_ne,
      olsPseudoinverse_eq hz hm]
  refine ⟨h_eq, ?_⟩
  ext p
  rw [olsCoeffVec_def, olsPseudoinverse_eq hz hm]
  dsimp only
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.transpose_apply,
    onesColVec_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- **Theorem 2.2 (Polynomial equivalence)**: Under distinct abscissa nodes `z`,
positive fiber multiplicity `1 ≤ m`, and positive fiber weights `∀ k, 0 < w k`, the weighted
least squares polynomial $\hat{f}_j^{WLS}$ equals the ordinary least squares polynomial
$\hat{f}_j^{LS}$ of degree at most $n - 1$. -/
theorem wlsPoly_eq_olsPoly {n m : ℕ} {z w : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) (hw : ∀ k : Fin n, 0 < w k)
    (y : Fin n × Fin m → ℝ) :
    wlsPoly z w y = olsPoly z y := by
  rw [wlsPoly_def, olsPoly_def, (wlsCoeffVec_eq_olsCoeffVec hz hm hw y).1]

/-- **Theorem 2.2 (Fitted vector equivalence)**: Under distinct abscissa nodes `z`, positive
fiber multiplicity `1 ≤ m`, and positive fiber weights `∀ k, 0 < w k`, the weighted and ordinary
least squares fitted vectors coincide and equal the fiber mean on each observation. -/
theorem wlsFittedVec_eq_olsFittedVec {n m : ℕ} {z w : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) (hw : ∀ k : Fin n, 0 < w k)
    (y : Fin n × Fin m → ℝ) :
    wlsFittedVec z w y = olsFittedVec z y ∧
      ∀ (k : Fin n) (r : Fin m),
        olsFittedVec z y (k, r) = (1 / (m : ℝ)) * ∑ r' : Fin m, y (k, r') := by
  have h_eq : wlsFittedVec z w y = olsFittedVec z y := by
    rw [wlsFittedVec_def, olsFittedVec_def, (wlsCoeffVec_eq_olsCoeffVec hz hm hw y).1]
  refine ⟨h_eq, fun k r ↦ ?_⟩
  have h_hat : olsFittedVec z y =
      ((1 / (m : ℝ)) • ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ allOnesMatrix m)).mulVec y := by
    rw [← olsHatMatrix_eq hz hm, olsFittedVec_def, olsCoeffVec_def]
    ext ⟨k', r'⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique,
      Fin.default_eq_zero, Matrix.mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k'' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r'' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [h_hat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, allOnesMatrix_apply,
    Finset.mul_sum]

end WlsOlsEquivalence

/-! ### 5. Theorem 2.3: Exact Interpolation of Pointwise Fiber Means -/

section PointwiseMeanInterpolation

/-- **Theorem 2.3 (Nodewise mean reproduction)**: For injective abscissa nodes `z : Fin n → ℝ`
and `1 ≤ m`, evaluating `olsPoly z y` at `z k` yields the `k`-th fiber sample mean
`m⁻¹ ∑ r, y (k, r)`. -/
theorem eval_olsPoly_eq_mean {n m : ℕ} {z : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m) (y : Fin n × Fin m → ℝ) (k : Fin n) :
    (olsPoly z y).eval (z k) = (1 / (m : ℝ)) * ∑ r : Fin m, y (k, r) := by
  have hw : ∀ k' : Fin n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  rw [eval_olsPoly_node_eq_olsFittedVec z y k ⟨0, hm⟩]
  exact (wlsFittedVec_eq_olsFittedVec hz hm hw y).2 k ⟨0, hm⟩

/-- **Theorem 2.3 (Pointwise fiber mean interpolation)**: Given an $N$-point
design `P : Fin N → Fin s → ℝ`, function `f : (Fin s → ℝ) → ℝ`, coordinate `j : Fin s`,
injective nodes `z : Fin n → ℝ`, `1 ≤ m`, and fiber equivalences
`e : ∀ k : Fin n, {i : Fin N // P i j = z k} ≃ Fin m`, fitting `olsPoly` to the fiber-indexed
evaluations `y (k, r) := f (P ((e k).symm r).1)` passes through `pointwiseMean P f j (z k)` at
every node `z k`. -/
theorem eval_olsPoly_eq_pointwiseMean {N s n m : ℕ} (P : Fin N → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) {z : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m)
    (e : ∀ k : Fin n, {i : Fin N // P i j = z k} ≃ Fin m) (k : Fin n) :
    (olsPoly z (fun p : Fin n × Fin m ↦ f (P ((e p.1).symm p.2).1))).eval (z k) =
      pointwiseMean P f j (z k) := by
  rw [eval_olsPoly_eq_mean hz hm, pointwiseMean_of_fiberEquiv P f j (z k) (e k)]

/-- **Theorem 2.3 (Lagrange polynomial identity for pointwise fiber means)**: Under the hypotheses
of `eval_olsPoly_eq_pointwiseMean`, the OLS polynomial `olsPoly z y` coincides identically in
`ℝ[X]` with the Lagrange interpolating polynomial through `(z k, pointwiseMean P f j (z k))`. -/
theorem olsPoly_eq_lagrange_interpolate_pointwiseMean {N s n m : ℕ} (P : Fin N → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) {z : Fin n → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m)
    (e : ∀ k : Fin n, {i : Fin N // P i j = z k} ≃ Fin m) :
    olsPoly z (fun p : Fin n × Fin m ↦ f (P ((e p.1).symm p.2).1)) =
      Lagrange.interpolate Finset.univ z (fun k : Fin n ↦ pointwiseMean P f j (z k)) := by
  let poly := olsPoly z (fun p : Fin n × Fin m ↦ f (P ((e p.1).symm p.2).1))
  have hdeg : poly.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_olsPoly_lt z _
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := z) hz.injOn hdeg
  refine hinterp.trans ?_
  dsimp only [poly]
  simp_rw [eval_olsPoly_eq_pointwiseMean P f j hz hm e]

/-- Pointwise evaluation corollary of `olsPoly_eq_lagrange_interpolate_pointwiseMean` in terms of
`Lagrange.nodalReconstruct` for `n + 1` nodes. -/
theorem eval_olsPoly_eq_nodalReconstruct_pointwiseMean {N s n m : ℕ} (P : Fin N → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) {z : Fin (n + 1) → ℝ}
    (hz : Function.Injective z) (hm : 1 ≤ m)
    (e : ∀ k : Fin (n + 1), {i : Fin N // P i j = z k} ≃ Fin m) (x : ℝ) :
    (olsPoly z (fun p : Fin (n + 1) × Fin m ↦ f (P ((e p.1).symm p.2).1))).eval x =
      Lagrange.nodalReconstruct z (fun k : Fin (n + 1) ↦ pointwiseMean P f j (z k)) x := by
  rw [olsPoly_eq_lagrange_interpolate_pointwiseMean P f j hz hm e,
    Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Lagrange.nodalReconstruct_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_C_mul, smul_eq_mul, mul_comm]

end PointwiseMeanInterpolation

/-! ### 6. Theorem 2.4: Partitioned Least Squares Interpolation of Bin Means -/

section PartitionMeanInterpolation

/-- **Theorem 2.4 (Partition bin mean interpolation)**: Given strictly monotone
partition breakpoints `z : Fin (n + 1) → ℝ`, `1 ≤ m`, and bin equivalences
`e : ∀ k : Fin n, {i : Fin N // P i j ∈ Set.Ico (z k.castSucc) (z k.succ)} ≃ Fin m`, fitting
`olsPoly` at the left bin endpoints `fun k : Fin n ↦ z k.castSucc` to
`y (k, r) := f (P ((e k).symm r).1)` passes through `partitionMean P f j (z k.castSucc) (z k.succ)`
at every left endpoint `z k.castSucc`. -/
theorem eval_partitionOlsPoly_eq_partitionMean {N s n m : ℕ} (P : Fin N → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (j : Fin s) {z : Fin (n + 1) → ℝ}
    (hz : StrictMono z) (hm : 1 ≤ m)
    (e : ∀ k : Fin n, {i : Fin N // P i j ∈ Set.Ico (z k.castSucc) (z k.succ)} ≃ Fin m)
    (k : Fin n) :
    (olsPoly (fun k' : Fin n ↦ z k'.castSucc)
        (fun p : Fin n × Fin m ↦ f (P ((e p.1).symm p.2).1))).eval (z k.castSucc) =
      partitionMean P f j (z k.castSucc) (z k.succ) := by
  have hzLeft : Function.Injective (fun k' : Fin n ↦ z k'.castSucc) :=
    hz.injective.comp (Fin.castSucc_injective n)
  rw [eval_olsPoly_eq_mean hzLeft hm,
    partitionMean_of_binEquiv P f j (z k.castSucc) (z k.succ) (e k)]

/-- **Theorem 2.4 (Lagrange polynomial identity for partition bin means)**: Under the hypotheses
of `eval_partitionOlsPoly_eq_partitionMean`, the partitioned OLS polynomial coincides identically
in `ℝ[X]` with the Lagrange interpolating polynomial through
`(z k.castSucc, partitionMean P f j (z k.castSucc) (z k.succ))`. -/
theorem partitionOlsPoly_eq_lagrange_interpolate_partitionMean {N s n m : ℕ}
    (P : Fin N → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (j : Fin s) {z : Fin (n + 1) → ℝ}
    (hz : StrictMono z) (hm : 1 ≤ m)
    (e : ∀ k : Fin n, {i : Fin N // P i j ∈ Set.Ico (z k.castSucc) (z k.succ)} ≃ Fin m) :
    olsPoly (fun k' : Fin n ↦ z k'.castSucc)
        (fun p : Fin n × Fin m ↦ f (P ((e p.1).symm p.2).1)) =
      Lagrange.interpolate Finset.univ (fun k' : Fin n ↦ z k'.castSucc)
        (fun k : Fin n ↦ partitionMean P f j (z k.castSucc) (z k.succ)) := by
  have hzLeft : Function.Injective (fun k' : Fin n ↦ z k'.castSucc) :=
    hz.injective.comp (Fin.castSucc_injective n)
  let poly := olsPoly (fun k' : Fin n ↦ z k'.castSucc)
    (fun p : Fin n × Fin m ↦ f (P ((e p.1).symm p.2).1))
  have hdeg : poly.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_olsPoly_lt _ _
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ)
    (v := fun k' : Fin n ↦ z k'.castSucc) hzLeft.injOn hdeg
  refine hinterp.trans ?_
  dsimp only [poly]
  simp_rw [eval_partitionOlsPoly_eq_partitionMean P f j hz hm e]

/-- Pointwise evaluation corollary of `partitionOlsPoly_eq_lagrange_interpolate_partitionMean` in
terms of `Lagrange.nodalReconstruct` for `n + 1` partition bins. -/
theorem eval_partitionOlsPoly_eq_nodalReconstruct_partitionMean {N s n m : ℕ}
    (P : Fin N → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (j : Fin s) {z : Fin (n + 2) → ℝ}
    (hz : StrictMono z) (hm : 1 ≤ m)
    (e : ∀ k : Fin (n + 1),
      {i : Fin N // P i j ∈ Set.Ico (z k.castSucc) (z k.succ)} ≃ Fin m)
    (x : ℝ) :
    (olsPoly (fun k' : Fin (n + 1) ↦ z k'.castSucc)
        (fun p : Fin (n + 1) × Fin m ↦ f (P ((e p.1).symm p.2).1))).eval x =
      Lagrange.nodalReconstruct (fun k' : Fin (n + 1) ↦ z k'.castSucc)
        (fun k : Fin (n + 1) ↦ partitionMean P f j (z k.castSucc) (z k.succ)) x := by
  rw [partitionOlsPoly_eq_lagrange_interpolate_partitionMean P f j hz hm e,
    Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Lagrange.nodalReconstruct_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_C_mul, smul_eq_mul, mul_comm]

end PartitionMeanInterpolation

end Papers.arxiv_1911_03045
