module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.QuasiDetAndSpectral
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hankel Reduction, Three-Term Recurrences, Heine Formula, and Christoffel–Darboux

Formalization of Sections 4.1–4.2 and 4.4 (Propositions 15–17 and 22–23,
`paper.tex:941-1083, 1156-1200`) of Manuel Mañas's lecture notes *"Revisiting Biorthogonal
Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`): Hankel shift commutation
and twistor symmetry, three-term recurrences (polynomial, formal Laurent, and complex Stieltjes),
Heine integral representations, and Christoffel–Darboux, confluent, and mixed formulas. Real
simple roots, modal matrix powers, moments, and Gaussian quadrature (`paper.tex:1084-1155`,
Section 4.3) live in `Papers.arxiv_1907_04280.HankelQuadrature`.

## Main declarations

* `Papers.arxiv_1907_04280.isHankelMatrix_iff_shift_comm`,
  `Papers.arxiv_1907_04280.spectral_twistor_of_shift_comm`,
  `Papers.arxiv_1907_04280.spectralMatrix_hankel_tridiagonal`
* `Papers.arxiv_1907_04280.threeTerm_poly`,
  `Papers.arxiv_1907_04280.threeTerm_secondKindSeries`,
  `Papers.arxiv_1907_04280.threeTerm_secondKindComplex`
* `Papers.arxiv_1907_04280.heine_integral_representation`,
  `Papers.arxiv_1907_04280.heine_integral_representation_prod`
* `Papers.arxiv_1907_04280.hankel_cdKernel_formula`,
  `Papers.arxiv_1907_04280.hankel_confluent_cdKernel_formula`,
  `Papers.arxiv_1907_04280.hankel_mixedCdKernel_formula`,
  `Papers.arxiv_1907_04280.hankel_mixedCdKernel_secondKindComplex`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Sections 4.1–4.2 and 4.4 (Propositions 15–17 and 22–23,
  `paper.tex:941-1083, 1156-1200`).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

private lemma poly_as_sum_range {K : Type*} [Semiring K] (P : K[X]) :
    P = ∑ k ∈ range (P.natDegree + 1), C (P.coeff k) * X ^ k := by
  simpa only [Polynomial.C_mul_X_pow_eq_monomial] using P.as_sum_range

private lemma poly₁_zero {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) : poly₁ d 0 = 1 := by
  rw [poly₁_def, range_one, sum_singleton, d.hS₁.2 0, map_one, pow_zero, mul_one]

private lemma infMul_lower_shift_zero {K : Type*} [Semiring K] {S : ℕ → ℕ → K}
    (hS : Matrix.IsInfLowerTriangular S) {m r : ℕ} (hr : m + 2 ≤ r) :
    Matrix.infMul S Matrix.infShift m r = 0 := by
  rw [Matrix.infMul_eq_sum_of_lower hS]
  exact sum_eq_zero fun k hk ↦ by
    rw [mem_range] at hk; simp [Matrix.infShift_apply, show k + 1 ≠ r by omega]

/-! ### 1. Hankel Shift Commutation, Twistor Symmetry, and Tridiagonal Jacobi Matrix -/

section HankelAndTwistor

variable {K : Type*}

/-- Every Hankel matrix `G` satisfies `G i j = G 0 (i + j)`. -/
theorem IsHankelMatrix.eq_zero_add {G : ℕ → ℕ → K} (hG : IsHankelMatrix G) (i j : ℕ) :
    G i j = G 0 (i + j) := by
  induction i generalizing j with
  | zero => simp only [zero_add]
  | succ i ih => rw [isHankelMatrix_iff] at hG; rw [hG i j, ih (j + 1)]; congr 1; omega

/-- Every Hankel matrix is symmetric: `Gᵀ = G`. -/
theorem IsHankelMatrix.transpose_eq {G : ℕ → ℕ → K} (hG : IsHankelMatrix G) :
    (G : Matrix ℕ ℕ K)ᵀ = G := by
  ext i j; change G j i = G i j; rw [hG.eq_zero_add j i, hG.eq_zero_add i j, Nat.add_comm]

private lemma infShift_transpose_eq [Zero K] [One K] :
    ((Matrix.infShift : ℕ → ℕ → K)ᵀ : ℕ → ℕ → K) = Matrix.infShiftTranspose := by
  ext i j; change Matrix.infShift j i = Matrix.infShiftTranspose i j
  simp only [Matrix.infShift_apply, Matrix.infShiftTranspose_apply, eq_comm]

/-- Hankel property characterized by shift commutation `Λ * G = G * Λᵀ`. -/
theorem isHankelMatrix_iff_shift_comm [Semiring K] (G : ℕ → ℕ → K) :
    IsHankelMatrix G ↔
      Matrix.infMul Matrix.infShift G = Matrix.infMul G (Matrix.infShift : ℕ → ℕ → K)ᵀ := by
  rw [infShift_transpose_eq, isHankelMatrix_iff]; constructor
  · intro hG; ext i j; rw [Matrix.infShift_infMul, Matrix.infMul_infShiftTranspose]; exact hG i j
  · intro h i j; have hij := congrFun (congrFun h i) j
    rwa [Matrix.infShift_infMul, Matrix.infMul_infShiftTranspose] at hij

/-- Self-adjointness of multiplication by `X` for a bilinear form with Hankel Gram matrix. -/
theorem IsHankelMatrix.bilinearForm_mul_X [CommSemiring K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (P Q : K[X]) : B (X * P) Q = B P (X * Q) := by
  have hmono : ∀ k l : ℕ, ∀ a b : K,
      B (X * (C a * X ^ k)) (C b * X ^ l) = B (C a * X ^ k) (X * (C b * X ^ l)) := fun k l a b ↦
    by
      rw [show X * (C a * X ^ k) = a • X ^ (k + 1) by
          rw [mul_left_comm, ← smul_eq_C_mul, pow_succ'],
        show X * (C b * X ^ l) = b • X ^ (l + 1) by
          rw [mul_left_comm, ← smul_eq_C_mul, pow_succ'],
        ← smul_eq_C_mul, ← smul_eq_C_mul]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hGkl := (isHankelMatrix_iff _).mp hG k l
      rw [gramMatrix_apply, gramMatrix_apply] at hGkl; rw [hGkl]
  conv_lhs => rw [poly_as_sum_range P, poly_as_sum_range Q]
  conv_rhs => rw [poly_as_sum_range P, poly_as_sum_range Q]
  simp only [mul_sum, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ hmono k l (P.coeff k) (Q.coeff l)

/-- Symmetry of a bilinear form whose Gram matrix is Hankel. -/
theorem IsHankelMatrix.bilinearForm_symm [CommSemiring K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (P Q : K[X]) : B P Q = B Q P := by
  rw [bilinearForm_eq_sum_gramMatrix B P Q, bilinearForm_eq_sum_gramMatrix B Q P, sum_comm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  have hT := congrFun (congrFun hG.transpose_eq k) l
  change gramMatrix B l k = gramMatrix B k l at hT; rw [hT]; ring

/-- Any bilinear form possessing Gauss–Borel factorization data is quasi-definite. -/
theorem GaussBorelData.isQuasiDefinite [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) : IsQuasiDefinite B := by
  rw [isQuasiDefinite_iff]; intro N
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (leadingPrincipal_gram_isUnit d N)).ne_zero

private lemma infMul_transpose_of_row_bounded [CommSemiring K] {A B : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) :
    ((Matrix.infMul A B : Matrix ℕ ℕ K)ᵀ : ℕ → ℕ → K) =
      Matrix.infMul ((B : Matrix ℕ ℕ K)ᵀ : ℕ → ℕ → K) ((A : Matrix ℕ ℕ K)ᵀ : ℕ → ℕ → K) := by
  ext i j; obtain ⟨M, hM⟩ := hA j
  let BT : ℕ → ℕ → K := (B : Matrix ℕ ℕ K)ᵀ; let AT : ℕ → ℕ → K := (A : Matrix ℕ ℕ K)ᵀ
  change Matrix.infMul A B j i = Matrix.infMul BT AT i j
  rw [Matrix.infMul_eq_sum_range_of_row_bound hM,
    Matrix.infMul_eq_sum_range_of_col_bound (M := M) (fun k hk ↦ hM k hk)]
  exact sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Twistor symmetry `J₁ * diag(H) = diag(H) * J₂ᵀ` under Hankel shift commutation
`Λ * G = G * Λᵀ`. -/
theorem spectral_twistor_of_shift_comm [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hshift : Matrix.infMul Matrix.infShift (gramMatrix B) =
      Matrix.infMul (gramMatrix B) (Matrix.infShift : ℕ → ℕ → K)ᵀ)
    (d : GaussBorelData B) :
    Matrix.infMul (spectralMatrix₁ d) (Matrix.infDiag d.H) =
      Matrix.infMul (Matrix.infDiag d.H) ((spectralMatrix₂ d : Matrix ℕ ℕ K)ᵀ) := by
  let S₁i := Matrix.infLowerInv d.S₁
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ; let S₂iT := Matrix.infUpperInv S₂T
  have hS₁ := d.hS₁.1.isInfRowBounded
  have hS₁i := (Matrix.infLowerInv_isInfLowerTriangular d.S₁).isInfRowBounded
  have hΛ : Matrix.IsInfRowBounded (Matrix.infShift : ℕ → ℕ → K) :=
    Matrix.infShiftPow_isInfRowBounded 1
  have hΛT : Matrix.IsInfColBounded (Matrix.infShiftTranspose : ℕ → ℕ → K) :=
    Matrix.infShiftTransposePow_isInfColBounded 1
  have hS₂TU : Matrix.IsInfUnitUpperTriangular S₂T := ⟨fun i j hij ↦ d.hS₂.1 j i hij, d.hS₂.2⟩
  have hS₂T := hS₂TU.1.isInfColBounded
  have hS₂iT := (Matrix.infUpperInv_isInfUpperTriangular S₂T).isInfColBounded
  have hinv₁ : Matrix.infMul d.S₁ S₁i = Matrix.infOne :=
    Matrix.infMul_infLowerInv d.hS₁.1
      (fun i ↦ by change d.S₁ i i ≠ 0; rw [d.hS₁.2]; exact one_ne_zero)
  have hinv₂ : Matrix.infMul S₂iT S₂T = Matrix.infOne :=
    Matrix.infUpperInv_infMul hS₂TU.1 (fun i ↦ by rw [hS₂TU.2]; exact one_ne_zero)
  have hLHS :
      Matrix.infMul (Matrix.infMul d.S₁ (Matrix.infMul Matrix.infShift (gramMatrix B))) S₂T =
        Matrix.infMul (spectralMatrix₁ d) (Matrix.infDiag d.H) := by
    rw [d.hfac]
    change Matrix.infMul (Matrix.infMul d.S₁ (Matrix.infMul Matrix.infShift
      (Matrix.infMul (Matrix.infMul S₁i (Matrix.infDiag d.H)) S₂iT))) S₂T = _
    rw [← Matrix.infMul_assoc_of_row_col_bounded hΛ _ hS₂iT,
      ← Matrix.infMul_assoc_of_row_col_bounded hS₁ _ hS₂iT,
      Matrix.infMul_assoc_of_col_bounded _ hS₂iT hS₂T, hinv₂, Matrix.infMul_infOne,
      ← Matrix.infMul_assoc_of_row_bounded hΛ hS₁i _,
      ← Matrix.infMul_assoc_of_row_bounded hS₁ (hΛ.infMul hS₁i) _,
      ← Matrix.infMul_assoc_of_row_bounded hS₁ hΛ S₁i, ← spectralMatrix₁_def]
  have hRHS :
      Matrix.infMul (Matrix.infMul d.S₁ (Matrix.infMul (gramMatrix B) Matrix.infShiftTranspose))
          S₂T =
        Matrix.infMul (Matrix.infDiag d.H) ((spectralMatrix₂ d : Matrix ℕ ℕ K)ᵀ) := by
    have hJ₂T : ((spectralMatrix₂ d : Matrix ℕ ℕ K)ᵀ : ℕ → ℕ → K) =
        Matrix.infMul S₂iT (Matrix.infMul Matrix.infShiftTranspose S₂T) := by
      rw [spectralMatrix₂_def, infMul_transpose_of_row_bounded (d.hS₂.1.isInfRowBounded.infMul hΛ),
        infMul_transpose_of_row_bounded d.hS₂.1.isInfRowBounded,
        infLowerInv_transpose_eq_infUpperInv d.hS₂, infShift_transpose_eq]
    change _ = Matrix.infMul (Matrix.infDiag d.H) ((spectralMatrix₂ d : Matrix ℕ ℕ K)ᵀ : ℕ → ℕ → K)
    rw [hJ₂T, d.hfac]
    change Matrix.infMul (Matrix.infMul d.S₁ (Matrix.infMul
      (Matrix.infMul (Matrix.infMul S₁i (Matrix.infDiag d.H)) S₂iT)
      Matrix.infShiftTranspose)) S₂T = _
    rw [Matrix.infMul_assoc_of_col_bounded _ hS₂iT hΛT,
      ← Matrix.infMul_assoc_of_row_col_bounded hS₁ _ (hS₂iT.infMul hΛT),
      ← Matrix.infMul_assoc_of_row_bounded hS₁ hS₁i _, hinv₁, Matrix.infOne_infMul,
      Matrix.infMul_assoc_of_col_bounded _ (hS₂iT.infMul hΛT) hS₂T,
      Matrix.infMul_assoc_of_col_bounded S₂iT hΛT hS₂T]
  rw [← hLHS, ← hRHS, hshift, infShift_transpose_eq]

/-- Diagonal entries of the first spectral matrix:
`J₁ k k = (if k = 0 then 0 else S₁ k (k - 1)) - S₁ (k + 1) k`. -/
theorem spectralMatrix₁_diag [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) :
    spectralMatrix₁ d k k = (if k = 0 then 0 else d.S₁ k (k - 1)) - d.S₁ (k + 1) k := by
  rw [spectralMatrix₁_def, Matrix.infMul_eq_sum_range_of_row_bound
    (fun r hr ↦ infMul_lower_shift_zero d.hS₁.1 hr), sum_range_succ, sum_range_succ]
  have hlt : ∑ r ∈ range k, Matrix.infMul d.S₁ Matrix.infShift k r *
      Matrix.infLowerInv d.S₁ r k = 0 := sum_eq_zero fun r hr ↦ by
    rw [mem_range] at hr; rw [Matrix.infLowerInv_of_lt d.S₁ hr, mul_zero]
  have hkk1 : Matrix.infMul d.S₁ Matrix.infShift k (k + 1) = 1 := by
    rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1, sum_eq_single k]
    · simp only [Matrix.infShift_apply, ↓reduceIte, d.hS₁.2 k, mul_one]
    · intro m _ hm; simp only [Matrix.infShift_apply, add_left_inj, hm, ↓reduceIte, mul_zero]
    · exact fun hm ↦ absurd (mem_range.mpr (Nat.lt_succ_self k)) hm
  have hkk : Matrix.infMul d.S₁ Matrix.infShift k k = if k = 0 then 0 else d.S₁ k (k - 1) := by
    rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1]; cases k with
    | zero =>
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add, range_one, sum_singleton,
        Matrix.infShift_apply, ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one]
      rw [sum_eq_single m]
      · simp only [Matrix.infShift_apply, ↓reduceIte, mul_one]
      · intro r _ hrm; simp only [Matrix.infShift_apply, ite_eq_right_iff, mul_eq_zero]; omega
      · exact fun hm ↦ absurd (mem_range.mpr (by omega)) hm
  rw [hlt, zero_add, hkk, hkk1, Matrix.infLowerInv_diag, d.hS₁.2 k, inv_one, mul_one, one_mul,
    d.hS₁.infLowerInv_subdiag k, sub_eq_add_neg]

private lemma spectralMatrix₁_zero_zero [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) : spectralMatrix₁ d 0 0 = -d.S₁ 1 0 := by
  rw [spectralMatrix₁_diag d 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_sub]

/-- When `gramMatrix B` is Hankel, `S₂ = S₁`, `J₂ = J₁`, and `J := spectralMatrix₁ d` is
tridiagonal with superdiagonal `1`, subdiagonal `H_{k+1} / H_k`, and diagonal
`S_{k, k-1} - S_{k+1, k}`. -/
theorem spectralMatrix_hankel_tridiagonal [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) :
    d.S₂ = d.S₁ ∧ spectralMatrix₂ d = spectralMatrix₁ d ∧
    (∀ m n : ℕ, m + 1 < n ∨ n + 1 < m → spectralMatrix₁ d m n = 0) ∧
    (∀ m : ℕ, spectralMatrix₁ d m (m + 1) = 1) ∧
    (∀ k : ℕ, spectralMatrix₁ d (k + 1) k = d.H (k + 1) / d.H k) ∧
    (∀ k : ℕ, spectralMatrix₁ d k k =
      (if k = 0 then 0 else d.S₁ k (k - 1)) - d.S₁ (k + 1) k) := by
  have hS : d.S₂ = d.S₁ := (gaussBorel_symm_eq d.isQuasiDefinite d hG.transpose_eq).symm
  have hJ : spectralMatrix₂ d = spectralMatrix₁ d := by
    rw [spectralMatrix₂_def, spectralMatrix₁_def, hS]
  let JT : ℕ → ℕ → K := (spectralMatrix₁ d : Matrix ℕ ℕ K)ᵀ
  have htw : Matrix.infMul (spectralMatrix₁ d) (Matrix.infDiag d.H) =
      Matrix.infMul (Matrix.infDiag d.H) JT := by
    have h := spectral_twistor_of_shift_comm ((isHankelMatrix_iff_shift_comm _).mp hG) d
    rwa [hJ] at h
  have hsym : ∀ m n : ℕ, spectralMatrix₁ d m n * d.H n = d.H m * spectralMatrix₁ d n m :=
    fun m n ↦ by
      have hmn := congrFun (congrFun htw m) n
      rwa [Matrix.infMul_infDiag, Matrix.infDiag_infMul] at hmn
  have hhess := spectralMatrix₁_isLowerUniHessenberg d
  refine ⟨hS, hJ, fun m n hmn ↦ ?_, hhess.2, fun k ↦ ?_, spectralMatrix₁_diag d⟩
  · rcases hmn with h1 | h2
    · exact hhess.1 m n h1
    · have h0 := hsym m n; rw [hhess.1 n m h2, mul_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (d.hH n)
  · have h0 := hsym (k + 1) k; rw [hhess.2 k, mul_one] at h0; exact eq_div_of_mul_eq (d.hH k) h0

end HankelAndTwistor

/-! ### 2. Three-Term Recurrence Relations -/

section ThreeTermRelations

variable {K : Type*}

private lemma sum_spectralMatrix₁_succ_mul [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) (m : ℕ)
    {R : Type*} [Ring R] (φ : K →+* R) (f : ℕ → R) :
    ∑ j ∈ range (m + 3), φ (spectralMatrix₁ d (m + 1) j) * f j =
      φ (d.H (m + 1) / d.H m) * f m +
        φ (d.S₁ (m + 1) m - d.S₁ (m + 2) (m + 1)) * f (m + 1) + f (m + 2) := by
  have htrid := spectralMatrix_hankel_tridiagonal hG d
  rw [sum_range_succ, sum_range_succ, sum_range_succ]
  have hz : ∑ j ∈ range m, φ (spectralMatrix₁ d (m + 1) j) * f j = 0 := sum_eq_zero fun j hj ↦ by
    rw [mem_range] at hj; rw [htrid.2.2.1 (m + 1) j (Or.inr (by omega)), map_zero, zero_mul]
  rw [hz, zero_add, htrid.2.2.2.2.1 m, htrid.2.2.2.2.2 (m + 1), htrid.2.2.2.1 (m + 1),
    map_one, one_mul]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one]

/-- Polynomial spectrality `∑_{j=0}^{m+1} (J₁)_{m,j} P_{1,j}(X) = X P_{1,m}(X)` in `K[X]`. -/
theorem spectrality_poly₁_poly [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (m : ℕ) :
    ∑ j ∈ range (m + 2), C (spectralMatrix₁ d m j) * poly₁ d j = X * poly₁ d m := by
  have hJ_bound : ∀ j : ℕ, m + 2 ≤ j → spectralMatrix₁ d m j = 0 :=
    fun j hj ↦ (spectralMatrix₁_isLowerUniHessenberg d).1 m j (by omega)
  have hΛ : Matrix.IsInfRowBounded (Matrix.infShift : ℕ → ℕ → K) :=
    Matrix.infShiftPow_isInfRowBounded 1
  have hmul : Matrix.infMul (spectralMatrix₁ d) d.S₁ = Matrix.infMul d.S₁ Matrix.infShift := by
    rw [spectralMatrix₁_def, Matrix.infMul_assoc_of_row_bounded
        (d.hS₁.1.isInfRowBounded.infMul hΛ) d.hS₁.infLowerInv.1.isInfRowBounded d.S₁,
      Matrix.infLowerInv_infMul d.hS₁.1 (fun i ↦ by rw [d.hS₁.2]; exact one_ne_zero),
      Matrix.infMul_infOne]
  calc
    ∑ j ∈ range (m + 2), C (spectralMatrix₁ d m j) * poly₁ d j
      = ∑ j ∈ range (m + 2), ∑ r ∈ range (m + 2),
          C (spectralMatrix₁ d m j * d.S₁ j r) * X ^ r := by
          refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
          rw [poly₁_def, mul_sum, ← sum_subset (range_mono (by omega : j + 1 ≤ m + 2))]
          · exact sum_congr rfl fun r _ ↦ by rw [map_mul, mul_assoc]
          · intro r hr hk; rw [mem_range] at hr hk
            rw [d.hS₁.1 j r (by omega), mul_zero, map_zero, zero_mul]
    _ = ∑ r ∈ range (m + 2), C (Matrix.infMul d.S₁ Matrix.infShift m r) * X ^ r := by
          rw [sum_comm, ← hmul]; exact sum_congr rfl fun r _ ↦ by
            rw [Matrix.infMul_eq_sum_range_of_row_bound hJ_bound, map_sum, sum_mul]
    _ = X * poly₁ d m := by
          rw [poly₁_def, mul_sum, sum_range_succ']
          have h0 : C (Matrix.infMul d.S₁ Matrix.infShift m 0) * X ^ 0 = 0 := by
            rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1,
              sum_eq_zero fun k _ ↦ by simp [Matrix.infShift_apply], map_zero, zero_mul]
          rw [h0, add_zero]; refine sum_congr rfl fun r hr ↦ ?_
          rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1, sum_eq_single r]
          · simp [Matrix.infShift_apply, pow_succ']; ring
          · intro k _ _; simp [Matrix.infShift_apply]; omega
          · exact fun hmem ↦ absurd hr hmem

/-- Base three-term relation `-S_{1,0} P_{1,0} + P_{1,1} = X P_{1,0}` in `K[X]`. -/
theorem threeTerm_poly_zero [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    -d.S₁ 1 0 • poly₁ d 0 + poly₁ d 1 = X * poly₁ d 0 := by
  have h := spectrality_poly₁_poly d 0
  rwa [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, spectralMatrix₁_zero_zero d,
    (spectralMatrix₁_isLowerUniHessenberg d).2 0, map_one, one_mul, ← smul_eq_C_mul] at h

/-- Three-term recurrence for orthogonal polynomials (`k ≥ 1`):
`(H_k / H_{k-1}) P_{1,k-1} + (S_{k,k-1} - S_{k+1,k}) P_{1,k} + P_{1,k+1} = X P_{1,k}`. -/
theorem threeTerm_poly [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) {k : ℕ} (hk : 1 ≤ k) :
    C (d.H k / d.H (k - 1)) * poly₁ d (k - 1) +
        C (d.S₁ k (k - 1) - d.S₁ (k + 1) k) * poly₁ d k + poly₁ d (k + 1) =
      X * poly₁ d k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa only [Nat.add_one_sub_one, RingHom.coe_coe] using
    (sum_spectralMatrix₁_succ_mul hG d m C (poly₁ d)).symm.trans (spectrality_poly₁_poly d (m + 1))

/-- Scalar evaluation form of the three-term recurrence for `poly₁ d`. -/
theorem threeTerm_poly_eval [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) {k : ℕ} (hk : 1 ≤ k) (x : K) :
    (d.H k / d.H (k - 1)) * (poly₁ d (k - 1)).eval x +
        (d.S₁ k (k - 1) - d.S₁ (k + 1) k) * (poly₁ d k).eval x +
        (poly₁ d (k + 1)).eval x =
      x * (poly₁ d k).eval x := by
  simpa only [eval_add, eval_mul, eval_C, eval_X] using
    congrArg (Polynomial.eval x) (threeTerm_poly hG d hk)

/-- Formal Laurent matrix recurrence `J₁ C₁ = C₁ Λᵀ` for the first second-kind series. -/
theorem threeTerm_secondKindSeries_sum [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) (k l : ℕ) :
    ∑ j ∈ range (k + 2), spectralMatrix₁ d k j * secondKindSeries₁ d j l =
      secondKindSeries₁ d k (l + 1) := by
  calc
    ∑ j ∈ range (k + 2), spectralMatrix₁ d k j * secondKindSeries₁ d j l
      = B (∑ j ∈ range (k + 2), C (spectralMatrix₁ d k j) * poly₁ d j) (X ^ l) := by
          rw [map_sum, LinearMap.sum_apply]; refine sum_congr rfl fun j _ ↦ ?_
          rw [secondKindSeries₁_apply, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = B (X * poly₁ d k) (X ^ l) := by rw [spectrality_poly₁_poly]
    _ = secondKindSeries₁ d k (l + 1) := by
          rw [hG.bilinearForm_mul_X, ← pow_succ', secondKindSeries₁_apply]

/-- Base three-term recurrence for the first second-kind series at `k = 0`. -/
theorem threeTerm_secondKindSeries_zero [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) (l : ℕ) :
    -d.S₁ 1 0 * secondKindSeries₁ d 0 l + secondKindSeries₁ d 1 l =
      secondKindSeries₁ d 0 (l + 1) := by
  have h := threeTerm_secondKindSeries_sum hG d 0 l
  rwa [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, spectralMatrix₁_zero_zero d,
    (spectralMatrix₁_isLowerUniHessenberg d).2 0, one_mul] at h

/-- Scalar three-term recurrence (`k ≥ 1`) for the first second-kind series. -/
theorem threeTerm_secondKindSeries [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    (d.H k / d.H (k - 1)) * secondKindSeries₁ d (k - 1) l +
        (d.S₁ k (k - 1) - d.S₁ (k + 1) k) * secondKindSeries₁ d k l +
        secondKindSeries₁ d (k + 1) l =
      secondKindSeries₁ d k (l + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa only [Nat.add_one_sub_one, RingHom.id_apply] using
    (sum_spectralMatrix₁_succ_mul hG d m (RingHom.id K)
      (fun j ↦ secondKindSeries₁ d j l)).symm.trans (threeTerm_secondKindSeries_sum hG d (m + 1) l)

private lemma eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = Complex.ofReal (p.eval x) := by
  change (p.map Complex.ofRealHom).eval (Complex.ofRealHom x) = Complex.ofRealHom (p.eval x)
  exact Polynomial.eval_map_apply Complex.ofRealHom x

/-- Analytic three-term spectral relation `J₁ C₁(z) = z C₁(z) - H_0 e_0` for `secondKindComplex₁`.
-/
theorem threeTerm_secondKindComplex_sum {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) (k : ℕ) {z : ℂ}
    (hz_ae : ∀ᵐ x : ℝ ∂μ, (x : ℂ) ≠ z)
    (hz_int : ∀ m : ℕ, Integrable
      (fun x : ℝ ↦ ((poly₁ d m).map Complex.ofRealHom).eval (x : ℂ) * (z - (x : ℂ))⁻¹) μ) :
    ∑ j ∈ range (k + 2),
        ((spectralMatrix₁ (B := measureBilinearForm μ hμ) d k j : ℝ) : ℂ) *
          secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ j z =
      z * secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ k z -
        if k = 0 then (d.H 0 : ℂ) else 0 := by
  let Pℂ : ℕ → ℂ[X] := fun m ↦ (poly₁ d m).map Complex.ofRealHom
  have hLHS : ∑ j ∈ range (k + 2),
        ((spectralMatrix₁ (B := measureBilinearForm μ hμ) d k j : ℝ) : ℂ) *
          secondKindComplex₁ Pℂ μ j z =
      ∫ x : ℝ, ∑ j ∈ range (k + 2),
        ((spectralMatrix₁ (B := measureBilinearForm μ hμ) d k j : ℝ) : ℂ) *
          ((Pℂ j).eval (x : ℂ) * (z - (x : ℂ))⁻¹) ∂μ := by
    simp_rw [secondKindComplex₁_def, ← integral_const_mul]
    exact (integral_finsetSum _ fun j _ ↦ (hz_int j).const_mul _).symm
  have hae : (fun x : ℝ ↦ ∑ j ∈ range (k + 2),
        ((spectralMatrix₁ (B := measureBilinearForm μ hμ) d k j : ℝ) : ℂ) *
          ((Pℂ j).eval (x : ℂ) * (z - (x : ℂ))⁻¹)) =ᵐ[μ] fun x : ℝ ↦
        z * ((Pℂ k).eval (x : ℂ) * (z - (x : ℂ))⁻¹) - Complex.ofReal ((poly₁ d k).eval x) := by
    filter_upwards [hz_ae] with x hxz
    have hspec := congrArg (Complex.ofRealHom : ℝ →+* ℂ) (spectrality_poly₁ d k x)
    simp only [map_sum, map_mul] at hspec
    have hzx : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr hxz.symm
    have hterm : ∀ j ∈ range (k + 2),
        ((spectralMatrix₁ (B := measureBilinearForm μ hμ) d k j : ℝ) : ℂ) *
          ((Pℂ j).eval (x : ℂ) * (z - (x : ℂ))⁻¹) =
        (((spectralMatrix₁ (B := measureBilinearForm μ hμ) d k j : ℝ) : ℂ) *
          Complex.ofReal ((poly₁ d j).eval x)) * (z - (x : ℂ))⁻¹ := fun j _ ↦ by
      rw [eval_map_ofReal, mul_assoc]
    have hsum : (∑ j ∈ range (k + 2),
          ((spectralMatrix₁ (B := measureBilinearForm μ hμ) d k j : ℝ) : ℂ) *
            ((Pℂ j).eval (x : ℂ) * (z - (x : ℂ))⁻¹)) =
        ((x : ℂ) * Complex.ofReal ((poly₁ d k).eval x)) * (z - (x : ℂ))⁻¹ := by
      rw [sum_congr rfl hterm, ← sum_mul]
      change (∑ j ∈ range (k + 2),
        Complex.ofRealHom (spectralMatrix₁ (B := measureBilinearForm μ hμ) d k j) *
          Complex.ofRealHom ((poly₁ d j).eval x)) * (z - (x : ℂ))⁻¹ = _
      rw [hspec]; rfl
    rw [hsum, eval_map_ofReal]; field_simp [hzx]; ring
  have hP1 : Integrable (fun x : ℝ ↦ (poly₁ d k).eval x) μ := by
    simpa only [eval_one, mul_one] using hμ (poly₁ d k) 1
  have hP1ℂ : Integrable (fun x : ℝ ↦ Complex.ofReal ((poly₁ d k).eval x)) μ := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hP1
  have hP_int_val :
      ∫ x : ℝ, Complex.ofReal ((poly₁ d k).eval x) ∂μ = if k = 0 then (d.H 0 : ℂ) else 0 := by
    have hc := Complex.ofRealCLM.integral_comp_comm hP1
    have hr : ∫ x : ℝ, (poly₁ d k).eval x ∂μ = measureBilinearForm μ hμ (poly₁ d k) (X ^ 0) := by
      rw [measureBilinearForm_apply]; simp only [pow_zero, eval_one, mul_one]
    have horth := orthogonality_poly₁_monomial d (Nat.zero_le k)
    rw [hr] at hc; change ∫ x : ℝ, Complex.ofRealCLM ((poly₁ d k).eval x) ∂μ = _
    rw [hc]; change Complex.ofRealHom (measureBilinearForm μ hμ (poly₁ d k) (X ^ 0)) = _
    rw [horth]; by_cases hk0 : k = 0 <;> simp [hk0, eq_comm]
  rw [hLHS, integral_congr_ae hae, integral_sub ((hz_int k).const_mul z) hP1ℂ,
    integral_const_mul, secondKindComplex₁_def, hP_int_val]

/-- Scalar analytic three-term recurrence (`k ≥ 1`) for `secondKindComplex₁`. -/
theorem threeTerm_secondKindComplex {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz_ae : ∀ᵐ x : ℝ ∂μ, (x : ℂ) ≠ z)
    (hz_int : ∀ m : ℕ, Integrable
      (fun x : ℝ ↦ ((poly₁ d m).map Complex.ofRealHom).eval (x : ℂ) * (z - (x : ℂ))⁻¹) μ) :
    ((d.H k / d.H (k - 1) : ℝ) : ℂ) *
          secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ (k - 1) z +
        ((d.S₁ k (k - 1) - d.S₁ (k + 1) k : ℝ) : ℂ) *
          secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ k z +
        secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ (k + 1) z =
      z * secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ k z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := threeTerm_secondKindComplex_sum d (m + 1) hz_ae hz_int
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero] at h
  have hsum := sum_spectralMatrix₁_succ_mul (isHankel_gramMatrix_measure μ hμ) d m
    Complex.ofRealHom (fun j ↦ secondKindComplex₁ (fun r ↦ (poly₁ d r).map Complex.ofRealHom) μ j z)
  have hcoe : ∀ r : ℝ, Complex.ofRealHom r = (r : ℂ) := fun _ ↦ rfl
  simp only [hcoe] at hsum
  simpa only [Nat.succ_eq_add_one, Nat.add_one_sub_one] using hsum.symm.trans h

/-- For non-real `z` (`z.im ≠ 0`), integrability and a.e. non-coincidence hold automatically, so
`secondKindComplex₁` satisfies the analytic three-term recurrence. -/
theorem threeTerm_secondKindComplex_of_im_ne_zero {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z.im ≠ 0) :
    ((d.H k / d.H (k - 1) : ℝ) : ℂ) *
          secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ (k - 1) z +
        ((d.S₁ k (k - 1) - d.S₁ (k + 1) k : ℝ) : ℂ) *
          secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ k z +
        secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ (k + 1) z =
      z * secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ k z := by
  have hz_ae : ∀ᵐ x : ℝ ∂μ, (x : ℂ) ≠ z := Filter.Eventually.of_forall fun x hxz ↦
    hz (by have := congrArg Complex.im hxz; simpa using this.symm)
  refine threeTerm_secondKindComplex d hk hz_ae fun m ↦ ?_
  have hcont : Continuous (fun x : ℝ ↦
      ((poly₁ d m).map Complex.ofRealHom).eval (x : ℂ) * (z - (x : ℂ))⁻¹) :=
    (((poly₁ d m).map Complex.ofRealHom).continuous.comp Complex.continuous_ofReal).mul
      ((continuous_const.sub Complex.continuous_ofReal).inv₀ fun x hzx ↦
        hz (by have := congrArg Complex.im hzx; simpa using this))
  have h1 : Integrable (fun x : ℝ ↦ (poly₁ d m).eval x) μ := by
    simpa only [eval_one, mul_one] using hμ (poly₁ d m) 1
  refine (h1.norm.const_mul |z.im|⁻¹).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_inv, eval_map_ofReal, Complex.norm_real, mul_comm]
  have him : |z.im| ≤ ‖z - (x : ℂ)‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - (x : ℂ))
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.mpr hz) him) (norm_nonneg _)

end ThreeTermRelations

/-! ### 3. Heine Integral Representation -/

section HeineFormula

private lemma quasiDetLast_eq_det_div_det {K : Type*} [Field K] {N : ℕ}
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hA : (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) :
    quasiDetLast M = M.det / (M.submatrix Fin.castSucc Fin.castSucc).det := by
  let A : Matrix (Fin N) (Fin N) K := M.submatrix Fin.castSucc Fin.castSucc
  let col : Matrix (Fin N) (Fin 1) K := fun a _ ↦ M a.castSucc (Fin.last N)
  let row : Matrix (Fin 1) (Fin N) K := fun _ b ↦ M (Fin.last N) b.castSucc
  let corner : Matrix (Fin 1) (Fin 1) K := fun _ _ ↦ M (Fin.last N) (Fin.last N)
  have hsub : M.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A col row corner := by
    ext i j; cases i with
    | inl a => cases j with | inl b => rfl | inr b => fin_cases b; rfl
    | inr a => fin_cases a; cases j with | inl b => rfl | inr b => fin_cases b; rfl
  have hdet := Matrix.det_fromBlocks_of_mul_eq_left col corner
    (Matrix.nonsing_inv_mul_cancel_right A row (isUnit_iff_ne_zero.mpr hA))
  rw [← hsub, Matrix.det_submatrix_equiv_self finSumFinEquiv M, Matrix.det_fin_one] at hdet
  have hschur : (corner - row * A⁻¹ * col) 0 0 = quasiDetLast M := by
    rw [quasiDetLast_def, Matrix.sub_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
    dsimp only [corner, row, col, A]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hschur] at hdet; rw [eq_div_iff hA, mul_comm]; exact hdet.symm

private lemma det_vandermonde_snoc {K : Type*} [CommRing K] {k : ℕ} (xs : Fin k → K) (x : K) :
    (Matrix.vandermonde (Fin.snoc xs x)).det =
      (∏ j : Fin k, (x - xs j)) * (Matrix.vandermonde xs).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
  let v : Fin (k + 1) → K := Fin.snoc xs x
  change (∏ i : Fin (k + 1), ∏ j ∈ Ioi i, (v j - v i)) = _
  have hIoi : ∀ {n : ℕ} (f : Fin n → K) (i : Fin n),
      (∏ j ∈ Ioi i, f j) = ∏ j : Fin n, if i < j then f j else 1 := fun f i ↦ by
    rw [← prod_filter]; refine prod_congr ?_ (fun _ _ ↦ rfl); ext j; simp [mem_Ioi]
  have hcast : ∀ j : Fin k, v j.castSucc = xs j := fun j ↦ by simp only [v, Fin.snoc_castSucc]
  have hlast_v : v (Fin.last k) = x := by simp only [v, Fin.snoc_last]
  simp_rw [hIoi]; rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (k + 1), if Fin.last k < j then v j - v (Fin.last k) else 1) = 1 :=
    prod_eq_one fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (Fin.le_last j))
  have hstep : ∀ i : Fin k,
      (∏ j : Fin (k + 1), if i.castSucc < j then v j - v i.castSucc else 1) =
        (x - xs i) * ∏ j : Fin k, if i < j then xs j - xs i else 1 := fun i ↦ by
    rw [Fin.prod_univ_castSucc, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.castSucc_lt_last i) h,
      hlast_v, hcast i, mul_comm]
    congr 1; exact prod_congr rfl fun j _ ↦ by simp only [Fin.castSucc_lt_castSucc_iff, hcast]
  rw [hlast, mul_one]; simp_rw [hstep, prod_mul_distrib]

private lemma heine_det_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (k : ℕ) (x : ℝ) :
    (borderedPoly₁Mat (measureBilinearForm μ hμ) k x).det = ∫ xs : Fin k → ℝ,
      (∏ j : Fin k, (x - xs j)) * (Matrix.vandermonde xs).det * (∏ j : Fin k, xs j ^ j.val)
        ∂(Measure.pi fun _ ↦ μ) := by
  let M := borderedPoly₁Mat (measureBilinearForm μ hμ) k x
  have hM_col : ∀ (a : Fin (k + 1)) (j : Fin k),
      M a j.castSucc = ∫ t : ℝ, t ^ a.val * t ^ j.val ∂μ := fun a j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;>
      simp only [M, borderedPoly₁Mat_def, Fin.lastCases_last, Fin.lastCases_castSucc,
        gramMatrix_apply, measureBilinearForm_apply, eval_pow, eval_X, Fin.val_last,
        Fin.val_castSucc]
  have hM_last : ∀ a : Fin (k + 1), M a (Fin.last k) = x ^ a.val := fun a ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;>
      simp only [M, borderedPoly₁Mat_def, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.val_last, Fin.val_castSucc]
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin (k + 1)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin (k + 1), M (σ a) a =
        ∫ xs : Fin k → ℝ, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((∏ j : Fin k, xs j ^ j.val) *
          (x ^ (σ (Fin.last k)).val * ∏ j : Fin k, xs j ^ (σ j.castSucc).val))
          ∂(Measure.pi fun _ ↦ μ) := fun σ ↦ by
    rw [Fin.prod_univ_castSucc, hM_last]; simp_rw [hM_col]
    rw [← MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun (j : Fin k) (t : ℝ) ↦ t ^ (σ j.castSucc).val * t ^ j.val),
      ← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun xs ↦ by simp_rw [prod_mul_distrib]; ring)
  have hint : ∀ σ : Equiv.Perm (Fin (k + 1)), Integrable (fun xs : Fin k → ℝ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((∏ j : Fin k, xs j ^ j.val) *
        (x ^ (σ (Fin.last k)).val * ∏ j : Fin k, xs j ^ (σ j.castSucc).val)))
      (Measure.pi fun _ ↦ μ) := fun σ ↦ by
    have heq : (fun xs : Fin k → ℝ ↦ (∏ j : Fin k, xs j ^ j.val) *
        (x ^ (σ (Fin.last k)).val * ∏ j : Fin k, xs j ^ (σ j.castSucc).val)) =
        fun xs : Fin k → ℝ ↦ x ^ (σ (Fin.last k)).val *
          ∏ j : Fin k, (xs j ^ j.val * xs j ^ (σ j.castSucc).val) := by
      ext xs; rw [mul_left_comm, ← prod_mul_distrib]
    refine Integrable.const_mul (heq ▸ Integrable.const_mul (Integrable.fintype_prod
      (f := fun (j : Fin k) (t : ℝ) ↦ t ^ j.val * t ^ (σ j.castSucc).val) fun j ↦ ?_) _) _
    simpa only [eval_pow, eval_X] using hμ (X ^ j.val) (X ^ (σ j.castSucc).val)
  rw [sum_congr rfl fun σ _ ↦ hterm σ, ← integral_finsetSum _ (fun σ _ ↦ hint σ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xs ↦ ?_); dsimp only
  have hvand_tr : (Matrix.vandermonde (Fin.snoc xs x))ᵀ.det =
      ∑ σ : Equiv.Perm (Fin (k + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (x ^ (σ (Fin.last k)).val * ∏ j : Fin k, xs j ^ (σ j.castSucc).val) := by
    rw [Matrix.det_apply']; refine sum_congr rfl fun σ _ ↦ ?_; rw [Fin.prod_univ_castSucc]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Fin.snoc_last,
      Fin.snoc_castSucc, mul_comm (∏ j : Fin k, xs j ^ (σ j.castSucc).val)]
  rw [← det_vandermonde_snoc xs x, ← Matrix.det_transpose, hvand_tr, sum_mul]
  exact sum_congr rfl fun σ _ ↦ by ring

/-- Heine integral representation of the monic orthogonal polynomial `P_k(x)`
(`(Matrix.vandermonde xs).det ^ 2` form). -/
theorem heine_integral_representation (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (d : GaussBorelData (measureBilinearForm μ hμ)) (k : ℕ) (x : ℝ) :
    (poly₁ d k).eval x =
      ((Nat.factorial k : ℝ) *
          (Matrix.leadingPrincipal (gramMatrix (measureBilinearForm μ hμ)) k).det)⁻¹ *
        ∫ xs : Fin k → ℝ,
          (∏ j : Fin k, (x - xs j)) * (Matrix.vandermonde xs).det ^ 2 ∂(Measure.pi fun _ ↦ μ) := by
  let B := measureBilinearForm μ hμ
  let M := borderedPoly₁Mat B k x
  have hsub : M.submatrix Fin.castSucc Fin.castSucc = Matrix.leadingPrincipal (gramMatrix B) k := by
    ext a b; dsimp only [M]; rw [Matrix.submatrix_apply, borderedPoly₁Mat_def]
    simp only [Fin.lastCases_castSucc, Matrix.leadingPrincipal_apply]
  have hG_ne : (Matrix.leadingPrincipal (gramMatrix B) k).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (leadingPrincipal_gram_isUnit d k)).ne_zero
  have hpoly : (poly₁ d k).eval x = M.det / (Matrix.leadingPrincipal (gramMatrix B) k).det := by
    rw [poly₁_eq_quasiDetLast d k x, quasiDetLast_eq_det_div_det M (hsub ▸ hG_ne), hsub]
  have hM_det := heine_det_eq_integral μ hμ k x
  let F : Equiv.Perm (Fin k) → (Fin k → ℝ) → ℝ := fun τ xs ↦ ((Equiv.Perm.sign τ : ℤ) : ℝ) *
    ((∏ j : Fin k, (x - xs j)) * (Matrix.vandermonde xs).det * ∏ j : Fin k, xs (τ j) ^ j.val)
  have hperm : ∀ τ : Equiv.Perm (Fin k), M.det = ∫ xs : Fin k → ℝ, F τ xs ∂(Measure.pi fun _ ↦ μ) :=
    fun τ ↦ by
      have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin k ↦ μ) τ.symm
      have hpi : ∀ xs : Fin k → ℝ,
          MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) τ.symm xs = fun j ↦ xs (τ j) :=
        fun xs ↦ funext fun j ↦ by
          simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant,
            Equiv.symm_symm]
      rw [show M.det = _ from hM_det, ← hmp.integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun xs ↦ ?_)
      dsimp only [F]; rw [hpi xs]
      have hvand_perm : (Matrix.vandermonde (fun j ↦ xs (τ j))).det =
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * (Matrix.vandermonde xs).det := by
        change ((Matrix.vandermonde xs).submatrix τ id).det = _; rw [Matrix.det_permute]
      rw [Equiv.prod_comp τ (fun j ↦ x - xs j), hvand_perm]; ring
  have hint_perm : ∀ τ : Equiv.Perm (Fin k), Integrable (F τ) (Measure.pi fun _ ↦ μ) := fun τ ↦ by
    have hpp : ∀ (xs : Fin k → ℝ) (π : Equiv.Perm (Fin k)),
        (∏ j : Fin k, xs (π j) ^ j.val) = ∏ j : Fin k, xs j ^ (π.symm j).val := fun xs π ↦
      (Equiv.prod_comp π.symm (fun j ↦ xs (π j) ^ j.val)).symm.trans
        (prod_congr rfl fun j _ ↦ by simp only [Equiv.apply_symm_apply])
    have heq : F τ = fun xs : Fin k → ℝ ↦ ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j : Fin k, ((x - xs j) * xs j ^ (σ.symm j).val * xs j ^ (τ.symm j).val) := by
      ext xs; dsimp only [F]; rw [Matrix.det_apply', mul_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun σ _ ↦ ?_
      simp only [Matrix.vandermonde_apply]; rw [prod_mul_distrib, prod_mul_distrib, ← hpp xs σ,
        ← hpp xs τ]; ring
    rw [heq]; refine integrable_finsetSum _ fun σ _ ↦ Integrable.const_mul
      (Integrable.fintype_prod
        (f := fun (j : Fin k) (t : ℝ) ↦ (x - t) * t ^ (σ.symm j).val * t ^ (τ.symm j).val)
        fun j ↦ ?_) _
    have hp : (fun t : ℝ ↦ (x - t) * t ^ (σ.symm j).val * t ^ (τ.symm j).val) =
        fun t : ℝ ↦ ((C x - X) * X ^ (σ.symm j).val).eval t * (X ^ (τ.symm j).val).eval t := by
      ext t; simp
    exact hp ▸ hμ ((C x - X) * X ^ (σ.symm j).val) (X ^ (τ.symm j).val)
  have hsum_det : (Nat.factorial k : ℝ) * M.det =
      ∫ xs : Fin k → ℝ, (∏ j : Fin k, (x - xs j)) * (Matrix.vandermonde xs).det ^ 2
        ∂(Measure.pi fun _ ↦ μ) := by
    have hcard : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) = (Nat.factorial k : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
    calc (Nat.factorial k : ℝ) * M.det
        = ∑ _τ : Equiv.Perm (Fin k), M.det := by rw [sum_const, card_univ, nsmul_eq_mul, hcard]
      _ = ∑ τ : Equiv.Perm (Fin k), ∫ xs : Fin k → ℝ, F τ xs ∂(Measure.pi fun _ ↦ μ) :=
          sum_congr rfl fun τ _ ↦ hperm τ
      _ = ∫ xs : Fin k → ℝ, ∑ τ : Equiv.Perm (Fin k), F τ xs ∂(Measure.pi fun _ ↦ μ) :=
          (integral_finsetSum _ fun τ _ ↦ hint_perm τ).symm
      _ = ∫ xs : Fin k → ℝ, (∏ j : Fin k, (x - xs j)) * (Matrix.vandermonde xs).det ^ 2
            ∂(Measure.pi fun _ ↦ μ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun xs ↦ ?_); dsimp only [F]
          have hv : (Matrix.vandermonde xs).det = ∑ τ : Equiv.Perm (Fin k),
              ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin k, xs (τ j) ^ j.val := by
            rw [Matrix.det_apply']; exact sum_congr rfl fun τ _ ↦ by
              simp only [Matrix.vandermonde_apply]
          conv_rhs => rw [sq]; rhs; rhs; rw [hv]
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun τ _ ↦ by ring
  have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hpoly, div_eq_mul_inv, mul_comm M.det,
    show M.det = (Nat.factorial k : ℝ)⁻¹ * ((Nat.factorial k : ℝ) * M.det) by
      rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul],
    hsum_det, mul_inv]; ring

/-- Heine integral representation of `P_k(x)` in explicit squared-difference product form. -/
theorem heine_integral_representation_prod (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (d : GaussBorelData (measureBilinearForm μ hμ)) (k : ℕ) (x : ℝ) :
    (poly₁ d k).eval x =
      ((Nat.factorial k : ℝ) *
          (Matrix.leadingPrincipal (gramMatrix (measureBilinearForm μ hμ)) k).det)⁻¹ *
        ∫ xs : Fin k → ℝ,
          (∏ j : Fin k, (x - xs j)) * (∏ i : Fin k, ∏ j ∈ Ioi i, (xs j - xs i) ^ 2)
          ∂(Measure.pi fun _ ↦ μ) := by
  rw [heine_integral_representation μ hμ d k x]
  congr 2 with xs; rw [Matrix.det_vandermonde, ← Finset.prod_pow]; congr 1
  exact prod_congr rfl fun i _ ↦ (Finset.prod_pow (Ioi i) 2 fun j ↦ xs j - xs i).symm

end HeineFormula

/-! ### 4. Christoffel–Darboux, Confluent, and Mixed Formulas -/

section ChristoffelDarbouxHankel

private lemma hankel_cdKernelY_poly_identity {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) (n : ℕ) (x : K) :
    (C x - X) * cdKernelY d n x =
      C ((d.H n)⁻¹ * (poly₁ d (n + 1)).eval x) * poly₁ d n -
        C ((d.H n)⁻¹ * (poly₁ d n).eval x) * poly₁ d (n + 1) := by
  have hS := (spectralMatrix_hankel_tridiagonal hG d).1
  have hpoly₂ : ∀ k : ℕ, poly₂ d k = poly₁ d k := fun k ↦ by rw [poly₁_def, poly₂_def, hS]
  rw [cdKernelY_def]; simp_rw [hpoly₂]
  induction n with
  | zero =>
    have hy0 := threeTerm_poly_zero d
    rw [poly₁_zero d, smul_eq_C_mul, map_neg, mul_one] at hy0
    have hp1 : poly₁ d 1 = X + C (d.S₁ 1 0) := by linear_combination hy0
    have hpx1 : (poly₁ d 1).eval x = x + d.S₁ 1 0 := by rw [hp1]; simp
    rw [range_one, sum_singleton, poly₁_zero d, mul_one, mul_one, eval_one, mul_one, hpx1, hp1]
    simp only [map_add, map_mul]; ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hx := threeTerm_poly_eval hG d (by omega : 1 ≤ n + 1) x
    have hY := threeTerm_poly hG d (by omega : 1 ≤ n + 1)
    simp only [Nat.add_one_sub_one] at hx hY
    have hdiv : C (d.H (n + 1) / d.H n) * C (d.H (n + 1))⁻¹ = C (d.H n)⁻¹ := by
      rw [← map_mul]; congr 1; field_simp [d.hH (n + 1)]
    have hstep : (C x - X) * (C ((d.H (n + 1))⁻¹ * (poly₁ d (n + 1)).eval x) * poly₁ d (n + 1)) =
        C (d.H (n + 1))⁻¹ * (C (x * (poly₁ d (n + 1)).eval x) * poly₁ d (n + 1) -
          C ((poly₁ d (n + 1)).eval x) * (X * poly₁ d (n + 1))) := by
      simp only [map_mul]; ring
    rw [hstep, ← hx, ← hY]; simp only [map_add, map_mul] at ih ⊢
    linear_combination
      (C ((poly₁ d n).eval x) * poly₁ d (n + 1) - C ((poly₁ d (n + 1)).eval x) * poly₁ d n) *
        hdiv

/-- Christoffel–Darboux formula in the Hankel case:
`(x - y) K_n(x, y) = P_n(y) H_n⁻¹ P_{n+1}(x) - P_{n+1}(y) H_n⁻¹ P_n(x)`. -/
theorem hankel_cdKernel_formula {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) (n : ℕ) (x y : K) :
    (x - y) * cdKernel d n x y =
      (poly₁ d n).eval y * (d.H n)⁻¹ * (poly₁ d (n + 1)).eval x -
        (poly₁ d (n + 1)).eval y * (d.H n)⁻¹ * (poly₁ d n).eval x := by
  have hev := congrArg (Polynomial.eval y) (hankel_cdKernelY_poly_identity hG d n x)
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_cdKernelY] at hev
  rw [hev]; ring

/-- Confluent Christoffel–Darboux formula in the Hankel case (`1 ≤ l`). -/
theorem hankel_confluent_cdKernel_formula {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B) {l : ℕ} (hl : 1 ≤ l) (x : K) :
    ∑ k ∈ range l, ((poly₁ d k).eval x) ^ 2 / d.H k =
      (d.H (l - 1))⁻¹ *
        ((poly₁ d l).derivative.eval x * (poly₁ d (l - 1)).eval x -
          (poly₁ d (l - 1)).derivative.eval x * (poly₁ d l).eval x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  simp only [Nat.add_one_sub_one]
  have hS := (spectralMatrix_hankel_tridiagonal hG d).1
  have hpoly₂ : ∀ k : ℕ, poly₂ d k = poly₁ d k := fun k ↦ by rw [poly₁_def, poly₂_def, hS]
  have hderiv := congrArg (fun p : K[X] ↦ p.derivative.eval x)
    (hankel_cdKernelY_poly_identity hG d n x)
  simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_sub,
    eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_X, sub_self, zero_mul,
    add_zero, neg_mul, one_mul, eval_cdKernelY, cdKernel_def] at hderiv
  simp_rw [hpoly₂] at hderiv
  have hsum : ∑ k ∈ range (n + 1), (poly₁ d k).eval x * (d.H k)⁻¹ * (poly₁ d k).eval x =
      ∑ k ∈ range (n + 1), (poly₁ d k).eval x ^ 2 / d.H k :=
    sum_congr rfl fun k _ ↦ by ring
  rw [hsum] at hderiv; linear_combination -hderiv

/-- Mixed Christoffel–Darboux formula for any family `C₁ : ℕ → K → K` satisfying the spectral
second-kind relation `J₁ C₁(x) = x C₁(x) - H_0 e_0`. -/
theorem hankel_mixedCdKernel_formula {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (hG : IsHankelMatrix (gramMatrix B)) (d : GaussBorelData B)
    (C₁ : ℕ → K → K) (n : ℕ) (x y : K)
    (hC : ∀ k : ℕ,
      ∑ j ∈ range (k + 2), spectralMatrix₁ d k j * C₁ j x =
        x * C₁ k x - if k = 0 then d.H 0 else 0) :
    (x - y) * mixedCdKernel d C₁ n x y =
      (poly₁ d n).eval y * (d.H n)⁻¹ * C₁ (n + 1) x -
        (poly₁ d (n + 1)).eval y * (d.H n)⁻¹ * C₁ n x + 1 := by
  have hS := (spectralMatrix_hankel_tridiagonal hG d).1
  have hpoly₂ : ∀ k : ℕ, poly₂ d k = poly₁ d k := fun k ↦ by rw [poly₁_def, poly₂_def, hS]
  rw [mixedCdKernel_def]; simp_rw [hpoly₂]
  induction n with
  | zero =>
    have hC0 := hC 0
    rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, spectralMatrix₁_zero_zero d,
      (spectralMatrix₁_isLowerUniHessenberg d).2 0, one_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hC0
    have hy0 := congrArg (Polynomial.eval y) (threeTerm_poly_zero d)
    simp only [eval_add, eval_smul, smul_eq_mul, eval_mul, eval_X, poly₁_zero d,
      eval_one] at hy0
    rw [range_one, sum_singleton, poly₁_zero d, eval_one, one_mul]
    have hmul : (-d.S₁ 1 0 * C₁ 0 x + C₁ 1 x - C₁ 0 x * (-d.S₁ 1 0 * 1 + (poly₁ d 1).eval y)) *
        (d.H 0)⁻¹ = (x * C₁ 0 x - d.H 0 - C₁ 0 x * (y * 1)) * (d.H 0)⁻¹ := by
      congr 1; linear_combination hC0 - C₁ 0 x * hy0
    have hinv : d.H 0 * (d.H 0)⁻¹ = 1 := mul_inv_cancel₀ (d.hH 0)
    linear_combination -hmul + hinv
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hCk := hC (n + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero] at hCk
    have hsum := sum_spectralMatrix₁_succ_mul hG d n (RingHom.id K) (fun j ↦ C₁ j x)
    simp only [RingHom.id_apply] at hsum
    have hCk' : d.H (n + 1) / d.H n * C₁ n x +
        (d.S₁ (n + 1) n - d.S₁ (n + 2) (n + 1)) * C₁ (n + 1) x + C₁ (n + 2) x =
        x * C₁ (n + 1) x := hsum.symm.trans hCk
    have hy := threeTerm_poly_eval hG d (by omega : 1 ≤ n + 1) y
    simp only [Nat.add_one_sub_one] at hy
    have hdiv : d.H (n + 1) / d.H n * (d.H (n + 1))⁻¹ = (d.H n)⁻¹ := by
      field_simp [d.hH (n + 1)]
    have hsub : ((poly₁ d (n + 1)).eval y * (d.H (n + 1) / d.H n * C₁ n x +
          (d.S₁ (n + 1) n - d.S₁ (n + 2) (n + 1)) * C₁ (n + 1) x + C₁ (n + 2) x) -
          C₁ (n + 1) x * (d.H (n + 1) / d.H n * (poly₁ d n).eval y +
            (d.S₁ (n + 1) n - d.S₁ (n + 2) (n + 1)) * (poly₁ d (n + 1)).eval y +
            (poly₁ d (n + 2)).eval y)) * (d.H (n + 1))⁻¹ =
        ((poly₁ d (n + 1)).eval y * (x * C₁ (n + 1) x) -
          C₁ (n + 1) x * (y * (poly₁ d (n + 1)).eval y)) * (d.H (n + 1))⁻¹ := by
      congr 1; linear_combination (poly₁ d (n + 1)).eval y * hCk' - C₁ (n + 1) x * hy
    linear_combination -hsub +
      ((poly₁ d (n + 1)).eval y * C₁ n x - (poly₁ d n).eval y * C₁ (n + 1) x) * hdiv

private lemma complex_poly_mul_integrable (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ) (p q : ℂ[X]) :
    Integrable (fun x : ℝ ↦ p.eval (x : ℂ) * q.eval (x : ℂ)) μ := by
  have hsum : (fun x : ℝ ↦ p.eval (x : ℂ) * q.eval (x : ℂ)) =
      fun x : ℝ ↦ ∑ k ∈ range (p.natDegree + 1), ∑ l ∈ range (q.natDegree + 1),
        (p.coeff k * q.coeff l) * ((x : ℂ) ^ (k + l)) := by
    ext x; conv_lhs => rw [poly_as_sum_range p, poly_as_sum_range q]
    simp_rw [← coe_evalRingHom, map_sum, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X,
      sum_mul, mul_sum]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by rw [pow_add]; ring
  rw [hsum]
  refine integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ Integrable.const_mul ?_ _
  have hreal : (fun x : ℝ ↦ (x : ℂ) ^ (k + l)) = fun x : ℝ ↦ ((x ^ (k + l) : ℝ) : ℂ) := by
    ext x; simp
  rw [hreal]
  simpa only [eval_pow, eval_X, eval_one, mul_one, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.integrable_comp (hμ (X ^ (k + l)) 1)

/-- Complex bilinear form `⟨P, Q⟩_μ = ∫ x, P(x) Q(x) dμ(x)` on `ℂ[X]` induced by a real Borel
measure `μ` with finite polynomial moments. -/
def measureComplexBilinearForm (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ) :
    ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ where
  toFun p :=
    { toFun := fun q ↦ ∫ x : ℝ, p.eval (x : ℂ) * q.eval (x : ℂ) ∂μ
      map_add' := fun q₁ q₂ ↦ by
        simp_rw [eval_add, mul_add]
        exact integral_add (complex_poly_mul_integrable μ hμ p q₁)
          (complex_poly_mul_integrable μ hμ p q₂)
      map_smul' := fun c q ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1 with x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    simp_rw [eval_add, add_mul]
    exact integral_add (complex_poly_mul_integrable μ hμ p₁ q)
      (complex_poly_mul_integrable μ hμ p₂ q)
  map_smul' c p := LinearMap.ext fun q ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_mul, ← integral_const_mul]
    congr 1 with x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring

@[simp] theorem measureComplexBilinearForm_apply (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ) (p q : ℂ[X]) :
    measureComplexBilinearForm μ hμ p q = ∫ x : ℝ, p.eval (x : ℂ) * q.eval (x : ℂ) ∂μ := by rfl

private lemma map_ofReal_infLowerInv (S : ℕ → ℕ → ℝ) (i j : ℕ) :
    ((Matrix.infLowerInv S i j : ℝ) : ℂ) = Matrix.infLowerInv (fun a b ↦ (S a b : ℂ)) i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [Matrix.infLowerInv_of_lt _ hij, Matrix.infLowerInv_of_lt _ hij, Complex.ofReal_zero]
    · rw [Matrix.infLowerInv_diag, Matrix.infLowerInv_diag, Complex.ofReal_inv]
    · rw [Matrix.infLowerInv_of_gt _ hij, Matrix.infLowerInv_of_gt _ hij,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_sum]
      refine congrArg (_ * ·) (sum_congr rfl fun k hk ↦ ?_)
      rw [mem_Ico] at hk; rw [Complex.ofReal_mul, ih k hk.2 j]

private lemma map_ofReal_infUpperInv (U : ℕ → ℕ → ℝ) (i j : ℕ) :
    ((Matrix.infUpperInv U i j : ℝ) : ℂ) = Matrix.infUpperInv (fun a b ↦ (U a b : ℂ)) i j := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    rcases lt_trichotomy j i with hij | rfl | hij
    · rw [Matrix.infUpperInv_of_gt _ hij, Matrix.infUpperInv_of_gt _ hij, Complex.ofReal_zero]
    · rw [Matrix.infUpperInv_diag, Matrix.infUpperInv_diag, Complex.ofReal_inv]
    · rw [Matrix.infUpperInv_of_lt _ hij, Matrix.infUpperInv_of_lt _ hij,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_sum]
      refine congrArg (fun s ↦ -s * _) (sum_congr rfl fun k hk ↦ ?_)
      rw [mem_Ico] at hk; rw [Complex.ofReal_mul, ih k hk.2 i]

/-- Lift of real Gauss–Borel data for `measureBilinearForm μ hμ` to `measureComplexBilinearForm`. -/
def GaussBorelData.mapComplex {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) :
    GaussBorelData (measureComplexBilinearForm μ hμ) where
  S₁ := fun i j ↦ (d.S₁ i j : ℂ)
  S₂ := fun i j ↦ (d.S₂ i j : ℂ)
  H := fun k ↦ (d.H k : ℂ)
  hS₁ := ⟨fun i j hij ↦ by simp [d.hS₁.1 i j hij], fun i ↦ by simp [d.hS₁.2 i]⟩
  hS₂ := ⟨fun i j hij ↦ by simp [d.hS₂.1 i j hij], fun i ↦ by simp [d.hS₂.2 i]⟩
  hH := fun k ↦ Complex.ofReal_ne_zero.mpr (d.hH k)
  hfac := by
    ext i j; have hij := congrFun (congrFun d.hfac i) j
    have hg : gramMatrix (measureComplexBilinearForm μ hμ) i j =
        ((@gramMatrix ℝ _ (measureBilinearForm μ hμ) i j : ℝ) : ℂ) := by
      rw [gramMatrix_apply, gramMatrix_apply, measureComplexBilinearForm_apply,
        measureBilinearForm_apply]
      simpa only [eval_pow, eval_X, Complex.ofRealCLM_apply, Complex.ofReal_mul,
        Complex.ofReal_pow] using Complex.ofRealCLM.integral_comp_comm (hμ (X ^ i) (X ^ j))
    rw [hg, hij]
    let S₂T : ℕ → ℕ → ℝ := (d.S₂ : Matrix ℕ ℕ ℝ)ᵀ
    let S₂Tℂ : ℕ → ℕ → ℂ := ((fun a b ↦ (d.S₂ a b : ℂ) : Matrix ℕ ℕ ℂ)ᵀ : ℕ → ℕ → ℂ)
    change ((Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H))
        (Matrix.infUpperInv S₂T) i j : ℝ) : ℂ) =
      Matrix.infMul (Matrix.infMul (Matrix.infLowerInv fun a b ↦ (d.S₁ a b : ℂ))
          (Matrix.infDiag fun k ↦ (d.H k : ℂ)))
        (Matrix.infUpperInv S₂Tℂ) i j
    rw [Matrix.infMul_eq_sum_of_upper _ (Matrix.infUpperInv_isInfUpperTriangular S₂T),
      Matrix.infMul_eq_sum_of_upper _ (Matrix.infUpperInv_isInfUpperTriangular S₂Tℂ)]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Matrix.infMul_infDiag]
    exact sum_congr rfl fun k _ ↦ by rw [map_ofReal_infLowerInv, map_ofReal_infUpperInv]; rfl

@[simp] theorem GaussBorelData.mapComplex_S₁_apply {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) (i j : ℕ) :
    d.mapComplex.S₁ i j = (d.S₁ i j : ℂ) := by rfl

@[simp] theorem GaussBorelData.mapComplex_S₂_apply {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) (i j : ℕ) :
    d.mapComplex.S₂ i j = (d.S₂ i j : ℂ) := by rfl

@[simp] theorem GaussBorelData.mapComplex_H_apply {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) (k : ℕ) :
    d.mapComplex.H k = (d.H k : ℂ) := by rfl

/-- Mixed Christoffel–Darboux formula specialized to analytic second-kind functions
`secondKindComplex₁`. -/
theorem hankel_mixedCdKernel_secondKindComplex {μ : Measure ℝ}
    {hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ}
    (d : GaussBorelData (measureBilinearForm μ hμ)) (n : ℕ) (z w : ℂ)
    (hz_ae : ∀ᵐ x : ℝ ∂μ, (x : ℂ) ≠ z)
    (hz_int : ∀ m : ℕ, Integrable
      (fun x : ℝ ↦ ((poly₁ d m).map Complex.ofRealHom).eval (x : ℂ) * (z - (x : ℂ))⁻¹) μ) :
    (z - w) *
        mixedCdKernel d.mapComplex
          (secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ) n z w =
      ((poly₁ d n).map Complex.ofRealHom).eval w * (d.H n : ℂ)⁻¹ *
          secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ (n + 1) z -
        ((poly₁ d (n + 1)).map Complex.ofRealHom).eval w * (d.H n : ℂ)⁻¹ *
          secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ n z + 1 := by
  let dℂ := d.mapComplex
  have hG : IsHankelMatrix (gramMatrix (measureComplexBilinearForm μ hμ)) := by
    rw [isHankelMatrix_iff]; intro i j
    simp only [gramMatrix_apply, measureComplexBilinearForm_apply, eval_pow, eval_X]
    congr 1 with x; ring
  have hpoly_eq : ∀ m : ℕ, poly₁ dℂ m = (poly₁ d m).map Complex.ofRealHom := fun m ↦ by
    rw [poly₁_def, poly₁_def, Polynomial.map_sum]
    exact sum_congr rfl fun j _ ↦ by
      simp only [dℂ, d.mapComplex_S₁_apply, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]; rfl
  have hJ_eq : ∀ m j : ℕ,
      spectralMatrix₁ dℂ m j =
        ((spectralMatrix₁ (B := measureBilinearForm μ hμ) d m j : ℝ) : ℂ) := fun m j ↦ by
    rw [spectralMatrix₁_def, spectralMatrix₁_def,
      Matrix.infMul_eq_sum_range_of_row_bound (fun r hr ↦ infMul_lower_shift_zero dℂ.hS₁.1 hr)]
    refine Eq.trans ?_ (congrArg Complex.ofReal (Matrix.infMul_eq_sum_range_of_row_bound
      (fun r hr ↦ infMul_lower_shift_zero d.hS₁.1 hr))).symm
    rw [Complex.ofReal_sum]; refine sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.infMul_eq_sum_of_lower dℂ.hS₁.1, Matrix.infMul_eq_sum_of_lower d.hS₁.1,
      Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · refine sum_congr rfl fun k _ ↦ ?_; rw [Complex.ofReal_mul]; congr 1
      by_cases hkr : k + 1 = r <;> simp [Matrix.infShift_apply, hkr]
    · exact (map_ofReal_infLowerInv d.S₁ r j).symm
  have hC : ∀ k : ℕ,
      ∑ j ∈ range (k + 2), spectralMatrix₁ dℂ k j *
        secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ j z =
      z * secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ k z -
        if k = 0 then dℂ.H 0 else 0 := fun k ↦ by
    simp_rw [hJ_eq k]
    simpa only [dℂ, d.mapComplex_H_apply] using threeTerm_secondKindComplex_sum d k hz_ae hz_int
  have hform := hankel_mixedCdKernel_formula hG dℂ
    (secondKindComplex₁ (fun m ↦ (poly₁ d m).map Complex.ofRealHom) μ) n z w hC
  simpa only [hpoly_eq, show dℂ.H n = (d.H n : ℂ) from d.mapComplex_H_apply n] using hform

end ChristoffelDarbouxHankel

end Papers.arxiv_1907_04280
