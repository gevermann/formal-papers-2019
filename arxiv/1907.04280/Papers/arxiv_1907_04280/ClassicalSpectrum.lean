module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.ClassicalLU
public import Papers.arxiv_1907_04280.QuasiDetAndSpectral

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Dressed Derivation, Classical Spectral Diagonalization, and Explicit Families

Formalization of Section 5 (Proposition 29 and classical Hermite/Laguerre/Jacobi families,
`paper.tex:1275, 1297-1345`) of Manuel Mañas's lecture notes *"Revisiting Biorthogonal
Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_04280.dressedDerivMatrix`,
  `Papers.arxiv_1907_04280.dressedDerivMatrix_strictLower`,
  `Papers.arxiv_1907_04280.infShift_comm_derivInfMatrix`,
  `Papers.arxiv_1907_04280.spectralMatrix_comm_dressedDeriv`,
  `Papers.arxiv_1907_04280.classicalDiffOp_dressed_eq`
* `Papers.arxiv_1907_04280.classicalDiffOp_diagonalization`,
  `Papers.arxiv_1907_04280.classicalDiffOp_dressed_symm`,
  `Papers.arxiv_1907_04280.infMul_S₁_classicalDiffOpInfMatrix`,
  `Papers.arxiv_1907_04280.classicalDiffOp_eigenfunction`,
  `Papers.arxiv_1907_04280.classical_S₁_subdiag`
* `Papers.arxiv_1907_04280.hermite_S₁_subdiag`, `Papers.arxiv_1907_04280.hermite_normSq`,
  `Papers.arxiv_1907_04280.hermite_eigenvalue`,
  `Papers.arxiv_1907_04280.hermite_eigenfunction`
* `Papers.arxiv_1907_04280.laguerre_S₁_subdiag`, `Papers.arxiv_1907_04280.laguerre_normSq`,
  `Papers.arxiv_1907_04280.laguerre_eigenvalue`,
  `Papers.arxiv_1907_04280.laguerre_eigenfunction`
* `Papers.arxiv_1907_04280.jacobi_S₁_subdiag`, `Papers.arxiv_1907_04280.jacobi_normSq`,
  `Papers.arxiv_1907_04280.jacobi_normSq_zero_beta`,
  `Papers.arxiv_1907_04280.jacobi_eigenvalue`,
  `Papers.arxiv_1907_04280.jacobi_eigenfunction`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Section 5 (Proposition 29 and classical tables,
  `paper.tex:1275, 1297-1345`).

## Formalization notes

* At `paper.tex:1325` (Section 5), the Hermite eigenvalue is written `-n` instead of `-2n`;
  formalized as `-2 * n` in `hermite_eigenvalue` and `hermite_eigenfunction`.
* At `paper.tex:1333` (Section 5), the Laguerre eigenvalue is written `-2n` instead of `-n`;
  formalized as `-n` in `laguerre_eigenvalue` and `laguerre_eigenfunction`.
* At `paper.tex:1342` (Section 5), the Jacobi eigenvalue is written `-n(β - α + 1 + n)` instead of
  `-n(α + β + 1 + n)`; formalized as `-n * (α + β + 1 + n)` in `jacobi_eigenvalue` and
  `jacobi_eigenfunction`.
* At `paper.tex:1338, 1341` (Section 5), the Gamma-function formulas for `H_0` and `H_n` of Jacobi
  polynomials require `n ≠ 0 ∨ α + β + 1 ≠ 0` (witnessed at `α = β = -1/2` in
  `ErrataExamples.lean`; see `jacobi_normSq_zero_beta` for the unconditional `n = 0` Beta
  expression).
-/

public section

noncomputable section

open Finset Polynomial
open scoped Matrix Nat

namespace Papers.arxiv_1907_04280

/-! ### 1. Dressed Derivation Matrix, `[J₁, M] = I`, and Dressed Operator -/

section DressedDerivation

/-- Dressed semi-infinite derivation matrix `M = S₁ D S₁⁻¹`. -/
def dressedDerivMatrix {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) : ℕ → ℕ → K :=
  Matrix.infMul (Matrix.infMul d.S₁ derivInfMatrix) (Matrix.infLowerInv d.S₁)

theorem dressedDerivMatrix_def {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) :
    dressedDerivMatrix d =
      Matrix.infMul (Matrix.infMul d.S₁ derivInfMatrix) (Matrix.infLowerInv d.S₁) := by
  rfl

/-- The dressed derivation matrix `M = S₁ D S₁⁻¹` is strictly lower triangular with subdiagonal
entries `M (n + 1) n = (n : K) + 1`. -/
theorem dressedDerivMatrix_strictLower {K : Type*} [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) :
    (∀ i j : ℕ, i ≤ j → dressedDerivMatrix d i j = 0) ∧
    (∀ n : ℕ, dressedDerivMatrix d (n + 1) n = (n : K) + 1) := by
  have hSD_zero : ∀ i m : ℕ, i ≤ m → Matrix.infMul d.S₁ derivInfMatrix i m = 0 := by
    intro i m him
    rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [derivInfMatrix_apply_ne (by omega), mul_zero]
  have hSD_sub : ∀ n : ℕ, Matrix.infMul d.S₁ derivInfMatrix (n + 1) n = (n : K) + 1 := by
    intro n
    rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1,
      sum_eq_single_of_mem (n + 1) (mem_range.mpr (by omega))
        (fun k hk hkne ↦ by rw [derivInfMatrix_apply_ne (by omega), mul_zero]),
      d.hS₁.2 (n + 1), one_mul, derivInfMatrix_apply_succ, Nat.cast_add, Nat.cast_one]
  refine ⟨fun i j hij ↦ ?_, fun n ↦ ?_⟩
  · rw [dressedDerivMatrix_def, Matrix.infMul_eq_sum_range_of_row_bound (M := i)
      (fun m hm ↦ hSD_zero i m hm)]
    refine sum_eq_zero fun m hm ↦ ?_
    rw [mem_range] at hm
    rw [Matrix.infLowerInv_of_lt d.S₁ (by omega), mul_zero]
  · rw [dressedDerivMatrix_def, Matrix.infMul_eq_sum_range_of_row_bound (M := n + 1)
      (fun m hm ↦ hSD_zero (n + 1) m hm),
      sum_eq_single_of_mem n (mem_range.mpr (by omega))
        (fun m hm hmne ↦ by
          rw [mem_range] at hm
          rw [Matrix.infLowerInv_of_lt d.S₁ (by omega), mul_zero]),
      hSD_sub n, Matrix.infLowerInv_diag, d.hS₁.2 n, inv_one, mul_one]

theorem dressedDerivMatrix_isInfLowerTriangular {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    Matrix.IsInfLowerTriangular (dressedDerivMatrix d) :=
  fun i j hij ↦ (dressedDerivMatrix_strictLower d).1 i j (le_of_lt hij)

/-- Canonical commutation relation `[Λ, D] = I` between the shift and derivation matrices. -/
theorem infShift_comm_derivInfMatrix {K : Type*} [Ring K] :
    Matrix.infMul (Matrix.infShift : ℕ → ℕ → K) derivInfMatrix -
      Matrix.infMul derivInfMatrix Matrix.infShift = Matrix.infOne := by
  ext i j
  change Matrix.infMul (Matrix.infShift : ℕ → ℕ → K) derivInfMatrix i j -
      Matrix.infMul derivInfMatrix Matrix.infShift i j = Matrix.infOne i j
  rw [Matrix.infShift_infMul, derivInfMatrix_infMul_apply]
  cases i with
  | zero =>
    simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, sub_zero, zero_add]
    by_cases hj : j = 0
    · subst hj; rw [derivInfMatrix_apply_succ, Nat.cast_one, Matrix.infOne_apply_eq]
    · rw [derivInfMatrix_apply_ne (by omega), Matrix.infOne_apply_ne (Ne.symm hj)]
  | succ k =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Matrix.infShift_apply]
    by_cases hkj : k + 1 = j
    · subst hkj
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, derivInfMatrix_apply_succ,
        Matrix.infOne_apply_eq]
      push_cast; abel
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), mul_zero,
        derivInfMatrix_apply_ne (by omega), sub_zero, Matrix.infOne_apply_ne hkj]

private lemma infShift_isInfRowBounded {K : Type*} [Ring K] :
    Matrix.IsInfRowBounded (Matrix.infShift : ℕ → ℕ → K) := by
  rw [← Matrix.infShiftPow_one (R := K)]
  exact Matrix.infShiftPow_isInfRowBounded 1

private lemma infMul_add_of_row_bound {K : Type*} [Ring K] {A B C : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) :
    Matrix.infMul A (B + C) = Matrix.infMul A B + Matrix.infMul A C := by
  ext i j
  obtain ⟨M, hM⟩ := hA i
  change Matrix.infMul A (fun r s ↦ B r s + C r s) i j =
    Matrix.infMul A B i j + Matrix.infMul A C i j
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM,
    Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM,
    Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ mul_add _ _ _

private lemma add_infMul_of_row_bound {K : Type*} [Ring K] {A B C : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) (hB : Matrix.IsInfRowBounded B) :
    Matrix.infMul (A + B) C = Matrix.infMul A C + Matrix.infMul B C := by
  ext i j
  obtain ⟨M₁, hM₁⟩ := hA i
  obtain ⟨M₂, hM₂⟩ := hB i
  have hAB : ∀ k, max M₁ M₂ ≤ k → (fun r s ↦ A r s + B r s) i k = 0 := fun k hk ↦ by
    dsimp only
    rw [hM₁ k ((le_max_left _ _).trans hk), hM₂ k ((le_max_right _ _).trans hk), add_zero]
  change Matrix.infMul (fun r s ↦ A r s + B r s) C i j =
    Matrix.infMul A C i j + Matrix.infMul B C i j
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := max M₁ M₂) hAB,
    Matrix.infMul_eq_sum_range_of_row_bound (M := max M₁ M₂)
      (fun k hk ↦ hM₁ k ((le_max_left _ _).trans hk)),
    Matrix.infMul_eq_sum_range_of_row_bound (M := max M₁ M₂)
      (fun k hk ↦ hM₂ k ((le_max_right _ _).trans hk)), ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ add_mul _ _ _

private lemma infMul_sub_of_row_bound {K : Type*} [Ring K] {A B C : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) :
    Matrix.infMul A (B - C) = Matrix.infMul A B - Matrix.infMul A C := by
  ext i j
  obtain ⟨M, hM⟩ := hA i
  change Matrix.infMul A (fun r s ↦ B r s - C r s) i j =
    Matrix.infMul A B i j - Matrix.infMul A C i j
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM,
    Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM,
    Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ mul_sub _ _ _

private lemma sub_infMul_of_row_bound {K : Type*} [Ring K] {A B C : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) (hB : Matrix.IsInfRowBounded B) :
    Matrix.infMul (A - B) C = Matrix.infMul A C - Matrix.infMul B C := by
  ext i j
  obtain ⟨M₁, hM₁⟩ := hA i
  obtain ⟨M₂, hM₂⟩ := hB i
  have hAB : ∀ k, max M₁ M₂ ≤ k → (fun r s ↦ A r s - B r s) i k = 0 := fun k hk ↦ by
    dsimp only
    rw [hM₁ k ((le_max_left _ _).trans hk), hM₂ k ((le_max_right _ _).trans hk), sub_zero]
  change Matrix.infMul (fun r s ↦ A r s - B r s) C i j =
    Matrix.infMul A C i j - Matrix.infMul B C i j
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := max M₁ M₂) hAB,
    Matrix.infMul_eq_sum_range_of_row_bound (M := max M₁ M₂)
      (fun k hk ↦ hM₁ k ((le_max_left _ _).trans hk)),
    Matrix.infMul_eq_sum_range_of_row_bound (M := max M₁ M₂)
      (fun k hk ↦ hM₂ k ((le_max_right _ _).trans hk)), ← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ sub_mul _ _ _

private lemma infMul_smul_of_row_bound {A B : ℕ → ℕ → ℝ}
    (hA : Matrix.IsInfRowBounded A) (c : ℝ) :
    Matrix.infMul A (c • B) = c • Matrix.infMul A B := by
  ext i j
  obtain ⟨M, hM⟩ := hA i
  change Matrix.infMul A (fun r s ↦ c * B r s) i j = c * Matrix.infMul A B i j
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM,
    Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

private lemma smul_infMul_of_row_bound {A B : ℕ → ℕ → ℝ}
    (hA : Matrix.IsInfRowBounded A) (c : ℝ) :
    Matrix.infMul (c • A) B = c • Matrix.infMul A B := by
  ext i j
  obtain ⟨M, hM⟩ := hA i
  have hcA : ∀ k, M ≤ k → (fun r s ↦ c * A r s) i k = 0 := fun k hk ↦ by
    dsimp only; rw [hM k hk, mul_zero]
  change Matrix.infMul (fun r s ↦ c * A r s) B i j = c * Matrix.infMul A B i j
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := M) hcA,
    Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

private lemma isInfRowBounded_add {K : Type*} [Ring K] {A B : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) (hB : Matrix.IsInfRowBounded B) :
    Matrix.IsInfRowBounded (A + B) := fun i ↦ by
  obtain ⟨M₁, hM₁⟩ := hA i
  obtain ⟨M₂, hM₂⟩ := hB i
  exact ⟨max M₁ M₂, fun k hk ↦ by
    change A i k + B i k = 0
    rw [hM₁ k ((le_max_left _ _).trans hk), hM₂ k ((le_max_right _ _).trans hk), add_zero]⟩

private lemma isInfRowBounded_smul {A : ℕ → ℕ → ℝ} (hA : Matrix.IsInfRowBounded A) (c : ℝ) :
    Matrix.IsInfRowBounded (c • A) := fun i ↦ by
  obtain ⟨M, hM⟩ := hA i
  exact ⟨M, fun k hk ↦ by change c * A i k = 0; rw [hM k hk, mul_zero]⟩

private lemma unitLower_conj_infMul {K : Type*} [Field K] {S : ℕ → ℕ → K}
    (hS : Matrix.IsInfUnitLowerTriangular S) {A B : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) (hB : Matrix.IsInfRowBounded B) :
    Matrix.infMul (Matrix.infMul (Matrix.infMul S A) (Matrix.infLowerInv S))
        (Matrix.infMul (Matrix.infMul S B) (Matrix.infLowerInv S)) =
      Matrix.infMul (Matrix.infMul S (Matrix.infMul A B)) (Matrix.infLowerInv S) := by
  have hS_row : Matrix.IsInfRowBounded S := hS.1.isInfRowBounded
  have hSinv_row : Matrix.IsInfRowBounded (Matrix.infLowerInv S) :=
    hS.infLowerInv.1.isInfRowBounded
  have hInv : Matrix.infMul (Matrix.infLowerInv S) S = Matrix.infOne :=
    Matrix.infLowerInv_infMul hS.1 (fun k ↦ by rw [hS.2 k]; exact one_ne_zero)
  rw [Matrix.infMul_assoc_of_row_bounded (hS_row.infMul hA) hSinv_row,
    ← Matrix.infMul_assoc_of_row_bounded hSinv_row (hS_row.infMul hB),
    ← Matrix.infMul_assoc_of_row_bounded hSinv_row hS_row, hInv, Matrix.infOne_infMul,
    ← Matrix.infMul_assoc_of_row_bounded (hS_row.infMul hA) hB,
    Matrix.infMul_assoc_of_row_bounded hS_row hA]

private lemma unitLower_conj_add {K : Type*} [Field K] {S : ℕ → ℕ → K}
    (hS : Matrix.IsInfUnitLowerTriangular S) {A B : ℕ → ℕ → K}
    (hA : Matrix.IsInfRowBounded A) (hB : Matrix.IsInfRowBounded B) :
    Matrix.infMul (Matrix.infMul S (A + B)) (Matrix.infLowerInv S) =
      Matrix.infMul (Matrix.infMul S A) (Matrix.infLowerInv S) +
        Matrix.infMul (Matrix.infMul S B) (Matrix.infLowerInv S) := by
  have hS_row : Matrix.IsInfRowBounded S := hS.1.isInfRowBounded
  rw [infMul_add_of_row_bound hS_row,
    add_infMul_of_row_bound (hS_row.infMul hA) (hS_row.infMul hB)]

private lemma unitLower_conj_smul {S : ℕ → ℕ → ℝ} (hS : Matrix.IsInfUnitLowerTriangular S)
    {A : ℕ → ℕ → ℝ} (hA : Matrix.IsInfRowBounded A) (c : ℝ) :
    Matrix.infMul (Matrix.infMul S (c • A)) (Matrix.infLowerInv S) =
      c • Matrix.infMul (Matrix.infMul S A) (Matrix.infLowerInv S) := by
  have hS_row : Matrix.IsInfRowBounded S := hS.1.isInfRowBounded
  rw [infMul_smul_of_row_bound hS_row, smul_infMul_of_row_bound (hS_row.infMul hA)]

/-- Canonical commutation relation `[J₁, M] = I` between the first spectral matrix `J₁` and
the dressed derivation matrix `M = S₁ D S₁⁻¹`. -/
theorem spectralMatrix_comm_dressedDeriv {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    Matrix.infMul (spectralMatrix₁ d) (dressedDerivMatrix d) -
      Matrix.infMul (dressedDerivMatrix d) (spectralMatrix₁ d) = Matrix.infOne := by
  have hL : Matrix.IsInfRowBounded (Matrix.infShift : ℕ → ℕ → K) := infShift_isInfRowBounded
  have hD : Matrix.IsInfRowBounded (derivInfMatrix : ℕ → ℕ → K) :=
    derivInfMatrix_isInfLowerTriangular.isInfRowBounded
  have hS_row : Matrix.IsInfRowBounded d.S₁ := d.hS₁.1.isInfRowBounded
  rw [spectralMatrix₁_def, dressedDerivMatrix_def,
    unitLower_conj_infMul d.hS₁ hL hD, unitLower_conj_infMul d.hS₁ hD hL,
    ← sub_infMul_of_row_bound (hS_row.infMul (hL.infMul hD)) (hS_row.infMul (hD.infMul hL)),
    ← infMul_sub_of_row_bound hS_row, infShift_comm_derivInfMatrix, Matrix.infMul_infOne,
    Matrix.infMul_infLowerInv d.hS₁.1 (fun k ↦ by rw [d.hS₁.2 k]; exact one_ne_zero)]

private lemma polyShiftOp_p₂_eq (w : PearsonWeightData) :
    polyShiftOp w.p₂ =
      w.a • Matrix.infMul (Matrix.infShift : ℕ → ℕ → ℝ) Matrix.infShift +
        w.b • (Matrix.infShift : ℕ → ℕ → ℝ) +
        w.c • (Matrix.infOne : ℕ → ℕ → ℝ) := by
  ext i j
  change polyShiftOp w.p₂ i j =
    w.a * Matrix.infMul (Matrix.infShift : ℕ → ℕ → ℝ) Matrix.infShift i j +
      w.b * Matrix.infShift i j + w.c * Matrix.infOne i j
  rw [polyShiftOp_apply, Matrix.infShift_infMul, Matrix.infShift_apply, Matrix.infShift_apply]
  have h0 : w.p₂.coeff 0 = w.c := by rw [w.p₂_def]; simp
  have h1 : w.p₂.coeff 1 = w.b := by rw [w.p₂_def]; simp
  have h2 : w.p₂.coeff 2 = w.a := by rw [w.p₂_def]; simp
  have hdeg := p₂_natDegree_le w
  by_cases hij : i ≤ j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [Nat.sub_self, h0, Matrix.infOne_apply_eq, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
      ring
    · have hne : i ≠ j := ne_of_lt hlt
      rw [Matrix.infOne_apply_ne hne, mul_zero, add_zero]
      by_cases hj1 : i + 1 = j
      · subst hj1
        rw [Nat.add_sub_cancel_left, h1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (by omega)]
        ring
      · by_cases hj2 : i + 1 + 1 = j
        · subst hj2
          rw [show i + 1 + 1 - i = 2 by omega, h2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (by omega)]
          ring
        · have hlt2 : 2 < j - i := by omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt2),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          ring
  · have hne : i ≠ j := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), Matrix.infOne_apply_ne hne,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    ring

private lemma polyShiftOp_p₂_deriv_add_p₁_eq (w : PearsonWeightData) :
    polyShiftOp (w.p₂.derivative + w.p₁) =
      w.A • (Matrix.infShift : ℕ → ℕ → ℝ) + w.B • (Matrix.infOne : ℕ → ℕ → ℝ) := by
  ext i j
  change polyShiftOp (w.p₂.derivative + w.p₁) i j =
    w.A * Matrix.infShift i j + w.B * Matrix.infOne i j
  rw [polyShiftOp_apply, Matrix.infShift_apply, w.p₂_derivative_add_p₁]
  have h0 : (C w.A * X + C w.B).coeff 0 = w.B := by simp
  have h1 : (C w.A * X + C w.B).coeff 1 = w.A := by simp
  have hdeg : (C w.A * X + C w.B).natDegree ≤ 1 := by
    rw [← w.p₂_derivative_add_p₁]; exact p₂_deriv_add_p₁_natDegree_le w
  by_cases hij : i ≤ j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [Nat.sub_self, h0, Matrix.infOne_apply_eq, ite_eq_right_iff.mpr (by omega)]
      ring
    · have hne : i ≠ j := ne_of_lt hlt
      rw [Matrix.infOne_apply_ne hne, mul_zero, add_zero]
      by_cases hj1 : i + 1 = j
      · subst hj1
        rw [Nat.add_sub_cancel_left, h1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · have hlt1 : 1 < j - i := by omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt1),
          ite_eq_right_iff.mpr (by omega), mul_zero]
  · have hne : i ≠ j := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), Matrix.infOne_apply_ne hne,
      ite_eq_right_iff.mpr (by omega)]
    ring

/-- Conjugating the second-order differential operator matrix by `S₁` expresses it as a
polynomial in `M = dressedDerivMatrix d` and `J₁ = spectralMatrix₁ d`. -/
theorem classicalDiffOp_dressed_eq (w : PearsonWeightData)
    (d : GaussBorelData w.bilinearForm) :
    Matrix.infMul (Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w)) (Matrix.infLowerInv d.S₁) =
      Matrix.infMul (Matrix.infMul (dressedDerivMatrix d) (dressedDerivMatrix d))
        (w.a • Matrix.infMul (spectralMatrix₁ d) (spectralMatrix₁ d) +
          w.b • spectralMatrix₁ d + w.c • (Matrix.infOne : ℕ → ℕ → ℝ)) +
      Matrix.infMul (dressedDerivMatrix d)
        (w.A • spectralMatrix₁ d + w.B • (Matrix.infOne : ℕ → ℕ → ℝ)) := by
  have hD_row : Matrix.IsInfRowBounded (derivInfMatrix : ℕ → ℕ → ℝ) :=
    derivInfMatrix_isInfLowerTriangular.isInfRowBounded
  have hL_row : Matrix.IsInfRowBounded (Matrix.infShift : ℕ → ℕ → ℝ) := infShift_isInfRowBounded
  have hOne_row : Matrix.IsInfRowBounded (Matrix.infOne : ℕ → ℕ → ℝ) :=
    (Matrix.isInfDiag_isInfLowerTriangular _).isInfRowBounded
  have hP2_row : Matrix.IsInfRowBounded (polyShiftOp w.p₂) := polyShiftOp_isInfRowBounded w.p₂
  have hP1_row : Matrix.IsInfRowBounded (polyShiftOp (w.p₂.derivative + w.p₁)) :=
    polyShiftOp_isInfRowBounded _
  have hC_split : classicalDiffOpInfMatrix w =
      Matrix.infMul (Matrix.infMul (derivInfMatrix : ℕ → ℕ → ℝ) derivInfMatrix)
        (polyShiftOp w.p₂) +
      Matrix.infMul (derivInfMatrix : ℕ → ℕ → ℝ) (polyShiftOp (w.p₂.derivative + w.p₁)) := by
    ext i j; rw [classicalDiffOpInfMatrix_def]; rfl
  have hconj_one : Matrix.infMul (Matrix.infMul d.S₁ (Matrix.infOne : ℕ → ℕ → ℝ))
      (Matrix.infLowerInv d.S₁) = Matrix.infOne := by
    rw [Matrix.infMul_infOne, Matrix.infMul_infLowerInv d.hS₁.1
      (fun k ↦ by rw [d.hS₁.2 k]; exact one_ne_zero)]
  have hconj_p₂ :
      Matrix.infMul (Matrix.infMul d.S₁ (polyShiftOp w.p₂)) (Matrix.infLowerInv d.S₁) =
      w.a • Matrix.infMul (spectralMatrix₁ d) (spectralMatrix₁ d) +
        w.b • spectralMatrix₁ d + w.c • (Matrix.infOne : ℕ → ℕ → ℝ) := by
    rw [polyShiftOp_p₂_eq w,
      unitLower_conj_add d.hS₁
        (isInfRowBounded_add (isInfRowBounded_smul (hL_row.infMul hL_row) w.a)
          (isInfRowBounded_smul hL_row w.b))
        (isInfRowBounded_smul hOne_row w.c),
      unitLower_conj_add d.hS₁ (isInfRowBounded_smul (hL_row.infMul hL_row) w.a)
        (isInfRowBounded_smul hL_row w.b),
      unitLower_conj_smul d.hS₁ (hL_row.infMul hL_row) w.a,
      unitLower_conj_smul d.hS₁ hL_row w.b,
      unitLower_conj_smul d.hS₁ hOne_row w.c,
      ← unitLower_conj_infMul d.hS₁ hL_row hL_row, ← spectralMatrix₁_def, hconj_one]
  have hconj_p₁ : Matrix.infMul (Matrix.infMul d.S₁ (polyShiftOp (w.p₂.derivative + w.p₁)))
      (Matrix.infLowerInv d.S₁) =
      w.A • spectralMatrix₁ d + w.B • (Matrix.infOne : ℕ → ℕ → ℝ) := by
    rw [polyShiftOp_p₂_deriv_add_p₁_eq w,
      unitLower_conj_add d.hS₁ (isInfRowBounded_smul hL_row w.A)
        (isInfRowBounded_smul hOne_row w.B),
      unitLower_conj_smul d.hS₁ hL_row w.A,
      unitLower_conj_smul d.hS₁ hOne_row w.B,
      ← spectralMatrix₁_def, hconj_one]
  rw [hC_split, unitLower_conj_add d.hS₁ ((hD_row.infMul hD_row).infMul hP2_row)
      (hD_row.infMul hP1_row),
    ← unitLower_conj_infMul d.hS₁ (hD_row.infMul hD_row) hP2_row,
    ← unitLower_conj_infMul d.hS₁ hD_row hD_row, ← dressedDerivMatrix_def, hconj_p₂,
    ← unitLower_conj_infMul d.hS₁ hD_row hP1_row, ← dressedDerivMatrix_def, hconj_p₁]

end DressedDerivation

/-! ### 2. Diagonalization of `classicalDiffOp` & Eigenfunctions (`paper.tex:1299, 1302-1317`) -/

section ClassicalDiagonalization

/-- Diagonalization of the classical second-order differential operator matrix by `S₁`:
`S₁ (D² p₂(Λ) + D (p₂' + p₁)(Λ)) S₁⁻¹ = diag(n (A_γ + (n - 1) a))`. -/
theorem classicalDiffOp_diagonalization (w : PearsonWeightData)
    (d : GaussBorelData w.bilinearForm) :
    Matrix.infMul (Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w)) (Matrix.infLowerInv d.S₁) =
      Matrix.infDiag (fun n ↦ (n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a)) := by
  let C : ℕ → ℕ → ℝ := classicalDiffOpInfMatrix w
  let N : ℕ → ℕ → ℝ := Matrix.infMul (Matrix.infMul d.S₁ C) (Matrix.infLowerInv d.S₁)
  let S₁T : ℕ → ℕ → ℝ := (d.S₁ : Matrix ℕ ℕ ℝ)ᵀ
  let CT : ℕ → ℕ → ℝ := fun i j ↦ C j i
  let G : ℕ → ℕ → ℝ := gramMatrix w.bilinearForm
  let H : ℕ → ℕ → ℝ := Matrix.infDiag d.H
  have hN_lower : Matrix.IsInfLowerTriangular N :=
    (d.hS₁.1.infMul (classicalDiffOpInfMatrix_isInfLowerTriangular w)).infMul
      (Matrix.infLowerInv_isInfLowerTriangular d.S₁)
  have hN_diag : ∀ n : ℕ, N n n = (n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a) := fun n ↦ by
    change Matrix.infMul (Matrix.infMul d.S₁ C) (Matrix.infLowerInv d.S₁) n n = _
    rw [Matrix.IsInfLowerTriangular.infMul_diag (d.hS₁.1.infMul
        (classicalDiffOpInfMatrix_isInfLowerTriangular w))
        (Matrix.infLowerInv_isInfLowerTriangular d.S₁) n,
      Matrix.IsInfLowerTriangular.infMul_diag d.hS₁.1
        (classicalDiffOpInfMatrix_isInfLowerTriangular w) n,
      Matrix.infLowerInv_diag, d.hS₁.2 n, inv_one, one_mul, mul_one,
      classicalDiffOpInfMatrix_diag w n]
  have hS_row : Matrix.IsInfRowBounded d.S₁ := d.hS₁.1.isInfRowBounded
  have hC_row : Matrix.IsInfRowBounded C := classicalDiffOpInfMatrix_isInfRowBounded w
  have hLinv_row : Matrix.IsInfRowBounded (Matrix.infLowerInv d.S₁) :=
    (Matrix.infLowerInv_isInfLowerTriangular d.S₁).isInfRowBounded
  have hS₁T_unit : Matrix.IsInfUnitUpperTriangular S₁T :=
    ⟨fun i j hij ↦ d.hS₁.1 j i hij, d.hS₁.2⟩
  have hS₁T_col : Matrix.IsInfColBounded S₁T := hS₁T_unit.1.isInfColBounded
  have hUinv_col : Matrix.IsInfColBounded (Matrix.infUpperInv S₁T) :=
    (Matrix.infUpperInv_isInfUpperTriangular S₁T).isInfColBounded
  have hCT_upper : Matrix.IsInfUpperTriangular CT :=
    fun i j hij ↦ classicalDiffOpInfMatrix_isInfLowerTriangular w j i hij
  have hCT_col : Matrix.IsInfColBounded CT := hCT_upper.isInfColBounded
  have hG : G = Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₁) H)
      (Matrix.infUpperInv S₁T) := by
    have hfac := d.hfac
    rw [d.S₂_eq_S₁_of_symm w.bilinearForm_symm] at hfac
    exact hfac
  have hconj := congrArg (fun M ↦ Matrix.infMul (Matrix.infMul d.S₁ M) S₁T)
    (classicalDiffOp_gram_symmetry w)
  have hlhs : Matrix.infMul (Matrix.infMul d.S₁ (Matrix.infMul C G)) S₁T =
      Matrix.infMul N H := by
    have hGS : Matrix.infMul G S₁T = Matrix.infMul (Matrix.infLowerInv d.S₁) H := by
      rw [hG, Matrix.infMul_assoc_of_col_bounded _ hUinv_col hS₁T_col,
        Matrix.infUpperInv_infMul hS₁T_unit.1 (fun k ↦ by rw [hS₁T_unit.2 k]; exact one_ne_zero),
        Matrix.infMul_infOne]
    rw [Matrix.infMul_assoc_of_row_col_bounded hS_row _ hS₁T_col,
      Matrix.infMul_assoc_of_row_col_bounded hC_row G hS₁T_col, hGS,
      ← Matrix.infMul_assoc_of_row_bounded hS_row hC_row,
      ← Matrix.infMul_assoc_of_row_bounded (hS_row.infMul hC_row) hLinv_row]
  have hrhs : Matrix.infMul (Matrix.infMul d.S₁ (Matrix.infMul G CT)) S₁T =
      Matrix.infMul H (fun i j ↦ N j i) := by
    have hSG : Matrix.infMul d.S₁ G = Matrix.infMul H (Matrix.infUpperInv S₁T) := by
      rw [hG, ← Matrix.infMul_assoc_of_row_col_bounded hS_row _ hUinv_col,
        ← Matrix.infMul_assoc_of_row_bounded hS_row hLinv_row,
        Matrix.infMul_infLowerInv d.hS₁.1 (fun k ↦ by rw [d.hS₁.2 k]; exact one_ne_zero),
        Matrix.infOne_infMul]
    have htr1 : Matrix.infMul (Matrix.infUpperInv S₁T) CT =
        fun i j ↦ Matrix.infMul C (Matrix.infLowerInv d.S₁) j i := by
      ext i j
      have hinvT : (Matrix.infUpperInv S₁T : ℕ → ℕ → ℝ) =
          fun a b ↦ Matrix.infLowerInv d.S₁ b a := by
        ext a b
        exact (congrFun (congrFun (infLowerInv_transpose_eq_infUpperInv d.hS₁) a) b).symm
      rw [hinvT]
      obtain ⟨M, hM⟩ := hC_row j
      rw [Matrix.infMul_eq_sum_range_of_col_bound (M := M) (fun k hk ↦ hM k hk),
        Matrix.infMul_eq_sum_range_of_row_bound (M := M) (fun k hk ↦ hM k hk)]
      exact sum_congr rfl fun k _ ↦ mul_comm _ _
    have htr2 : Matrix.infMul (fun i j ↦ Matrix.infMul C (Matrix.infLowerInv d.S₁) j i) S₁T =
        fun i j ↦ N j i := by
      ext i j
      obtain ⟨M, hM⟩ := hS_row j
      change Matrix.infMul (fun i j ↦ Matrix.infMul C (Matrix.infLowerInv d.S₁) j i) S₁T i j =
        Matrix.infMul (Matrix.infMul d.S₁ C) (Matrix.infLowerInv d.S₁) j i
      rw [Matrix.infMul_assoc_of_row_bounded hS_row hC_row,
        Matrix.infMul_eq_sum_range_of_col_bound (M := M) (fun k hk ↦ hM k hk),
        Matrix.infMul_eq_sum_range_of_row_bound (M := M) (fun k hk ↦ hM k hk)]
      exact sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [← Matrix.infMul_assoc_of_row_col_bounded hS_row G hCT_col, hSG,
      Matrix.infMul_assoc_of_col_bounded H hUinv_col hCT_col,
      Matrix.infMul_assoc_of_col_bounded H (hUinv_col.infMul hCT_col) hS₁T_col,
      htr1, htr2]
  have hNH : Matrix.infMul N H = Matrix.infMul H (fun i j ↦ N j i) := by
    rw [← hlhs, ← hrhs]; exact hconj
  ext i j
  change N i j = Matrix.infDiag (fun n ↦ (n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a)) i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hN_lower i j hij, Matrix.infDiag_apply_ne _ (ne_of_lt hij)]
  · rw [hN_diag i, Matrix.infDiag_apply_eq]
  · have hji := congrFun (congrFun hNH j) i
    rw [Matrix.infMul_infDiag, Matrix.infDiag_infMul, hN_lower j i hij, zero_mul] at hji
    have hNij : N i j = 0 := (mul_eq_zero.mp hji.symm).resolve_left (d.hH j)
    rw [hNij, Matrix.infDiag_apply_ne _ (ne_of_gt hij)]

/-- Symmetry of the dressed classical differential operator matrix
`S₁ (D² p₂(Λ) + D (p₂' + p₁)(Λ)) S₁⁻¹`. -/
theorem classicalDiffOp_dressed_symm (w : PearsonWeightData)
    (d : GaussBorelData w.bilinearForm) :
    (Matrix.infMul (Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w))
      (Matrix.infLowerInv d.S₁) : Matrix ℕ ℕ ℝ)ᵀ =
      Matrix.infMul (Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w))
        (Matrix.infLowerInv d.S₁) := by
  rw [classicalDiffOp_diagonalization w d]
  ext i j
  change Matrix.infDiag (fun n ↦ (n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a)) j i =
    Matrix.infDiag (fun n ↦ (n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a)) i j
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.infDiag_apply_ne _ hij, Matrix.infDiag_apply_ne _ (Ne.symm hij)]

/-- Symmetry of the polynomial-dressed differential operator
`M² (a J₁² + b J₁ + c I) + M (A_γ J₁ + B_γ I)`. -/
theorem classicalDiffOp_dressed_op_symm (w : PearsonWeightData)
    (d : GaussBorelData w.bilinearForm) :
    (Matrix.infMul (Matrix.infMul (dressedDerivMatrix d) (dressedDerivMatrix d))
        (w.a • Matrix.infMul (spectralMatrix₁ d) (spectralMatrix₁ d) +
          w.b • spectralMatrix₁ d + w.c • (Matrix.infOne : ℕ → ℕ → ℝ)) +
      Matrix.infMul (dressedDerivMatrix d)
        (w.A • spectralMatrix₁ d + w.B • (Matrix.infOne : ℕ → ℕ → ℝ)) : Matrix ℕ ℕ ℝ)ᵀ =
    Matrix.infMul (Matrix.infMul (dressedDerivMatrix d) (dressedDerivMatrix d))
        (w.a • Matrix.infMul (spectralMatrix₁ d) (spectralMatrix₁ d) +
          w.b • spectralMatrix₁ d + w.c • (Matrix.infOne : ℕ → ℕ → ℝ)) +
      Matrix.infMul (dressedDerivMatrix d)
        (w.A • spectralMatrix₁ d + w.B • (Matrix.infOne : ℕ → ℕ → ℝ)) := by
  rw [← classicalDiffOp_dressed_eq w d]
  exact classicalDiffOp_dressed_symm w d

/-- Intertwining relation `S₁ (D² p₂(Λ) + D (p₂' + p₁)(Λ)) = diag(n (A_γ + (n - 1) a)) S₁`. -/
theorem infMul_S₁_classicalDiffOpInfMatrix (w : PearsonWeightData)
    (d : GaussBorelData w.bilinearForm) :
    Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w) =
      Matrix.infMul (Matrix.infDiag (fun n ↦ (n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a))) d.S₁ := by
  have hS_row : Matrix.IsInfRowBounded d.S₁ := d.hS₁.1.isInfRowBounded
  have hC_row : Matrix.IsInfRowBounded (classicalDiffOpInfMatrix w) :=
    classicalDiffOpInfMatrix_isInfRowBounded w
  have hSinv_row : Matrix.IsInfRowBounded (Matrix.infLowerInv d.S₁) :=
    (Matrix.infLowerInv_isInfLowerTriangular d.S₁).isInfRowBounded
  calc Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w)
      = Matrix.infMul (Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w)) Matrix.infOne :=
          (Matrix.infMul_infOne _).symm
    _ = Matrix.infMul (Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w))
          (Matrix.infMul (Matrix.infLowerInv d.S₁) d.S₁) := by
          rw [Matrix.infLowerInv_infMul d.hS₁.1 (fun k ↦ by rw [d.hS₁.2 k]; exact one_ne_zero)]
    _ = Matrix.infMul (Matrix.infMul (Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w))
          (Matrix.infLowerInv d.S₁)) d.S₁ :=
          (Matrix.infMul_assoc_of_row_bounded (hS_row.infMul hC_row) hSinv_row d.S₁).symm
    _ = Matrix.infMul (Matrix.infDiag (fun n ↦ (n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a))) d.S₁ := by
          rw [classicalDiffOp_diagonalization w d]

/-- Eigenfunction equation `L_γ P_{1,n} = n (A_γ + (n - 1) a) P_{1,n}` for classical
orthogonal polynomials. -/
theorem classicalDiffOp_eigenfunction (w : PearsonWeightData)
    (d : GaussBorelData w.bilinearForm) (n : ℕ) :
    classicalDiffOp w (poly₁ d n) = ((n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a)) • poly₁ d n := by
  have hinter : ∀ m : ℕ,
      Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w) n m =
        ((n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a)) * d.S₁ n m := fun m ↦ by
    rw [infMul_S₁_classicalDiffOpInfMatrix w d, Matrix.infDiag_infMul]
  calc classicalDiffOp w (poly₁ d n)
      = ∑ k ∈ range (n + 1), d.S₁ n k • classicalDiffOp w (X ^ k) := by
          rw [poly₁_def, map_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [← smul_eq_C_mul, map_smul]
    _ = ∑ k ∈ range (n + 1), ∑ m ∈ range (n + 1),
          C (d.S₁ n k * classicalDiffOpInfMatrix w k m) * X ^ m := by
          refine sum_congr rfl fun k hk ↦ ?_
          rw [mem_range] at hk
          rw [classicalDiffOp_eval_X_pow w k, smul_sum,
            ← sum_subset (range_mono (by omega : k + 1 ≤ n + 1))]
          · refine sum_congr rfl fun m _ ↦ ?_
            rw [← smul_eq_C_mul, ← smul_eq_C_mul, smul_smul]
          · intro m hm hknot
            rw [mem_range] at hm hknot
            rw [classicalDiffOpInfMatrix_isInfLowerTriangular w k m (by omega), mul_zero,
              map_zero, zero_mul]
    _ = ∑ m ∈ range (n + 1), C (Matrix.infMul d.S₁ (classicalDiffOpInfMatrix w) n m) * X ^ m := by
          rw [sum_comm]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [Matrix.infMul_eq_sum_of_lower d.hS₁.1, map_sum, sum_mul]
    _ = ((n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a)) • poly₁ d n := by
          rw [poly₁_def, smul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [hinter m, ← smul_eq_C_mul, ← smul_eq_C_mul, smul_smul]

end ClassicalDiagonalization

/-! ### 3. Subdiagonal Formula `(S_γ)_{n+1, n}` (`paper.tex:1275`) -/

section SubdiagonalFormula

private lemma classicalDiffOpInfMatrix_subdiag (w : PearsonWeightData) (n : ℕ) :
    classicalDiffOpInfMatrix w (n + 1) n = ((n : ℝ) + 1) * (w.B + (n : ℝ) * w.b) := by
  rw [classicalDiffOpInfMatrix_def]
  dsimp only
  rw [derivInfMatrix_sq_infMul_apply, derivInfMul_polyShiftOp_apply, polyShiftOp_apply]
  have hp2 : w.p₂.coeff 1 = w.b := by rw [w.p₂_def]; simp
  have hp1 : (w.p₂.derivative + w.p₁).coeff 0 = w.B := by rw [w.p₂_derivative_add_p₁]; simp
  have ht2 : (if 1 ≤ n + 1 ∧ n + 1 - 1 ≤ n then
      ((n + 1 : ℕ) : ℝ) * (w.p₂.derivative + w.p₁).coeff (n - (n + 1 - 1)) else 0) =
      ((n : ℝ) + 1) * w.B := by
    rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel, Nat.sub_self, hp1, Nat.cast_add,
      Nat.cast_one]
  rw [ht2]
  cases n with
  | zero => simp
  | succ m =>
    have hm2 : 2 ≤ m + 1 + 1 := by omega
    have hm1 : m + 1 + 1 - 2 ≤ m + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h),
      show m + 1 - (m + 1 + 1 - 2) = 1 by omega, hp2, show m + 1 + 1 - 1 = m + 1 by omega]
    push_cast; ring

/-- Subdiagonal entry formula `(S_γ)_{n+1, n} = (n + 1)(B_γ + n b) / (A_γ + 2 n a)` for
classical orthogonal polynomials. -/
theorem classical_S₁_subdiag (w : PearsonWeightData) (d : GaussBorelData w.bilinearForm)
    (n : ℕ) (hden : w.A + 2 * (n : ℝ) * w.a ≠ 0) :
    d.S₁ (n + 1) n =
      ((n : ℝ) + 1) * (w.B + (n : ℝ) * w.b) / (w.A + 2 * (n : ℝ) * w.a) := by
  have hinter := congrFun (congrFun (infMul_S₁_classicalDiffOpInfMatrix w d) (n + 1)) n
  rw [Matrix.infDiag_infMul, Matrix.infMul_eq_sum_of_lower d.hS₁.1] at hinter
  have hsum : ∑ k ∈ range (n + 1 + 1), d.S₁ (n + 1) k * classicalDiffOpInfMatrix w k n =
      d.S₁ (n + 1) n * classicalDiffOpInfMatrix w n n +
        d.S₁ (n + 1) (n + 1) * classicalDiffOpInfMatrix w (n + 1) n := by
    rw [sum_range_succ, sum_range_succ, sum_eq_zero (fun k hk ↦ ?_), zero_add]
    rw [mem_range] at hk
    rw [classicalDiffOpInfMatrix_isInfLowerTriangular w k n (by omega), mul_zero]
  rw [hsum, d.hS₁.2 (n + 1), one_mul, classicalDiffOpInfMatrix_diag w n,
    classicalDiffOpInfMatrix_subdiag w n] at hinter
  have hmul : (w.A + 2 * (n : ℝ) * w.a) * d.S₁ (n + 1) n =
      ((n : ℝ) + 1) * (w.B + (n : ℝ) * w.b) := by
    push_cast at hinter
    linear_combination -hinter
  exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact hmul)

end SubdiagonalFormula

/-! ### 4. Explicit Hermite, Laguerre, and Jacobi Formulas (`paper.tex:1320-1344`) -/

section ClassicalFamilies

private lemma classical_normSq_step_of_eq {w w' : PearsonWeightData}
    (hA' : w.A + 2 * w.a ≠ 0) (hw : w.shift hA' = w')
    (hw' : IsQuasiDefinite w'.bilinearForm)
    (d : GaussBorelData w.bilinearForm) {n : ℕ}
    (hAn : w.A + (n : ℝ) * w.a ≠ 0) :
    ∃ d' : GaussBorelData w'.bilinearForm,
      d.H (n + 1) = -(((n : ℝ) + 1) / (w.A + (n : ℝ) * w.a)) * d'.H n := by
  subst hw
  exact ⟨canonicalGaussBorel _ hw', classical_normSq_step w hA' d _ n hAn⟩

/-- Subdiagonal coefficient `S_{n+1, n} = 0` for monic Hermite polynomials. -/
theorem hermite_S₁_subdiag (d : GaussBorelData hermitePearsonWeight.bilinearForm) (n : ℕ) :
    d.S₁ (n + 1) n = 0 := by
  have hden : hermitePearsonWeight.A + 2 * (n : ℝ) * hermitePearsonWeight.a ≠ 0 := by simp
  rw [classical_S₁_subdiag hermitePearsonWeight d n hden]
  simp

/-- Squared norms `H_n = √π · n! / 2^n` for monic Hermite polynomials. -/
theorem hermite_normSq (d : GaussBorelData hermitePearsonWeight.bilinearForm) (n : ℕ) :
    d.H n = Real.sqrt Real.pi * (n ! : ℝ) / (2 : ℝ) ^ n := by
  induction n generalizing d with
  | zero =>
    rw [gaussBorel_H_zero_eq d, gramMatrix_apply, pow_zero, hermitePearsonWeight_H_zero]
    simp
  | succ m ih =>
    have hA' : hermitePearsonWeight.A + 2 * hermitePearsonWeight.a ≠ 0 := by simp
    have hAm : hermitePearsonWeight.A + (m : ℝ) * hermitePearsonWeight.a ≠ 0 := by simp
    obtain ⟨d', hd'⟩ := classical_normSq_step_of_eq hA' (hermitePearsonWeight_shift hA')
      hermitePearsonWeight_isQuasiDefinite d hAm
    rw [hd', ih d', hermitePearsonWeight_A, hermitePearsonWeight_a, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    ring

/-- Differential operator eigenvalues `N_n = -2n` for Hermite polynomials. -/
theorem hermite_eigenvalue (n : ℕ) :
    classicalDiffOpInfMatrix hermitePearsonWeight n n = -2 * (n : ℝ) := by
  rw [classicalDiffOpInfMatrix_diag, hermitePearsonWeight_A, hermitePearsonWeight_a]
  ring

/-- Eigenfunction equation for monic Hermite polynomials. -/
theorem hermite_eigenfunction (d : GaussBorelData hermitePearsonWeight.bilinearForm) (n : ℕ) :
    classicalDiffOp hermitePearsonWeight (poly₁ d n) = (-2 * (n : ℝ)) • poly₁ d n := by
  rw [classicalDiffOp_eigenfunction hermitePearsonWeight d n, hermitePearsonWeight_A,
    hermitePearsonWeight_a]
  ring_nf

/-- Subdiagonal coefficient `(S_α)_{n+1, n} = -(n + 1)(n + 1 + α)` for monic Laguerre
polynomials. -/
theorem laguerre_S₁_subdiag (α : ℝ) (hα : -1 < α)
    (d : GaussBorelData (laguerrePearsonWeight α hα).bilinearForm) (n : ℕ) :
    d.S₁ (n + 1) n = -(((n : ℝ) + 1) * ((n : ℝ) + 1 + α)) := by
  have hden : (laguerrePearsonWeight α hα).A +
      2 * (n : ℝ) * (laguerrePearsonWeight α hα).a ≠ 0 := by simp
  rw [classical_S₁_subdiag (laguerrePearsonWeight α hα) d n hden,
    laguerrePearsonWeight_A, laguerrePearsonWeight_B, laguerrePearsonWeight_a,
    laguerrePearsonWeight_b]
  ring

/-- Squared norms `(H_α)_n = n! Γ(α + n + 1)` for monic Laguerre polynomials. -/
theorem laguerre_normSq (α : ℝ) (hα : -1 < α)
    (d : GaussBorelData (laguerrePearsonWeight α hα).bilinearForm) (n : ℕ) :
    d.H n = (n ! : ℝ) * Real.Gamma (α + (n : ℝ) + 1) := by
  induction n generalizing α d with
  | zero =>
    rw [gaussBorel_H_zero_eq d, gramMatrix_apply, pow_zero, laguerrePearsonWeight_H_zero α hα]
    simp
  | succ m ih =>
    have hα1 : -1 < α + 1 := by linarith
    have hA' : (laguerrePearsonWeight α hα).A +
        2 * (laguerrePearsonWeight α hα).a ≠ 0 := by simp
    have hAm : (laguerrePearsonWeight α hα).A +
        (m : ℝ) * (laguerrePearsonWeight α hα).a ≠ 0 := by simp
    obtain ⟨d', hd'⟩ := classical_normSq_step_of_eq hA' (laguerrePearsonWeight_shift α hα hA')
      (laguerrePearsonWeight_isQuasiDefinite (α + 1) hα1) d hAm
    rw [hd', ih (α + 1) hα1 d', laguerrePearsonWeight_A, laguerrePearsonWeight_a,
      Nat.factorial_succ]
    push_cast
    rw [show α + 1 + (m : ℝ) + 1 = α + ((m : ℝ) + 1) + 1 by ring]
    ring

/-- Differential operator eigenvalues `(N_α)_n = -n` for Laguerre polynomials. -/
theorem laguerre_eigenvalue (α : ℝ) (hα : -1 < α) (n : ℕ) :
    classicalDiffOpInfMatrix (laguerrePearsonWeight α hα) n n = -(n : ℝ) := by
  rw [classicalDiffOpInfMatrix_diag, laguerrePearsonWeight_A, laguerrePearsonWeight_a]
  ring

/-- Eigenfunction equation for monic Laguerre polynomials. -/
theorem laguerre_eigenfunction (α : ℝ) (hα : -1 < α)
    (d : GaussBorelData (laguerrePearsonWeight α hα).bilinearForm) (n : ℕ) :
    classicalDiffOp (laguerrePearsonWeight α hα) (poly₁ d n) = (-(n : ℝ)) • poly₁ d n := by
  rw [classicalDiffOp_eigenfunction (laguerrePearsonWeight α hα) d n, laguerrePearsonWeight_A,
    laguerrePearsonWeight_a]
  ring_nf

/-- Subdiagonal coefficient `(S_{α,β})_{n+1, n} = (n + 1)(α - β) / (α + β + 2 + 2n)` for
monic Jacobi polynomials. -/
theorem jacobi_S₁_subdiag (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (d : GaussBorelData (jacobiPearsonWeight α β hα hβ).bilinearForm) (n : ℕ) :
    d.S₁ (n + 1) n = ((n : ℝ) + 1) * (α - β) / (α + β + 2 + 2 * (n : ℝ)) := by
  have hden : (jacobiPearsonWeight α β hα hβ).A +
      2 * (n : ℝ) * (jacobiPearsonWeight α β hα hβ).a ≠ 0 := by
    simp only [jacobiPearsonWeight_A, jacobiPearsonWeight_a]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [classical_S₁_subdiag (jacobiPearsonWeight α β hα hβ) d n hden,
    jacobiPearsonWeight_A, jacobiPearsonWeight_B, jacobiPearsonWeight_a,
    jacobiPearsonWeight_b,
    show -(α + β + 2) + 2 * (n : ℝ) * -1 = -(α + β + 2 + 2 * (n : ℝ)) by ring,
    show ((n : ℝ) + 1) * (-(α - β) + (n : ℝ) * 0) = -(((n : ℝ) + 1) * (α - β)) by ring,
    neg_div_neg_eq]

/-- Unconditional Beta-function formula for `(H_{α,β})_0` of monic Jacobi polynomials. -/
theorem jacobi_normSq_zero_beta (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (d : GaussBorelData (jacobiPearsonWeight α β hα hβ).bilinearForm) :
    d.H 0 = 2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) := by
  rw [gaussBorel_H_zero_eq d, gramMatrix_apply, pow_zero,
    jacobiPearsonWeight_H_zero_beta α β hα hβ]

/-- Squared norms `(H_{α,β})_n` for monic Jacobi polynomials in Gamma-function form. -/
theorem jacobi_normSq (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (d : GaussBorelData (jacobiPearsonWeight α β hα hβ).bilinearForm) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    d.H n =
      (n ! : ℝ) * (2 : ℝ) ^ (α + β + 2 * (n : ℝ) + 1) *
          (Real.Gamma (α + β + (n : ℝ) + 1) * Real.Gamma (α + (n : ℝ) + 1) *
            Real.Gamma (β + (n : ℝ) + 1)) /
        ((α + β + 2 * (n : ℝ) + 1) * (Real.Gamma (α + β + 2 * (n : ℝ) + 1)) ^ 2) := by
  induction n generalizing α β d with
  | zero =>
    have hsum : α + β + 1 ≠ 0 := hn.resolve_left (by simp)
    have hg : Real.Gamma (α + β + 1) ≠ 0 := by
      refine Real.Gamma_ne_zero fun k ↦ ?_
      cases k with
      | zero => simpa using hsum
      | succ k' =>
        have hk : -((k' + 1 : ℕ) : ℝ) ≤ -1 := by
          have : (1 : ℝ) ≤ (k' + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k'
          linarith
        linarith
    rw [gaussBorel_H_zero_eq d, gramMatrix_apply, pow_zero,
      jacobiPearsonWeight_H_zero α β hα hβ hsum]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, add_zero]
    field_simp [hsum, hg]
  | succ m ih =>
    have hα1 : -1 < α + 1 := by linarith
    have hβ1 : -1 < β + 1 := by linarith
    have hA' : (jacobiPearsonWeight α β hα hβ).A +
        2 * (jacobiPearsonWeight α β hα hβ).a ≠ 0 :=
      (jacobiPearsonWeight_A_add_mul_a_lt_zero α β hα hβ 2).ne
    have hAm : (jacobiPearsonWeight α β hα hβ).A +
        (m : ℝ) * (jacobiPearsonWeight α β hα hβ).a ≠ 0 :=
      (jacobiPearsonWeight_A_add_mul_a_lt_zero α β hα hβ m).ne
    obtain ⟨d', hd'⟩ := classical_normSq_step_of_eq hA' (jacobiPearsonWeight_shift α β hα hβ hA')
      (jacobiPearsonWeight_isQuasiDefinite (α + 1) (β + 1) hα1 hβ1) d hAm
    have hih := ih (α + 1) (β + 1) hα1 hβ1 d' (Or.inr (by linarith))
    have hm_pos : α + β + (m : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm3 : α + β + 2 * ((m : ℝ) + 1) + 1 ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hGm3 : Real.Gamma (α + β + 2 * ((m : ℝ) + 1) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hG_step : Real.Gamma (α + 1 + (β + 1) + (m : ℝ) + 1) =
        (α + β + (m : ℝ) + 2) * Real.Gamma (α + β + (m : ℝ) + 2) := by
      rw [show α + 1 + (β + 1) + (m : ℝ) + 1 = (α + β + (m : ℝ) + 2) + 1 by ring,
        Real.Gamma_add_one hm_pos]
    rw [hd', hih, jacobiPearsonWeight_A, jacobiPearsonWeight_a, Nat.factorial_succ, hG_step]
    push_cast
    rw [show -(α + β + 2) + (m : ℝ) * -1 = -(α + β + (m : ℝ) + 2) by ring,
      show α + 1 + (β + 1) + 2 * (m : ℝ) + 1 = α + β + 2 * ((m : ℝ) + 1) + 1 by ring,
      show α + 1 + (m : ℝ) + 1 = α + ((m : ℝ) + 1) + 1 by ring,
      show β + 1 + (m : ℝ) + 1 = β + ((m : ℝ) + 1) + 1 by ring,
      show α + β + ((m : ℝ) + 1) + 1 = α + β + (m : ℝ) + 2 by ring]
    field_simp [hm_pos, hm3, hGm3]

/-- Differential operator eigenvalues `(N_{α,β})_n = -n (α + β + 1 + n)` for Jacobi
polynomials. -/
theorem jacobi_eigenvalue (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    classicalDiffOpInfMatrix (jacobiPearsonWeight α β hα hβ) n n =
      -(n : ℝ) * (α + β + 1 + (n : ℝ)) := by
  rw [classicalDiffOpInfMatrix_diag, jacobiPearsonWeight_A, jacobiPearsonWeight_a]
  ring

/-- Eigenfunction equation for monic Jacobi polynomials. -/
theorem jacobi_eigenfunction (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (d : GaussBorelData (jacobiPearsonWeight α β hα hβ).bilinearForm) (n : ℕ) :
    classicalDiffOp (jacobiPearsonWeight α β hα hβ) (poly₁ d n) =
      (-(n : ℝ) * (α + β + 1 + (n : ℝ))) • poly₁ d n := by
  rw [classicalDiffOp_eigenfunction (jacobiPearsonWeight α β hα hβ) d n, jacobiPearsonWeight_A,
    jacobiPearsonWeight_a]
  ring_nf

end ClassicalFamilies

end Papers.arxiv_1907_04280
