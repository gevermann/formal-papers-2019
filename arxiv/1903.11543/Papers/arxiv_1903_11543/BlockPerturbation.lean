module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Heavner, Per-Gunnar Martinsson,
   "Efficient nuclear norm approximation via the randomized UTV algorithm", arXiv:1903.11543,
   https://arxiv.org/abs/1903.11543. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Block-Diagonal Perturbation Bounds, Relative Singular-Value Error, and Rectangular Benchmarks

This module formalizes the deterministic block-perturbation analysis, relative singular-value error
metric, and concrete spectral benchmarks for `arXiv:1903.11543v1` (*Efficient nuclear norm
approximation via the randomized UTV algorithm*, by Nathan Heavner and Per-Gunnar Martinsson) in
standard Lean axioms.

Given a block size `b : ℕ` and a middle factor `T : Matrix (Fin m) (Fin n) ℝ` from a two-sided
orthogonal factorization `A = U * T * Vᵀ`, we decompose `T = T_d + T_u` into its `b × b` main
block-diagonal component `blockDiagPart b T` and its off-block-diagonal remainder
`blockOffDiagPart b T`.

## Main declarations

- **Block decomposition & Frobenius geometry**: `blockDiagPart`, `blockDiagPartLinear`,
  `blockOffDiagPart`, `eq_blockDiagPart_add_blockOffDiagPart`,
  `blockDiagPart_apply_eq_ite_exists_block`, `blockDiagPart_eq_self_of_le`,
  `blockOffDiagPart_eq_zero_of_le`, `frobenius_inner_blockDiagPart_blockOffDiagPart`,
  `frobenius_norm_sq_eq_add_blockDiagPart_blockOffDiagPart`.
- **Block-upper-trapezoidal sparsity & recursive splitting**: `IsBlockUpperTrapezoidal`,
  `isBlockUpperTrapezoidal_of_isUpperTrapezoidal`, `isBlockUpperTrapezoidal_one_iff`,
  `IsBlockUpperTrapezoidal.blockOffDiagPart_apply_eq_zero_of_ge`,
  `IsBlockUpperTrapezoidal.isUpperTrapezoidal_blockOffDiagPart`,
  `IsBlockUpperTrapezoidal.mul_succ_div_le_of_blockOffDiagPart_ne_zero`,
  `IsBlockUpperTrapezoidal.card_blockOffDiagPart_ne_zero_le`,
  `IsBlockUpperTrapezoidal.card_blockOffDiagPart_ne_zero_le_sq`,
  `nuclearNorm_blockDiagPart_split`, `frobenius_norm_sq_blockOffDiagPart_split`.
- **Mirsky–Stewart singular-value, nuclear-norm, and Schatten-norm bounds**:
  `eq_orthogonal_mul_mul_transpose_iff`, `singularValues_eq_of_orthogonal_mul_mul_transpose`,
  `nuclearNorm_eq_of_orthogonal_mul_mul_transpose`,
  `schattenNorm_eq_of_orthogonal_mul_mul_transpose`, `nuclearNorm_eq_sum_fin_min`,
  `sum_sq_singularValues_sub_blockDiagPart_le`, `sqrt_sum_sq_singularValues_sub_blockDiagPart_le`,
  `abs_singularValues_sub_blockDiagPart_le`, `sum_abs_singularValues_sub_blockDiagPart_le`,
  `abs_nuclearNorm_sub_blockDiagPart_le_sqrt_min_mul_frobenius`,
  `abs_nuclearNorm_sub_blockDiagPart_le_nuclearNorm`,
  `abs_nuclearNorm_sub_blockDiagPart_le_sqrt_rank_mul_frobenius`,
  `abs_schattenNorm_sub_blockDiagPart_le`, `abs_schattenNorm_sub_blockDiagPart_le_frobenius`,
  `singularValues_eq_blockDiagPart_of_blockOffDiagPart_eq_zero`,
  `nuclearNorm_eq_blockDiagPart_of_blockOffDiagPart_eq_zero`.
- **Relative singular-value error metric**: `singularValueRelError`, `singularValueRelError_self`,
  `singularValueRelError_eq_zero_iff`, `singularValueRelError_blockDiagPart_le`.
- **Sorting & rectangular `m > n` final-panel benchmarks**: `benchmarkTwoBlockDiag`
  (`nuclearNorm_benchmarkTwoBlockDiag`, `benchmarkTwoBlockDiag_singularValues`,
  `sum_sq_unsorted_benchmarkTwoBlockDiag`), `tallSliceCounterexample`
  (`tallSliceCounterexample_rank`, `tallSliceCounterexample_topSlice_eq_one`,
  `nuclearNorm_tallSliceCounterexample_topSlice`, `tallSliceCounterexample_singularValues_zero`,
  `tallSliceCounterexample_singularValues_one`, `nuclearNorm_tallSliceCounterexample`,
  `seven_lt_nuclearNorm_tallSliceCounterexample`,
  `not_isBlockUpperTrapezoidal_tallSliceCounterexample`,
  `frobenius_norm_blockOffDiagPart_tallSliceCounterexample`).

## Source correspondence

- Section 3.1 (`nuc-norm.tex`, lines 138–152): `nuclearNorm_blockDiagPart_split`,
  `frobenius_norm_sq_blockOffDiagPart_split`, `nuclearNorm_eq_of_orthogonal_mul_mul_transpose`.
- Section 4 (`nuc-norm.tex`, lines 258–267): `blockDiagPart`,
  `blockOffDiagPart`, `eq_blockDiagPart_add_blockOffDiagPart`,
  `singularValues_eq_of_orthogonal_mul_mul_transpose`,
  `sqrt_sum_sq_singularValues_sub_blockDiagPart_le` (Equation (2)),
  `IsBlockUpperTrapezoidal.card_blockOffDiagPart_ne_zero_le_sq` (line 267 `O(n^2)` cost).
- Section 5.2 (`nuc-norm.tex`, line 315): `singularValueRelError`,
  `singularValueRelError_blockDiagPart_le`.
- Figure 1 (`nuc-norm.tex`, line 204): `tallSliceCounterexample` and
  `benchmarkTwoBlockDiag`.

## Formalization notes

In Figure 1 (line 204) of `arXiv:1903.11543v1`, the terminal `else` branch evaluates
`svd(T(I1, J1))` rather than `svd(T([I1 I2], J1))`. When `m > n`, the trailing row index vector
`I2` can remain nonempty on the final iteration (`i = ⌈n / b⌉`), omitting rows below index `n`
from the final diagonal block SVD. `tallSliceCounterexample` (`4 × 2`, `b = 2`) gives an explicit
full-column-rank witness with zero entries strictly above the main diagonal whose top `2 × 2`
slice is `I₂` (nuclear norm `2`), whereas the full `4 × 2` matrix has singular values `√17, √10`
and nuclear norm `√17 + √10 > 7`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1903_11543

open scoped Matrix InnerProductSpace

/-! ### 1. Block-Diagonal and Off-Block-Diagonal Decomposition -/

section BlockDecomposition

/-- The `b × b` main block-diagonal part `T_d` of `T : Matrix (Fin m) (Fin n) ℝ`, retaining entries
`(i, j)` in the leading `n` rows (`i.1 < n`) with matching block index `i.1 / b = j.1 / b`. -/
def blockDiagPart {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 < n ∧ i.1 / b = j.1 / b then T i j else 0

/-- Definitional expansion of `blockDiagPart`. -/
theorem blockDiagPart_def {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagPart b T =
      Matrix.of fun i j ↦ if i.1 < n ∧ i.1 / b = j.1 / b then T i j else 0 := rfl

/-- Entrywise evaluation of `blockDiagPart`. -/
@[simp, grind =] theorem blockDiagPart_apply {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    blockDiagPart b T i j = if i.1 < n ∧ i.1 / b = j.1 / b then T i j else 0 := rfl

/-- On square `n × n` matrices, the row bound `i.1 < n` in `blockDiagPart` holds automatically. -/
theorem blockDiagPart_apply_sq {n : ℕ} (b : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    blockDiagPart b T i j = if i.1 / b = j.1 / b then T i j else 0 := by simp [i.isLt]

/-- `blockDiagPart` maps the zero matrix to zero. -/
@[simp, grind =] theorem blockDiagPart_zero {m n : ℕ} (b : ℕ) :
    blockDiagPart b (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by ext i j; simp

/-- Additivity of `blockDiagPart`. -/
theorem blockDiagPart_add {m n : ℕ} (b : ℕ) (S T : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagPart b (S + T) = blockDiagPart b S + blockDiagPart b T := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Negation equivariance of `blockDiagPart`. -/
@[simp, grind =] theorem blockDiagPart_neg {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagPart b (-T) = -blockDiagPart b T := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Subtraction equivariance of `blockDiagPart`. -/
theorem blockDiagPart_sub {m n : ℕ} (b : ℕ) (S T : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagPart b (S - T) = blockDiagPart b S - blockDiagPart b T := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Scalar-multiplication equivariance of `blockDiagPart`. -/
@[simp, grind =] theorem blockDiagPart_smul {m n : ℕ} (b : ℕ) (c : ℝ)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagPart b (c • T) = c • blockDiagPart b T := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Idempotency of the block-diagonal projection `blockDiagPart`. -/
@[simp, grind =] theorem blockDiagPart_idem {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagPart b (blockDiagPart b T) = blockDiagPart b T := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- `blockDiagPart` packaged as a real linear projection on `Matrix (Fin m) (Fin n) ℝ`. -/
def blockDiagPartLinear (m n b : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun := blockDiagPart b
  map_add' := blockDiagPart_add b
  map_smul' := blockDiagPart_smul b

/-- Evaluation of `blockDiagPartLinear`. -/
@[simp, grind =] theorem blockDiagPartLinear_apply {m n : ℕ} (b : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagPartLinear m n b T = blockDiagPart b T := rfl

/-- The off-block-diagonal remainder `T_u = T - T_d` complementary to `blockDiagPart b T`. -/
def blockOffDiagPart {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  T - blockDiagPart b T

/-- Definitional expansion of `blockOffDiagPart`. -/
theorem blockOffDiagPart_def {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) :
    blockOffDiagPart b T = T - blockDiagPart b T := rfl

/-- Entrywise evaluation of `blockOffDiagPart`. -/
@[simp, grind =] theorem blockOffDiagPart_apply {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    blockOffDiagPart b T i j = if i.1 < n ∧ i.1 / b = j.1 / b then 0 else T i j := by
  rw [blockOffDiagPart_def, Matrix.sub_apply, blockDiagPart_apply]; split_ifs <;> simp

/-- `blockOffDiagPart` maps the zero matrix to zero. -/
@[simp, grind =] theorem blockOffDiagPart_zero {m n : ℕ} (b : ℕ) :
    blockOffDiagPart b (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by ext i j; simp

/-- Additivity of `blockOffDiagPart`. -/
theorem blockOffDiagPart_add {m n : ℕ} (b : ℕ) (S T : Matrix (Fin m) (Fin n) ℝ) :
    blockOffDiagPart b (S + T) = blockOffDiagPart b S + blockOffDiagPart b T := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Scalar-multiplication equivariance of `blockOffDiagPart`. -/
@[simp, grind =] theorem blockOffDiagPart_smul {m n : ℕ} (b : ℕ) (c : ℝ)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    blockOffDiagPart b (c • T) = c • blockOffDiagPart b T := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Complementary projection identity `blockDiagPart b (blockOffDiagPart b T) = 0`. -/
@[simp, grind =] theorem blockDiagPart_blockOffDiagPart {m n : ℕ} (b : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagPart b (blockOffDiagPart b T) = 0 := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Complementary projection identity `blockOffDiagPart b (blockDiagPart b T) = 0`. -/
@[simp, grind =] theorem blockOffDiagPart_blockDiagPart {m n : ℕ} (b : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    blockOffDiagPart b (blockDiagPart b T) = 0 := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Idempotency of `blockOffDiagPart`. -/
@[simp, grind =] theorem blockOffDiagPart_idem {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) :
    blockOffDiagPart b (blockOffDiagPart b T) = blockOffDiagPart b T := by
  ext i j; by_cases h : i.1 < n ∧ i.1 / b = j.1 / b <;> simp [h]

/-- Exact additive decomposition `T = blockDiagPart b T + blockOffDiagPart b T`. -/
theorem eq_blockDiagPart_add_blockOffDiagPart {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) :
    T = blockDiagPart b T + blockOffDiagPart b T := by
  rw [blockOffDiagPart_def, add_sub_cancel]

private lemma div_eq_iff_mem_block {b i k : ℕ} (hb : 1 ≤ b) :
    i / b = k ↔ k * b ≤ i ∧ i < (k + 1) * b := by
  have hb0 : 0 < b := hb
  constructor
  · rintro rfl
    have hdm : b * (i / b) + i % b = i := Nat.div_add_mod i b
    have hlt : i % b < b := Nat.mod_lt i hb0
    have h1 : (i / b) * b = b * (i / b) := mul_comm _ _
    have h2 : (i / b + 1) * b = b * (i / b) + b := by ring
    omega
  · rintro ⟨hlo, hhi⟩
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb0).mpr hhi))
      ((Nat.le_div_iff_mul_le hb0).mpr hlo)

/-- For positive block size `1 ≤ b`, `blockDiagPart b T` retains precisely the entries belonging
to one of the `(n + b - 1) / b` (`= ⌈n / b⌉`) diagonal `b × b` blocks `[k * b, (k + 1) * b)` inside
the leading `n × n` submatrix. -/
theorem blockDiagPart_apply_eq_ite_exists_block {m n b : ℕ} (hb : 1 ≤ b)
    (T : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    blockDiagPart b T i j =
      if ∃ k < (n + b - 1) / b,
        i.1 < n ∧ k * b ≤ i.1 ∧ i.1 < (k + 1) * b ∧ k * b ≤ j.1 ∧ j.1 < (k + 1) * b
      then T i j else 0 := by
  classical
  rw [blockDiagPart_apply]; congr 1; apply propext
  constructor
  · rintro ⟨hin, hdiv⟩
    obtain ⟨hi1, hi2⟩ := (div_eq_iff_mem_block hb).mp (rfl : i.1 / b = i.1 / b)
    obtain ⟨hj1, hj2⟩ := (div_eq_iff_mem_block hb).mp hdiv.symm
    refine ⟨i.1 / b, ?_, hin, hi1, hi2, hj1, hj2⟩
    have hexp : (i.1 / b + 1) * b = (i.1 / b) * b + b := add_one_mul _ _
    have hmul : (i.1 / b + 1) * b ≤ n + b - 1 := by omega
    exact (Nat.le_div_iff_mul_le hb).mpr hmul
  · rintro ⟨k, -, hin, hi1, hi2, hj1, hj2⟩
    exact ⟨hin, ((div_eq_iff_mem_block hb).mpr ⟨hi1, hi2⟩).trans
      ((div_eq_iff_mem_block hb).mpr ⟨hj1, hj2⟩).symm⟩

/-- Single-block collapse: when `n ≤ b` and rows `≥ n` vanish, `blockDiagPart b T = T`. -/
theorem blockDiagPart_eq_self_of_le {m n b : ℕ} (hnb : n ≤ b) {T : Matrix (Fin m) (Fin n) ℝ}
    (hbot : ∀ i : Fin m, ∀ j : Fin n, n ≤ i.1 → T i j = 0) :
    blockDiagPart b T = T := by
  ext i j; rw [blockDiagPart_apply]
  by_cases hi : i.1 < n
  · simp [hi, Nat.div_eq_of_lt (lt_of_lt_of_le hi hnb),
      Nat.div_eq_of_lt (lt_of_lt_of_le j.isLt hnb)]
  · simp [hi, hbot i j (Nat.le_of_not_lt hi)]

/-- Single-block collapse for `blockOffDiagPart`: when `n ≤ b` and rows `≥ n` vanish,
`blockOffDiagPart b T = 0`. -/
theorem blockOffDiagPart_eq_zero_of_le {m n b : ℕ} (hnb : n ≤ b) {T : Matrix (Fin m) (Fin n) ℝ}
    (hbot : ∀ i : Fin m, ∀ j : Fin n, n ≤ i.1 → T i j = 0) :
    blockOffDiagPart b T = 0 := by
  rw [blockOffDiagPart_def, blockDiagPart_eq_self_of_le hnb hbot, sub_self]

/-- Every square diagonal matrix coincides with its `b × b` block-diagonal part for any `b`. -/
@[simp] theorem blockDiagPart_diagonal {n : ℕ} (b : ℕ) (d : Fin n → ℝ) :
    blockDiagPart b (Matrix.diagonal d) = Matrix.diagonal d := by
  ext i j; rw [blockDiagPart_apply_sq]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Every square diagonal matrix has zero off-block-diagonal part for any `b`. -/
@[simp] theorem blockOffDiagPart_diagonal {n : ℕ} (b : ℕ) (d : Fin n → ℝ) :
    blockOffDiagPart b (Matrix.diagonal d) = 0 := by
  rw [blockOffDiagPart_def, blockDiagPart_diagonal, sub_self]

open scoped Matrix.Norms.Frobenius in
/-- Disjoint entrywise support makes `blockDiagPart b T` and `blockOffDiagPart b T` orthogonal in
the Frobenius inner product. -/
theorem frobenius_inner_blockDiagPart_blockOffDiagPart {m n : ℕ} (b : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    ⟪blockDiagPart b T, blockOffDiagPart b T⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [blockDiagPart_apply, blockOffDiagPart_apply]; split_ifs <;> simp

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean Frobenius-norm identity
`‖T‖_F² = ‖blockDiagPart b T‖_F² + ‖blockOffDiagPart b T‖_F²`. -/
theorem frobenius_norm_sq_eq_add_blockDiagPart_blockOffDiagPart {m n : ℕ} (b : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    ‖T‖ ^ 2 = ‖blockDiagPart b T‖ ^ 2 + ‖blockOffDiagPart b T‖ ^ 2 := by
  conv_lhs => rw [eq_blockDiagPart_add_blockOffDiagPart b T]
  rw [norm_add_sq_real, frobenius_inner_blockDiagPart_blockOffDiagPart]; ring

end BlockDecomposition

/-! ### 2. Block-Upper-Trapezoidal Structure, Sparsity, and Recursive Two-Block Splitting -/

section SparsityAndRecursion

/-- A rectangular matrix `T : Matrix (Fin m) (Fin n) ℝ` is *block upper trapezoidal* with block
size `b` if all rows from index `n` onward vanish and all entries strictly below the `b × b` block
diagonal (`j.1 / b < i.1 / b`) vanish. -/
def IsBlockUpperTrapezoidal {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i : Fin m, ∀ j : Fin n, n ≤ i.1 → T i j = 0) ∧
    (∀ i : Fin m, ∀ j : Fin n, j.1 / b < i.1 / b → T i j = 0)

/-- Definitional expansion of `IsBlockUpperTrapezoidal`. -/
theorem isBlockUpperTrapezoidal_def {m n : ℕ} (b : ℕ) (T : Matrix (Fin m) (Fin n) ℝ) :
    IsBlockUpperTrapezoidal b T ↔
      (∀ i : Fin m, ∀ j : Fin n, n ≤ i.1 → T i j = 0) ∧
        (∀ i : Fin m, ∀ j : Fin n, j.1 / b < i.1 / b → T i j = 0) := Iff.rfl

/-- Simplification characterization of `IsBlockUpperTrapezoidal`. -/
@[simp, grind =] theorem isBlockUpperTrapezoidal_iff {m n : ℕ} {b : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} :
    IsBlockUpperTrapezoidal b T ↔
      (∀ i : Fin m, ∀ j : Fin n, n ≤ i.1 → T i j = 0) ∧
        (∀ i : Fin m, ∀ j : Fin n, j.1 / b < i.1 / b → T i j = 0) := Iff.rfl

/-- Every upper-trapezoidal matrix is block upper trapezoidal for every block size `b`. -/
theorem isBlockUpperTrapezoidal_of_isUpperTrapezoidal {m n : ℕ} (b : ℕ)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T.IsUpperTrapezoidal) :
    IsBlockUpperTrapezoidal b T := by
  rw [Matrix.isUpperTrapezoidal_iff] at hT
  refine ⟨fun i j hi ↦ hT i j (lt_of_lt_of_le j.isLt hi), fun i j hdiv ↦ hT i j ?_⟩
  by_contra hle
  exact Nat.not_lt.mpr (Nat.div_le_div_right (Nat.le_of_not_lt hle)) hdiv

/-- At unit block size `b = 1`, `IsBlockUpperTrapezoidal 1 T` is equivalent to
`T.IsUpperTrapezoidal`. -/
theorem isBlockUpperTrapezoidal_one_iff {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ} :
    IsBlockUpperTrapezoidal 1 T ↔ T.IsUpperTrapezoidal :=
  ⟨fun h ↦ Matrix.isUpperTrapezoidal_iff.mpr fun i j hij ↦ h.2 i j (by simpa using hij),
    isBlockUpperTrapezoidal_of_isUpperTrapezoidal 1⟩

/-- If `IsBlockUpperTrapezoidal b T`, then `blockOffDiagPart b T` is strictly upper triangular:
every entry on or below the main diagonal (`j.1 ≤ i.1`) vanishes. -/
theorem IsBlockUpperTrapezoidal.blockOffDiagPart_apply_eq_zero_of_ge {m n b : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsBlockUpperTrapezoidal b T)
    {i : Fin m} {j : Fin n} (hij : j.1 ≤ i.1) :
    blockOffDiagPart b T i j = 0 := by
  rw [blockOffDiagPart_apply]; split_ifs with h
  · rfl
  · by_cases hin : i.1 < n
    · exact hT.2 i j (lt_of_le_of_ne (Nat.div_le_div_right hij) (fun heq ↦ h ⟨hin, heq.symm⟩))
    · exact hT.1 i j (Nat.le_of_not_lt hin)

/-- If `IsBlockUpperTrapezoidal b T`, then `blockOffDiagPart b T` is upper trapezoidal. -/
theorem IsBlockUpperTrapezoidal.isUpperTrapezoidal_blockOffDiagPart {m n b : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsBlockUpperTrapezoidal b T) :
    (blockOffDiagPart b T).IsUpperTrapezoidal :=
  Matrix.isUpperTrapezoidal_iff.mpr fun _ _ hij ↦
    hT.blockOffDiagPart_apply_eq_zero_of_ge (le_of_lt hij)

/-- Strict block-upper-triangularity of `blockOffDiagPart b T`: for `1 ≤ b`, every nonzero entry
of `blockOffDiagPart b T` under `IsBlockUpperTrapezoidal b T` lies in a strictly later `b`-column
block `(i.1 / b + 1) * b ≤ j.1` (and satisfies `i.1 < n`). -/
theorem IsBlockUpperTrapezoidal.mul_succ_div_le_of_blockOffDiagPart_ne_zero {m n b : ℕ}
    (hb : 1 ≤ b) {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsBlockUpperTrapezoidal b T)
    {i : Fin m} {j : Fin n} (hne : blockOffDiagPart b T i j ≠ 0) :
    i.1 < n ∧ (i.1 / b + 1) * b ≤ j.1 := by
  have hin : i.1 < n := by
    by_contra hge; apply hne; rw [blockOffDiagPart_apply]; split_ifs
    · rfl
    · exact hT.1 i j (Nat.le_of_not_lt hge)
  have hdiv_lt : i.1 / b < j.1 / b := by
    rcases lt_trichotomy (i.1 / b) (j.1 / b) with hlt | heq | hgt
    · exact hlt
    · exact absurd (by simp [hin, heq]) hne
    · exfalso; apply hne; rw [blockOffDiagPart_apply]; split_ifs
      · rfl
      · exact hT.2 i j hgt
  exact ⟨hin, (Nat.le_div_iff_mul_le hb).mp hdiv_lt⟩

private lemma card_filter_lt_fin (n : ℕ) :
    (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2).card = n * (n - 1) / 2 := by
  let S_lt := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2
  let S_gt := Finset.univ.filter fun q : Fin n × Fin n ↦ q.2 < q.1
  let S_eq := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 = q.2
  have hswap : S_lt.card = S_gt.card :=
    Finset.card_bij (fun q _ ↦ q.swap) (fun q hq ↦ by simpa [S_lt, S_gt] using hq)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun q hq ↦ ⟨q.swap, by simpa [S_lt, S_gt] using hq, Prod.swap_swap q⟩)
  have heq_card : S_eq.card = n := by
    have himg : S_eq = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨a, c⟩; simp [S_eq, eq_comm]
    rw [himg, Finset.card_image_of_injective _ (fun a c h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have hdisj1 : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_left]; intro q hq heq
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq heq
    exact hq.elim (fun h1 ↦ ne_of_lt h1 heq) (fun h2 ↦ ne_of_gt h2 heq)
  have hunion : (S_lt ∪ S_gt) ∪ S_eq = Finset.univ := by
    ext ⟨a, c⟩
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact (lt_trichotomy a c).elim (Or.inl ∘ Or.inl) fun h ↦ h.elim Or.inr (Or.inl ∘ Or.inr)
  have htotal : (S_lt.card + S_gt.card) + S_eq.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← hswap, heq_card] at htotal
  have hmul : 2 * S_lt.card = n * (n - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
  calc S_lt.card = 2 * S_lt.card / 2 := (Nat.mul_div_right S_lt.card (by decide : 0 < 2)).symm
    _ = n * (n - 1) / 2 := by rw [hmul]

/-- For a block-upper-trapezoidal matrix `T`, `blockOffDiagPart b T` has at most
`n * (n - 1) / 2` nonzero entries. -/
theorem IsBlockUpperTrapezoidal.card_blockOffDiagPart_ne_zero_le {m n b : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsBlockUpperTrapezoidal b T) :
    (Finset.univ.filter fun p : Fin m × Fin n ↦ blockOffDiagPart b T p.1 p.2 ≠ 0).card ≤
      n * (n - 1) / 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← card_filter_lt_fin n]
    refine Finset.card_le_card_of_injOn
      (fun p : Fin m × Fin n ↦ (⟨min p.1.1 (n - 1), by omega⟩, p.2)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hlt : p.1.1 < p.2.1 := by
        by_contra hge; exact hp (hT.blockOffDiagPart_apply_eq_zero_of_ge (Nat.le_of_not_lt hge))
      have h2 : p.2.1 < n := p.2.isLt
      change min p.1.1 (n - 1) < p.2.1; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hlt₁ : p₁.1.1 < p₁.2.1 := by
        by_contra hge; exact hp₁ (hT.blockOffDiagPart_apply_eq_zero_of_ge (Nat.le_of_not_lt hge))
      have hlt₂ : p₂.1.1 < p₂.2.1 := by
        by_contra hge; exact hp₂ (hT.blockOffDiagPart_apply_eq_zero_of_ge (Nat.le_of_not_lt hge))
      have h2₁ : p₁.2.1 < n := p₁.2.isLt; have h2₂ : p₂.2.1 < n := p₂.2.isLt
      have hfst := congrArg (fun q : Fin n × Fin n ↦ q.1.1) heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hfst hsnd
      exact Prod.ext (Fin.ext (by omega)) hsnd

/-- Quadratic sparsity bound: under `IsBlockUpperTrapezoidal b T`, `blockOffDiagPart b T` has at
most `n ^ 2` nonzero entries (independent of the ambient row count `m`). -/
theorem IsBlockUpperTrapezoidal.card_blockOffDiagPart_ne_zero_le_sq {m n b : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsBlockUpperTrapezoidal b T) :
    (Finset.univ.filter fun p : Fin m × Fin n ↦ blockOffDiagPart b T p.1 p.2 ≠ 0).card ≤ n ^ 2 :=
  hT.card_blockOffDiagPart_ne_zero_le.trans <|
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm)

private lemma shift_block_cond_iff {b n : ℕ} (hb_n : b ≤ n) (i j : ℕ) :
    (b + i < n ∧ (b + i) / b = (b + j) / b) ↔ (i < n - b ∧ i / b = j / b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hdiv1 : (b + i) / b = i / b + 1 := by rw [add_comm b i, Nat.add_div_right i hb]
    have hdiv2 : (b + j) / b = j / b + 1 := by rw [add_comm b j, Nat.add_div_right j hb]
    rw [hdiv1, hdiv2]; omega

/-- Recursive two-block nuclear-norm decomposition of `blockDiagPart b T`: when `b ≤ m` and
`b ≤ n`, `nuclearNorm (blockDiagPart b T)` splits into the nuclear norm of the leading `b × b`
block plus that of `blockDiagPart b` of the trailing `(m - b) × (n - b)` submatrix. -/
theorem nuclearNorm_blockDiagPart_split {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.nuclearNorm (blockDiagPart b T) =
      Matrix.nuclearNorm (T.submatrix (Fin.castLE hb_m) (Fin.castLE hb_n)) +
        Matrix.nuclearNorm (blockDiagPart b
          (T.submatrix (fun i : Fin (m - b) ↦ ⟨b + i.1, by omega⟩)
            (fun j : Fin (n - b) ↦ ⟨b + j.1, by omega⟩))) := by
  let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hb_m))
  let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hb_n))
  have hem_l (i : Fin b) : em (Sum.inl i) = Fin.castLE hb_m i := by ext; simp [em]
  have hem_r (i : Fin (m - b)) : em (Sum.inr i) = ⟨b + i.1, by omega⟩ := by ext; simp [em]
  have hen_l (j : Fin b) : en (Sum.inl j) = Fin.castLE hb_n j := by ext; simp [en]
  have hen_r (j : Fin (n - b)) : en (Sum.inr j) = ⟨b + j.1, by omega⟩ := by ext; simp [en]
  let T₁₁ := T.submatrix (Fin.castLE hb_m) (Fin.castLE hb_n)
  let T₂₂ := T.submatrix (fun i : Fin (m - b) ↦ ⟨b + i.1, by omega⟩)
    (fun j : Fin (n - b) ↦ ⟨b + j.1, by omega⟩)
  have hsub : (blockDiagPart b T).submatrix em en =
      Matrix.fromBlocks T₁₁ 0 0 (blockDiagPart b T₂₂) := by
    ext (i | i) (j | j)
    · rw [Matrix.submatrix_apply, hem_l, hen_l, blockDiagPart_apply, Matrix.fromBlocks_apply₁₁]
      simp [lt_of_lt_of_le i.isLt hb_n, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt, T₁₁]
    · rw [Matrix.submatrix_apply, hem_l, hen_r, blockDiagPart_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      have hib : i.1 / b = 0 := Nat.div_eq_of_lt i.isLt
      have hjb : 1 ≤ (b + j.1) / b :=
        (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt i.isLt)).mpr (by omega)
      have hcond : ¬ ((Fin.castLE hb_m i).1 < n ∧ (Fin.castLE hb_m i).1 / b = (b + j.1) / b) := by
        simp only [Fin.val_castLE]; omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond
    · rw [Matrix.submatrix_apply, hem_r, hen_l, blockDiagPart_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      have hjb : j.1 / b = 0 := Nat.div_eq_of_lt j.isLt
      have hib : 1 ≤ (b + i.1) / b :=
        (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt j.isLt)).mpr (by omega)
      have hcond : ¬ (b + i.1 < n ∧ (b + i.1) / b = (Fin.castLE hb_n j).1 / b) := by
        simp only [Fin.val_castLE]; omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond
    · rw [Matrix.submatrix_apply, hem_r, hen_r, blockDiagPart_apply, Matrix.fromBlocks_apply₂₂,
        blockDiagPart_apply]
      dsimp only [T₂₂, Matrix.submatrix_apply]
      have hiff := shift_block_cond_iff hb_n i.1 j.1
      by_cases h2 : i.1 < n - b ∧ i.1 / b = j.1 / b
      · have h1 : (⟨b + i.1, by omega⟩ : Fin m).1 < n ∧
            (⟨b + i.1, by omega⟩ : Fin m).1 / b = (⟨b + j.1, by omega⟩ : Fin n).1 / b :=
          hiff.mpr h2
        simp [h1, h2]
      · have h1 : ¬ ((⟨b + i.1, by omega⟩ : Fin m).1 < n ∧
            (⟨b + i.1, by omega⟩ : Fin m).1 / b = (⟨b + j.1, by omega⟩ : Fin n).1 / b) :=
          fun hc ↦ h2 (hiff.mp hc)
        simp [h1, h2]
  rw [← Matrix.nuclearNorm_submatrix_equiv em en (blockDiagPart b T), hsub,
    Matrix.nuclearNorm_fromBlocks_zero]

open scoped Matrix.Norms.Frobenius in
/-- Recursive two-block squared Frobenius-norm decomposition of `blockOffDiagPart b T`: when
`b ≤ m`, `b ≤ n`, and the bottom-left `(m - b) × b` block vanishes, `‖blockOffDiagPart b T‖_F²`
splits into `‖T₁₂‖_F²` plus `‖blockOffDiagPart b T₂₂‖_F²`. -/
theorem frobenius_norm_sq_blockOffDiagPart_split {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    {T : Matrix (Fin m) (Fin n) ℝ}
    (h21 : ∀ (i : Fin (m - b)) (j : Fin b), T ⟨b + i.1, by omega⟩ ⟨j.1, by omega⟩ = 0) :
    ‖blockOffDiagPart b T‖ ^ 2 =
      ‖T.submatrix (Fin.castLE hb_m) (fun j : Fin (n - b) ↦ ⟨b + j.1, by omega⟩)‖ ^ 2 +
        ‖blockOffDiagPart b
          (T.submatrix (fun i : Fin (m - b) ↦ ⟨b + i.1, by omega⟩)
            (fun j : Fin (n - b) ↦ ⟨b + j.1, by omega⟩))‖ ^ 2 := by
  let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hb_m))
  let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hb_n))
  have hem_l (i : Fin b) : em (Sum.inl i) = Fin.castLE hb_m i := by ext; simp [em]
  have hem_r (i : Fin (m - b)) : em (Sum.inr i) = ⟨b + i.1, by omega⟩ := by ext; simp [em]
  have hen_l (j : Fin b) : en (Sum.inl j) = ⟨j.1, by omega⟩ := by ext; simp [en]
  have hen_r (j : Fin (n - b)) : en (Sum.inr j) = ⟨b + j.1, by omega⟩ := by ext; simp [en]
  simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [← em.sum_comp, ← Finset.sum_congr rfl fun _ _ ↦ en.sum_comp _, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have h11 : ∑ j : Fin b,
        blockOffDiagPart b T (em (Sum.inl i)) (en (Sum.inl j)) *
          blockOffDiagPart b T (em (Sum.inl i)) (en (Sum.inl j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hem_l, hen_l, blockOffDiagPart_apply]
      simp [lt_of_lt_of_le i.isLt hb_n, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt]
    rw [h11, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hem_l, hen_r, blockOffDiagPart_apply]
    have hib : (Fin.castLE hb_m i).1 / b = 0 := Nat.div_eq_of_lt i.isLt
    have hjb : 1 ≤ (b + j.1) / b :=
      (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt i.isLt)).mpr (by omega)
    have hcond : ¬ ((Fin.castLE hb_m i).1 < n ∧ (Fin.castLE hb_m i).1 / b = (b + j.1) / b) := by
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have h21_sum : ∑ j : Fin b,
        blockOffDiagPart b T (em (Sum.inr i)) (en (Sum.inl j)) *
          blockOffDiagPart b T (em (Sum.inr i)) (en (Sum.inl j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hem_r, hen_l, blockOffDiagPart_apply]; split_ifs <;> simp [h21 i j]
    rw [h21_sum, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hem_r, hen_r, blockOffDiagPart_apply, blockOffDiagPart_apply]
    dsimp only [Matrix.submatrix_apply]
    have hiff := shift_block_cond_iff hb_n i.1 j.1
    by_cases h2 : i.1 < n - b ∧ i.1 / b = j.1 / b
    · have h1 : (⟨b + i.1, by omega⟩ : Fin m).1 < n ∧
          (⟨b + i.1, by omega⟩ : Fin m).1 / b = (⟨b + j.1, by omega⟩ : Fin n).1 / b := hiff.mpr h2
      simp [h1, h2]
    · have h1 : ¬ ((⟨b + i.1, by omega⟩ : Fin m).1 < n ∧
          (⟨b + i.1, by omega⟩ : Fin m).1 / b = (⟨b + j.1, by omega⟩ : Fin n).1 / b) :=
        fun hc ↦ h2 (hiff.mp hc)
      simp [h1, h2]

end SparsityAndRecursion

/-! ### 3. Orthogonal Factorizations and Mirsky–Stewart Perturbation Bounds -/

section MirskyStewartBounds

open scoped Matrix.Norms.Frobenius

/-- Two-sided orthogonal relation `A = U * T * Vᵀ` is equivalent to `T = Uᵀ * A * V`. -/
theorem eq_orthogonal_mul_mul_transpose_iff {m n : ℕ} (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ ↔
      T = (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ) := by
  have hU1 : (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using U.2.1
  have hU2 : (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using U.2.2
  have hV1 : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using V.2.1
  have hV2 : (V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using V.2.2
  constructor
  · rintro rfl; symm
    calc (U : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          ((U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            (V : Matrix (Fin n) (Fin n) ℝ)
        = ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ)) * T *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)) := by
          simp only [Matrix.mul_assoc]
      _ = T := by rw [hU1, hV1, Matrix.one_mul, Matrix.mul_one]
  · rintro rfl; symm
    calc (U : Matrix (Fin m) (Fin m) ℝ) *
          ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)) *
            (V : Matrix (Fin n) (Fin n) ℝ)ᵀ
        = ((U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * A *
            ((V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [hU2, hV2, Matrix.one_mul, Matrix.mul_one]

/-- In a two-sided orthogonal factorization `A = U * T * Vᵀ`, `A` and `T` have identical singular
value sequences. -/
theorem singularValues_eq_of_orthogonal_mul_mul_transpose {m n : ℕ}
    (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    (A.toEuclideanLin).singularValues = (T.toEuclideanLin).singularValues := by
  have hVt : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hAT, hVt, Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul]

/-- In a two-sided orthogonal factorization `A = U * T * Vᵀ`, `A` and `T` have equal nuclear
norms. -/
theorem nuclearNorm_eq_of_orthogonal_mul_mul_transpose {m n : ℕ}
    (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    Matrix.nuclearNorm A = Matrix.nuclearNorm T := by
  rw [Matrix.nuclearNorm_eq_sum_singularValues, Matrix.nuclearNorm_eq_sum_singularValues,
    singularValues_eq_of_orthogonal_mul_mul_transpose A T U V hAT]

/-- In a two-sided orthogonal factorization `A = U * T * Vᵀ`, `A` and `T` have equal Schatten
`p`-quasinorms for every exponent `p : ℝ`. -/
theorem schattenNorm_eq_of_orthogonal_mul_mul_transpose {m n : ℕ} (p : ℝ)
    (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    Matrix.schattenNorm p A = Matrix.schattenNorm p T := by
  rw [Matrix.schattenNorm_def, Matrix.schattenNorm_def,
    singularValues_eq_of_orthogonal_mul_mul_transpose A T U V hAT]

/-- The nuclear norm of `X : Matrix (Fin m) (Fin n) ℝ` equals the sum of its leading `min m n`
singular values. -/
theorem nuclearNorm_eq_sum_fin_min {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.nuclearNorm X = ∑ i : Fin (min m n), (X.toEuclideanLin).singularValues i := by
  rw [Matrix.nuclearNorm_eq_sum_singularValues]
  have hcard : ∑ i : Fin (Fintype.card (Fin n)), (X.toEuclideanLin).singularValues i =
      ∑ i : Fin n, (X.toEuclideanLin).singularValues i :=
    Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun _ ↦ rfl
  rw [hcard]
  rcases le_total n m with hnm | hmn
  · exact Fintype.sum_equiv (finCongr (min_eq_right hnm).symm) _ _ fun _ ↦ rfl
  · have hsub : ∑ i : Fin n, (X.toEuclideanLin).singularValues i =
        ∑ j : Fin m, (X.toEuclideanLin).singularValues (Fin.castLE hmn j) := by
      classical
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hmn)))]
      · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hmn h
      · intro k _ hk
        have hge : m ≤ k.1 := by
          by_contra hlt
          exact hk (Finset.mem_image.mpr ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _,
            Fin.ext rfl⟩)
        exact X.toEuclideanLin.singularValues_of_finrank_le_right
          (by simpa [finrank_euclideanSpace] using hge)
    rw [hsub]
    exact Fintype.sum_equiv (finCongr (min_eq_left hmn).symm) _ _ fun _ ↦ rfl

/-- Squared Mirsky–Stewart singular-value perturbation bound for `A = U * T * Vᵀ`: the sum of
squared singular-value differences between `A` and `blockDiagPart b T` is at most
`‖blockOffDiagPart b T‖_F²`. -/
theorem sum_sq_singularValues_sub_blockDiagPart_le
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    ∑ i : Fin (min m n),
      ((A.toEuclideanLin).singularValues i -
        ((blockDiagPart b T).toEuclideanLin).singularValues i) ^ 2 ≤
      ‖blockOffDiagPart b T‖ ^ 2 := by
  rw [singularValues_eq_of_orthogonal_mul_mul_transpose A T U V hAT, blockOffDiagPart_def]
  exact Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq
    (k := min m n) T (blockDiagPart b T)

/-- **Mirsky–Stewart perturbation bound** for `A = U * T * Vᵀ`: the Euclidean distance between the
ordered singular values of `A` and those of the `b × b` block-diagonal part `blockDiagPart b T` is
at most the Frobenius norm `‖blockOffDiagPart b T‖_F`. -/
theorem sqrt_sum_sq_singularValues_sub_blockDiagPart_le
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    Real.sqrt (∑ i : Fin (min m n),
      ((A.toEuclideanLin).singularValues i -
        ((blockDiagPart b T).toEuclideanLin).singularValues i) ^ 2) ≤
      ‖blockOffDiagPart b T‖ :=
  (Real.sqrt_le_sqrt (sum_sq_singularValues_sub_blockDiagPart_le b A T U V hAT)).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

/-- Pointwise singular-value error bound: for each index `i : Fin (min m n)`,
`|σ_i(A) - σ_i(blockDiagPart b T)| ≤ ‖blockOffDiagPart b T‖_F`. -/
theorem abs_singularValues_sub_blockDiagPart_le
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (i : Fin (min m n)) :
    |(A.toEuclideanLin).singularValues i -
      ((blockDiagPart b T).toEuclideanLin).singularValues i| ≤
      ‖blockOffDiagPart b T‖ := by
  let f : Fin (min m n) → ℝ := fun j ↦
    ((A.toEuclideanLin).singularValues j -
      ((blockDiagPart b T).toEuclideanLin).singularValues j) ^ 2
  have hsingle : f i ≤ ‖blockOffDiagPart b T‖ ^ 2 :=
    (Finset.single_le_sum (f := f) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (sum_sq_singularValues_sub_blockDiagPart_le b A T U V hAT)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (blockOffDiagPart b T))]
  exact Real.sqrt_le_sqrt hsingle

/-- `ℓ¹` singular-value perturbation bound deduced by Cauchy–Schwarz from the Mirsky–Stewart
inequality: `∑_i |σ_i(A) - σ_i(blockDiagPart b T)| ≤ √(min m n) * ‖blockOffDiagPart b T‖_F`. -/
theorem sum_abs_singularValues_sub_blockDiagPart_le
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    ∑ i : Fin (min m n),
      |(A.toEuclideanLin).singularValues i -
        ((blockDiagPart b T).toEuclideanLin).singularValues i| ≤
      Real.sqrt (min m n : ℝ) * ‖blockOffDiagPart b T‖ := by
  have hN : (0 : ℝ) ≤ (min m n : ℝ) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg (blockOffDiagPart b T)), ← Real.sqrt_mul hN]
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ i : Fin (min m n),
        |(A.toEuclideanLin).singularValues i -
          ((blockDiagPart b T).toEuclideanLin).singularValues i|) ^ 2
      ≤ (Finset.univ : Finset (Fin (min m n))).card *
          ∑ i : Fin (min m n),
            |(A.toEuclideanLin).singularValues i -
              ((blockDiagPart b T).toEuclideanLin).singularValues i| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (min m n : ℝ) * ∑ i : Fin (min m n),
          ((A.toEuclideanLin).singularValues i -
            ((blockDiagPart b T).toEuclideanLin).singularValues i) ^ 2 := by simp [sq_abs]
    _ ≤ (min m n : ℝ) * ‖blockOffDiagPart b T‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_sq_singularValues_sub_blockDiagPart_le b A T U V hAT) hN

/-- Cauchy–Schwarz nuclear-norm error bound:
`|nuclearNorm A - nuclearNorm (blockDiagPart b T)| ≤ √(min m n) * ‖blockOffDiagPart b T‖_F`. -/
theorem abs_nuclearNorm_sub_blockDiagPart_le_sqrt_min_mul_frobenius
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    |Matrix.nuclearNorm A - Matrix.nuclearNorm (blockDiagPart b T)| ≤
      Real.sqrt (min m n : ℝ) * ‖blockOffDiagPart b T‖ := by
  rw [nuclearNorm_eq_sum_fin_min A, nuclearNorm_eq_sum_fin_min (blockDiagPart b T),
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_abs_singularValues_sub_blockDiagPart_le b A T U V hAT)

/-- Reverse-triangle nuclear-norm error bound:
`|nuclearNorm A - nuclearNorm (blockDiagPart b T)| ≤ nuclearNorm (blockOffDiagPart b T)`. -/
theorem abs_nuclearNorm_sub_blockDiagPart_le_nuclearNorm
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    |Matrix.nuclearNorm A - Matrix.nuclearNorm (blockDiagPart b T)| ≤
      Matrix.nuclearNorm (blockOffDiagPart b T) := by
  rw [nuclearNorm_eq_of_orthogonal_mul_mul_transpose A T U V hAT, blockOffDiagPart_def]
  exact Matrix.abs_nuclearNorm_sub_nuclearNorm_le T (blockDiagPart b T)

/-- Rank-refined Frobenius nuclear-norm error bound:
`|nuclearNorm A - nuclearNorm (blockDiagPart b T)| ≤
  √((blockOffDiagPart b T).rank) * ‖blockOffDiagPart b T‖_F`. -/
theorem abs_nuclearNorm_sub_blockDiagPart_le_sqrt_rank_mul_frobenius
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    |Matrix.nuclearNorm A - Matrix.nuclearNorm (blockDiagPart b T)| ≤
      Real.sqrt ((blockOffDiagPart b T).rank : ℝ) * ‖blockOffDiagPart b T‖ :=
  (abs_nuclearNorm_sub_blockDiagPart_le_nuclearNorm b A T U V hAT).trans
    (Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius (blockOffDiagPart b T))

/-- Schatten `p`-norm perturbation bound (`1 ≤ p`) for `A = U * T * Vᵀ`:
`|schattenNorm p A - schattenNorm p (blockDiagPart b T)| ≤ schattenNorm p (blockOffDiagPart b T)`.
-/
theorem abs_schattenNorm_sub_blockDiagPart_le {m n : ℕ} {p : ℝ} (hp : 1 ≤ p) (b : ℕ)
    (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    |Matrix.schattenNorm p A - Matrix.schattenNorm p (blockDiagPart b T)| ≤
      Matrix.schattenNorm p (blockOffDiagPart b T) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hneg (X : Matrix (Fin m) (Fin n) ℝ) :
      Matrix.schattenNorm p (-X) = Matrix.schattenNorm p X := by
    simpa using Matrix.schattenNorm_smul hp0 (-1 : ℝ) X
  rw [schattenNorm_eq_of_orthogonal_mul_mul_transpose p A T U V hAT, blockOffDiagPart_def]
  have h1 := Matrix.schattenNorm_add_le hp (T - blockDiagPart b T) (blockDiagPart b T)
  rw [sub_add_cancel] at h1
  have h2 := Matrix.schattenNorm_add_le hp (blockDiagPart b T - T) T
  rw [sub_add_cancel, show blockDiagPart b T - T = -(T - blockDiagPart b T) by abel, hneg] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For `2 ≤ p`, the Schatten `p`-norm approximation error is bounded directly by the Frobenius
norm `‖blockOffDiagPart b T‖_F`. -/
theorem abs_schattenNorm_sub_blockDiagPart_le_frobenius {m n : ℕ} {p : ℝ} (hp : 2 ≤ p) (b : ℕ)
    (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    |Matrix.schattenNorm p A - Matrix.schattenNorm p (blockDiagPart b T)| ≤
      ‖blockOffDiagPart b T‖ := by
  have hp1 : 1 ≤ p := by linarith
  have hs2 : Matrix.schattenNorm 2 (blockOffDiagPart b T) = ‖blockOffDiagPart b T‖ := by
    refine (sq_eq_sq₀ (Matrix.schattenNorm_nonneg 2 _) (norm_nonneg _)).mp ?_
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, RCLike.re_to_real,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]
  exact (abs_schattenNorm_sub_blockDiagPart_le hp1 b A T U V hAT).trans
    ((Matrix.schattenNorm_anti_left (by norm_num : (0 : ℝ) < 2) hp _).trans_eq hs2)

/-- Exactness of singular values when the off-block-diagonal remainder vanishes
(`blockOffDiagPart b T = 0`). -/
theorem singularValues_eq_blockDiagPart_of_blockOffDiagPart_eq_zero
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (h0 : blockOffDiagPart b T = 0) (i : Fin (min m n)) :
    (A.toEuclideanLin).singularValues i =
      ((blockDiagPart b T).toEuclideanLin).singularValues i := by
  rw [(sub_eq_zero.mp h0).symm, singularValues_eq_of_orthogonal_mul_mul_transpose A T U V hAT]

/-- Exactness of the nuclear norm when `blockOffDiagPart b T = 0`. -/
theorem nuclearNorm_eq_blockDiagPart_of_blockOffDiagPart_eq_zero
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (h0 : blockOffDiagPart b T = 0) :
    Matrix.nuclearNorm A = Matrix.nuclearNorm (blockDiagPart b T) := by
  rw [(sub_eq_zero.mp h0).symm, nuclearNorm_eq_of_orthogonal_mul_mul_transpose A T U V hAT]

end MirskyStewartBounds

/-! ### 4. Relative Singular-Value Error Metric -/

section RelativeError

/-- Relative error `|σ_i(A) - σ_i(B)| / |σ_i(A)|` of the `i`-th leading singular value of `B` as
an approximation to that of `A`. -/
noncomputable def singularValueRelError {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) : ℝ :=
  |(A.toEuclideanLin).singularValues i - (B.toEuclideanLin).singularValues i| /
    |(A.toEuclideanLin).singularValues i|

/-- Definitional expansion of `singularValueRelError`. -/
theorem singularValueRelError_def {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    singularValueRelError A B i =
      |(A.toEuclideanLin).singularValues i - (B.toEuclideanLin).singularValues i| /
        |(A.toEuclideanLin).singularValues i| := rfl

/-- The relative singular-value error of `A` against itself is zero. -/
@[simp] theorem singularValueRelError_self {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    singularValueRelError A A i = 0 := by simp [singularValueRelError]

/-- Nonnegativity of `singularValueRelError`. -/
theorem singularValueRelError_nonneg {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    0 ≤ singularValueRelError A B i := div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Because singular values are nonnegative, the denominator `|σ_i(A)|` simplifies to `σ_i(A)`. -/
theorem singularValueRelError_eq_div {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    singularValueRelError A B i =
      |(A.toEuclideanLin).singularValues i - (B.toEuclideanLin).singularValues i| /
        (A.toEuclideanLin).singularValues i := by
  rw [singularValueRelError_def, abs_of_nonneg ((A.toEuclideanLin).singularValues_nonneg i)]

/-- At a strictly positive singular value `0 < σ_i(A)`, `singularValueRelError A B i = 0` holds if
and only if `σ_i(A) = σ_i(B)`. -/
theorem singularValueRelError_eq_zero_iff {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {i : Fin (min m n)}
    (hσ : 0 < (A.toEuclideanLin).singularValues i) :
    singularValueRelError A B i = 0 ↔
      (A.toEuclideanLin).singularValues i = (B.toEuclideanLin).singularValues i := by
  rw [singularValueRelError_eq_div, div_eq_zero_iff, or_iff_left hσ.ne', abs_eq_zero, sub_eq_zero]

open scoped Matrix.Norms.Frobenius in
/-- Guarded relative singular-value error bound for `A = U * T * Vᵀ`: whenever `0 < σ_i(A)`,
`singularValueRelError A (blockDiagPart b T) i ≤ ‖blockOffDiagPart b T‖_F / σ_i(A)`. -/
theorem singularValueRelError_blockDiagPart_le
    {m n : ℕ} (b : ℕ) (A T : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hAT : A = (U : Matrix (Fin m) (Fin m) ℝ) * T * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (i : Fin (min m n)) (hσ : 0 < (A.toEuclideanLin).singularValues i) :
    singularValueRelError A (blockDiagPart b T) i ≤
      ‖blockOffDiagPart b T‖ / (A.toEuclideanLin).singularValues i := by
  rw [singularValueRelError_def, abs_of_pos hσ]
  exact div_le_div_of_nonneg_right
    (abs_singularValues_sub_blockDiagPart_le b A T U V hAT i) hσ.le

end RelativeError

/-! ### 5. Two-Block Diagonal Sorting Benchmark (`4 × 4`, `b = 2`) -/

section SortingBenchmark

/-- Two-block diagonal `4 × 4` benchmark matrix `diag(10, 1, 5, 1/2)` with `2 × 2` diagonal blocks
`diag(10, 1)` and `diag(5, 1/2)` whose concatenated block singular values `[10, 1, 5, 1/2]` are not
globally sorted. -/
noncomputable def benchmarkTwoBlockDiag : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![10, 1, 5, (1 / 2 : ℝ)]

/-- Definitional expansion of `benchmarkTwoBlockDiag`. -/
theorem benchmarkTwoBlockDiag_def :
    benchmarkTwoBlockDiag = Matrix.diagonal ![10, 1, 5, (1 / 2 : ℝ)] := rfl

/-- At `b = 2`, `blockDiagPart 2 benchmarkTwoBlockDiag` equals `benchmarkTwoBlockDiag`. -/
@[simp] theorem blockDiagPart_benchmarkTwoBlockDiag :
    blockDiagPart 2 benchmarkTwoBlockDiag = benchmarkTwoBlockDiag := blockDiagPart_diagonal 2 _

/-- At `b = 2`, `blockOffDiagPart 2 benchmarkTwoBlockDiag = 0`. -/
@[simp] theorem blockOffDiagPart_benchmarkTwoBlockDiag :
    blockOffDiagPart 2 benchmarkTwoBlockDiag = 0 := blockOffDiagPart_diagonal 2 _

/-- Both `benchmarkTwoBlockDiag` and `blockDiagPart 2 benchmarkTwoBlockDiag` have nuclear norm
`33 / 2`. -/
theorem nuclearNorm_benchmarkTwoBlockDiag :
    Matrix.nuclearNorm (blockDiagPart 2 benchmarkTwoBlockDiag) = 33 / 2 ∧
      Matrix.nuclearNorm benchmarkTwoBlockDiag = 33 / 2 := by
  have h : Matrix.nuclearNorm benchmarkTwoBlockDiag = 33 / 2 := by
    rw [benchmarkTwoBlockDiag_def, Matrix.nuclearNorm_diagonal, Fin.sum_univ_four]; norm_num
  exact ⟨by rw [blockDiagPart_benchmarkTwoBlockDiag, h], h⟩

/-- The globally sorted singular values of `benchmarkTwoBlockDiag` (and of its `2 × 2`
block-diagonal part) are `![10, 5, 1, 1 / 2]`. -/
theorem benchmarkTwoBlockDiag_singularValues (i : Fin 4) :
    (benchmarkTwoBlockDiag.toEuclideanLin).singularValues i =
      (![10, 5, 1, (1 / 2 : ℝ)] : Fin 4 → ℝ) i := by
  let d : Fin 4 → ℝ := ![10, 1, 5, (1 / 2 : ℝ)]
  let π : Fin 4 ≃ Fin 4 := Equiv.swap (1 : Fin 4) (2 : Fin 4)
  have hπ0 : π 0 = 0 := by decide
  have hπ1 : π 1 = 2 := by decide
  have hπ2 : π 2 = 1 := by decide
  have hπ3 : π 3 = 3 := by decide
  have hval (k : Fin 4) : ‖d (π k)‖ = (![10, 5, 1, (1 / 2 : ℝ)] : Fin 4 → ℝ) k := by
    fin_cases k <;> simp [d, hπ0, hπ1, hπ2, hπ3]
  have hπ : Antitone fun k : Fin 4 ↦ ‖d (π k)‖ := by
    intro a b hab; dsimp only; rw [hval b, hval a]
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
  have hdiag := Matrix.singularValues_toLin_diagonal
    (EuclideanSpace.basisFun (Fin 4) ℝ) d π hπ i
  simpa only [benchmarkTwoBlockDiag_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, hval i] using
    hdiag

open scoped Matrix.Norms.Frobenius in
/-- With globally sorted singular values, the Mirsky–Stewart squared error and Frobenius remainder
both vanish (`0 = 0`). -/
theorem sum_sq_sorted_benchmarkTwoBlockDiag :
    ∑ i : Fin 4,
      ((benchmarkTwoBlockDiag.toEuclideanLin).singularValues i -
        (((blockDiagPart 2 benchmarkTwoBlockDiag).toEuclideanLin).singularValues i)) ^ 2 = 0 ∧
      ‖blockOffDiagPart 2 benchmarkTwoBlockDiag‖ = 0 := by simp

/-- Without global sorting across blocks, the raw blockwise concatenation `![10, 1, 5, 1 / 2]`
still sums to the exact nuclear norm `33 / 2`, yet incurs squared `ℓ²` discrepancy `32 > 0` against
the globally sorted singular values `σ_i(benchmarkTwoBlockDiag)`. -/
theorem sum_sq_unsorted_benchmarkTwoBlockDiag :
    (∑ i : Fin 4, (![10, 1, 5, (1 / 2 : ℝ)] : Fin 4 → ℝ) i =
        Matrix.nuclearNorm benchmarkTwoBlockDiag) ∧
      (∑ i : Fin 4,
        ((benchmarkTwoBlockDiag.toEuclideanLin).singularValues i -
          (![10, 1, 5, (1 / 2 : ℝ)] : Fin 4 → ℝ) i) ^ 2 = 32) := by
  refine ⟨?_, ?_⟩
  · rw [nuclearNorm_benchmarkTwoBlockDiag.2, Fin.sum_univ_four]; norm_num
  · simp_rw [benchmarkTwoBlockDiag_singularValues]; rw [Fin.sum_univ_four]; norm_num

end SortingBenchmark

/-! ### 6. Tall Rectangular `4 × 2` Final-Panel Slice Counterexample -/

section TallSliceCounterexample

/-- Explicit `4 × 2` full-column-rank matrix whose top `2 × 2` slice is the identity matrix `I₂`
and whose bottom `2 × 2` slice is `diag(3, 4)`, witnessing the discrepancy between `T(I1, J1)` and
`T([I1 I2], J1)` on the final `m > n` block panel at `b = 2`. -/
def tallSliceCounterexample : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 3 | 3, 1 => 4 | _, _ => 0

/-- Definitional expansion of `tallSliceCounterexample`. -/
theorem tallSliceCounterexample_def :
    tallSliceCounterexample = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 3 | 3, 1 => 4 | _, _ => 0 := rfl

/-- `tallSliceCounterexample` has zero entries strictly above the main diagonal (`i.1 < j.1`). -/
theorem tallSliceCounterexample_apply_eq_zero_of_lt (i : Fin 4) (j : Fin 2) (hij : i.1 < j.1) :
    tallSliceCounterexample i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [tallSliceCounterexample] at hij ⊢

/-- `tallSliceCounterexample` is not block upper trapezoidal at `b = 2` because its unreduced rows
`i ≥ 2` below the leading `2 × 2` block are nonzero. -/
theorem not_isBlockUpperTrapezoidal_tallSliceCounterexample :
    ¬ IsBlockUpperTrapezoidal 2 tallSliceCounterexample := by
  intro h; have h20 := h.1 (2 : Fin 4) (0 : Fin 2) (by decide)
  norm_num [tallSliceCounterexample] at h20

/-- The naive top `2 × 2` slice `tallSliceCounterexample.submatrix (Fin.castLE _) id` equals the
`2 × 2` identity matrix `1`. -/
theorem tallSliceCounterexample_topSlice_eq_one :
    tallSliceCounterexample.submatrix (Fin.castLE (by decide : 2 ≤ 4)) id =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Both singular values of the naive top `2 × 2` slice equal `1`. -/
theorem tallSliceCounterexample_topSlice_singularValues (k : Fin 2) :
    ((tallSliceCounterexample.submatrix (Fin.castLE (by decide : 2 ≤ 4)) id).toEuclideanLin
      ).singularValues k = 1 := by
  rw [tallSliceCounterexample_topSlice_eq_one]
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hone]
  have hanti : Antitone fun i : Fin 2 ↦ ‖(fun _ : Fin 2 ↦ (1 : ℝ)) (Equiv.refl (Fin 2) i)‖ :=
    fun _ _ _ ↦ le_rfl
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
      (fun _ : Fin 2 ↦ (1 : ℝ)) (Equiv.refl (Fin 2)) hanti k

/-- The naive top `2 × 2` slice has nuclear norm `2`. -/
theorem nuclearNorm_tallSliceCounterexample_topSlice :
    Matrix.nuclearNorm
      (tallSliceCounterexample.submatrix (Fin.castLE (by decide : 2 ≤ 4)) id) = 2 := by
  rw [tallSliceCounterexample_topSlice_eq_one]
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hone, Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num

private noncomputable def tallSliceCompactSVD : Matrix.CompactSVD 4 2 2 where
  U := Matrix.of fun i k ↦ match i.1, k.1 with
    | 1, 0 => 1 / Real.sqrt 17 | 3, 0 => 4 / Real.sqrt 17
    | 0, 1 => 1 / Real.sqrt 10 | 2, 1 => 3 / Real.sqrt 10
    | _, _ => 0
  s := ![Real.sqrt 17, Real.sqrt 10]
  V := Matrix.of fun j k ↦ match j.1, k.1 with
    | 1, 0 => 1 | 0, 1 => 1 | _, _ => 0

private lemma isCompactSVD_tallSliceCompactSVD :
    tallSliceCompactSVD.IsCompactSVD tallSliceCounterexample := by
  have hs17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h17_ne : Real.sqrt 17 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h10_ne : Real.sqrt 10 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;>
      simp [tallSliceCompactSVD, Matrix.mul_apply, Function.swap, Fin.sum_univ_four]
    · field_simp; nlinarith [hs17]
    · field_simp; nlinarith [hs10]
  · ext k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;>
      simp [tallSliceCompactSVD, Matrix.mul_apply, Function.swap, Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [tallSliceCompactSVD]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [tallSliceCounterexample, tallSliceCompactSVD, Matrix.CompactSVD.eval_apply,
        Fin.sum_univ_two, h17_ne, h10_ne]

private lemma isOrderedThinSVD_tallSliceThinSVD :
    (tallSliceCompactSVD.castRank (by decide : 2 = min 4 2)).IsOrderedThinSVD
      tallSliceCounterexample := by
  have hmin : min 4 2 = 2 := by decide
  have hanti2 : Antitone tallSliceCompactSVD.s := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp [tallSliceCompactSVD] at hxy ⊢
    norm_num
  rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
  rcases (Matrix.CompactSVD.isCompactSVD_iff _ _).mp isCompactSVD_tallSliceCompactSVD with
    ⟨hU, hV, hs, heval⟩
  refine ⟨⟨?_, ?_, fun i ↦ hs (Fin.cast hmin i), ?_⟩, fun _ _ hab ↦ hanti2 hab⟩
  · ext k₁ k₂
    have hk := congrFun (congrFun hU (Fin.cast hmin k₁)) (Fin.cast hmin k₂)
    simpa [Matrix.CompactSVD.castRank_U, Matrix.mul_apply, Matrix.one_apply, Fin.cast_inj] using hk
  · ext k₁ k₂
    have hk := congrFun (congrFun hV (Fin.cast hmin k₁)) (Fin.cast hmin k₂)
    simpa [Matrix.CompactSVD.castRank_V, Matrix.mul_apply, Matrix.one_apply, Fin.cast_inj] using hk
  · rw [Matrix.CompactSVD.castRank_eval]; exact heval

/-- `tallSliceCounterexample` has full column rank `2`. -/
theorem tallSliceCounterexample_rank : tallSliceCounterexample.rank = 2 := by
  have hmin : min 4 2 = 2 := by decide
  have hpos2 (x : Fin 2) : 0 < tallSliceCompactSVD.s x := by
    fin_cases x <;> simp [tallSliceCompactSVD]
  rw [← isOrderedThinSVD_tallSliceThinSVD.card_pos_eq_rank]
  have hfilt : (Finset.univ.filter fun i : Fin (min 4 2) ↦
      0 < (tallSliceCompactSVD.castRank (by decide : 2 = min 4 2)).s i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ hpos2 (Fin.cast hmin i)
  rw [hfilt, Finset.card_fin, hmin]

/-- The leading singular value `σ₀` of `tallSliceCounterexample` is `√17`. -/
theorem tallSliceCounterexample_singularValues_zero :
    (tallSliceCounterexample.toEuclideanLin).singularValues 0 = Real.sqrt 17 := by
  simpa [tallSliceCompactSVD] using
    (isOrderedThinSVD_tallSliceThinSVD.singularValues_eq ⟨0, by decide⟩).symm

/-- The second singular value `σ₁` of `tallSliceCounterexample` is `√10`. -/
theorem tallSliceCounterexample_singularValues_one :
    (tallSliceCounterexample.toEuclideanLin).singularValues 1 = Real.sqrt 10 := by
  simpa [tallSliceCompactSVD] using
    (isOrderedThinSVD_tallSliceThinSVD.singularValues_eq ⟨1, by decide⟩).symm

/-- The nuclear norm of `tallSliceCounterexample` is `√17 + √10`. -/
theorem nuclearNorm_tallSliceCounterexample :
    Matrix.nuclearNorm tallSliceCounterexample = Real.sqrt 17 + Real.sqrt 10 := by
  rw [isCompactSVD_tallSliceCompactSVD.nuclearNorm_eq, Fin.sum_univ_two]
  simp [tallSliceCompactSVD]

/-- `nuclearNorm tallSliceCounterexample` strictly exceeds `7` (whereas the naive top `2 × 2` slice
has nuclear norm `2`). -/
theorem seven_lt_nuclearNorm_tallSliceCounterexample :
    7 < Matrix.nuclearNorm tallSliceCounterexample ∧
      Matrix.nuclearNorm
        (tallSliceCounterexample.submatrix (Fin.castLE (by decide : 2 ≤ 4)) id) <
        Matrix.nuclearNorm tallSliceCounterexample := by
  have h17 : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h10 : (3 : ℝ) < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt : 7 < Matrix.nuclearNorm tallSliceCounterexample := by
    rw [nuclearNorm_tallSliceCounterexample]; linarith
  exact ⟨hgt, by rw [nuclearNorm_tallSliceCounterexample_topSlice]; linarith⟩

open scoped Matrix.Norms.Frobenius in
/-- On `tallSliceCounterexample` at `b = 2`, the unreduced rows `2` and `3` land in
`blockOffDiagPart 2 tallSliceCounterexample` with Frobenius norm `5`. -/
theorem frobenius_norm_blockOffDiagPart_tallSliceCounterexample :
    ‖blockOffDiagPart 2 tallSliceCounterexample‖ = 5 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, blockOffDiagPart_apply, tallSliceCounterexample, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]; norm_num

end TallSliceCounterexample

end Papers.arxiv_1903_11543

end
