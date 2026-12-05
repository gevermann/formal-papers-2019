module

public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs

import all Mathlib.Tactic.Hessenberg.Charpoly

/-!
# Deformed Pascal Hessenberg Matrices and Normalized Upper Hessenberg Recurrences

This module formalizes Section 1 and the Hessenberg matrix determinant recurrence of Section 2
from Jishe Feng, Cunqin Shi, and Huani Zhao, *Two deformed Pascal's triangles and its new
properties* (`arXiv:1909.00611`, submitted 2019-09-02, revised 2020-09-26; `main.tex`).

## Main declarations

- **Integer-indexed binomial coefficients**:
  - `Papers.arxiv_1909_00611.intBinom`: integer-indexed binomial coefficient returning `0` on
    negative arguments, avoiding truncated subtraction on `ℕ`.
  - `Papers.arxiv_1909_00611.intBinom_natCast_natCast`,
    `Papers.arxiv_1909_00611.intBinom_add_one_add_one`: agreement with `Nat.choose` on `ℕ` and
    Pascal's recurrence on nonnegative integers.
- **Infinite and finite Pascal matrices**:
  - `Papers.arxiv_1909_00611.pascalEntry`, `Papers.arxiv_1909_00611.pascalMatrix`: entrywise
    Pascal triangle and its `n × n` sequential principal submatrix over any semiring `R`.
  - `Papers.arxiv_1909_00611.isLowerTriangular_pascalMatrix`,
    `Papers.arxiv_1909_00611.det_pascalMatrix`: lower triangularity and unit determinant of
    `pascalMatrix R n`.
- **Deformed Pascal Hessenberg matrix and sequential principal minors**:
  - `Papers.arxiv_1909_00611.deformedPascalEntry`,
    `Papers.arxiv_1909_00611.deformedPascalMatrix`,
    `Papers.arxiv_1909_00611.deformedPascalMinor`: the deformed Pascal upper Hessenberg matrix
    $A$ with $(i, j)$-entry $\binom{i + 1}{j - i + 1}$ (`0`-indexed) and its $n \times n$
    sequential principal minors $A_n = \det A_n$, together with benchmark evaluations $A_0 = 1$,
    $A_1 = 1$, $A_2 = 2$, $A_3 = 5$, $A_4 = 14$.
- **Normalized upper Hessenberg matrices and Laplace determinant recurrence**:
  - `Papers.arxiv_1909_00611.IsNormalizedUpperHessenberg`: upper Hessenberg matrices with unit
    subdiagonal entries $H_{j + 1, j} = 1$, instantiated on `deformedPascalMatrix n` and
    preserved by leading principal submatrices (`IsNormalizedUpperHessenberg.submatrix_castLE`).
  - `Papers.arxiv_1909_00611.det_succ_eq_sum_of_isNormalizedUpperHessenberg`,
    `Papers.arxiv_1909_00611.det_eq_sum_Icc_of_isNormalizedUpperHessenberg`,
    `Papers.arxiv_1909_00611.det_eq_sum_Icc_min_of_isNormalizedUpperHessenberg`: the full Laplace
    determinant recurrence summing up to $n$ (retaining the top-right term $h_{1, n} |H_0|$).
  - `Papers.arxiv_1909_00611.det_eq_sum_Icc_pred_of_topRight_eq_zero`,
    `Papers.arxiv_1909_00611.det_eq_sum_Icc_pred_min_of_topRight_eq_zero`,
    `Papers.arxiv_1909_00611.deformedPascalMinor_eq_sum_Icc_pred`: agreement with the upper
    summation limit $n - 1$ when $n \ge 2$ and $h_{1, n} = 0$, together with the specialization to
    $A_n$.
  - `Papers.arxiv_1909_00611.cyclicPermHessenberg3`,
    `Papers.arxiv_1909_00611.erratum_hessenberg_last_limit_counterexample`,
    `Papers.arxiv_1909_00611.erratum_hessenberg_one_counterexample`: normalized upper Hessenberg
    counterexamples to the literal upper summation limit $n - 1$ at $n = 3$ (when $h_{1, 3} \neq 0$)
    and at $n = 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1909.00611`, revised 2020-09-26):
- Section 1, lines 92–97 (Pascal matrix $P = (\binom{i}{j})_{i, j \ge 0}$):
  `Papers.arxiv_1909_00611.pascalEntry`, `Papers.arxiv_1909_00611.pascalMatrix`,
  `Papers.arxiv_1909_00611.isLowerTriangular_pascalMatrix`,
  `Papers.arxiv_1909_00611.det_pascalMatrix`.
- Section 1, Eq. (1) and lines 97–116 (deformed Pascal Hessenberg matrix $A$ and sequential
  principal minors $A_n = \det (\binom{i + 1}{j - i + 1})_{i, j = 0}^{n - 1}$):
  `Papers.arxiv_1909_00611.intBinom`, `Papers.arxiv_1909_00611.deformedPascalEntry`,
  `Papers.arxiv_1909_00611.deformedPascalMatrix`,
  `Papers.arxiv_1909_00611.deformedPascalMinor`.
- Section 2, lines 163–178 (normalized upper Hessenberg matrices $H_n$):
  `Papers.arxiv_1909_00611.IsNormalizedUpperHessenberg`,
  `Papers.arxiv_1909_00611.isNormalizedUpperHessenberg_deformedPascalMatrix`.
- Section 2, Eq. (4), lines 179–185 (determinant recurrence for $|H_n|$):
  `Papers.arxiv_1909_00611.det_succ_eq_sum_of_isNormalizedUpperHessenberg`,
  `Papers.arxiv_1909_00611.det_eq_sum_Icc_of_isNormalizedUpperHessenberg`,
  `Papers.arxiv_1909_00611.det_eq_sum_Icc_min_of_isNormalizedUpperHessenberg`,
  `Papers.arxiv_1909_00611.det_eq_sum_Icc_pred_of_topRight_eq_zero`,
  `Papers.arxiv_1909_00611.det_eq_sum_Icc_pred_min_of_topRight_eq_zero`,
  `Papers.arxiv_1909_00611.deformedPascalMinor_eq_sum_Icc_pred`.

## Implementation notes

See `README.md` (`## Formalization Notes` §1) for discussion of the summation upper limit in
Section 2, Eq. (4) (`main.tex`, lines 181–185). In the general recurrence for an $n \times n$
normalized upper Hessenberg matrix $H_n$, retaining the $i = n$ summand
$(-1)^{n - 1} h_{1, n} |H_0|$ (with $|H_0| = 1$) gives the exact expansion over $1 \le i \le n$
(`Papers.arxiv_1909_00611.det_eq_sum_Icc_of_isNormalizedUpperHessenberg`). When $n \ge 2$ and
$h_{1, n} = 0$ (which holds for `deformedPascalMatrix n`), the truncated sum over
$1 \le i \le n - 1$ agrees (`Papers.arxiv_1909_00611.det_eq_sum_Icc_pred_of_topRight_eq_zero`);
counterexamples at $n = 3$ and $n = 1$ are recorded in
`Papers.arxiv_1909_00611.erratum_hessenberg_last_limit_counterexample` and
`Papers.arxiv_1909_00611.erratum_hessenberg_one_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_1909_00611

/-! ### 1. Integer-indexed binomial coefficients -/

section IntBinom

/-- Integer-indexed binomial coefficient $\binom{m}{k}$, equal to `Nat.choose m.toNat k.toNat`
for $0 \le m$ and $0 \le k$, and `0` whenever $m < 0$ or $k < 0$. -/
def intBinom (m k : ℤ) : ℤ :=
  if 0 ≤ m ∧ 0 ≤ k then (Nat.choose m.toNat k.toNat : ℤ) else 0

/-- Definitional unfolding of `intBinom`. -/
theorem intBinom_def (m k : ℤ) :
    intBinom m k = if 0 ≤ m ∧ 0 ≤ k then (Nat.choose m.toNat k.toNat : ℤ) else 0 :=
  rfl

@[simp, grind =]
theorem intBinom_natCast_natCast (m k : ℕ) : intBinom m k = (Nat.choose m k : ℤ) := by
  simp [intBinom_def]

/-- `intBinom m k` vanishes whenever $m < 0$. -/
theorem intBinom_of_neg_left {m k : ℤ} (hm : m < 0) : intBinom m k = 0 := by
  rw [intBinom_def, ite_eq_right_iff]
  omega

/-- `intBinom m k` vanishes whenever $k < 0$. -/
theorem intBinom_of_neg_right {m k : ℤ} (hk : k < 0) : intBinom m k = 0 := by
  rw [intBinom_def, ite_eq_right_iff]
  omega

/-- For $0 \le m$, $\binom{m}{0} = 1$. -/
theorem intBinom_zero_right_of_nonneg {m : ℤ} (hm : 0 ≤ m) : intBinom m 0 = 1 := by
  lift m to ℕ using hm
  exact (intBinom_natCast_natCast m 0).trans (by simp)

/-- For $0 \le m$, $\binom{m}{m} = 1$. -/
theorem intBinom_self_of_nonneg {m : ℤ} (hm : 0 ≤ m) : intBinom m m = 1 := by
  lift m to ℕ using hm
  simp

/-- For $0 \le m < k$, $\binom{m}{k} = 0$. -/
theorem intBinom_eq_zero_of_lt {m k : ℤ} (hm : 0 ≤ m) (hmk : m < k) : intBinom m k = 0 := by
  have hk : 0 ≤ k := hm.trans hmk.le
  lift m to ℕ using hm
  lift k to ℕ using hk
  rw [intBinom_natCast_natCast, Nat.choose_eq_zero_of_lt (Int.ofNat_lt.mp hmk), Nat.cast_zero]

/-- Pascal's identity $\binom{m + 1}{k + 1} = \binom{m}{k} + \binom{m}{k + 1}$ for nonnegative
integers $m, k \ge 0$. -/
theorem intBinom_add_one_add_one {m k : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k) :
    intBinom (m + 1) (k + 1) = intBinom m k + intBinom m (k + 1) := by
  lift m to ℕ using hm
  lift k to ℕ using hk
  have h1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
  have h2 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, h2, intBinom_natCast_natCast, intBinom_natCast_natCast, intBinom_natCast_natCast]
  exact_mod_cast Nat.choose_succ_succ m k

end IntBinom

/-! ### 2. Infinite and finite Pascal matrices -/

section PascalMatrix

/-- Entry $(i, j)$ of the infinite lower-triangular Pascal matrix $P = (\binom{i}{j})_{i, j \ge 0}$,
defined explicitly with the guard $j \le i$ matching the source text. -/
def pascalEntry (i j : ℕ) : ℕ :=
  if j ≤ i then Nat.choose i j else 0

/-- Definitional unfolding of `pascalEntry`. -/
theorem pascalEntry_def (i j : ℕ) :
    pascalEntry i j = if j ≤ i then Nat.choose i j else 0 :=
  rfl

@[simp, grind =]
theorem pascalEntry_eq_choose (i j : ℕ) : pascalEntry i j = Nat.choose i j := by
  rw [pascalEntry_def]
  split_ifs with h
  · rfl
  · symm
    exact Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)

/-- For $j \le i$, `pascalEntry i j` equals $\binom{i}{j}$. -/
theorem pascalEntry_of_le {i j : ℕ} (h : j ≤ i) : pascalEntry i j = Nat.choose i j := by
  rw [pascalEntry_def, ite_eq_left_iff]
  intro hnot
  exact absurd h hnot

/-- Above the main diagonal ($i < j$), `pascalEntry i j` vanishes. -/
theorem pascalEntry_of_gt {i j : ℕ} (h : i < j) : pascalEntry i j = 0 := by
  rw [pascalEntry_eq_choose, Nat.choose_eq_zero_of_lt h]

/-- Diagonal entries of the Pascal matrix equal $1$. -/
theorem pascalEntry_diag (i : ℕ) : pascalEntry i i = 1 := by
  simp

/-- Initial-column entries of the Pascal matrix equal $1$. -/
theorem pascalEntry_zero_right (i : ℕ) : pascalEntry i 0 = 1 := by
  simp

/-- The $n \times n$ sequential principal submatrix of the Pascal matrix over a semiring `R`,
with $(i, j)$-entry $\binom{i}{j}$. -/
def pascalMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ (Nat.choose (i : ℕ) (j : ℕ) : R)

/-- Definitional unfolding of `pascalMatrix`. -/
theorem pascalMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    pascalMatrix R n = Matrix.of fun i j : Fin n ↦ (Nat.choose (i : ℕ) (j : ℕ) : R) :=
  rfl

@[simp, grind =]
theorem pascalMatrix_apply {R : Type*} [Semiring R] {n : ℕ} (i j : Fin n) :
    pascalMatrix R n i j = (Nat.choose (i : ℕ) (j : ℕ) : R) :=
  rfl

/-- Every finite Pascal matrix `pascalMatrix R n` is lower triangular
(`Matrix.BlockTriangular _ OrderDual.toDual`). -/
theorem isLowerTriangular_pascalMatrix (R : Type*) [Semiring R] (n : ℕ) :
    (pascalMatrix R n).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
  rw [pascalMatrix_apply, Nat.choose_eq_zero_of_lt hij', Nat.cast_zero]

/-- Every finite Pascal matrix over a commutative ring has determinant $1$. -/
@[simp]
theorem det_pascalMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (pascalMatrix R n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_pascalMatrix R n)]
  simp

end PascalMatrix

/-! ### 3. Deformed Pascal Hessenberg matrix and sequential principal minors -/

section DeformedPascalMatrix

/-- Entry $(i, j)$ (`0`-indexed) of the infinite deformed Pascal Hessenberg matrix $A$,
given by $\binom{i + 1}{j - i + 1}$ via `intBinom`. -/
def deformedPascalEntry (i j : ℕ) : ℤ :=
  intBinom ((i : ℤ) + 1) ((j : ℤ) - (i : ℤ) + 1)

/-- Definitional unfolding of `deformedPascalEntry`. -/
theorem deformedPascalEntry_def (i j : ℕ) :
    deformedPascalEntry i j = intBinom ((i : ℤ) + 1) ((j : ℤ) - (i : ℤ) + 1) :=
  rfl

/-- Strictly below the subdiagonal ($j + 1 < i$), `deformedPascalEntry i j` vanishes. -/
theorem deformedPascalEntry_of_lt {i j : ℕ} (h : j + 1 < i) : deformedPascalEntry i j = 0 := by
  rw [deformedPascalEntry_def]
  apply intBinom_of_neg_right
  omega

/-- Every subdiagonal entry $(j + 1, j)$ of the deformed Pascal matrix equals
$\binom{j + 2}{0} = 1$. -/
theorem deformedPascalEntry_subdiag (j : ℕ) : deformedPascalEntry (j + 1) j = 1 := by
  rw [deformedPascalEntry_def]
  have hsub : ((j : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) = 0 := by push_cast; ring
  rw [hsub]
  exact intBinom_zero_right_of_nonneg (by positivity)

/-- On and above the subdiagonal ($i \le j + 1$), `deformedPascalEntry i j` equals the natural
binomial coefficient $\binom{i + 1}{j + 1 - i}$. -/
theorem deformedPascalEntry_of_le {i j : ℕ} (h : i ≤ j + 1) :
    deformedPascalEntry i j = (Nat.choose (i + 1) (j + 1 - i) : ℤ) := by
  rw [deformedPascalEntry_def]
  have h1 : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
  have h2 : ((j : ℤ) - (i : ℤ) + 1) = ((j + 1 - i : ℕ) : ℤ) := by omega
  rw [h1, h2, intBinom_natCast_natCast]

/-- For $2i < j$, `deformedPascalEntry i j` vanishes because $j - i + 1 > i + 1$. -/
theorem deformedPascalEntry_of_gt {i j : ℕ} (h : 2 * i < j) : deformedPascalEntry i j = 0 := by
  rw [deformedPascalEntry_def]
  apply intBinom_eq_zero_of_lt
  · positivity
  · omega

/-- The $n \times n$ sequential principal submatrix $A_n$ of the deformed Pascal Hessenberg
matrix $A$, with $(i, j)$-entry `deformedPascalEntry i j`. -/
def deformedPascalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j : Fin n ↦ deformedPascalEntry i j

/-- Definitional unfolding of `deformedPascalMatrix`. -/
theorem deformedPascalMatrix_def (n : ℕ) :
    deformedPascalMatrix n = Matrix.of fun i j : Fin n ↦ deformedPascalEntry i j :=
  rfl

@[simp, grind =]
theorem deformedPascalMatrix_apply {n : ℕ} (i j : Fin n) :
    deformedPascalMatrix n i j = deformedPascalEntry i j :=
  rfl

/-- Leading $k \times k$ sequential principal submatrices of `deformedPascalMatrix n` coincide
with `deformedPascalMatrix k`. -/
@[simp, grind =]
theorem submatrix_castLE_deformedPascalMatrix {k n : ℕ} (h : k ≤ n) :
    (deformedPascalMatrix n).submatrix (Fin.castLE h) (Fin.castLE h) =
      deformedPascalMatrix k := by
  ext i j
  simp

/-- The $n$-th sequential principal minor $A_n = \det A_n$ of the deformed Pascal Hessenberg
matrix $A$. -/
def deformedPascalMinor (n : ℕ) : ℤ :=
  (deformedPascalMatrix n).det

/-- Definitional unfolding of `deformedPascalMinor`. -/
theorem deformedPascalMinor_def (n : ℕ) :
    deformedPascalMinor n = (deformedPascalMatrix n).det :=
  rfl

/-- For $k \le n$, `deformedPascalMinor k` is the determinant of the leading $k \times k$
sequential principal submatrix of `deformedPascalMatrix n`. -/
theorem deformedPascalMinor_eq_det_submatrix {k n : ℕ} (h : k ≤ n) :
    deformedPascalMinor k =
      ((deformedPascalMatrix n).submatrix (Fin.castLE h) (Fin.castLE h)).det := by
  rw [submatrix_castLE_deformedPascalMatrix, deformedPascalMinor_def]

/-- The $0$-th sequential principal minor $A_0$ equals $1$. -/
@[simp]
theorem deformedPascalMinor_zero : deformedPascalMinor 0 = 1 := by
  rw [deformedPascalMinor_def, Matrix.det_isEmpty]

/-- The $1$-st sequential principal minor $A_1$ equals $1$. -/
@[simp]
theorem deformedPascalMinor_one : deformedPascalMinor 1 = 1 := by
  decide

/-- The $2$-nd sequential principal minor $A_2$ equals $2$. -/
theorem deformedPascalMinor_two : deformedPascalMinor 2 = 2 := by
  decide

/-- The $3$-rd sequential principal minor $A_3$ equals $5$. -/
theorem deformedPascalMinor_three : deformedPascalMinor 3 = 5 := by
  decide

/-- The $4$-th sequential principal minor $A_4$ equals $14$. -/
theorem deformedPascalMinor_four : deformedPascalMinor 4 = 14 := by
  decide

end DeformedPascalMatrix

/-! ### 4. Normalized upper Hessenberg matrices and Laplace determinant recurrence -/

section NormalizedUpperHessenberg

/-- An $n \times n$ matrix $H$ is a normalized upper Hessenberg matrix if it is upper Hessenberg
(`H i j = 0` for `j + 1 < i`) and every subdiagonal entry equals `1` (`H (j + 1) j = 1`). -/
def IsNormalizedUpperHessenberg {R : Type*} [Zero R] [One R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) : Prop :=
  H.IsUpperHessenberg ∧ ∀ j : Fin n, (h : (j : ℕ) + 1 < n) → H ⟨(j : ℕ) + 1, h⟩ j = 1

/-- Definitional unfolding of `IsNormalizedUpperHessenberg`. -/
theorem isNormalizedUpperHessenberg_def {R : Type*} [Zero R] [One R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) :
    IsNormalizedUpperHessenberg H ↔
      H.IsUpperHessenberg ∧ ∀ j : Fin n, (h : (j : ℕ) + 1 < n) → H ⟨(j : ℕ) + 1, h⟩ j = 1 :=
  Iff.rfl

/-- Every normalized upper Hessenberg matrix is upper Hessenberg. -/
theorem IsNormalizedUpperHessenberg.isUpperHessenberg {R : Type*} [Zero R] [One R] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H) :
    H.IsUpperHessenberg :=
  hH.1

/-- Every subdiagonal entry of a normalized upper Hessenberg matrix equals `1`. -/
theorem IsNormalizedUpperHessenberg.subdiag_eq_one {R : Type*} [Zero R] [One R] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H)
    (j : Fin n) (h : (j : ℕ) + 1 < n) :
    H ⟨(j : ℕ) + 1, h⟩ j = 1 :=
  hH.2 j h

/-- Leading $k \times k$ principal submatrices preserve `IsNormalizedUpperHessenberg`. -/
theorem IsNormalizedUpperHessenberg.submatrix_castLE {R : Type*} [Zero R] [One R] {k n : ℕ}
    (h : k ≤ n) {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H) :
    IsNormalizedUpperHessenberg (H.submatrix (Fin.castLE h) (Fin.castLE h)) := by
  refine ⟨Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
  · exact Matrix.isUpperHessenberg_fin_iff.mp hH.1 (Fin.castLE h i) (Fin.castLE h j) hij
  · simpa using hH.2 (Fin.castLE h j) (hj.trans_le h)

/-- Every `deformedPascalMatrix n` is upper Hessenberg. -/
theorem isUpperHessenberg_deformedPascalMatrix (n : ℕ) :
    (deformedPascalMatrix n).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ by
    rw [deformedPascalMatrix_apply]
    exact deformedPascalEntry_of_lt hij

/-- Every `deformedPascalMatrix n` is a normalized upper Hessenberg matrix. -/
theorem isNormalizedUpperHessenberg_deformedPascalMatrix (n : ℕ) :
    IsNormalizedUpperHessenberg (deformedPascalMatrix n) :=
  ⟨isUpperHessenberg_deformedPascalMatrix n, fun j _ ↦ by
    rw [deformedPascalMatrix_apply]
    exact deformedPascalEntry_subdiag j⟩

private theorem hessTerm_congr {R : Type*} [CommRing R] {n a b e₁ e₂ : ℕ}
    (H : Matrix (Fin n) (Fin n) R) (ha : a < n) (hb : b < n)
    (ha' : a ≤ n) (hb' : b ≤ n) (he : e₁ = e₂) (hab : a = b) (j : Fin n) :
    (-1 : R) ^ e₁ * H ⟨a, ha⟩ j * (H.submatrix (Fin.castLE ha') (Fin.castLE ha')).det =
      (-1 : R) ^ e₂ * H ⟨b, hb⟩ j * (H.submatrix (Fin.castLE hb') (Fin.castLE hb')).det := by
  subst he hab
  rfl

/-- Last-column Laplace expansion recurrence for the determinant of an $(m + 1) \times (m + 1)$
normalized upper Hessenberg matrix over any commutative ring `R`:
$$\det H = \sum_{k = 0}^m (-1)^k H_{m - k, m} \det H_{m - k}.$$ -/
theorem det_succ_eq_sum_of_isNormalizedUpperHessenberg {R : Type*} [CommRing R] {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hH : IsNormalizedUpperHessenberg H) :
    H.det = ∑ k ∈ Finset.range (m + 1),
      (-1 : R) ^ k * H ⟨m - k, by omega⟩ (Fin.last m) *
        (H.submatrix (Fin.castLE (by omega : m - k ≤ m + 1))
          (Fin.castLE (by omega))).det := by
  let f : ℕ → R := fun r ↦
    if hr : r ≤ m then
      (-1 : R) ^ (m - r) * H ⟨r, Nat.lt_succ_of_le hr⟩ (Fin.last m) *
        (H.submatrix (Fin.castLE (Nat.le_succ_of_le hr))
          (Fin.castLE (Nat.le_succ_of_le hr))).det
    else 0
  rw [Mathlib.Tactic.Hessenberg.det_eq_sum_of_isUpperHessenberg H hH.isUpperHessenberg]
  have hsum :
      (∑ i : Fin m,
        H i.castSucc (Fin.last m) *
          ((H.leadingBlock i.castSucc.isLt.le).det *
            ∏ j ∈ Finset.Ici i, -H j.succ j.castSucc)) =
      ∑ r ∈ Finset.range m, f r := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod : (∏ j ∈ Finset.Ici i, -H j.succ j.castSucc) = (-1 : R) ^ (m - (i : ℕ)) := by
      have hones : ∀ j ∈ Finset.Ici i, -H j.succ j.castSucc = (-1 : R) := fun j _ ↦ by
        have hsub : H j.succ j.castSucc = 1 := hH.subdiag_eq_one j.castSucc (by simp)
        exact congrArg Neg.neg hsub
      rw [Finset.prod_congr rfl hones, Finset.prod_const, Fin.card_Ici]
    rw [hprod]
    have hi : (i : ℕ) ≤ m := i.isLt.le
    dsimp [f]
    split_ifs
    change H ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ (Fin.last m) *
        ((H.submatrix (Fin.castLE (Nat.le_succ_of_le hi))
          (Fin.castLE (Nat.le_succ_of_le hi))).det * (-1 : R) ^ (m - (i : ℕ))) = _
    ring
  have htop : H (Fin.last m) (Fin.last m) * (H.leadingBlock m.le_succ).det = f m := by
    dsimp [f]
    split_ifs
    · rw [Nat.sub_self, pow_zero, one_mul]
      rfl
    · omega
  rw [hsum, htop, add_comm, ← Finset.sum_range_succ]
  symm
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  dsimp [f]
  split_ifs
  exact hessTerm_congr H _ _ _ _ (by omega) (by omega) (Fin.last m)

/-- Exact `1`-indexed determinant recurrence for an $n \times n$ normalized upper Hessenberg
matrix ($1 \le n$) over any commutative ring `R`, summing over $i \in \{1, \dots, n\}$:
$$\det H = \sum_{i = 1}^n (-1)^{i - 1} H_{n - i, n - 1} \det H_{n - i}.$$ -/
theorem det_eq_sum_Icc_of_isNormalizedUpperHessenberg {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H) :
    H.det = ∑ i ∈ (Finset.Icc 1 n).attach,
      (-1 : R) ^ (i.1 - 1) *
        H ⟨n - i.1, by have := (Finset.mem_Icc.mp i.2).1; omega⟩ ⟨n - 1, by omega⟩ *
        (H.submatrix (Fin.castLE (by omega : n - i.1 ≤ n)) (Fin.castLE (by omega))).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [det_succ_eq_sum_of_isNormalizedUpperHessenberg hH]
  symm
  refine Finset.sum_bij (fun i _ ↦ i.1 - 1) ?_ ?_ ?_ ?_
  · intro i _
    have hi := Finset.mem_Icc.mp i.2
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ _ i₂ _ h
    ext
    have h1 := Finset.mem_Icc.mp i₁.2
    have h2 := Finset.mem_Icc.mp i₂.2
    omega
  · intro k hk
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    refine ⟨⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact Nat.add_sub_cancel k 1
  · intro i _
    have hi := Finset.mem_Icc.mp i.2
    have hsub : m + 1 - i.1 = m - (i.1 - 1) := by omega
    have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
    rw [hlast]
    exact hessTerm_congr H _ _ _ _ rfl hsub (Fin.last m)

/-- Unattached `1`-indexed determinant recurrence summing directly over `i ∈ Finset.Icc 1 n`
(with index guard `min (n - i) (n - 1)`, equal to `n - i` for every `1 ≤ i ≤ n`). -/
theorem det_eq_sum_Icc_min_of_isNormalizedUpperHessenberg {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H) :
    H.det = ∑ i ∈ Finset.Icc 1 n,
      (-1 : R) ^ (i - 1) * H ⟨min (n - i) (n - 1), by omega⟩ ⟨n - 1, by omega⟩ *
        (H.submatrix (Fin.castLE (by omega : n - i ≤ n)) (Fin.castLE (by omega))).det := by
  rw [det_eq_sum_Icc_of_isNormalizedUpperHessenberg hn hH, ← Finset.sum_attach (Finset.Icc 1 n)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
  have hmin : min (n - i.1) (n - 1) = n - i.1 := by omega
  simp only [hmin]

/-- When $2 \le n$ and the top-right entry $H_{0, n - 1}$ vanishes, the $i = n$ summand drops out
and $\det H$ agrees with the truncated sum over $i \in \{1, \dots, n - 1\}$. -/
theorem det_eq_sum_Icc_pred_of_topRight_eq_zero
    {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) R}
    (hH : IsNormalizedUpperHessenberg H) (htop : H ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 0) :
    H.det = ∑ i ∈ (Finset.Icc 1 (n - 1)).attach,
      (-1 : R) ^ (i.1 - 1) *
        H ⟨n - i.1, by have := (Finset.mem_Icc.mp i.2).1; omega⟩ ⟨n - 1, by omega⟩ *
        (H.submatrix (Fin.castLE (by omega : n - i.1 ≤ n)) (Fin.castLE (by omega))).det := by
  rw [det_eq_sum_Icc_min_of_isNormalizedUpperHessenberg (by omega : 1 ≤ n) hH]
  have hins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hins, Finset.sum_insert hnotmem]
  have hzero : (-1 : R) ^ (n - 1) * H ⟨min (n - n) (n - 1), by omega⟩ ⟨n - 1, by omega⟩ *
      (H.submatrix (Fin.castLE (by omega : n - n ≤ n)) (Fin.castLE (by omega))).det = 0 := by
    have hidx : (⟨min (n - n) (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := by ext; simp
    rw [hidx, htop, mul_zero, zero_mul]
  rw [hzero, zero_add, ← Finset.sum_attach (Finset.Icc 1 (n - 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
  have hmin : min (n - i.1) (n - 1) = n - i.1 := by omega
  simp only [hmin]

/-- Unattached form of `det_eq_sum_Icc_pred_of_topRight_eq_zero` summing directly over
`i ∈ Finset.Icc 1 (n - 1)` when $2 \le n$ and $H_{0, n - 1} = 0$. -/
theorem det_eq_sum_Icc_pred_min_of_topRight_eq_zero
    {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) R}
    (hH : IsNormalizedUpperHessenberg H) (htop : H ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 0) :
    H.det = ∑ i ∈ Finset.Icc 1 (n - 1),
      (-1 : R) ^ (i - 1) * H ⟨min (n - i) (n - 1), by omega⟩ ⟨n - 1, by omega⟩ *
        (H.submatrix (Fin.castLE (by omega : n - i ≤ n)) (Fin.castLE (by omega))).det := by
  rw [det_eq_sum_Icc_pred_of_topRight_eq_zero hn hH htop,
    ← Finset.sum_attach (Finset.Icc 1 (n - 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
  have hmin : min (n - i.1) (n - 1) = n - i.1 := by omega
  simp only [hmin]

/-- Specialization to `deformedPascalMinor`: for every $n \ge 2$, the top-right entry of
`deformedPascalMatrix n` is $\binom{1}{n} = 0$, so `deformedPascalMinor n` satisfies the
recurrence summing over $i \in \{1, \dots, n - 1\}$. -/
theorem deformedPascalMinor_eq_sum_Icc_pred {n : ℕ} (hn : 2 ≤ n) :
    deformedPascalMinor n = ∑ i ∈ (Finset.Icc 1 (n - 1)).attach,
      (-1 : ℤ) ^ (i.1 - 1) *
        deformedPascalEntry (n - i.1) (n - 1) *
        deformedPascalMinor (n - i.1) := by
  rw [deformedPascalMinor_def,
    det_eq_sum_Icc_pred_of_topRight_eq_zero hn
      (isNormalizedUpperHessenberg_deformedPascalMatrix n)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deformedPascalMatrix_apply, submatrix_castLE_deformedPascalMatrix, deformedPascalMinor_def]
  · rw [deformedPascalMatrix_apply]
    exact deformedPascalEntry_of_gt (by dsimp; omega)

/-! ### 5. Counterexamples to the truncated upper summation limit -/

/-- The $3 \times 3$ cyclic-permutation normalized upper Hessenberg matrix over `ℤ` with
subdiagonal `1`s at $(1, 0)$ and $(2, 1)$, top-right entry `1` at $(0, 2)$, and `0` elsewhere. -/
def cyclicPermHessenberg3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦
    if (i : ℕ) = (j : ℕ) + 1 then 1
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then 1
    else 0

/-- Definitional unfolding of `cyclicPermHessenberg3`. -/
theorem cyclicPermHessenberg3_def :
    cyclicPermHessenberg3 = Matrix.of fun i j : Fin 3 ↦
      if (i : ℕ) = (j : ℕ) + 1 then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then 1
      else 0 :=
  rfl

@[simp, grind =]
theorem cyclicPermHessenberg3_apply (i j : Fin 3) :
    cyclicPermHessenberg3 i j =
      if (i : ℕ) = (j : ℕ) + 1 then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then 1
      else 0 :=
  rfl

/-- `cyclicPermHessenberg3` is a normalized upper Hessenberg matrix. -/
theorem isNormalizedUpperHessenberg_cyclicPermHessenberg3 :
    IsNormalizedUpperHessenberg cyclicPermHessenberg3 := by
  refine ⟨Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ ?_, fun j _ ↦ ?_⟩
  · rw [cyclicPermHessenberg3_apply]
    split_ifs <;> omega
  · rw [cyclicPermHessenberg3_apply, ite_eq_left_iff]
    intro h
    exact absurd rfl h

/-- `cyclicPermHessenberg3` has determinant $1$. -/
theorem det_cyclicPermHessenberg3 : cyclicPermHessenberg3.det = 1 := by
  decide

/-- Counterexample at $n = 3$: `cyclicPermHessenberg3` is a normalized upper Hessenberg matrix
with determinant $1$, whereas the literal sum up to $n - 1 = 2$ evaluates to $0$ because it omits
the $i = 3$ top-right term $(-1)^2 H_{0, 2} \det H_0 = 1$. -/
theorem erratum_hessenberg_last_limit_counterexample :
    IsNormalizedUpperHessenberg cyclicPermHessenberg3 ∧
      (∑ i ∈ (Finset.Icc 1 (3 - 1)).attach,
        (-1 : ℤ) ^ (i.1 - 1) *
          cyclicPermHessenberg3 ⟨3 - i.1, by have := (Finset.mem_Icc.mp i.2).1; omega⟩
            ⟨3 - 1, by decide⟩ *
          (cyclicPermHessenberg3.submatrix
            (Fin.castLE (by omega : 3 - i.1 ≤ 3)) (Fin.castLE (by omega))).det) = 0 ∧
      cyclicPermHessenberg3.det ≠
        ∑ i ∈ (Finset.Icc 1 (3 - 1)).attach,
          (-1 : ℤ) ^ (i.1 - 1) *
            cyclicPermHessenberg3 ⟨3 - i.1, by have := (Finset.mem_Icc.mp i.2).1; omega⟩
              ⟨3 - 1, by decide⟩ *
            (cyclicPermHessenberg3.submatrix
              (Fin.castLE (by omega : 3 - i.1 ≤ 3)) (Fin.castLE (by omega))).det := by
  refine ⟨isNormalizedUpperHessenberg_cyclicPermHessenberg3, ?_, ?_⟩
  · decide
  · rw [det_cyclicPermHessenberg3]
    decide

/-- Counterexample at $n = 1$: `deformedPascalMatrix 1` is a normalized upper Hessenberg matrix
with determinant $1$, whereas the literal sum over `Finset.Icc 1 (1 - 1)` is empty and evaluates
to $0$. -/
theorem erratum_hessenberg_one_counterexample :
    IsNormalizedUpperHessenberg (deformedPascalMatrix 1) ∧
      (∑ i ∈ (Finset.Icc 1 (1 - 1)).attach,
        (-1 : ℤ) ^ (i.1 - 1) *
          (deformedPascalMatrix 1) ⟨1 - i.1, by have := (Finset.mem_Icc.mp i.2).1; omega⟩
            ⟨1 - 1, by decide⟩ *
          ((deformedPascalMatrix 1).submatrix
            (Fin.castLE (by omega : 1 - i.1 ≤ 1)) (Fin.castLE (by omega))).det) = 0 ∧
      (deformedPascalMatrix 1).det ≠
        ∑ i ∈ (Finset.Icc 1 (1 - 1)).attach,
          (-1 : ℤ) ^ (i.1 - 1) *
            (deformedPascalMatrix 1) ⟨1 - i.1, by have := (Finset.mem_Icc.mp i.2).1; omega⟩
              ⟨1 - 1, by decide⟩ *
            ((deformedPascalMatrix 1).submatrix
              (Fin.castLE (by omega : 1 - i.1 ≤ 1)) (Fin.castLE (by omega))).det := by
  refine ⟨isNormalizedUpperHessenberg_deformedPascalMatrix 1, ?_, ?_⟩
  · decide
  · have hdet : (deformedPascalMatrix 1).det = 1 := deformedPascalMinor_one
    rw [hdet]
    decide

end NormalizedUpperHessenberg

end Papers.arxiv_1909_00611

end
