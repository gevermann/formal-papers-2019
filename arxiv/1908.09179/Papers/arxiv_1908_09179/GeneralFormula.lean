module

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_1908_09179.Commutators
public import Papers.arxiv_1908_09179.QuasiLowerTriangular
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Matrices $S$, $U_b$, Column Vectors $H_c$, $e_j$, and the General Copeland Identity

This module constructs the shift matrix $S$, the lower-triangular commutator matrix $U_b$, the
power column vector $H_c$, the standard basis vectors $e_j$, and the top-rows equivalence relation
$A \equiv_k B$, and proves the general noncommutative identity
\[
  (ba)^n = e_0^T (U_b S)^n H_1
\]
for all $n \in \mathbb{N}$ and $m \in \mathbb{N} \cup \{\infty\}$ with $n < m$, valid uniformly
for both finite and countably infinite matrices. In the finite case, $S$ is identified with
`TauCeti.superdiagonalShift m`.

## Main declarations

* `Papers.arxiv_1908_09179.shiftMat`, `Papers.arxiv_1908_09179.shiftMatQlt`,
  `Papers.arxiv_1908_09179.ringEquivMatrixFin_shiftMatQlt`: the shift matrix
  $S = ([j = i + 1])_{0 \le i, j < m}$, its `QuasiLowerTriangular` bundle, and its identification
  with `TauCeti.superdiagonalShift m` for finite $m$.
* `Papers.arxiv_1908_09179.commMat`, `Papers.arxiv_1908_09179.commMatQlt`,
  `Papers.arxiv_1908_09179.commMatFin`: the lower-triangular matrix
  $U_b = (\binom{i}{j} \mathrm{ad}_a^{i-j}(b))_{i \ge j}$, its `QuasiLowerTriangular` bundle, and
  its `Fin m × Fin m` counterpart.
* `Papers.arxiv_1908_09179.powVec`, `Papers.arxiv_1908_09179.powVecFin`: the column vector
  $H_c = (a^i c)_{0 \le i < m}$.
* `Papers.arxiv_1908_09179.stdVec`, `Papers.arxiv_1908_09179.stdRow`,
  `Papers.arxiv_1908_09179.stdRowFin`: the standard basis column vector $e_j$ and its transpose
  row vector $e_j^T$.
* `Papers.arxiv_1908_09179.stdRow_qltMul_apply`, `Papers.arxiv_1908_09179.stdRow_qltMul_eq_sum`:
  row extraction and row expansion formulas for $e_i^T A$.
* `Papers.arxiv_1908_09179.stdRow_qltMul_shiftMat`,
  `Papers.arxiv_1908_09179.stdRow_qltMul_shiftMat_powVec`,
  `Papers.arxiv_1908_09179.shiftMat_qltMul_powVec_top`: shift action on $e_u^T$ and $H_c$.
* `Papers.arxiv_1908_09179.commMat_qltMul_powVec`: commutator matrix action $U_b H_c = H_{bc}$.
* `Papers.arxiv_1908_09179.RowEquiv`, `Papers.arxiv_1908_09179.rowEquiv_commMat_qltMul`,
  `Papers.arxiv_1908_09179.rowEquiv_shiftMat_qltMul`,
  `Papers.arxiv_1908_09179.rowEquiv_shiftMat_powVec`,
  `Papers.arxiv_1908_09179.rowEquiv_commMat_shiftMat_pow_powVec`: top-rows equivalence
  $A \equiv_k B$ and its invariance under $U_b$ and $S$.
* `Papers.arxiv_1908_09179.pow_mul_eq_stdRow_qltMul_pow_powVec`,
  `Papers.arxiv_1908_09179.pow_mul_eq_stdRow_mul_pow_powVec_fin`: the general identity
  $(ba)^n = e_0^T (U_b S)^n H_1$ in full generality ($m \in \mathbb{N} \cup \{\infty\}$) and
  specialized to standard finite Mathlib matrices `Matrix (Fin m) (Fin m) L`.
* `Papers.arxiv_1908_09179.not_isKLowerTriangular_ell_sub_one_counterexample`: counterexample to
  the minor sign slip $(\ell - 1)$ vs $(1 - \ell)$ in Proposition 2.3.

## Source correspondence

Corresponds to Darij Grinberg, *Commutators, matrices and an identity of Copeland*
(`arXiv:1908.09179v1`):
* Subsection 2.3 / Proposition 2.3:
  `Papers.arxiv_1908_09179.not_isKLowerTriangular_ell_sub_one_counterexample` (sharp parameter
  `1 - ℓ` in `Papers.arxiv_1908_09179.isKLowerTriangular_of_finite_cols`; see `README.md`).
* Subsection 2.4: `Papers.arxiv_1908_09179.shiftMat`, `Papers.arxiv_1908_09179.commMat`,
  `Papers.arxiv_1908_09179.powVec`, `Papers.arxiv_1908_09179.stdVec`,
  `Papers.arxiv_1908_09179.stdRow`.
* Theorem 2.7: `Papers.arxiv_1908_09179.pow_mul_eq_stdRow_qltMul_pow_powVec` and
  `Papers.arxiv_1908_09179.pow_mul_eq_stdRow_mul_pow_powVec_fin`.
* Example 2.8 ($m = 3$, $n = 2$): `Papers.arxiv_1908_09179.example_m3_n2`.
* Proposition 3.1: `Papers.arxiv_1908_09179.shiftMat_qltMul_powVec_top`.
* Propositions 3.2 and 3.8: `Papers.arxiv_1908_09179.commMat_qltMul_powVec`.
* Lemma 3.5: `Papers.arxiv_1908_09179.stdRow_qltMul_apply`.
* Lemma 3.6: `Papers.arxiv_1908_09179.stdRow_qltMul_eq_sum`,
  `Papers.arxiv_1908_09179.stdRow_qltMul_eq_sum_fin`,
  `Papers.arxiv_1908_09179.stdRow_qltMul_eq_finsum_apply`.
* Proposition 3.7: `Papers.arxiv_1908_09179.stdRow_qltMul_shiftMat` (a) and
  `Papers.arxiv_1908_09179.stdRow_qltMul_shiftMat_powVec` (b).
* Definition 3.9: `Papers.arxiv_1908_09179.RowEquiv`.
* Lemma 3.10: `Papers.arxiv_1908_09179.rowEquiv_commMat_qltMul`.
* Lemma 3.11: `Papers.arxiv_1908_09179.rowEquiv_shiftMat_qltMul`.
* Lemma 3.12: `Papers.arxiv_1908_09179.rowEquiv_shiftMat_powVec`.
* Lemma 3.13: `Papers.arxiv_1908_09179.rowEquiv_commMat_shiftMat_pow_powVec`.
-/

public section

open Matrix

namespace Papers.arxiv_1908_09179

section Definitions

variable {L : Type*} [Ring L]

/-- The $m \times m$ shift matrix $S = ([j = i + 1])_{0 \le i < m,\, 0 \le j < m}$ over `L`. -/
@[expose]
def shiftMat (m : ℕ∞) : Matrix (MatrixDim m) (MatrixDim m) L :=
  Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0

/-- Definitional unfolding lemma for `shiftMat`. -/
theorem shiftMat_def (m : ℕ∞) :
    shiftMat (L := L) m = Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem shiftMat_apply (m : ℕ∞) (i j : MatrixDim m) :
    shiftMat (L := L) m i j = if j.val = i.val + 1 then 1 else 0 := rfl

/-- The shift matrix `shiftMat m` is `(-1)`-lower-triangular. -/
theorem isKLowerTriangular_shiftMat (m : ℕ∞) :
    IsKLowerTriangular (-1) (shiftMat (L := L) m) := by
  intro i j hij
  rw [shiftMat_apply, ite_eq_right_iff]
  omega

/-- The shift matrix `shiftMat m` is quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_shiftMat (m : ℕ∞) :
    IsQuasiLowerTriangular (shiftMat (L := L) m) :=
  ⟨-1, isKLowerTriangular_shiftMat m⟩

/-- The shift matrix $S$ as an element of `QuasiLowerTriangular m L`. -/
@[expose]
def shiftMatQlt (m : ℕ∞) : QuasiLowerTriangular m L :=
  QuasiLowerTriangular.ofMatrix (shiftMat m) (isQuasiLowerTriangular_shiftMat m)

@[simp, grind =]
theorem shiftMatQlt_apply (m : ℕ∞) (i j : MatrixDim m) :
    shiftMatQlt (L := L) m i j = if j.val = i.val + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem toMatrix_shiftMatQlt (m : ℕ∞) : (shiftMatQlt (L := L) m).toMatrix = shiftMat m := rfl

/-- For finite `m : ℕ`, `QuasiLowerTriangular.ringEquivMatrixFin m` maps `shiftMatQlt (m : ℕ∞)`
to `TauCeti.superdiagonalShift m`. -/
@[simp]
theorem ringEquivMatrixFin_shiftMatQlt (m : ℕ) :
    QuasiLowerTriangular.ringEquivMatrixFin m (shiftMatQlt (L := L) (m : ℕ∞)) =
      TauCeti.superdiagonalShift m := by
  ext i j
  simp [TauCeti.superdiagonalShift_apply]

/-- The $m \times m$ lower-triangular commutator matrix $U_b$ with $(i, j)$-entry
$\binom{i}{j} \mathrm{ad}_a^{i - j}(b)$ for $i \ge j$ and $0$ for $i < j$. -/
@[expose]
def commMat (m : ℕ∞) (a b : L) : Matrix (MatrixDim m) (MatrixDim m) L :=
  Matrix.of fun i j ↦ if j.val ≤ i.val then (i.val.choose j.val : L) * (adOp a)^[i.val - j.val] b
    else 0

/-- Definitional unfolding lemma for `commMat`. -/
theorem commMat_def (m : ℕ∞) (a b : L) :
    commMat m a b = Matrix.of fun i j ↦
      if j.val ≤ i.val then (i.val.choose j.val : L) * (adOp a)^[i.val - j.val] b else 0 := rfl

@[simp, grind =]
theorem commMat_apply (m : ℕ∞) (a b : L) (i j : MatrixDim m) :
    commMat m a b i j =
      if j.val ≤ i.val then (i.val.choose j.val : L) * (adOp a)^[i.val - j.val] b else 0 := rfl

/-- The finite $m \times m$ commutator matrix $U_b$ on `Fin m` over `L`. -/
@[expose]
def commMatFin (m : ℕ) (a b : L) : Matrix (Fin m) (Fin m) L :=
  Matrix.of fun i j ↦ if j.val ≤ i.val then (i.val.choose j.val : L) * (adOp a)^[i.val - j.val] b
    else 0

/-- Definitional unfolding lemma for `commMatFin`. -/
theorem commMatFin_def (m : ℕ) (a b : L) :
    commMatFin m a b = Matrix.of fun i j ↦
      if j.val ≤ i.val then (i.val.choose j.val : L) * (adOp a)^[i.val - j.val] b else 0 := rfl

@[simp, grind =]
theorem commMatFin_apply (m : ℕ) (a b : L) (i j : Fin m) :
    commMatFin m a b i j =
      if j.val ≤ i.val then (i.val.choose j.val : L) * (adOp a)^[i.val - j.val] b else 0 := rfl

/-- The commutator matrix `commMat m a b` is `0`-lower-triangular (lower-triangular). -/
theorem isKLowerTriangular_commMat (m : ℕ∞) (a b : L) :
    IsKLowerTriangular 0 (commMat m a b) := by
  intro i j hij
  rw [commMat_apply, ite_eq_right_iff]
  omega

/-- The commutator matrix `commMat m a b` is quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_commMat (m : ℕ∞) (a b : L) :
    IsQuasiLowerTriangular (commMat m a b) :=
  ⟨0, isKLowerTriangular_commMat m a b⟩

/-- The commutator matrix $U_b$ as an element of `QuasiLowerTriangular m L`. -/
@[expose]
def commMatQlt (m : ℕ∞) (a b : L) : QuasiLowerTriangular m L :=
  QuasiLowerTriangular.ofMatrix (commMat m a b) (isQuasiLowerTriangular_commMat m a b)

@[simp, grind =]
theorem commMatQlt_apply (m : ℕ∞) (a b : L) (i j : MatrixDim m) :
    commMatQlt m a b i j =
      if j.val ≤ i.val then (i.val.choose j.val : L) * (adOp a)^[i.val - j.val] b else 0 := rfl

@[simp, grind =]
theorem toMatrix_commMatQlt (m : ℕ∞) (a b : L) :
    (commMatQlt m a b).toMatrix = commMat m a b := rfl

/-- The $m \times 1$ column vector $H_c = (a^i c)_{0 \le i < m}$ over `L`. -/
@[expose]
def powVec (m : ℕ∞) (a c : L) : Matrix (MatrixDim m) (MatrixDim (1 : ℕ∞)) L :=
  Matrix.of fun i _ ↦ a ^ i.val * c

/-- Definitional unfolding lemma for `powVec`. -/
theorem powVec_def (m : ℕ∞) (a c : L) :
    powVec m a c = Matrix.of fun i _ ↦ a ^ i.val * c := rfl

@[simp, grind =]
theorem powVec_apply (m : ℕ∞) (a c : L) (i : MatrixDim m) (j : MatrixDim (1 : ℕ∞)) :
    powVec m a c i j = a ^ i.val * c := rfl

/-- The finite $m \times 1$ column vector $H_c$ on `Fin m × Fin 1` over `L`. -/
@[expose]
def powVecFin (m : ℕ) (a c : L) : Matrix (Fin m) (Fin 1) L :=
  Matrix.of fun i _ ↦ a ^ i.val * c

/-- Definitional unfolding lemma for `powVecFin`. -/
theorem powVecFin_def (m : ℕ) (a c : L) :
    powVecFin m a c = Matrix.of fun i _ ↦ a ^ i.val * c := rfl

@[simp, grind =]
theorem powVecFin_apply (m : ℕ) (a c : L) (i : Fin m) (j : Fin 1) :
    powVecFin m a c i j = a ^ i.val * c := rfl

/-- The column vector `powVec m a c` is quasi-lower-triangular (it has 1 column). -/
theorem isQuasiLowerTriangular_powVec (m : ℕ∞) (a c : L) :
    IsQuasiLowerTriangular (powVec m a c) :=
  isQuasiLowerTriangular_of_finite_cols 1 (powVec m a c)

/-- The $j$-th standard basis column vector $e_j \in L^{m \times 1}$ (for `j : MatrixDim m`). -/
@[expose]
def stdVec (m : ℕ∞) (j : MatrixDim m) : Matrix (MatrixDim m) (MatrixDim (1 : ℕ∞)) L :=
  Matrix.of fun p _ ↦ if p = j then 1 else 0

/-- Definitional unfolding lemma for `stdVec`. -/
theorem stdVec_def (m : ℕ∞) (j : MatrixDim m) :
    stdVec (L := L) m j = Matrix.of fun p _ ↦ if p = j then 1 else 0 := rfl

@[simp, grind =]
theorem stdVec_apply (m : ℕ∞) (j p : MatrixDim m) (q : MatrixDim (1 : ℕ∞)) :
    stdVec (L := L) m j p q = if p = j then 1 else 0 := rfl

/-- The $j$-th standard basis row vector $e_j^T \in L^{1 \times m}$ (transpose of `stdVec m j`). -/
@[expose]
def stdRow (m : ℕ∞) (j : MatrixDim m) : Matrix (MatrixDim (1 : ℕ∞)) (MatrixDim m) L :=
  (stdVec m j)ᵀ

/-- Definitional unfolding lemma for `stdRow`. -/
theorem stdRow_def (m : ℕ∞) (j : MatrixDim m) :
    stdRow (L := L) m j = (stdVec m j)ᵀ := rfl

@[simp, grind =]
theorem stdRow_apply (m : ℕ∞) (j : MatrixDim m) (p : MatrixDim (1 : ℕ∞)) (q : MatrixDim m) :
    stdRow (L := L) m j p q = if q = j then 1 else 0 := rfl

/-- The finite $j$-th standard basis row vector $e_j^T$ on `Fin 1 × Fin m` over `L`. -/
@[expose]
def stdRowFin (m : ℕ) (j : Fin m) : Matrix (Fin 1) (Fin m) L :=
  Matrix.of fun _ q ↦ if q = j then 1 else 0

/-- Definitional unfolding lemma for `stdRowFin`. -/
theorem stdRowFin_def (m : ℕ) (j : Fin m) :
    stdRowFin (L := L) m j = Matrix.of fun _ q ↦ if q = j then 1 else 0 := rfl

@[simp, grind =]
theorem stdRowFin_apply (m : ℕ) (j : Fin m) (p : Fin 1) (q : Fin m) :
    stdRowFin (L := L) m j p q = if q = j then 1 else 0 := rfl

/-- The row vector `stdRow m j` is `(-j.val)`-lower-triangular, hence quasi-lower-triangular. -/
theorem isKLowerTriangular_stdRow (m : ℕ∞) (j : MatrixDim m) :
    IsKLowerTriangular (-(j.val : ℤ)) (stdRow (L := L) m j) := by
  intro p q hpq
  rw [stdRow_apply, ite_eq_right_iff]
  intro hqj
  subst hqj
  have hp : p.val = 0 := Nat.lt_one_iff.mp (MatrixDim.val_lt_nat p)
  omega

/-- The row vector `stdRow m j` is quasi-lower-triangular. -/
theorem isQuasiLowerTriangular_stdRow (m : ℕ∞) (j : MatrixDim m) :
    IsQuasiLowerTriangular (stdRow (L := L) m j) :=
  ⟨-(j.val : ℤ), isKLowerTriangular_stdRow m j⟩

end Definitions

/-! ### 1. Formulas for $e_i^T A$ -/

section StdRowFormulas

variable {L : Type*} [Ring L]

/-- Left multiplication by $e_i^T$ extracts the $i$-th row of any $m \times \ell$ matrix $A$
(finite or infinite) (Lemma 3.5). -/
theorem stdRow_qltMul_apply {m ℓ : ℕ∞} (i : MatrixDim m)
    (A : Matrix (MatrixDim m) (MatrixDim ℓ) L)
    (p : MatrixDim (1 : ℕ∞)) (q : MatrixDim ℓ) :
    qltMul (stdRow m i) A p q = A i q := by
  rw [qltMul_apply, finsum_eq_single _ i]
  · simp [stdRow_apply]
  · intro j hji
    simp [stdRow_apply, hji]

/-- Expansion of $e_i^T A$ as the finite-support linear combination $\sum_{j} A_{i,j} e_j^T$
over any finset containing the support of row $i$ of $A$ (Lemma 3.6). -/
theorem stdRow_qltMul_eq_sum {m : ℕ∞} (i : MatrixDim m)
    (A : Matrix (MatrixDim m) (MatrixDim m) L) {s : Finset (MatrixDim m)}
    (hs : ∀ j : MatrixDim m, A i j ≠ 0 → j ∈ s) :
    qltMul (stdRow m i) A = ∑ j ∈ s, A i j • stdRow m j := by
  ext p q
  rw [stdRow_qltMul_apply, Matrix.sum_apply]
  by_cases hqs : q ∈ s
  · rw [Finset.sum_eq_single q]
    · simp [stdRow_apply]
    · intro j _ hjq
      simp [stdRow_apply, Ne.symm hjq]
    · intro hnot
      exact absurd hqs hnot
  · have hAi0 : A i q = 0 := by
      by_contra hne
      exact hqs (hs q hne)
    rw [hAi0, Finset.sum_eq_zero]
    intro j hj
    have hjq : q ≠ j := fun h ↦ hqs (h ▸ hj)
    simp [stdRow_apply, hjq]

/-- Row expansion $e_i^T A = \sum_{j} A_{i,j} e_j^T$ for finite $m \in \mathbb{N}$ (Lemma 3.6). -/
theorem stdRow_qltMul_eq_sum_fin {m : ℕ} (i : MatrixDim (m : ℕ∞))
    (A : Matrix (MatrixDim (m : ℕ∞)) (MatrixDim (m : ℕ∞)) L) :
    qltMul (stdRow (m : ℕ∞) i) A = ∑ j : MatrixDim (m : ℕ∞), A i j • stdRow (m : ℕ∞) j :=
  stdRow_qltMul_eq_sum i A (s := Finset.univ) fun _ _ ↦ Finset.mem_univ _

/-- Entrywise `finsum` row expansion $(e_i^T A)_{p, q} = \sum_j (A_{i, j} e_j^T)_{p, q}$ valid for
arbitrary $m \in \mathbb{N} \cup \{\infty\}$ and arbitrary $m \times m$ matrix $A$ (Lemma 3.6). -/
theorem stdRow_qltMul_eq_finsum_apply {m : ℕ∞} (i : MatrixDim m)
    (A : Matrix (MatrixDim m) (MatrixDim m) L) (p : MatrixDim (1 : ℕ∞)) (q : MatrixDim m) :
    qltMul (stdRow m i) A p q = ∑ᶠ j : MatrixDim m, (A i j • stdRow m j) p q := by
  rw [stdRow_qltMul_apply, finsum_eq_single _ q]
  · simp [stdRow_apply]
  · intro j hjq
    simp [stdRow_apply, Ne.symm hjq]

end StdRowFormulas

/-! ### 2. Action of $S$ and $U_b$ on $H_c$ -/

section ActionOnPowVec

variable {L : Type*} [Ring L]

/-- For $u \in \mathbb{N}$ with $u + 1 < m$, $e_u^T S = e_{u+1}^T$ (Proposition 3.7(a)). -/
theorem stdRow_qltMul_shiftMat {m : ℕ∞} {u : ℕ} (hu : ((u + 1 : ℕ) : ℕ∞) < m) :
    qltMul
      (stdRow (L := L) m
        (MatrixDim.mk u (lt_trans (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self u)) hu)))
      (shiftMat m) =
      stdRow (L := L) m (MatrixDim.mk (u + 1) hu) := by
  ext p q
  rw [stdRow_qltMul_apply, shiftMat_apply, stdRow_apply, MatrixDim.val_mk]
  have hiff : q.val = u + 1 ↔ q = MatrixDim.mk (u + 1) hu :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h]; rfl⟩
  simp [hiff]

/-- For $u \in \mathbb{N}$ with $u + 1 < m$ and any $c \in L$, $e_u^T S H_c = e_u^T H_{ac}$
(Proposition 3.7(b)). -/
theorem stdRow_qltMul_shiftMat_powVec {m : ℕ∞} (a c : L) {u : ℕ}
    (hu : ((u + 1 : ℕ) : ℕ∞) < m) :
    qltMul
      (stdRow m (MatrixDim.mk u (lt_trans (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self u)) hu)))
      (qltMul (shiftMat m) (powVec m a c)) =
      qltMul
        (stdRow m (MatrixDim.mk u (lt_trans (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self u)) hu)))
        (powVec m a (a * c)) := by
  rw [← qltMul_assoc (isQuasiLowerTriangular_stdRow m _) (isQuasiLowerTriangular_shiftMat m)
    (powVec m a c), stdRow_qltMul_shiftMat hu]
  ext p q
  rw [stdRow_qltMul_apply, stdRow_qltMul_apply, powVec_apply, powVec_apply,
    MatrixDim.val_mk, MatrixDim.val_mk, pow_succ, mul_assoc]

/-- When $m = \infty$, $S H_c = H_{ac}$ for every $c \in L$ (Proposition 3.1). -/
theorem shiftMat_qltMul_powVec_top (a c : L) :
    qltMul (shiftMat ⊤) (powVec ⊤ a c) = powVec ⊤ a (a * c) := by
  ext u q
  have h := stdRow_qltMul_shiftMat_powVec (m := ⊤) a c (u := u.val) (WithTop.coe_lt_top _)
  have happ := congrArg (fun M ↦ M MatrixDim.zeroOne q) h
  simpa only [stdRow_qltMul_apply, MatrixDim.mk_val] using happ

/-- For any $m \in \mathbb{N} \cup \{\infty\}$ and any $a, b, c \in L$, $U_b H_c = H_{bc}$
(Propositions 3.2 and 3.8). -/
theorem commMat_qltMul_powVec (m : ℕ∞) (a b c : L) :
    qltMul (commMat m a b) (powVec m a c) = powVec m a (b * c) := by
  ext u q
  rw [qltMul_apply_eq_sum_finsetLt (isKLowerTriangular_commMat m a b), powVec_apply]
  have h1 : Int.toNat ((u.val : ℤ) - 0) + 1 = u.val + 1 := by omega
  rw [h1]
  have hsum :
      ∑ j ∈ MatrixDim.finsetLt m (u.val + 1), commMat m a b u j * powVec m a c j q =
        ∑ k ∈ Finset.range (u.val + 1),
          ((u.val.choose k : L) * (adOp a)^[u.val - k] b * a ^ k) * c := by
    refine Finset.sum_nbij (fun j ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      rw [MatrixDim.mem_finsetLt_iff] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Subtype.ext h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      have hkm : (k : ℕ∞) < m :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)) u.val_lt
      refine ⟨MatrixDim.mk k hkm, ?_, rfl⟩
      rw [Finset.mem_coe, MatrixDim.mem_finsetLt_iff, MatrixDim.val_mk]
      exact hk
    · intro j hj
      rw [MatrixDim.mem_finsetLt_iff] at hj
      have hjle : j.val ≤ u.val := Nat.lt_succ_iff.mp hj
      rw [commMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjle h, powVec_apply]
      simp only [mul_assoc]
  rw [hsum, ← Finset.sum_mul, ← pow_mul_eq_sum_choose_adOp_iterate a b u.val, mul_assoc]

end ActionOnPowVec

/-! ### 3. The $\equiv_k$ top-rows equivalence relation and main theorem -/

section RowEquivAndMain

variable {L : Type*} [Ring L]

/-- Two $m \times \ell$ matrices $A, B$ satisfy $A \equiv_k B$ (for $k \ge 1$) if
$e_u^T A = e_u^T B$ for every $u \in \mathbb{N}$ with $u + k \le m$ (which is equivalent to
$u \in \{0, 1, \ldots, m - k\}$ for finite $m$ and $u \in \mathbb{N}$ for $m = \infty$)
(Definition 3.9). -/
@[expose]
def RowEquiv {m ℓ : ℕ∞} (k : ℕ) (A B : Matrix (MatrixDim m) (MatrixDim ℓ) L) : Prop :=
  ∀ u : MatrixDim m, ((u.val + k : ℕ) : ℕ∞) ≤ m →
    qltMul (stdRow m u) A = qltMul (stdRow m u) B

/-- Definitional unfolding lemma for `RowEquiv`. -/
theorem rowEquiv_def {m ℓ : ℕ∞} (k : ℕ) (A B : Matrix (MatrixDim m) (MatrixDim ℓ) L) :
    RowEquiv k A B =
      ∀ u : MatrixDim m, ((u.val + k : ℕ) : ℕ∞) ≤ m →
        qltMul (stdRow m u) A = qltMul (stdRow m u) B := rfl

@[grind =]
theorem rowEquiv_iff {m ℓ : ℕ∞} {k : ℕ} {A B : Matrix (MatrixDim m) (MatrixDim ℓ) L} :
    RowEquiv k A B ↔
      ∀ u : MatrixDim m, ((u.val + k : ℕ) : ℕ∞) ≤ m →
        qltMul (stdRow m u) A = qltMul (stdRow m u) B := Iff.rfl

/-- Reflexivity of `RowEquiv k`. -/
theorem rowEquiv_refl {m ℓ : ℕ∞} (k : ℕ) (A : Matrix (MatrixDim m) (MatrixDim ℓ) L) :
    RowEquiv k A A :=
  fun _ _ ↦ rfl

/-- Entrywise characterization of `RowEquiv k`: $A \equiv_k B$ iff $A_{u, q} = B_{u, q}$ for all
$u$ with $u + k \le m$ and all $q$. -/
theorem rowEquiv_iff_entry {m ℓ : ℕ∞} {k : ℕ}
    {A B : Matrix (MatrixDim m) (MatrixDim ℓ) L} :
    RowEquiv k A B ↔
      ∀ u : MatrixDim m, ((u.val + k : ℕ) : ℕ∞) ≤ m → ∀ q : MatrixDim ℓ, A u q = B u q := by
  constructor
  · intro h u hu q
    have happ := congrArg (fun M ↦ M MatrixDim.zeroOne q) (h u hu)
    simpa only [stdRow_qltMul_apply] using happ
  · intro h u hu
    ext p q
    rw [stdRow_qltMul_apply, stdRow_qltMul_apply]
    exact h u hu q

/-- If $k > 0$ and $A \equiv_k B$, then $U_b A \equiv_k U_b B$ (Lemma 3.10). -/
theorem rowEquiv_commMat_qltMul {m ℓ : ℕ∞} {k : ℕ} (hk : 0 < k)
    {A B : Matrix (MatrixDim m) (MatrixDim ℓ) L} (hAB : RowEquiv k A B) (a b : L) :
    RowEquiv k (qltMul (commMat m a b) A) (qltMul (commMat m a b) B) := by
  rw [rowEquiv_iff_entry] at hAB ⊢
  intro u hu q
  have hum : ((u.val + 1 : ℕ) : ℕ∞) ≤ m :=
    le_trans (Nat.cast_le.mpr (Nat.add_le_add_left hk u.val)) hu
  rw [qltMul_apply_eq_sum_finsetLt (isKLowerTriangular_commMat m a b),
    qltMul_apply_eq_sum_finsetLt (isKLowerTriangular_commMat m a b)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [MatrixDim.mem_finsetLt_iff] at hj
  have hjk : ((j.val + k : ℕ) : ℕ∞) ≤ m := by
    by_cases hju : j.val = u.val
    · rw [hju]; exact hu
    · exact le_trans (Nat.cast_le.mpr (by omega)) (le_trans hum (le_refl m) |> fun _ ↦ hu)
  rw [hAB j hjk q]

/-- If $k > 0$ and $A \equiv_k B$, then $S A \equiv_{k + 1} S B$ (Lemma 3.11). -/
theorem rowEquiv_shiftMat_qltMul {m ℓ : ℕ∞} {k : ℕ} (hk : 0 < k)
    {A B : Matrix (MatrixDim m) (MatrixDim ℓ) L} (hAB : RowEquiv k A B) :
    RowEquiv (k + 1) (qltMul (shiftMat m) A) (qltMul (shiftMat m) B) := by
  intro u hu
  have hu1_lt : ((u.val + 1 : ℕ) : ℕ∞) < m :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hu
  have hu1_k : (((u.val + 1) + k : ℕ) : ℕ∞) ≤ m := by
    have heq : (u.val + 1) + k = u.val + (k + 1) := by omega
    rw [heq]
    exact hu
  have hu_eq : u = MatrixDim.mk u.val (lt_trans
      (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self u.val)) hu1_lt) :=
    Subtype.ext rfl
  rw [hu_eq,
    ← qltMul_assoc (isQuasiLowerTriangular_stdRow m _) (isQuasiLowerTriangular_shiftMat m) A,
    ← qltMul_assoc (isQuasiLowerTriangular_stdRow m _) (isQuasiLowerTriangular_shiftMat m) B,
    stdRow_qltMul_shiftMat hu1_lt]
  exact hAB (MatrixDim.mk (u.val + 1) hu1_lt) hu1_k

/-- If $k > 0$ and $A \equiv_k H_c$, then $S A \equiv_{k + 1} H_{ac}$ (Lemma 3.12). -/
theorem rowEquiv_shiftMat_powVec {m : ℕ∞} {k : ℕ} (hk : 0 < k)
    {A : Matrix (MatrixDim m) (MatrixDim (1 : ℕ∞)) L} (a c : L)
    (hA : RowEquiv k A (powVec m a c)) :
    RowEquiv (k + 1) (qltMul (shiftMat m) A) (powVec m a (a * c)) := by
  have hSA := rowEquiv_shiftMat_qltMul hk hA
  intro u hu
  have hu1_lt : ((u.val + 1 : ℕ) : ℕ∞) < m :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hu
  rw [hSA u hu]
  have hu_eq : u = MatrixDim.mk u.val (lt_trans
      (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self u.val)) hu1_lt) :=
    Subtype.ext rfl
  rw [hu_eq]
  exact stdRow_qltMul_shiftMat_powVec a c hu1_lt

/-- For any $m \in \mathbb{N} \cup \{\infty\}$, $a, b \in L$, and $n \in \mathbb{N}$,
$(U_b S)^n H_1 \equiv_{n + 1} H_{(ba)^n}$ (Lemma 3.13). -/
theorem rowEquiv_commMat_shiftMat_pow_powVec (m : ℕ∞) (a b : L) (n : ℕ) :
    RowEquiv (n + 1)
      (qltMul (((commMatQlt m a b * shiftMatQlt m) ^ n).toMatrix) (powVec m a 1))
      (powVec m a ((b * a) ^ n)) := by
  induction n with
  | zero =>
    simp only [pow_zero, QuasiLowerTriangular.toMatrix_one, one_qltMul]
    exact rowEquiv_refl 1 (powVec m a 1)
  | succ k ih =>
    have hS :
        RowEquiv ((k + 1) + 1)
          (qltMul (shiftMat m)
            (qltMul (((commMatQlt m a b * shiftMatQlt m) ^ k).toMatrix) (powVec m a 1)))
          (powVec m a (a * (b * a) ^ k)) :=
      rowEquiv_shiftMat_powVec (Nat.succ_pos k) a ((b * a) ^ k) ih
    have hUb :
        RowEquiv (k + 2)
          (qltMul (commMat m a b)
            (qltMul (shiftMat m)
              (qltMul (((commMatQlt m a b * shiftMatQlt m) ^ k).toMatrix) (powVec m a 1))))
          (qltMul (commMat m a b) (powVec m a (a * (b * a) ^ k))) :=
      rowEquiv_commMat_qltMul (Nat.succ_pos (k + 1)) hS a b
    have hLHS :
        qltMul (commMat m a b)
          (qltMul (shiftMat m)
            (qltMul (((commMatQlt m a b * shiftMatQlt m) ^ k).toMatrix) (powVec m a 1))) =
          qltMul (((commMatQlt m a b * shiftMatQlt m) ^ (k + 1)).toMatrix) (powVec m a 1) := by
      rw [QuasiLowerTriangular.toMatrix_pow_succ', QuasiLowerTriangular.toMatrix_mul,
        toMatrix_commMatQlt, toMatrix_shiftMatQlt]
      rw [← qltMul_assoc (isQuasiLowerTriangular_commMat m a b) (isQuasiLowerTriangular_shiftMat m),
        ← qltMul_assoc (isQuasiLowerTriangular_qltMul (isQuasiLowerTriangular_commMat m a b)
          (isQuasiLowerTriangular_shiftMat m))
          (((commMatQlt m a b * shiftMatQlt m) ^ k).toMatrix_isQuasiLowerTriangular)
          (powVec m a 1)]
    have hRHS :
        qltMul (commMat m a b) (powVec m a (a * (b * a) ^ k)) =
          powVec m a ((b * a) ^ (k + 1)) := by
      rw [commMat_qltMul_powVec, ← mul_assoc, ← pow_succ']
    rw [hLHS, hRHS] at hUb
    exact hUb

/-- Unified finite and infinite general formula (Theorem 2.7): for any associative unital ring `L`,
$m \in \mathbb{N} \cup \{\infty\}$, $n \in \mathbb{N}$ with $n < m$, and $a, b \in L$,
\[
  (ba)^n = \bigl(e_0^T (U_b S)^n H_1\bigr)_{0, 0}.
\] -/
theorem pow_mul_eq_stdRow_qltMul_pow_powVec {m : ℕ∞} {n : ℕ} (hnm : (n : ℕ∞) < m) (a b : L) :
    (b * a) ^ n =
      qltMul
        (qltMul
          (stdRow m (MatrixDim.mk 0 (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.zero_le n)) hnm)))
          (((commMatQlt m a b * shiftMatQlt m) ^ n).toMatrix))
        (powVec m a 1) MatrixDim.zeroOne MatrixDim.zeroOne := by
  have h0m : ((0 : ℕ) : ℕ∞) < m := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.zero_le n)) hnm
  have hle : (((MatrixDim.mk 0 h0m).val + (n + 1) : ℕ) : ℕ∞) ≤ m := by
    rw [MatrixDim.val_mk, Nat.zero_add]
    exact Order.add_one_le_of_lt hnm
  have hgen := rowEquiv_commMat_shiftMat_pow_powVec m a b n (MatrixDim.mk 0 h0m) hle
  rw [qltMul_assoc (isQuasiLowerTriangular_stdRow m _)
    (((commMatQlt m a b * shiftMatQlt m) ^ n).toMatrix_isQuasiLowerTriangular)
    (powVec m a 1)]
  rw [hgen, stdRow_qltMul_apply, powVec_apply, MatrixDim.val_mk, pow_zero, one_mul]

/-- Finite-dimension specialization of Theorem 2.7 using standard Mathlib matrix multiplication `*`
and matrix powers on `Matrix (Fin m) (Fin m) L`. -/
theorem pow_mul_eq_stdRow_mul_pow_powVec_fin {m n : ℕ} (hnm : n < m) (a b : L) :
    (b * a) ^ n =
      (stdRowFin (L := L) m ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le n) hnm⟩ *
        (commMatFin m a b * TauCeti.superdiagonalShift (A := L) m) ^ n *
        powVecFin m a 1) (0 : Fin 1) (0 : Fin 1) := by
  have h := pow_mul_eq_stdRow_qltMul_pow_powVec (m := (m : ℕ∞))
    (ENat.natCast_lt_natCast.mpr hnm) a b
  have hcomm : QuasiLowerTriangular.ringEquivMatrixFin m (commMatQlt (m : ℕ∞) a b) =
      commMatFin m a b := by
    ext i j
    simp [QuasiLowerTriangular.ringEquivMatrixFin_apply, commMatQlt_apply, commMatFin_apply]
  have hpow : QuasiLowerTriangular.ringEquivMatrixFin m
      ((commMatQlt (m : ℕ∞) a b * shiftMatQlt (m : ℕ∞)) ^ n) =
      (commMatFin m a b * TauCeti.superdiagonalShift (A := L) m) ^ n := by
    rw [map_pow, map_mul, hcomm, ringEquivMatrixFin_shiftMatQlt]
  rw [qltMul_eq_mul_fin, qltMul_eq_mul_fin] at h
  rw [h, Matrix.mul_apply, Matrix.mul_apply]
  let z0 : Fin m := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le n) hnm⟩
  have hrow0 : ∀ j : MatrixDim (m : ℕ∞),
      ((stdRow (L := L) (m : ℕ∞) (MatrixDim.mk 0 (ENat.natCast_lt_natCast.mpr z0.isLt)) *
        ((commMatQlt (m : ℕ∞) a b * shiftMatQlt (L := L) (m : ℕ∞)) ^ n).toMatrix)
        MatrixDim.zeroOne j) =
      ((commMatFin m a b * TauCeti.superdiagonalShift (A := L) m) ^ n) z0
        (MatrixDim.equivFin m j) := by
    intro j
    have hr := stdRow_qltMul_apply
      (MatrixDim.mk 0 (ENat.natCast_lt_natCast.mpr z0.isLt))
      (((commMatQlt (m : ℕ∞) a b * shiftMatQlt (L := L) (m : ℕ∞)) ^ n).toMatrix)
      MatrixDim.zeroOne j
    rw [qltMul_eq_mul_fin] at hr
    rw [hr, ← hpow, QuasiLowerTriangular.ringEquivMatrixFin_apply]
    congr 1
  have hrow0_fin : ∀ j : Fin m,
      (stdRowFin (L := L) m z0 *
        (commMatFin m a b * TauCeti.superdiagonalShift (A := L) m) ^ n) (0 : Fin 1) j =
      ((commMatFin m a b * TauCeti.superdiagonalShift (A := L) m) ^ n) z0 j := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single z0]
    · simp [stdRowFin_apply]
    · intro k _ hk
      simp [stdRowFin_apply, hk]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  refine Fintype.sum_equiv (MatrixDim.equivFin m) _ _ fun j ↦ ?_
  rw [hrow0 j, hrow0_fin (MatrixDim.equivFin m j), powVec_apply, powVecFin_apply,
    MatrixDim.equivFin_apply_val]

/-- Concrete example (Example 2.8, $m = 3$, $n = 2$): verifies that
$(ba)^2 = (e_0^T (U_b S)^2 H_1)_{0, 0}$ for arbitrary elements $a, b$ of any ring $L$. -/
theorem example_m3_n2 (a b : L) :
    (b * a) ^ 2 =
      ((stdRowFin (L := L) 3 (0 : Fin 3) *
        (commMatFin 3 a b * TauCeti.superdiagonalShift (A := L) 3) ^ 2 *
        powVecFin 3 a 1 : Matrix (Fin 1) (Fin 1) L)) 0 0 :=
  pow_mul_eq_stdRow_mul_pow_powVec_fin (m := 3) (n := 2) (by omega) a b

end RowEquivAndMain

/-! ### 4. Counterexample for Proposition 2.3 $(\ell - 1)$ vs $(1 - \ell)$ sign slip -/

section Prop23Counterexample

/-- For $k = 2$ and $\ell = 2$ over $\mathbb{Z}$, the $2 \times 2$ identity matrix is not
$(\ell - 1)$-lower-triangular (i.e., not $1$-lower-triangular), since $0 < 0 + 1$ while the
$(0, 0)$ entry is $1 \ne 0$; by contrast, every $k \times \ell$ matrix is
$(1 - \ell)$-lower-triangular (`isKLowerTriangular_of_finite_cols`). -/
theorem not_isKLowerTriangular_ell_sub_one_counterexample :
    ∃ A : Matrix (MatrixDim (2 : ℕ∞)) (MatrixDim (2 : ℕ∞)) ℤ,
      ¬ IsKLowerTriangular ((2 : ℤ) - 1) A ∧ IsKLowerTriangular (1 - (2 : ℤ)) A := by
  refine ⟨(1 : Matrix (MatrixDim (2 : ℕ∞)) (MatrixDim (2 : ℕ∞)) ℤ), ?_,
    isKLowerTriangular_of_finite_cols 2 _⟩
  intro h
  have h00 := h (MatrixDim.mk 0 (by norm_cast)) (MatrixDim.mk 0 (by norm_cast)) (by simp)
  simp at h00

end Prop23Counterexample

end Papers.arxiv_1908_09179
