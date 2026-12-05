module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malgorzata Stawiska, "A generalized
   eigenvector-eigenvalue identity from the viewpoint of exterior algebra", arXiv:1912.06967,
   https://arxiv.org/abs/1912.06967, DOI: https://doi.org/10.1007/s00006-025-01375-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_06967.Preliminaries
public import Papers.arxiv_1912_06967.CompoundAdjugate
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup

/-!
# The Hermitian Eigenvector-Eigenvalue Identity and Concrete Non-Vacuity Witnesses

This module formalizes Theorem 1.1 (`main.tex:134–138`, the Denton–Parke–Tao–Zhang
eigenvector-eigenvalue identity for Hermitian matrices) and the Hermitian adjugate comparison
in Section 4.2 (`main.tex:527`) of Malgorzata Stawiska, *"A generalized eigenvector-eigenvalue
identity from the viewpoint of exterior algebra"* (`arXiv:1912.06967v2`, *Advances in Applied
Clifford Algebras* (2025) 35:15), together with concrete `3 × 3` non-vacuity witnesses for both
simple and multiple eigenvalues, under standard Lean axioms.

## Main Definitions and Results

1. **Principal submatrices $M_j$ and spectral determinant formulas (`main.tex:134–138, 527`)**:
   * `minorSubmatrix`: the `(n - 1) × (n - 1)` principal submatrix $M_j$ formed by removing the
     $j$-th row and column of an $n \times n$ matrix $A$.
   * `isHermitian_minorSubmatrix`: if $A$ is Hermitian, then $M_j$ is Hermitian.
   * `sub_eq_eigenvectorUnitary_mul_diagonal_mul_star`: unitary diagonalization of $c I - A$.
   * `det_sub_diagonal_eigenvalues` and `re_det_sub_eq_prod_eigenvalues`:
     $\det(\mu I - B) = \prod_k (\mu - \lambda_k(B))$ for any Hermitian matrix $B$.
   * `adjugate_sub_apply_self_eq_prod_minor_eigenvalues` and
     `re_adjugate_sub_apply_self_eq_prod_minor_eigenvalues`: the $(j, j)$ entry of
     $\mathrm{adj}(\lambda_i(A) I - A)$ equals $\prod_{k \neq j} (\lambda_i(A) - \lambda_k(M_j))$.
2. **Theorem 1.1: The Hermitian eigenvector-eigenvalue identity (`main.tex:134–138`)**:
   * `adjugate_diagonal_apply` and `adjugate_diagonal_of_apply_eq_zero`: explicit formula for the
     adjugate of a diagonal matrix and its rank-one collapse when one diagonal entry vanishes.
   * `adjugate_conj_of_mul_eq_one`: unitary/invertible conjugation equivariance of the adjugate.
   * `adjugate_sub_eigenvalue_apply` and `adjugate_sub_apply_self_eq_norm_sq_mul_prod`: spectral
     rank-one decomposition of $\mathrm{adj}(\lambda_i(A) I - A)$.
   * `hermitian_eigenvector_eigenvalue_identity_basis` and
     `hermitian_eigenvector_eigenvalue_identity`: Theorem 1.1 for the canonical orthonormal
     eigenvector basis and for any unit eigenvector $v$ associated to $\lambda_i(A)$.
3. **Concrete `3 × 3` non-vacuity witnesses**:
   * `nonHermitian_corank_one_witness_fin_three`: non-symmetric $3 \times 3$ matrix with a simple
     eigenvalue ($k = 1$, $\mathrm{rank}(A) = 2$) and distinct right/left eigenvectors $v \neq w$.
   * `multiplicity_two_witness_fin_three`: non-symmetric $3 \times 3$ matrix with a semisimple
     eigenvalue of multiplicity $k = 2$ ($\mathrm{rank}(A) = 1$) satisfying the higher adjugate
     identity $\mathrm{tr}(\mathrm{adj}_2(A))\, c_2(v) c_2(w)^T = \mathrm{adj}_2(A)$.
-/

public section

namespace Papers.arxiv_1912_06967

open Matrix
open scoped Matrix

/-! ## 1. Principal Submatrix $M_j$ and Spectral Determinant Formulas -/

section PrincipalSubmatrix

variable {𝕜 n m : Type*}

/-- The `(n - 1) × (n - 1)` principal submatrix $M_j$ of an $n \times n$ matrix $A$ formed by
removing the $j$-th row and $j$-th column (`main.tex:135–136`). -/
def minorSubmatrix (A : Matrix n n 𝕜) (j : n) :
    Matrix {x : n // x ≠ j} {x : n // x ≠ j} 𝕜 :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional formula for `minorSubmatrix`. -/
theorem minorSubmatrix_def (A : Matrix n n 𝕜) (j : n) :
    minorSubmatrix A j = A.submatrix Subtype.val Subtype.val := by rfl

@[simp]
theorem minorSubmatrix_apply (A : Matrix n n 𝕜) (j : n)
    (r c : {x : n // x ≠ j}) :
    minorSubmatrix A j r c = A r.1 c.1 := by rfl

/-- The principal submatrix $M_j$ of a Hermitian matrix $A$ is Hermitian. -/
theorem isHermitian_minorSubmatrix [Star 𝕜] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (j : n) :
    (minorSubmatrix A j).IsHermitian :=
  hA.submatrix Subtype.val

/-- Forming the principal submatrix $M_j$ commutes with subtracting $A$ from a scalar multiple
of the identity matrix. -/
@[simp]
theorem minorSubmatrix_smul_one_sub [DecidableEq n] [Zero 𝕜] [One 𝕜]
    [SMul 𝕜 𝕜] [Sub 𝕜] (c : 𝕜) (A : Matrix n n 𝕜) (j : n) :
    minorSubmatrix (c • (1 : Matrix n n 𝕜) - A) j =
      c • (1 : Matrix {x : n // x ≠ j} {x : n // x ≠ j} 𝕜) - minorSubmatrix A j := by
  ext r c'
  simp [minorSubmatrix_apply, Matrix.one_apply, Subtype.ext_iff]

variable [RCLike 𝕜]

/-- **Unitary diagonalization of a shifted Hermitian matrix $c I - B$.**
For any Hermitian matrix $B$ and scalar $c \in \mathbb{K}$,
$c I - B = U \, \mathrm{diag}(c - \lambda_k(B)) \, U^*$, where $U$ is the unitary eigenvector
matrix `hB.eigenvectorUnitary`. -/
theorem sub_eq_eigenvectorUnitary_mul_diagonal_mul_star
    [Fintype m] [DecidableEq m] {B : Matrix m m 𝕜} (hB : B.IsHermitian) (c : 𝕜) :
    c • (1 : Matrix m m 𝕜) - B =
      (hB.eigenvectorUnitary : Matrix m m 𝕜) *
        Matrix.diagonal (fun k : m ↦ c - (hB.eigenvalues k : 𝕜)) *
        star (hB.eigenvectorUnitary : Matrix m m 𝕜) := by
  let U : Matrix m m 𝕜 := hB.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hB_diag : B = U * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hdiag : Matrix.diagonal (fun k : m ↦ c - (hB.eigenvalues k : 𝕜)) =
      c • (1 : Matrix m m 𝕜) - Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU, ← hB_diag]

/-- **Conjugation of $c I - B$ by $U^*$ yields the shifted eigenvalue diagonal matrix.** -/
theorem star_eigenvectorUnitary_mul_sub_mul
    [Fintype m] [DecidableEq m] {B : Matrix m m 𝕜} (hB : B.IsHermitian) (c : 𝕜) :
    star (hB.eigenvectorUnitary : Matrix m m 𝕜) *
        (c • (1 : Matrix m m 𝕜) - B) *
        (hB.eigenvectorUnitary : Matrix m m 𝕜) =
      Matrix.diagonal (fun k : m ↦ c - (hB.eigenvalues k : 𝕜)) := by
  let U : Matrix m m 𝕜 := hB.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  rw [sub_eq_eigenvectorUnitary_mul_diagonal_mul_star hB c]
  calc star U * (U * Matrix.diagonal (fun k : m ↦ c - (hB.eigenvalues k : 𝕜)) * star U) * U
      = (star U * U) * Matrix.diagonal (fun k : m ↦ c - (hB.eigenvalues k : 𝕜)) *
          (star U * U) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun k : m ↦ c - (hB.eigenvalues k : 𝕜)) := by
        rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- **Spectral determinant formula for a shifted Hermitian matrix (`main.tex:527`).**
For any Hermitian matrix $B$ and $\mu \in \mathbb{R}$,
$\det(\mu I - B) = \prod_{k} (\mu - \lambda_k(B))$. -/
theorem det_sub_diagonal_eigenvalues
    [Fintype m] [DecidableEq m] {B : Matrix m m 𝕜} (hB : B.IsHermitian) (μ : ℝ) :
    ((μ : 𝕜) • (1 : Matrix m m 𝕜) - B).det =
      ∏ k : m, ((μ : 𝕜) - (hB.eigenvalues k : 𝕜)) := by
  have hUV : (hB.eigenvectorUnitary : Matrix m m 𝕜) *
      star (hB.eigenvectorUnitary : Matrix m m 𝕜) = 1 :=
    Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hdetU : (hB.eigenvectorUnitary : Matrix m m 𝕜).det *
      (star (hB.eigenvectorUnitary : Matrix m m 𝕜)).det = 1 := by
    rw [← Matrix.det_mul, hUV, Matrix.det_one]
  rw [sub_eq_eigenvectorUnitary_mul_diagonal_mul_star hB (μ : 𝕜),
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc (hB.eigenvectorUnitary : Matrix m m 𝕜).det *
        (∏ i : m, ((μ : 𝕜) - (hB.eigenvalues i : 𝕜))) *
        (star (hB.eigenvectorUnitary : Matrix m m 𝕜)).det
      = ((hB.eigenvectorUnitary : Matrix m m 𝕜).det *
          (star (hB.eigenvectorUnitary : Matrix m m 𝕜)).det) *
          ∏ i : m, ((μ : 𝕜) - (hB.eigenvalues i : 𝕜)) := by ring
    _ = ∏ i : m, ((μ : 𝕜) - (hB.eigenvalues i : 𝕜)) := by rw [hdetU, one_mul]

/-- **Real part of the spectral determinant of $\mu I - B$.** -/
theorem re_det_sub_eq_prod_eigenvalues
    [Fintype m] [DecidableEq m] {B : Matrix m m 𝕜} (hB : B.IsHermitian) (μ : ℝ) :
    RCLike.re ((μ : 𝕜) • (1 : Matrix m m 𝕜) - B).det =
      ∏ k : m, (μ - hB.eigenvalues k) := by
  have hcast : (∏ k : m, ((μ : 𝕜) - (hB.eigenvalues k : 𝕜))) =
      ((∏ k : m, (μ - hB.eigenvalues k) : ℝ) : 𝕜) := by
    push_cast
    rfl
  rw [det_sub_diagonal_eigenvalues hB μ, hcast, RCLike.ofReal_re]

/-- **Adjugate diagonal entry as the product of minor eigenvalue differences
(`main.tex:527`).**
For any Hermitian matrix $A$ and indices $i, j$, the $(j, j)$ entry of
$\mathrm{adj}(\lambda_i(A) I - A)$ equals $\prod_{k \neq j} (\lambda_i(A) - \lambda_k(M_j))$. -/
theorem adjugate_sub_apply_self_eq_prod_minor_eigenvalues
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i j : n) :
    (((hA.eigenvalues i : 𝕜) • (1 : Matrix n n 𝕜) - A).adjugate j j) =
      ∏ k : {x : n // x ≠ j},
        ((hA.eigenvalues i : 𝕜) - ((isHermitian_minorSubmatrix hA j).eigenvalues k : 𝕜)) := by
  rw [Matrix.adjugate_apply_self_eq_det_submatrix_ne, ← minorSubmatrix_def,
    minorSubmatrix_smul_one_sub,
    det_sub_diagonal_eigenvalues (isHermitian_minorSubmatrix hA j) (hA.eigenvalues i)]

/-- **Real-valued form of `adjugate_sub_apply_self_eq_prod_minor_eigenvalues`.** -/
theorem re_adjugate_sub_apply_self_eq_prod_minor_eigenvalues
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i j : n) :
    RCLike.re (((hA.eigenvalues i : 𝕜) • (1 : Matrix n n 𝕜) - A).adjugate j j) =
      ∏ k : {x : n // x ≠ j},
        (hA.eigenvalues i - (isHermitian_minorSubmatrix hA j).eigenvalues k) := by
  rw [Matrix.adjugate_apply_self_eq_det_submatrix_ne, ← minorSubmatrix_def,
    minorSubmatrix_smul_one_sub,
    re_det_sub_eq_prod_eigenvalues (isHermitian_minorSubmatrix hA j) (hA.eigenvalues i)]

end PrincipalSubmatrix

/-! ## 2. Theorem 1.1: The Denton–Parke–Tao–Zhang Eigenvector-Eigenvalue Identity -/

section HermitianEigenvectorIdentity

variable {R 𝕜 n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Adjugate of a diagonal matrix.**
For any `d : n → R`, `(Matrix.diagonal d).adjugate` is diagonal with `(i, i)` entry equal to
`∏ k ∈ Finset.univ.erase i, d k`. -/
theorem adjugate_diagonal_apply (d : n → R) (i j : n) :
    (Matrix.diagonal d).adjugate i j =
      if i = j then ∏ k ∈ Finset.univ.erase i, d k else 0 := by
  rw [Matrix.adjugate_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    have hupd : (Matrix.diagonal d).updateRow i (Pi.single i 1) =
        Matrix.diagonal (Function.update d i 1) := by
      ext r c
      by_cases hri : r = i
      · subst r
        by_cases hci : c = i
        · subst c; simp
        · simp [Pi.single_eq_of_ne hci, Matrix.diagonal_apply_ne _ (Ne.symm hci)]
      · rw [Matrix.updateRow_ne hri]
        by_cases hrc : r = c
        · subst c; simp [Function.update_of_ne hri]
        · simp [Matrix.diagonal_apply_ne _ hrc]
    rw [hupd, Matrix.det_diagonal,
      ← Finset.mul_prod_erase Finset.univ (Function.update d i 1) (Finset.mem_univ i),
      Function.update_self, one_mul]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp [Finset.ne_of_mem_erase hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    refine Matrix.det_eq_zero_of_column_eq_zero j fun r ↦ ?_
    by_cases hrj : r = j
    · subst r
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne (Ne.symm hij)]
    · rw [Matrix.updateRow_ne hrj, Matrix.diagonal_apply_ne _ hrj]

/-- **Rank-one collapse of the adjugate of a diagonal matrix with a zero diagonal entry.**
If `d i = 0`, then `(Matrix.diagonal d).adjugate` vanishes everywhere except possibly at `(i, i)`,
where its entry is `∏ k ∈ Finset.univ.erase i, d k`. -/
theorem adjugate_diagonal_of_apply_eq_zero {d : n → R} {i : n} (hdi : d i = 0) (r c : n) :
    (Matrix.diagonal d).adjugate r c =
      if r = i ∧ c = i then ∏ k ∈ Finset.univ.erase i, d k else 0 := by
  rw [adjugate_diagonal_apply]
  by_cases hrc : r = c
  · subst c
    by_cases hri : r = i
    · subst r; simp
    · simp only [↓reduceIte, hri, and_self]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hri, Finset.mem_univ i⟩) hdi
  · have hnot : ¬(r = i ∧ c = i) := fun h ↦ hrc (h.1.trans h.2.symm)
    simp [hrc, hnot]

/-- **Conjugation equivariance of the classical adjugate under two-sided inverse matrices.**
If `U * V = 1` and `V * U = 1`, then `(U * M * V).adjugate = U * M.adjugate * V`. -/
theorem adjugate_conj_of_mul_eq_one {U V : Matrix n n R}
    (hUV : U * V = 1) (hVU : V * U = 1) (M : Matrix n n R) :
    (U * M * V).adjugate = U * M.adjugate * V := by
  have hU_adj : U.adjugate = U.det • V := by
    calc U.adjugate = U.adjugate * 1 := (Matrix.mul_one _).symm
      _ = U.adjugate * (U * V) := by rw [hUV]
      _ = (U.adjugate * U) * V := (Matrix.mul_assoc _ _ _).symm
      _ = (U.det • (1 : Matrix n n R)) * V := by rw [Matrix.adjugate_mul]
      _ = U.det • V := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hV_adj : V.adjugate = V.det • U := by
    calc V.adjugate = V.adjugate * 1 := (Matrix.mul_one _).symm
      _ = V.adjugate * (V * U) := by rw [hVU]
      _ = (V.adjugate * V) * U := (Matrix.mul_assoc _ _ _).symm
      _ = (V.det • (1 : Matrix n n R)) * U := by rw [Matrix.adjugate_mul]
      _ = V.det • U := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hdet : V.det * U.det = 1 := by
    rw [← Matrix.det_mul, hVU, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hU_adj, hV_adj,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hdet, one_smul]
  simp only [Matrix.mul_assoc]

variable [RCLike 𝕜]

/-- **Entrywise spectral formula for the adjugate of $\lambda_i(A) I - A$ (`main.tex:527`).**
For any Hermitian matrix $A$ and indices $i, j, l$, the $(j, l)$ entry of
$\mathrm{adj}(\lambda_i(A) I - A)$ factors as
$v_{i,j} \overline{v_{i,l}} \prod_{k \neq i} (\lambda_i(A) - \lambda_k(A))$ where $v_i$ is the
$i$-th vector of `hA.eigenvectorBasis`. -/
theorem adjugate_sub_eigenvalue_apply {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i j l : n) :
    (((hA.eigenvalues i : 𝕜) • (1 : Matrix n n 𝕜) - A).adjugate j l) =
      ((hA.eigenvectorBasis i).ofLp j * star ((hA.eigenvectorBasis i).ofLp l)) *
        ∏ k ∈ Finset.univ.erase i, ((hA.eigenvalues i : 𝕜) - (hA.eigenvalues k : 𝕜)) := by
  have hdi : (fun k : n ↦ (hA.eigenvalues i : 𝕜) - (hA.eigenvalues k : 𝕜)) i = 0 := sub_self _
  have hUV : (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      star (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : star (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [sub_eq_eigenvectorUnitary_mul_diagonal_mul_star hA (hA.eigenvalues i : 𝕜),
    adjugate_conj_of_mul_eq_one hUV hVU, Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [adjugate_diagonal_of_apply_eq_zero
          (d := fun k : n ↦ (hA.eigenvalues i : 𝕜) - (hA.eigenvalues k : 𝕜)) (i := i) hdi,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, rfl⟩))]
      have hUji : (hA.eigenvectorUnitary : Matrix n n 𝕜) j i = (hA.eigenvectorBasis i).ofLp j :=
        hA.eigenvectorUnitary_apply j i
      have hUli : (star (hA.eigenvectorUnitary : Matrix n n 𝕜)) i l =
          star ((hA.eigenvectorBasis i).ofLp l) := by
        change star ((hA.eigenvectorUnitary : Matrix n n 𝕜) l i) = _
        rw [hA.eigenvectorUnitary_apply l i]
      rw [hUji, hUli]
      ring
    · intro r _ hri
      rw [adjugate_diagonal_of_apply_eq_zero
          (d := fun k : n ↦ (hA.eigenvalues i : 𝕜) - (hA.eigenvalues k : 𝕜)) (i := i) hdi,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hri h.1)), mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro c _ hci
    rw [Matrix.mul_apply]
    convert zero_mul ((star (hA.eigenvectorUnitary : Matrix n n 𝕜)) c l)
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [adjugate_diagonal_of_apply_eq_zero
        (d := fun k : n ↦ (hA.eigenvalues i : 𝕜) - (hA.eigenvalues k : 𝕜)) (i := i) hdi,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hci h.2)), mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Diagonal entry of $\mathrm{adj}(\lambda_i(A) I - A)$ in terms of $|v_{i,j}|^2$.** -/
theorem adjugate_sub_apply_self_eq_norm_sq_mul_prod
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i j : n) :
    (((hA.eigenvalues i : 𝕜) • (1 : Matrix n n 𝕜) - A).adjugate j j) =
      ((‖(hA.eigenvectorBasis i).ofLp j‖ ^ 2 : ℝ) : 𝕜) *
        ∏ k ∈ Finset.univ.erase i, ((hA.eigenvalues i : 𝕜) - (hA.eigenvalues k : 𝕜)) := by
  rw [adjugate_sub_eigenvalue_apply hA i j j]
  congr 1
  rw [← starRingEnd_apply, RCLike.mul_conj, RCLike.ofReal_pow]

/-- **Theorem 1.1 (`main.tex:134–138`, Denton–Parke–Tao–Zhang eigenvector-eigenvalue identity for
the canonical orthonormal eigenvector basis).**
For any $n \times n$ Hermitian matrix $A$ and any indices $i, j \in \{1, \dots, n\}$,
$|v_{i,j}|^2 \prod_{k \neq i} (\lambda_i(A) - \lambda_k(A)) =
\prod_{k=1}^{n-1} (\lambda_i(A) - \lambda_k(M_j))$. -/
theorem hermitian_eigenvector_eigenvalue_identity_basis
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i j : n) :
    ‖(hA.eigenvectorBasis i).ofLp j‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
      ∏ k : {x : n // x ≠ j},
        (hA.eigenvalues i - (isHermitian_minorSubmatrix hA j).eigenvalues k) := by
  apply RCLike.ofReal_injective (K := 𝕜)
  have hL : (((‖(hA.eigenvectorBasis i).ofLp j‖ ^ 2 *
      ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) : ℝ) : 𝕜)) =
      (((hA.eigenvalues i : 𝕜) • (1 : Matrix n n 𝕜) - A).adjugate j j) := by
    rw [adjugate_sub_apply_self_eq_norm_sq_mul_prod hA i j]; push_cast; rfl
  have hR : (((∏ k : {x : n // x ≠ j},
      (hA.eigenvalues i - (isHermitian_minorSubmatrix hA j).eigenvalues k) : ℝ) : 𝕜)) =
      (((hA.eigenvalues i : 𝕜) • (1 : Matrix n n 𝕜) - A).adjugate j j) := by
    rw [adjugate_sub_apply_self_eq_prod_minor_eigenvalues hA i j]; push_cast; rfl
  exact hL.trans hR.symm

/-- If $\lambda_i(A)$ is a simple eigenvalue ($\lambda_k(A) \neq \lambda_i(A)$ for all $k \neq i$),
then any unit eigenvector $v$ of $A$ associated to $\lambda_i(A)$ has the same componentwise
squared norms $|v_j|^2$ as the $i$-th basis eigenvector `hA.eigenvectorBasis i`. -/
private lemma norm_sq_eq_eigenvectorBasis_of_simple
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {i : n} {v : n → 𝕜}
    (hv : A *ᵥ v = (hA.eigenvalues i : 𝕜) • v) (hunit : star v ⬝ᵥ v = 1)
    (hsep : ∀ k ∈ Finset.univ.erase i, hA.eigenvalues i - hA.eigenvalues k ≠ 0) (j : n) :
    ‖v j‖ ^ 2 = ‖(hA.eigenvectorBasis i).ofLp j‖ ^ 2 := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  let c : n → 𝕜 := (star U) *ᵥ v
  have hUV : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUc : U *ᵥ c = v := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
  have hdiag_c : Matrix.diagonal
      (fun k : n ↦ (hA.eigenvalues i : 𝕜) - (hA.eigenvalues k : 𝕜)) *ᵥ c = 0 := by
    rw [← star_eigenvectorUnitary_mul_sub_mul hA (hA.eigenvalues i : 𝕜),
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUc,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self,
      Matrix.mulVec_zero]
  have hc_zero : ∀ k ∈ Finset.univ.erase i, c k = 0 := by
    intro k hk
    have hk_eq := congrFun hdiag_c k
    rw [Matrix.mulVec_diagonal, Pi.zero_apply] at hk_eq
    have hne : ((hA.eigenvalues i : 𝕜) - (hA.eigenvalues k : 𝕜)) ≠ 0 := by
      rw [← RCLike.ofReal_sub, Ne, RCLike.ofReal_eq_zero]; exact hsep k hk
    exact (mul_eq_zero.mp hk_eq).resolve_left hne
  have hv_eq : v = c i • (hA.eigenvectorBasis i).ofLp := by
    ext l
    rw [← hUc, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · have hUli : U l i = (hA.eigenvectorBasis i).ofLp l := hA.eigenvectorUnitary_apply l i
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, hUli]
    · intro k _ hki
      rw [hc_zero k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩), mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hbasis_unit : star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
    have h1 := congrFun (congrFun hVU i) i
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
    rw [← h1, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hUli : U l i = (hA.eigenvectorBasis i).ofLp l := hA.eigenvectorUnitary_apply l i
    change star ((hA.eigenvectorBasis i).ofLp l) * (hA.eigenvectorBasis i).ofLp l =
      star (U l i) * U l i
    rw [hUli]
  have hci_unit : star (c i) * c i = 1 := by
    have h1 : star v ⬝ᵥ v = (star (c i) * c i) *
        (star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp) := by
      rw [hv_eq, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [hunit, hbasis_unit, mul_one] at h1
    exact h1.symm
  have hci_norm : ‖c i‖ ^ 2 = 1 := by
    have hn := congrArg norm hci_unit
    rw [norm_mul, norm_star, norm_one, ← sq] at hn
    exact hn
  rw [hv_eq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hci_norm, one_mul]

/-- **Theorem 1.1 (`main.tex:134–138`, Denton–Parke–Tao–Zhang eigenvector-eigenvalue identity for
an arbitrary unit eigenvector).**
If $A$ is an $n \times n$ Hermitian matrix and $v$ is any unit eigenvector of $A$ associated to the
eigenvalue $\lambda_i(A)$ ($A v = \lambda_i(A) v$ and $v^* v = 1$), then for every $j$,
$|v_j|^2 \prod_{k \neq i} (\lambda_i(A) - \lambda_k(A)) =
\prod_{k=1}^{n-1} (\lambda_i(A) - \lambda_k(M_j))$. -/
theorem hermitian_eigenvector_eigenvalue_identity
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i j : n) {v : n → 𝕜}
    (hv : A *ᵥ v = (hA.eigenvalues i : 𝕜) • v) (hunit : star v ⬝ᵥ v = 1) :
    ‖v j‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
      ∏ k : {x : n // x ≠ j},
        (hA.eigenvalues i - (isHermitian_minorSubmatrix hA j).eigenvalues k) := by
  rw [← hermitian_eigenvector_eigenvalue_identity_basis hA i j]
  by_cases hdeg : ∃ k ∈ Finset.univ.erase i, hA.eigenvalues i - hA.eigenvalues k = 0
  · rcases hdeg with ⟨k, hk, hzero⟩
    rw [Finset.prod_eq_zero hk hzero, mul_zero, mul_zero]
  · push Not at hdeg
    rw [norm_sq_eq_eigenvectorBasis_of_simple hA hv hunit hdeg j]

end HermitianEigenvectorIdentity

/-! ## 3. Concrete `3 × 3` Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- The concrete non-symmetric `3 × 3` matrix `![![1, 1, 1], ![0, 2, 0], ![0, 0, 0]]` over `ℚ`
with a simple eigenvalue `0` (`k = 1`, `rank = 2`). -/
def nonHermitianCorankOneMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 1, 1], ![0, 2, 0], ![0, 0, 0]]

theorem nonHermitianCorankOneMatrix_def :
    nonHermitianCorankOneMatrix = Matrix.of ![![1, 1, 1], ![0, 2, 0], ![0, 0, 0]] := by rfl

@[simp] theorem nonHermitianCorankOneMatrix_apply (i j : Fin 3) :
    nonHermitianCorankOneMatrix i j = ![![1, 1, 1], ![0, 2, 0], ![0, 0, 0]] i j := by rfl

/-- Right eigenvector `v = ![-1, 0, 1]` of `nonHermitianCorankOneMatrix` for eigenvalue `0`. -/
def nonHermitianCorankOneRightVec : Fin 3 → ℚ := ![-1, 0, 1]

theorem nonHermitianCorankOneRightVec_def :
    nonHermitianCorankOneRightVec = ![-1, 0, 1] := by rfl

@[simp] theorem nonHermitianCorankOneRightVec_apply (i : Fin 3) :
    nonHermitianCorankOneRightVec i = (![-1, 0, 1] : Fin 3 → ℚ) i := by rfl

/-- Left eigenvector `w = ![0, 0, 1]` of `nonHermitianCorankOneMatrix` for eigenvalue `0`. -/
def nonHermitianCorankOneLeftVec : Fin 3 → ℚ := ![0, 0, 1]

theorem nonHermitianCorankOneLeftVec_def :
    nonHermitianCorankOneLeftVec = ![0, 0, 1] := by rfl

@[simp] theorem nonHermitianCorankOneLeftVec_apply (i : Fin 3) :
    nonHermitianCorankOneLeftVec i = (![0, 0, 1] : Fin 3 → ℚ) i := by rfl

/-- **Concrete `3 × 3` non-Hermitian corank-one witness (`k = 1`, `n = 3`).**
Exhibits a non-symmetric `3 × 3` matrix `A` over `ℚ` of rank `2` with distinct right and left
`0`-eigenvectors `v ≠ w` satisfying `w ⬝ᵥ v = 1`, `A.adjugate.trace = 2 ≠ 0`, and the rank-one
adjugate identity `A.adjugate.trace • Matrix.vecMulVec v w = A.adjugate`. -/
theorem nonHermitian_corank_one_witness_fin_three :
    nonHermitianCorankOneMatrixᵀ ≠ nonHermitianCorankOneMatrix ∧
      nonHermitianCorankOneRightVec ≠ nonHermitianCorankOneLeftVec ∧
      nonHermitianCorankOneMatrix *ᵥ nonHermitianCorankOneRightVec = 0 ∧
      nonHermitianCorankOneMatrixᵀ *ᵥ nonHermitianCorankOneLeftVec = 0 ∧
      nonHermitianCorankOneLeftVec ⬝ᵥ nonHermitianCorankOneRightVec = 1 ∧
      nonHermitianCorankOneMatrix.adjugate.trace = 2 ∧
      nonHermitianCorankOneMatrix.adjugate.trace •
        Matrix.vecMulVec nonHermitianCorankOneRightVec nonHermitianCorankOneLeftVec =
        nonHermitianCorankOneMatrix.adjugate ∧
      nonHermitianCorankOneMatrix.rank = 2 := by
  have hne_symm : nonHermitianCorankOneMatrixᵀ ≠ nonHermitianCorankOneMatrix := by
    intro h; have h01 := congrFun (congrFun h 0) 1; simp at h01
  have hne_vec : nonHermitianCorankOneRightVec ≠ nonHermitianCorankOneLeftVec := by
    intro h; have h0 := congrFun h 0; simp at h0
  have hR : nonHermitianCorankOneMatrix *ᵥ nonHermitianCorankOneRightVec = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hL : nonHermitianCorankOneMatrixᵀ *ᵥ nonHermitianCorankOneLeftVec = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdot : nonHermitianCorankOneLeftVec ⬝ᵥ nonHermitianCorankOneRightVec = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have htr : nonHermitianCorankOneMatrix.adjugate.trace = 2 := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.adjugate_apply, Matrix.det_fin_three,
      Matrix.updateRow_apply]
  have hadj : nonHermitianCorankOneMatrix.adjugate.trace •
      Matrix.vecMulVec nonHermitianCorankOneRightVec nonHermitianCorankOneLeftVec =
      nonHermitianCorankOneMatrix.adjugate := by
    rw [htr]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMulVec_apply, Matrix.adjugate_apply, Matrix.det_fin_three,
        Matrix.updateRow_apply]
  have hrank : nonHermitianCorankOneMatrix.rank = 2 := by
    have hadj_rank : nonHermitianCorankOneMatrix.adjugate.rank = 1 := by
      rw [rank_eq_one_iff_exists_vecMulVec]
      refine ⟨(2 : ℚ) • nonHermitianCorankOneRightVec, nonHermitianCorankOneLeftVec, ?_, ?_, ?_⟩
      · intro h; have h0 := congrFun h 0; simp at h0
      · intro h; have h2 := congrFun h 2; simp at h2
      · rw [← hadj, htr]; ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
    have hlex : (Matrix.lexCompoundAdjugate 1 (by decide) nonHermitianCorankOneMatrix).rank =
        nonHermitianCorankOneMatrix.rank.choose 2 :=
      rank_lexCompoundAdjugate (p := 1) (n := 3) (by decide) nonHermitianCorankOneMatrix
    have hsub := congrArg Matrix.rank (submatrix_lexCompoundAdjugate_one_eq_adjugate (n := 3)
      (by decide) nonHermitianCorankOneMatrix)
    rw [Matrix.rank_submatrix, hlex, hadj_rank] at hsub
    have hle : nonHermitianCorankOneMatrix.rank ≤ 3 :=
      (nonHermitianCorankOneMatrix.rank_le_card_height).trans (by simp)
    generalize hr : nonHermitianCorankOneMatrix.rank = r at hsub hle
    rcases r with _ | _ | _ | _ | r <;> [simp at hsub; simp at hsub; rfl; simp at hsub; omega]
  exact ⟨hne_symm, hne_vec, hR, hL, hdot, htr, hadj, hrank⟩

/-- The concrete non-symmetric `3 × 3` matrix `![![2, 1, 0], ![0, 0, 0], ![0, 0, 0]]` over `ℚ`
with a semisimple eigenvalue `0` of multiplicity `k = 2` (`rank = 1`). -/
def multiplicityTwoMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![2, 1, 0], ![0, 0, 0], ![0, 0, 0]]

theorem multiplicityTwoMatrix_def :
    multiplicityTwoMatrix = Matrix.of ![![2, 1, 0], ![0, 0, 0], ![0, 0, 0]] := by rfl

@[simp] theorem multiplicityTwoMatrix_apply (i j : Fin 3) :
    multiplicityTwoMatrix i j = ![![2, 1, 0], ![0, 0, 0], ![0, 0, 0]] i j := by rfl

/-- Right eigenbasis `v : Fin 2 → (Fin 3 → ℚ)` for `ker multiplicityTwoMatrix`. -/
def multiplicityTwoRightBasis : Fin 2 → (Fin 3 → ℚ) := ![![-1 / 2, 1, 0], ![0, 0, 1]]

theorem multiplicityTwoRightBasis_def :
    multiplicityTwoRightBasis = ![![-1 / 2, 1, 0], ![0, 0, 1]] := by rfl

@[simp] theorem multiplicityTwoRightBasis_apply (i : Fin 2) (j : Fin 3) :
    multiplicityTwoRightBasis i j = (![![-1 / 2, 1, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℚ) i j := by
  rfl

/-- Biorthogonal left eigenbasis `w : Fin 2 → (Fin 3 → ℚ)` for `ker multiplicityTwoMatrixᵀ`. -/
def multiplicityTwoLeftBasis : Fin 2 → (Fin 3 → ℚ) := ![![0, 1, 0], ![0, 0, 1]]

theorem multiplicityTwoLeftBasis_def :
    multiplicityTwoLeftBasis = ![![0, 1, 0], ![0, 0, 1]] := by rfl

@[simp] theorem multiplicityTwoLeftBasis_apply (i : Fin 2) (j : Fin 3) :
    multiplicityTwoLeftBasis i j = (![![0, 1, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℚ) i j := by rfl

private lemma pluckerVec_three_two_apply (x : Fin 2 → (Fin 3 → ℚ)) (r : Fin (Nat.choose 3 2)) :
    pluckerVec x r =
      x 0 (((Fin.cast (by decide : Nat.choose 3 2 = 3) r).rev).succAbove 0) *
          x 1 (((Fin.cast (by decide : Nat.choose 3 2 = 3) r).rev).succAbove 1) -
        x 1 (((Fin.cast (by decide : Nat.choose 3 2 = 3) r).rev).succAbove 0) *
          x 0 (((Fin.cast (by decide : Nat.choose 3 2 = 3) r).rev).succAbove 1) := by
  rw [pluckerVec_apply,
    Set.powersetCard.coe_lexOrderEmb_succ (m := 2) (by decide : Nat.choose 3 2 = 3) r,
    Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, colMatrix_apply, id_eq]

private lemma sign_lexFinChooseEquiv_symm_three_two (r : Fin (Nat.choose 3 2)) :
    ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv 3 2).symm r) : ℤ) : ℚ) =
      (-1 : ℚ) ^ (3 - (r.rev : ℕ) + 1) := by
  let r' : Fin 3 := (Fin.cast rfl r).rev
  have hsum : (∑ i ∈ ({r'}ᶜ : Finset (Fin 3)), (i : ℕ)) = 3 - (r.rev : ℕ) := by
    have h := Finset.sum_compl_add_sum ({r'} : Finset (Fin 3)) (fun i : Fin 3 ↦ (i : ℕ))
    simp only [Finset.sum_singleton, Fin.sum_univ_three] at h
    change (∑ i ∈ ({r'}ᶜ : Finset (Fin 3)), (i : ℕ)) + (r.rev : ℕ) = 0 + 1 + 2 at h
    omega
  have hsum2 : (∑ a : Fin 2, (a : ℕ)) = 1 := by rw [Fin.sum_univ_two]; rfl
  rw [Set.powersetCard.sign_eq_neg_one_pow_sum,
    Set.powersetCard.lexFinChooseEquiv_symm_sub_one (n := 3) (by decide) rfl r,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  change (-1 : ℚ) ^ ((∑ i ∈ ({r'}ᶜ : Finset (Fin 3)), (i : ℕ)) + ∑ a : Fin 2, (a : ℕ)) = _
  rw [hsum, hsum2]

private lemma lexCompoundAdjugate_three_two_apply (A : Matrix (Fin 3) (Fin 3) ℚ)
    (r c : Fin (Nat.choose 3 2)) :
    Matrix.lexCompoundAdjugate 2 (by decide) A r c =
      (-1 : ℚ) ^ (3 - (r.rev : ℕ) + 1) * A c.rev r.rev *
        (-1 : ℚ) ^ (3 - (c.rev : ℕ) + 1) := by
  have hcompl : Matrix.lexComplCompound 2 (by decide) A c r = A c.rev r.rev := by
    rw [Matrix.lexComplCompound_apply_eq_lexCompound]
    change Matrix.lexCompound 1 A (Fin.cast rfl c.rev) (Fin.cast rfl r.rev) = _
    rw [Matrix.lexCompound_apply, Matrix.det_unique, Matrix.submatrix_apply, Fin.default_eq_zero,
      Set.powersetCard.lexOrderEmb_one, Set.powersetCard.lexOrderEmb_one]
    rfl
  rw [Matrix.lexCompoundAdjugate_apply, sign_lexFinChooseEquiv_symm_three_two r,
    sign_lexFinChooseEquiv_symm_three_two c, hcompl]

/-- **Concrete `3 × 3` multiplicity-two witness (`k = 2`, `n = 3`).**
Exhibits a non-symmetric `3 × 3` matrix `A` over `ℚ` of rank `1` (`k = 2`), linearly independent
right and left `0`-eigenvector families `v, w : Fin 2 → (Fin 3 → ℚ)` satisfying
`w i ⬝ᵥ v j = δ_{ij}`, `pluckerVec w ⬝ᵥ pluckerVec v = 1`, `adj_1(A) = 0`,
`rank(adj_2(A)) = 1`, `tr(adj_2(A)) = 2 ≠ 0`, and the exterior eigenvector-eigenvalue identity
`tr(adj_2(A)) • vecMulVec (pluckerVec v) (pluckerVec w) = adj_2(A)`. -/
theorem multiplicity_two_witness_fin_three :
    multiplicityTwoMatrixᵀ ≠ multiplicityTwoMatrix ∧
      multiplicityTwoMatrix.rank = 1 ∧
      (∀ i : Fin 2, multiplicityTwoMatrix *ᵥ multiplicityTwoRightBasis i = 0) ∧
      (∀ i : Fin 2, multiplicityTwoMatrixᵀ *ᵥ multiplicityTwoLeftBasis i = 0) ∧
      (∀ i j : Fin 2,
        multiplicityTwoLeftBasis i ⬝ᵥ multiplicityTwoRightBasis j = if i = j then 1 else 0) ∧
      LinearIndependent ℚ multiplicityTwoRightBasis ∧
      LinearIndependent ℚ multiplicityTwoLeftBasis ∧
      pluckerVec multiplicityTwoLeftBasis ⬝ᵥ pluckerVec multiplicityTwoRightBasis = 1 ∧
      Matrix.lexCompoundAdjugate 1 (by decide) multiplicityTwoMatrix = 0 ∧
      (Matrix.lexCompoundAdjugate 2 (by decide) multiplicityTwoMatrix).rank = 1 ∧
      (Matrix.lexCompoundAdjugate 2 (by decide) multiplicityTwoMatrix).trace = 2 ∧
      (Matrix.lexCompoundAdjugate 2 (by decide) multiplicityTwoMatrix).trace •
        Matrix.vecMulVec (pluckerVec multiplicityTwoRightBasis)
          (pluckerVec multiplicityTwoLeftBasis) =
        Matrix.lexCompoundAdjugate 2 (by decide) multiplicityTwoMatrix := by
  have hne_symm : multiplicityTwoMatrixᵀ ≠ multiplicityTwoMatrix := by
    intro h; have h01 := congrFun (congrFun h 0) 1; simp at h01
  have hrank : multiplicityTwoMatrix.rank = 1 := by
    rw [rank_eq_one_iff_exists_vecMulVec]
    refine ⟨![1, 0, 0], ![2, 1, 0], ?_, ?_, ?_⟩
    · intro h; have h0 := congrFun h 0; simp at h0
    · intro h; have h0 := congrFun h 0; simp at h0
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
  have hR : ∀ i : Fin 2, multiplicityTwoMatrix *ᵥ multiplicityTwoRightBasis i = 0 := by
    intro i; ext j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hL : ∀ i : Fin 2, multiplicityTwoMatrixᵀ *ᵥ multiplicityTwoLeftBasis i = 0 := by
    intro i; ext j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hbi : ∀ i j : Fin 2,
      multiplicityTwoLeftBasis i ⬝ᵥ multiplicityTwoRightBasis j = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
  have hplucker :
      pluckerVec multiplicityTwoLeftBasis ⬝ᵥ pluckerVec multiplicityTwoRightBasis = 1 :=
    dotProduct_pluckerVec_of_biorthogonal hbi
  have hliR : LinearIndependent ℚ multiplicityTwoRightBasis := by
    rw [← pluckerVec_ne_zero_iff_linearIndependent]; intro h0
    have h1 : pluckerVec multiplicityTwoLeftBasis ⬝ᵥ pluckerVec multiplicityTwoRightBasis = 0 := by
      rw [h0, dotProduct_zero]
    exact one_ne_zero (hplucker.symm.trans h1)
  have hliL : LinearIndependent ℚ multiplicityTwoLeftBasis := by
    rw [← pluckerVec_ne_zero_iff_linearIndependent]; intro h0
    have h1 : pluckerVec multiplicityTwoLeftBasis ⬝ᵥ pluckerVec multiplicityTwoRightBasis = 0 := by
      rw [h0, zero_dotProduct]
    exact one_ne_zero (hplucker.symm.trans h1)
  have hadj1 : Matrix.lexCompoundAdjugate 1 (by decide) multiplicityTwoMatrix = 0 :=
    lexCompoundAdjugate_eq_zero_of_lt (k := 2) (j := 1) (by decide) (by decide) hrank (by decide)
  have hadj2_rank : (Matrix.lexCompoundAdjugate 2 (by decide) multiplicityTwoMatrix).rank = 1 :=
    rank_lexCompoundAdjugate_self_eq_one (k := 2) (by decide) hrank
  have hadj2_tr : (Matrix.lexCompoundAdjugate 2 (by decide) multiplicityTwoMatrix).trace = 2 := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, lexCompoundAdjugate_three_two_apply]
    change (∑ i : Fin 3,
      (-1 : ℚ) ^ (3 - (i.rev : ℕ) + 1) * multiplicityTwoMatrix i.rev i.rev *
        (-1 : ℚ) ^ (3 - (i.rev : ℕ) + 1)) = 2
    rw [Fin.sum_univ_three]; simp [Fin.rev]; norm_num
  have hadj2_eq :
      (Matrix.lexCompoundAdjugate 2 (by decide) multiplicityTwoMatrix).trace •
        Matrix.vecMulVec (pluckerVec multiplicityTwoRightBasis)
          (pluckerVec multiplicityTwoLeftBasis) =
        Matrix.lexCompoundAdjugate 2 (by decide) multiplicityTwoMatrix := by
    rw [hadj2_tr]
    have hentry : ∀ i j : Fin 3,
        (2 : ℚ) •
          ((multiplicityTwoRightBasis 0 (i.rev.succAbove 0) *
              multiplicityTwoRightBasis 1 (i.rev.succAbove 1) -
            multiplicityTwoRightBasis 1 (i.rev.succAbove 0) *
              multiplicityTwoRightBasis 0 (i.rev.succAbove 1)) *
           (multiplicityTwoLeftBasis 0 (j.rev.succAbove 0) *
              multiplicityTwoLeftBasis 1 (j.rev.succAbove 1) -
            multiplicityTwoLeftBasis 1 (j.rev.succAbove 0) *
              multiplicityTwoLeftBasis 0 (j.rev.succAbove 1))) =
        (-1 : ℚ) ^ (3 - (i.rev : ℕ) + 1) *
          multiplicityTwoMatrix j.rev i.rev *
          (-1 : ℚ) ^ (3 - (j.rev : ℕ) + 1) := by
      intro i j; fin_cases i <;> fin_cases j <;> (dsimp [Fin.rev, Fin.succAbove]; norm_num)
    ext i j
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, pluckerVec_three_two_apply,
      pluckerVec_three_two_apply, lexCompoundAdjugate_three_two_apply]
    exact hentry (Fin.cast (by decide : Nat.choose 3 2 = 3) i)
      (Fin.cast (by decide : Nat.choose 3 2 = 3) j)
  exact ⟨hne_symm, hrank, hR, hL, hbi, hliR, hliL, hplucker, hadj1, hadj2_rank, hadj2_tr,
    hadj2_eq⟩

end ConcreteWitnesses

end Papers.arxiv_1912_06967
