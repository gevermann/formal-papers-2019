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

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Orthogonal UTV Factorizations, Submatrix Norms, and Block Nuclear-Norm Preliminaries

Foundational definitions, matrix norm characterizations, Golub–Van Loan submatrix slicing, and
block-partitioning nuclear-norm observations from Nathan Heavner and Per-Gunnar Martinsson,
*"Efficient nuclear norm approximation via the randomized UTV algorithm"* (`arXiv:1903.11543v1`),
proved under standard Lean axioms.

## Main declarations

* **Orthogonal UTV factorization**: `UTVFactorization`, `UTVFactorization.eval`,
  `UTVFactorization.IsUTVFactorization`, `UTVFactorization.ofFullSVD`,
  `exists_isUTVFactorization_of_fullSVD`, `exists_isUTVFactorization_qr`,
  `exists_isUTVFactorization`, `witnessUTVFinThreeTwo`,
  `isUTVFactorization_witnessUTVFinThreeTwo`, and singular-value / spectral / nuclear / Frobenius /
  Schatten norm invariance on `F.T`.
* **Submatrix slicing and matrix norms**: `submatrixIdx`, `rowSliceIdx`, `colSliceIdx`,
  `l2_opNorm_eq_sSup_sphere`, `l2_opNorm_eq_singularValues_zero`,
  `l2_opNorm_eq_singularValues_zero_min`, `nuclearNorm_eq_sum_min_singularValues`,
  `frobenius_norm_eq_sqrt_sum_sq`, `frobenius_norm_sq_eq_sum_min_singularValues_sq`,
  `schattenNorm_one_eq_nuclearNorm`, `schattenNorm_two_eq_frobenius_norm`,
  `nuclearNorm_le_rank_mul_l2_opNorm`, `nuclearNorm_le_rank_of_l2_opNorm_le_one`,
  `orthogonalProjector_l2_opNorm_and_nuclearNorm`.
* **Block partitioning and fundamental observations**: `leadIdx`, `tailIdx`, `finSplitEquiv`,
  `topLeftBlock`, `topRightBlock`, `botLeftBlock`, `botRightBlock`,
  `submatrix_finSplitEquiv_eq_fromBlocks`, `nuclearNorm_eq_add_of_offDiag_blocks_zero`,
  `nuclearNorm_fromBlocks_zero_offDiag`, `schattenNorm_fromBlocks_zero_rpow`,
  `singularValues_orthogonal_mul`, `singularValues_mul_orthogonal`,
  `nuclearNorm_orthogonal_mul`, `nuclearNorm_mul_orthogonal`,
  `nuclearNorm_transpose_orthogonal_mul_orthogonal`, `colSpanLead`, `IsOptimalRotationPair`,
  `exists_isOptimalRotationPair`, `IsOptimalRotationPair.topRightBlock_eq_zero`,
  `IsOptimalRotationPair.botLeftBlock_eq_zero`, `IsOptimalRotationPair.nuclearNorm_eq_add`,
  `IsOptimalRotationPair.singularValues_topLeftBlock`,
  `IsOptimalRotationPair.singularValues_botRightBlock`, `colSpanLead_unique_of_singularValue_gap`,
  `exists_singularValue_gap_fin_three_two`.

## Source correspondence

Corresponds to `nuc-norm.tex` (`arXiv:1903.11543v1`):
* Abstract & Section 1 (Equation (1), lines 78, 93–108): `UTVFactorization`,
  `exists_isUTVFactorization`, `nuclearNorm_le_rank_of_l2_opNorm_le_one`.
* Section 2 (lines 113–126): `submatrixIdx`, `rowSliceIdx`, `colSliceIdx`,
  and spectral, nuclear, Frobenius, and Schatten norm formulas.
* Section 3.1 (lines 136–153): `2 × 2` block partitioning at block size `b`
  and the three nuclear-norm observations (`IsOptimalRotationPair` and block decoupling).
-/

@[expose] public section

namespace Papers.arxiv_1903_11543

open scoped Matrix InnerProductSpace

/-! ### Private Orthogonal and Norm Helpers -/

section PrivateHelpers

private def orthogonalToUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.orthogonalGroup ι ℝ) : Matrix.unitaryGroup ι ℝ :=
  ⟨U.1, Matrix.mem_unitaryGroup_iff.mpr <| by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff ι ℝ).mp U.2⟩

private lemma mem_orthogonalGroup_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) : Q ∈ Matrix.orthogonalGroup ι ℝ :=
  (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr <| by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ

private lemma transpose_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.orthogonalGroup ι ℝ) : (U : Matrix ι ι ℝ)ᵀ ∈ Matrix.orthogonalGroup ι ℝ :=
  (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr <| by
    simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp U.2

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_eq_singularValues_nat_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) : ‖A‖ = (A.toEuclideanLin).singularValues 0 :=
  Matrix.l2_opNorm_def A ▸ A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

private lemma submatrix_mul_of_equiv {α α' β β' γ γ' : Type*} [Fintype β] [Fintype β']
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (e₃ : γ' ≃ γ) (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).submatrix e₁ e₃ = M.submatrix e₁ e₂ * N.submatrix e₂ e₃ := by
  ext i k; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e₂ fun j ↦ M (e₁ i) j * N j (e₃ k)).symm

private def fromBlocksUnitary {n₁ n₂ : ℕ}
    (U₁ : Matrix.unitaryGroup (Fin n₁) ℝ) (U₂ : Matrix.unitaryGroup (Fin n₂) ℝ) :
    Matrix.unitaryGroup (Fin n₁ ⊕ Fin n₂) ℝ :=
  ⟨Matrix.fromBlocks U₁.1 (0 : Matrix (Fin n₁) (Fin n₂) ℝ) 0 U₂.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have h₁ : U₁.1 * U₁.1ᵀ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp U₁.2
    have h₂ : U₂.1 * U₂.1ᵀ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp U₂.2
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h₁, h₂, Matrix.fromBlocks_one]⟩

end PrivateHelpers

/-! ### 1. Orthogonal Invariance (Observation 2) -/

section OrthogonalInvariance

/-- Left multiplication by an orthogonal matrix preserves all singular values. -/
theorem singularValues_orthogonal_mul {m n : ℕ} (U : Matrix.orthogonalGroup (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (((U : Matrix (Fin m) (Fin m) ℝ) * A).toEuclideanLin).singularValues =
      (A.toEuclideanLin).singularValues :=
  Matrix.singularValues_toEuclideanLin_unitary_mul A (orthogonalToUnitary U)

/-- Right multiplication by an orthogonal matrix preserves all singular values. -/
theorem singularValues_mul_orthogonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((A * (V : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin).singularValues =
      (A.toEuclideanLin).singularValues :=
  Matrix.singularValues_toEuclideanLin_mul_unitary A (orthogonalToUnitary V)

/-- Two-sided multiplication `Uᵀ * A * V` by orthogonal matrices preserves all singular values. -/
theorem singularValues_transpose_orthogonal_mul_orthogonal {m n : ℕ}
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A *
        (V : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin).singularValues =
      (A.toEuclideanLin).singularValues := by
  let Ut : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨(U : Matrix (Fin m) (Fin m) ℝ)ᵀ, transpose_mem_orthogonalGroup U⟩
  have hUt : (U : Matrix (Fin m) (Fin m) ℝ)ᵀ = (Ut : Matrix (Fin m) (Fin m) ℝ) := rfl
  rw [hUt, singularValues_mul_orthogonal, singularValues_orthogonal_mul]

/-- Left multiplication by an orthogonal matrix preserves `Matrix.nuclearNorm`. -/
theorem nuclearNorm_orthogonal_mul {m n : ℕ} (U : Matrix.orthogonalGroup (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.nuclearNorm ((U : Matrix (Fin m) (Fin m) ℝ) * A) = Matrix.nuclearNorm A :=
  Matrix.nuclearNorm_mul_left_of_transpose_mul_self
    ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp U.2) A

/-- Right multiplication by an orthogonal matrix preserves `Matrix.nuclearNorm`. -/
theorem nuclearNorm_mul_orthogonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.nuclearNorm (A * (V : Matrix (Fin n) (Fin n) ℝ)) = Matrix.nuclearNorm A := by
  have hVt : ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp V.2
  simpa only [Matrix.transpose_transpose] using
    Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hVt A

/-- Two-sided orthogonal transformation `Uᵀ * A * V` preserves `Matrix.nuclearNorm`. -/
theorem nuclearNorm_transpose_orthogonal_mul_orthogonal {m n : ℕ}
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.nuclearNorm ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)) =
      Matrix.nuclearNorm A := by
  let Ut : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨(U : Matrix (Fin m) (Fin m) ℝ)ᵀ, transpose_mem_orthogonalGroup U⟩
  have hUt : (U : Matrix (Fin m) (Fin m) ℝ)ᵀ = (Ut : Matrix (Fin m) (Fin m) ℝ) := rfl
  rw [hUt, nuclearNorm_mul_orthogonal, nuclearNorm_orthogonal_mul]

end OrthogonalInvariance

/-! ### 2. Orthogonal UTV Factorization -/

section UTVFactorization

/-- An orthogonal UTV factorization candidate for a real `m × n` matrix, storing orthogonal
factors `U ∈ O(m)` and `V ∈ O(n)` together with a middle `m × n` matrix `T`. -/
@[ext]
structure UTVFactorization (m n : ℕ) where
  /-- Left `m × m` orthogonal matrix. -/
  U : Matrix.orthogonalGroup (Fin m) ℝ
  /-- Middle `m × n` factor. -/
  T : Matrix (Fin m) (Fin n) ℝ
  /-- Right `n × n` orthogonal matrix. -/
  V : Matrix.orthogonalGroup (Fin n) ℝ

/-- Reconstructed `m × n` matrix `U * T * Vᵀ` of an orthogonal UTV candidate `F`. -/
def UTVFactorization.eval {m n : ℕ} (F : UTVFactorization m n) : Matrix (Fin m) (Fin n) ℝ :=
  (F.U : Matrix (Fin m) (Fin m) ℝ) * F.T * (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ
/-- Definitional unfolding of `UTVFactorization.eval`. -/
theorem UTVFactorization.eval_def {m n : ℕ} (F : UTVFactorization m n) :
    F.eval = (F.U : Matrix (Fin m) (Fin m) ℝ) * F.T * (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ := rfl
@[simp, grind =] theorem UTVFactorization.eval_apply {m n : ℕ} (F : UTVFactorization m n)
    (i : Fin m) (j : Fin n) : F.eval i j = ∑ r : Fin m, ∑ c : Fin n,
      (F.U : Matrix (Fin m) (Fin m) ℝ) i r * F.T r c * (F.V : Matrix (Fin n) (Fin n) ℝ) j c := by
  simp only [UTVFactorization.eval_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Recovering the middle factor `F.T` via `Uᵀ * F.eval * V = F.T`. -/
theorem UTVFactorization.transpose_mul_eval_mul {m n : ℕ} (F : UTVFactorization m n) :
    (F.U : Matrix (Fin m) (Fin m) ℝ)ᵀ * F.eval * (F.V : Matrix (Fin n) (Fin n) ℝ) = F.T := by
  have hU := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp F.U.2
  have hV := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp F.V.2
  calc (F.U : Matrix (Fin m) (Fin m) ℝ)ᵀ * F.eval * (F.V : Matrix (Fin n) (Fin n) ℝ)
      = ((F.U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (F.U : Matrix (Fin m) (Fin m) ℝ)) * F.T *
          ((F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (F.V : Matrix (Fin n) (Fin n) ℝ)) := by
        simp only [UTVFactorization.eval_def, Matrix.mul_assoc]
    _ = F.T := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]

/-- Predicate asserting that `F : UTVFactorization m n` is a valid orthogonal UTV factorization
of `A : Matrix (Fin m) (Fin n) ℝ`, meaning `F.T` is upper trapezoidal and `A = F.eval`. -/
def UTVFactorization.IsUTVFactorization {m n : ℕ} (F : UTVFactorization m n)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop := F.T.IsUpperTrapezoidal ∧ A = F.eval
/-- Definitional unfolding of `UTVFactorization.IsUTVFactorization`. -/
theorem UTVFactorization.isUTVFactorization_def {m n : ℕ} (F : UTVFactorization m n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    F.IsUTVFactorization A ↔ F.T.IsUpperTrapezoidal ∧ A = F.eval := Iff.rfl
@[simp, grind =] theorem UTVFactorization.isUTVFactorization_iff {m n : ℕ}
    {F : UTVFactorization m n} {A : Matrix (Fin m) (Fin n) ℝ} :
    F.IsUTVFactorization A ↔ F.T.IsUpperTrapezoidal ∧ A = F.eval := Iff.rfl

/-- Construct an orthogonal UTV factorization from a full SVD `D` of `A`. -/
def UTVFactorization.ofFullSVD {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) : UTVFactorization m n := ⟨⟨D.U, hD.1⟩, D.sigmaMatrix, ⟨D.V, hD.2.1⟩⟩
/-- Definitional unfolding of `UTVFactorization.ofFullSVD`. -/
theorem UTVFactorization.ofFullSVD_def {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) :
    UTVFactorization.ofFullSVD hD = ⟨⟨D.U, hD.1⟩, D.sigmaMatrix, ⟨D.V, hD.2.1⟩⟩ := rfl

/-- Every full SVD `D` of `A` induces a valid orthogonal UTV factorization. -/
theorem UTVFactorization.isUTVFactorization_ofFullSVD {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) :
    (UTVFactorization.ofFullSVD hD).IsUTVFactorization A := by
  refine ⟨?_, hD.2.2.2.2⟩
  have hrect : (UTVFactorization.ofFullSVD hD).T = Matrix.rectDiagMatrix D.s := by ext; rfl
  rw [hrect]; exact Matrix.rectDiagMatrix_isUpperTrapezoidal D.s

/-- Unconditional existence of an orthogonal UTV factorization via the canonical full SVD. -/
theorem exists_isUTVFactorization_of_fullSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ F : UTVFactorization m n,
      F.IsUTVFactorization A ∧ F.T = (Matrix.canonicalFullSVD A).sigmaMatrix :=
  ⟨UTVFactorization.ofFullSVD (Matrix.isFullSVD_canonicalFullSVD A),
    UTVFactorization.isUTVFactorization_ofFullSVD (Matrix.isFullSVD_canonicalFullSVD A), rfl⟩

/-- Unconditional existence of an orthogonal UTV factorization via full rectangular QR
factorization (with `F.V = 1` and nonnegative diagonal entries on `F.T`). -/
theorem exists_isUTVFactorization_qr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ F : UTVFactorization m n, F.IsUTVFactorization A ∧ F.V = 1 ∧
      ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ F.T i j := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hA⟩ := Matrix.exists_qr_factorization A
  let F : UTVFactorization m n := ⟨⟨Q, mem_orthogonalGroup_of_mem_unitaryGroup hQ⟩, R, 1⟩
  refine ⟨F, ⟨hR_trap, ?_⟩, rfl, hR_diag⟩
  simpa only [UTVFactorization.eval_def, F, Submonoid.coe_one, Matrix.transpose_one,
    Matrix.mul_one] using hA

/-- Every real `m × n` matrix admits an orthogonal UTV factorization `A = U * T * Vᵀ`. -/
theorem exists_isUTVFactorization {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ F : UTVFactorization m n, F.IsUTVFactorization A :=
  let ⟨F, hF, _⟩ := exists_isUTVFactorization_of_fullSVD A; ⟨F, hF⟩

/-- Concrete non-diagonal upper-trapezoidal `Fin 3 × Fin 2` orthogonal UTV witness with a planar
`(3/5, 4/5)` rotation in `O(3)`, column swap in `O(2)`, and nonzero superdiagonal entry `T 0 1 = 2`.
-/
noncomputable def witnessUTVFinThreeTwo : UTVFactorization 3 2 where
  U := ⟨Matrix.of fun (i j : Fin 3) ↦
      if i = 0 ∧ j = 0 then (3 / 5 : ℝ) else if i = 0 ∧ j = 1 then (-4 / 5 : ℝ)
      else if i = 1 ∧ j = 0 then (4 / 5 : ℝ) else if i = 1 ∧ j = 1 then (3 / 5 : ℝ)
      else if i = 2 ∧ j = 2 then 1 else 0, by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num⟩
  T := Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
    if i = 0 ∧ j = 0 then 5 else if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 1 then 3 else 0
  V := ⟨Matrix.of fun (i j : Fin 2) ↦ if i = j then 0 else 1, by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
/-- Definitional unfolding of the middle factor of `witnessUTVFinThreeTwo`. -/
theorem witnessUTVFinThreeTwo_T_def :
    witnessUTVFinThreeTwo.T = Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if i = 0 ∧ j = 0 then 5 else if i = 0 ∧ j = 1 then 2
      else if i = 1 ∧ j = 1 then 3 else 0 := rfl

/-- `witnessUTVFinThreeTwo` is a valid orthogonal UTV factorization of a non-diagonal `3 × 2`
matrix with nonzero superdiagonal entry `T 0 1 = 2` and non-identity orthogonal factors. -/
theorem isUTVFactorization_witnessUTVFinThreeTwo :
    witnessUTVFinThreeTwo.IsUTVFactorization witnessUTVFinThreeTwo.eval ∧
      witnessUTVFinThreeTwo.T 0 1 = 2 ∧
      (witnessUTVFinThreeTwo.U : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (witnessUTVFinThreeTwo.V : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 := by
  refine ⟨⟨?_, rfl⟩, by simp [witnessUTVFinThreeTwo], ?_, ?_⟩
  · rw [Matrix.isUpperTrapezoidal_iff]
    intro i j hji; fin_cases i <;> fin_cases j <;> simp [witnessUTVFinThreeTwo] at hji ⊢
  · intro hU; have h00 := congrFun (congrFun hU 0) 0; norm_num [witnessUTVFinThreeTwo] at h00
  · intro hV; have h00 := congrFun (congrFun hV 0) 0; norm_num [witnessUTVFinThreeTwo] at h00

/-- In any orthogonal UTV factorization `A = U * T * Vᵀ`, `A` and `T` share all singular values. -/
theorem UTVFactorization.IsUTVFactorization.singularValues_eq {m n : ℕ}
    {F : UTVFactorization m n} {A : Matrix (Fin m) (Fin n) ℝ} (h : F.IsUTVFactorization A) :
    (A.toEuclideanLin).singularValues = (F.T.toEuclideanLin).singularValues := by
  let Vt : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨(F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ, transpose_mem_orthogonalGroup F.V⟩
  have hVt : (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ = (Vt : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [h.2, UTVFactorization.eval_def, hVt, singularValues_mul_orthogonal,
    singularValues_orthogonal_mul]

/-- In any orthogonal UTV factorization `A = U * T * Vᵀ`, `Matrix.nuclearNorm A` equals
`Matrix.nuclearNorm F.T`. -/
theorem UTVFactorization.IsUTVFactorization.nuclearNorm_eq {m n : ℕ}
    {F : UTVFactorization m n} {A : Matrix (Fin m) (Fin n) ℝ} (h : F.IsUTVFactorization A) :
    Matrix.nuclearNorm A = Matrix.nuclearNorm F.T := by
  let Vt : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨(F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ, transpose_mem_orthogonalGroup F.V⟩
  have hVt : (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ = (Vt : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [h.2, UTVFactorization.eval_def, hVt, nuclearNorm_mul_orthogonal, nuclearNorm_orthogonal_mul]

open scoped Matrix.Norms.L2Operator in
/-- In any orthogonal UTV factorization `A = U * T * Vᵀ`, `A` and `F.T` have equal spectral norm.
-/
theorem UTVFactorization.IsUTVFactorization.l2_opNorm_eq {m n : ℕ}
    {F : UTVFactorization m n} {A : Matrix (Fin m) (Fin n) ℝ} (h : F.IsUTVFactorization A) :
    ‖A‖ = ‖F.T‖ := by
  rw [l2_opNorm_eq_singularValues_nat_zero, l2_opNorm_eq_singularValues_nat_zero,
    h.singularValues_eq]

open scoped Matrix.Norms.Frobenius in
/-- In any orthogonal UTV factorization `A = U * T * Vᵀ`, `A` and `F.T` have equal Frobenius norm.
-/
theorem UTVFactorization.IsUTVFactorization.frobenius_norm_eq {m n : ℕ}
    {F : UTVFactorization m n} {A : Matrix (Fin m) (Fin n) ℝ} (h : F.IsUTVFactorization A) :
    ‖A‖ = ‖F.T‖ := by
  refine (sq_eq_sq₀ (norm_nonneg A) (norm_nonneg F.T)).mp ?_
  have hU := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp F.U.2
  have hV := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp F.V.2
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul, h.2,
    UTVFactorization.eval_def]
  have hgram :
      ((F.U : Matrix (Fin m) (Fin m) ℝ) * F.T * (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ *
          ((F.U : Matrix (Fin m) (Fin m) ℝ) * F.T * (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
        (F.V : Matrix (Fin n) (Fin n) ℝ) * (F.Tᵀ * F.T) * (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    calc ((F.U : Matrix (Fin m) (Fin m) ℝ) * F.T * (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ *
            ((F.U : Matrix (Fin m) (Fin m) ℝ) * F.T * (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
        = (F.V : Matrix (Fin n) (Fin n) ℝ) * F.Tᵀ *
            ((F.U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (F.U : Matrix (Fin m) (Fin m) ℝ)) * F.T *
            (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (F.V : Matrix (Fin n) (Fin n) ℝ) * (F.Tᵀ * F.T) *
            (F.V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- In any orthogonal UTV factorization `A = U * T * Vᵀ` (including `m = n` and `0 < p`),
`Matrix.schattenNorm p A = Matrix.schattenNorm p F.T`. -/
theorem UTVFactorization.IsUTVFactorization.schattenNorm_eq {m n : ℕ}
    {F : UTVFactorization m n} {A : Matrix (Fin m) (Fin n) ℝ} (h : F.IsUTVFactorization A)
    (p : ℝ) : Matrix.schattenNorm p A = Matrix.schattenNorm p F.T := by
  rw [Matrix.schattenNorm_def, Matrix.schattenNorm_def, h.singularValues_eq]

end UTVFactorization

/-! ### 3. Golub–Van Loan Index-Vector Submatrix Slicing and Norm Characterizations -/

section PrelimsAndNorms

/-- Golub–Van Loan index-vector submatrix `A(I, J)` of size `k × l` extracted from `A`. -/
def submatrixIdx {m n k l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin m) (J : Fin l → Fin n) : Matrix (Fin k) (Fin l) ℝ := A.submatrix I J
/-- Definitional unfolding of `submatrixIdx`. -/
theorem submatrixIdx_def {m n k l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin m) (J : Fin l → Fin n) : submatrixIdx A I J = A.submatrix I J := rfl
@[simp, grind =] theorem submatrixIdx_apply {m n k l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin m) (J : Fin l → Fin n) (i : Fin k) (j : Fin l) :
    submatrixIdx A I J i j = A (I i) (J j) := rfl

/-- Golub–Van Loan row-slice submatrix `A(I, :)` retaining all `n` columns. -/
def rowSliceIdx {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin k → Fin m) :
    Matrix (Fin k) (Fin n) ℝ := A.submatrix I id
/-- Definitional unfolding of `rowSliceIdx`. -/
theorem rowSliceIdx_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin k → Fin m) :
    rowSliceIdx A I = A.submatrix I id := rfl
@[simp, grind =] theorem rowSliceIdx_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin m) (i : Fin k) (j : Fin n) : rowSliceIdx A I i j = A (I i) j := rfl
/-- `rowSliceIdx A I` agrees with `submatrixIdx A I id`. -/
theorem rowSliceIdx_eq_submatrixIdx_id {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin m) : rowSliceIdx A I = submatrixIdx A I id := rfl

/-- Golub–Van Loan column-slice submatrix `A(:, J)` retaining all `m` rows. -/
def colSliceIdx {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Fin l → Fin n) :
    Matrix (Fin m) (Fin l) ℝ := A.submatrix id J
/-- Definitional unfolding of `colSliceIdx`. -/
theorem colSliceIdx_def {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Fin l → Fin n) :
    colSliceIdx A J = A.submatrix id J := rfl
@[simp, grind =] theorem colSliceIdx_apply {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Fin l → Fin n) (i : Fin m) (j : Fin l) : colSliceIdx A J i j = A i (J j) := rfl
/-- `colSliceIdx A J` agrees with `submatrixIdx A id J`. -/
theorem colSliceIdx_eq_submatrixIdx_id {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Fin l → Fin n) : colSliceIdx A J = submatrixIdx A id J := rfl

@[simp, grind =] theorem submatrixIdx_submatrixIdx {m n k l k' l' : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin k → Fin m) (J : Fin l → Fin n)
    (I' : Fin k' → Fin k) (J' : Fin l' → Fin l) :
    submatrixIdx (submatrixIdx A I J) I' J' = submatrixIdx A (I ∘ I') (J ∘ J') := rfl
@[simp, grind =] theorem colSliceIdx_rowSliceIdx {m n k l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin m) (J : Fin l → Fin n) :
    colSliceIdx (rowSliceIdx A I) J = submatrixIdx A I J := rfl
@[simp, grind =] theorem rowSliceIdx_colSliceIdx {m n k l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Fin l → Fin n) (I : Fin k → Fin m) :
    rowSliceIdx (colSliceIdx A J) I = submatrixIdx A I J := rfl
/-- Right column-slicing commutes with left matrix multiplication: `A * B(:, J) = (A * B)(:, J)`. -/
theorem mul_colSliceIdx {m p n l : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (J : Fin l → Fin n) :
    A * colSliceIdx B J = colSliceIdx (A * B) J := by ext i j; simp [Matrix.mul_apply]
/-- Left row-slicing commutes with right matrix multiplication: `A(I, :) * B = (A * B)(I, :)`. -/
theorem rowSliceIdx_mul {m p n k : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (I : Fin k → Fin m) :
    rowSliceIdx A I * B = rowSliceIdx (A * B) I := by ext i j; simp [Matrix.mul_apply]
@[simp, grind =] theorem transpose_submatrixIdx {m n k l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin m) (J : Fin l → Fin n) : (submatrixIdx A I J)ᵀ = submatrixIdx Aᵀ J I := rfl
@[simp, grind =] theorem transpose_rowSliceIdx {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k → Fin m) : (rowSliceIdx A I)ᵀ = colSliceIdx Aᵀ I := rfl
@[simp, grind =] theorem transpose_colSliceIdx {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Fin l → Fin n) : (colSliceIdx A J)ᵀ = rowSliceIdx Aᵀ J := rfl
@[simp, grind =] theorem submatrixIdx_id_id {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    submatrixIdx A id id = A := rfl
@[simp, grind =] theorem rowSliceIdx_id {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rowSliceIdx A id = A := rfl
@[simp, grind =] theorem colSliceIdx_id {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    colSliceIdx A id = A := rfl

open scoped Matrix.Norms.L2Operator in
/-- Unit-sphere supremum formula for the spectral norm when `n ≥ 1` (`[NeZero n]`):
`‖A‖ = sup_{‖x‖₂ = 1} ‖A x‖₂`. -/
theorem l2_opNorm_eq_sSup_sphere {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin x‖) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let f := A.toEuclideanLin.toContinuousLinearMap
  set S : Set ℝ := (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin x‖) ''
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 (0 : Fin n) 1
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [e₀, PiLp.norm_single]
  have hS_bdd : BddAbove S := ⟨‖f‖, by
    rintro _ ⟨x, hx, rfl⟩; have hx1 : ‖x‖ = 1 := by simpa using hx
    simpa only [f, LinearMap.coe_toContinuousLinearMap', hx1, mul_one] using f.le_opNorm x⟩
  rw [Matrix.l2_opNorm_def A, LinearEquiv.trans_apply]
  refine le_antisymm ?_ (csSup_le ⟨‖A.toEuclideanLin e₀‖, e₀, he₀, rfl⟩ ?_)
  · have hsSup_nonneg : 0 ≤ sSup S :=
      (norm_nonneg (A.toEuclideanLin e₀)).trans (le_csSup hS_bdd ⟨e₀, he₀, rfl⟩)
    refine f.opNorm_le_bound hsSup_nonneg fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hu_le : ‖A.toEuclideanLin u‖ ≤ sSup S := le_csSup hS_bdd ⟨u, hu_mem, rfl⟩
      have hfu : ‖A.toEuclideanLin u‖ = ‖x‖⁻¹ * ‖f x‖ := by simp [u, f, map_smul, norm_smul]
      rw [hfu] at hu_le
      simpa only [mul_comm] using (inv_mul_le_iff₀ hx_pos).mp hu_le
  · rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    simpa only [f, LinearMap.coe_toContinuousLinearMap', hx1, mul_one] using f.le_opNorm x

open scoped Matrix.Norms.L2Operator in
/-- Leading singular value formula `‖A‖ = σ₁(A)` indexed in `Fin n` for `1 ≤ n`. -/
theorem l2_opNorm_eq_singularValues_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hn : 1 ≤ n) :
    ‖A‖ = (A.toEuclideanLin).singularValues (⟨0, hn⟩ : Fin n) :=
  l2_opNorm_eq_singularValues_nat_zero A

open scoped Matrix.Norms.L2Operator in
/-- Leading singular value formula `‖A‖ = σ₁(A)` indexed in `Fin (min m n)` for `1 ≤ m, n`. -/
theorem l2_opNorm_eq_singularValues_zero_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ‖A‖ = (A.toEuclideanLin).singularValues (⟨0, Nat.lt_min.mpr ⟨hm, hn⟩⟩ : Fin (min m n)) :=
  l2_opNorm_eq_singularValues_nat_zero A

/-- Exact `min m n` singular-value summation formula `‖A‖_* = ∑_{i=1}^{min(m, n)} σᵢ(A)`. -/
theorem nuclearNorm_eq_sum_min_singularValues {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.nuclearNorm A = ∑ i : Fin (min m n), (A.toEuclideanLin).singularValues i := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [hD.1.nuclearNorm_eq]; exact Finset.sum_congr rfl fun i _ ↦ hD.singularValues_eq i

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm as the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq_entries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

open scoped Matrix.Norms.Frobenius in
/-- Entrywise Euclidean formula `‖A‖_F = (∑_{i=1}^m ∑_{j=1}^n A_{i,j}²)^{1/2}`. -/
theorem frobenius_norm_eq_sqrt_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by
  rw [← frobenius_norm_sq_eq_sum_sq_entries, Real.sqrt_sq (norm_nonneg A)]

open scoped Matrix.Norms.Frobenius in
/-- Parseval singular-value identity `‖A‖_F² = ∑_{i=1}^{min(m, n)} σᵢ(A)²`. -/
theorem frobenius_norm_sq_eq_sum_min_singularValues_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin (min m n), ((A.toEuclideanLin).singularValues i) ^ 2 := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [frobenius_norm_sq_eq_sum_sq_entries, ← hD.1.sum_sq_eq_sum_sq_entries]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hD.singularValues_eq i]

/-- Bridge identifying the Schatten `1`-norm with `Matrix.nuclearNorm`. -/
theorem schattenNorm_one_eq_nuclearNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.schattenNorm 1 A = Matrix.nuclearNorm A := by
  rw [Matrix.schattenNorm_one, Matrix.nuclearNorm_eq_sum_singularValues]

open scoped Matrix.Norms.Frobenius in
/-- Bridge identifying the Schatten `2`-norm with the Frobenius norm `‖A‖_F`. -/
theorem schattenNorm_two_eq_frobenius_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.schattenNorm 2 A = ‖A‖ := by
  refine (sq_eq_sq₀ (Matrix.schattenNorm_nonneg 2 A) (norm_nonneg A)).mp ?_
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, RCLike.re_to_real,
    Matrix.conjTranspose_eq_transpose_of_trivial, frobenius_norm_sq_eq_trace_transpose_mul]

open scoped Matrix.Norms.L2Operator in
/-- Sharp spectral-rank inequality `‖X‖_* ≤ rank(X) * ‖X‖` underlying the nuclear-norm heuristic
for rank minimization. -/
theorem nuclearNorm_le_rank_mul_l2_opNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.nuclearNorm X ≤ (X.rank : ℝ) * ‖X‖ := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD X
  rw [hD.1.nuclearNorm_eq, ← hD.card_pos_eq_rank]
  let P := Finset.univ.filter fun i : Fin (min m n) ↦ 0 < (Matrix.canonicalThinSVD X).s i
  have hsplit : ∑ i : Fin (min m n), (Matrix.canonicalThinSVD X).s i =
      ∑ i ∈ P, (Matrix.canonicalThinSVD X).s i := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    exact le_antisymm (not_lt.mp (by simpa [P] using hi)) (hD.1.2.2.1 i)
  rw [hsplit]
  calc ∑ i ∈ P, (Matrix.canonicalThinSVD X).s i
      ≤ ∑ _i ∈ P, ‖X‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [hD.singularValues_eq i, l2_opNorm_eq_singularValues_nat_zero]
        exact (X.toEuclideanLin).singularValues_antitone (Nat.zero_le _)
    _ = (P.card : ℝ) * ‖X‖ := by simp

open scoped Matrix.Norms.L2Operator in
/-- Convex-envelope rank-minimization bound: on `‖X‖ ≤ 1`, `Matrix.nuclearNorm X ≤ (X.rank : ℝ)`. -/
theorem nuclearNorm_le_rank_of_l2_opNorm_le_one {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : ‖X‖ ≤ 1) : Matrix.nuclearNorm X ≤ (X.rank : ℝ) :=
  (nuclearNorm_le_rank_mul_l2_opNorm X).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg X.rank) hX)

open scoped Matrix.Norms.L2Operator in
/-- Every symmetric idempotent matrix (orthogonal projector) `P` satisfies `‖P‖ ≤ 1` and attains
equality `Matrix.nuclearNorm P = (P.rank : ℝ)` in the convex rank-envelope bound. -/
theorem orthogonalProjector_l2_opNorm_and_nuclearNorm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP_symm : P.IsSymm) (hP_idem : P * P = P) :
    ‖P‖ ≤ 1 ∧ Matrix.nuclearNorm P = (P.rank : ℝ) := by
  let D := Matrix.canonicalThinSVD P
  have hD : D.IsOrderedThinSVD P := Matrix.isOrderedThinSVD_canonicalThinSVD P
  have hgram : Pᵀ * P = P := by rw [hP_symm.eq, hP_idem]
  have h01 : ∀ k : Fin (min n n), D.s k = 0 ∨ D.s k = 1 := fun k ↦ by
    let v : Fin n → ℝ := fun j ↦ D.V j k
    have hv1 : (Pᵀ * P) *ᵥ v = (D.s k ^ 2) • v := hD.1.transpose_mul_self_mulVec_col_V k
    have hv2 : (Pᵀ * P) *ᵥ ((Pᵀ * P) *ᵥ v) = (D.s k ^ 2 * D.s k ^ 2) • v := by
      rw [hv1, Matrix.mulVec_smul, hv1, smul_smul]
    rw [Matrix.mulVec_mulVec, hgram, hP_idem, ← hgram, hv1] at hv2
    have hdot := congrArg (fun w ↦ dotProduct w v) hv2
    have hv_norm : dotProduct v v = 1 := by
      simpa only [v, ↓reduceIte] using hD.1.dotProduct_col_V k k
    simp only [smul_dotProduct, hv_norm, smul_eq_mul, mul_one] at hdot
    rcases eq_or_lt_of_le (hD.1.2.2.1 k) with hk0 | hk_pos
    · exact Or.inl hk0.symm
    · have hsq1 : D.s k ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hk_pos.ne') (by linarith)
      exact Or.inr (by nlinarith [hD.1.2.2.1 k])
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [Subsingleton.elim P 0, norm_zero]; exact zero_le_one
    · have h0 : 0 < min n n := by omega
      rw [l2_opNorm_eq_singularValues_nat_zero,
        show (0 : ℕ) = ((⟨0, h0⟩ : Fin (min n n)) : ℕ) from rfl, ← hD.singularValues_eq ⟨0, h0⟩]
      rcases h01 ⟨0, h0⟩ with h | h <;> linarith
  · rw [hD.1.nuclearNorm_eq, ← hD.card_pos_eq_rank]
    let S := Finset.univ.filter fun k : Fin (min n n) ↦ 0 < D.s k
    have hsplit : ∑ k : Fin (min n n), D.s k = ∑ _k ∈ S, (1 : ℝ) := by
      calc ∑ k : Fin (min n n), D.s k = ∑ k ∈ S, D.s k := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
            exact le_antisymm (not_lt.mp (by simpa [S] using hk)) (hD.1.2.2.1 k)
        _ = ∑ _k ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun k hk ↦ by
            have hk_pos : 0 < D.s k := (Finset.mem_filter.mp hk).2
            rcases h01 k with h | h <;> linarith
    rw [hsplit]; simp [S]

end PrelimsAndNorms

/-! ### 4. Block Partitioning and Observation 1 (Block-Diagonal Additivity) -/

section BlockPartition

/-- Embedding of the leading `b` indices `0, …, b - 1` into `Fin d` for `b ≤ d`. -/
def leadIdx {d b : ℕ} (hb : b ≤ d) : Fin b → Fin d := Fin.castLE hb
/-- Definitional unfolding of `leadIdx`. -/
theorem leadIdx_def {d b : ℕ} (hb : b ≤ d) : leadIdx hb = Fin.castLE hb := rfl
/-- Pointwise unfolding of `leadIdx`. -/
theorem leadIdx_apply {d b : ℕ} (hb : b ≤ d) (i : Fin b) : leadIdx hb i = Fin.castLE hb i := rfl
@[simp, grind =] theorem val_leadIdx {d b : ℕ} (hb : b ≤ d) (i : Fin b) :
    (leadIdx hb i : ℕ) = i.1 := rfl
/-- `leadIdx hb` is injective. -/
theorem leadIdx_injective {d b : ℕ} (hb : b ≤ d) : Function.Injective (leadIdx hb) :=
  Fin.castLE_injective hb

/-- Embedding of the trailing `d - b` indices `b, …, d - 1` into `Fin d` for `b ≤ d`. -/
def tailIdx {d b : ℕ} (hb : b ≤ d) : Fin (d - b) → Fin d := fun i ↦ ⟨b + i.1, by omega⟩
/-- Definitional unfolding of `tailIdx`. -/
theorem tailIdx_def {d b : ℕ} (hb : b ≤ d) :
    tailIdx hb = fun i : Fin (d - b) ↦ ⟨b + i.1, by omega⟩ := rfl
/-- Pointwise unfolding of `tailIdx`. -/
theorem tailIdx_apply {d b : ℕ} (hb : b ≤ d) (i : Fin (d - b)) :
    tailIdx hb i = ⟨b + i.1, by omega⟩ := rfl
@[simp, grind =] theorem val_tailIdx {d b : ℕ} (hb : b ≤ d) (i : Fin (d - b)) :
    (tailIdx hb i : ℕ) = b + i.1 := rfl
/-- `tailIdx hb` is injective. -/
theorem tailIdx_injective {d b : ℕ} (hb : b ≤ d) : Function.Injective (tailIdx hb) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
/-- Leading and trailing index embeddings have disjoint ranges. -/
theorem leadIdx_ne_tailIdx {d b : ℕ} (hb : b ≤ d) (i : Fin b) (j : Fin (d - b)) :
    leadIdx hb i ≠ tailIdx hb j :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

/-- Canonical index equivalence splitting `Fin d` into `Fin b ⊕ Fin (d - b)` for `b ≤ d`. -/
def finSplitEquiv {d b : ℕ} (hb : b ≤ d) : Fin b ⊕ Fin (d - b) ≃ Fin d where
  toFun := Sum.elim (leadIdx hb) (tailIdx hb)
  invFun k := if hk : k.1 < b then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - b, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.2]
    · simp [show ¬ b + j.1 < b by omega]
  right_inv k := by
    by_cases hk : k.1 < b
    · simp [hk]; rfl
    · simp only [hk, ↓reduceDIte, Sum.elim_inr, tailIdx_apply]; exact Fin.ext (by dsimp; omega)
@[simp, grind =] theorem finSplitEquiv_inl {d b : ℕ} (hb : b ≤ d) (i : Fin b) :
    finSplitEquiv hb (Sum.inl i) = leadIdx hb i := rfl
@[simp, grind =] theorem finSplitEquiv_inr {d b : ℕ} (hb : b ≤ d) (j : Fin (d - b)) :
    finSplitEquiv hb (Sum.inr j) = tailIdx hb j := rfl
@[simp, grind =] theorem finSplitEquiv_symm_leadIdx {d b : ℕ} (hb : b ≤ d) (i : Fin b) :
    (finSplitEquiv hb).symm (leadIdx hb i) = Sum.inl i :=
  (finSplitEquiv hb).symm_apply_apply (Sum.inl i)
@[simp, grind =] theorem finSplitEquiv_symm_tailIdx {d b : ℕ} (hb : b ≤ d) (j : Fin (d - b)) :
    (finSplitEquiv hb).symm (tailIdx hb j) = Sum.inr j :=
  (finSplitEquiv hb).symm_apply_apply (Sum.inr j)

/-- Top-left `b × b` block `A₁₁` of `A : Matrix (Fin m) (Fin n) ℝ` for `b ≤ m` and `b ≤ n`. -/
def topLeftBlock {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    Matrix (Fin b) (Fin b) ℝ := A.submatrix (leadIdx hb_m) (leadIdx hb_n)
/-- Definitional unfolding of `topLeftBlock`. -/
theorem topLeftBlock_def {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    topLeftBlock A hb_m hb_n = A.submatrix (leadIdx hb_m) (leadIdx hb_n) := rfl
@[simp, grind =] theorem topLeftBlock_apply {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) (i j : Fin b) :
    topLeftBlock A hb_m hb_n i j = A (leadIdx hb_m i) (leadIdx hb_n j) := rfl

/-- Top-right `b × (n - b)` block `A₁₂` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def topRightBlock {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    Matrix (Fin b) (Fin (n - b)) ℝ := A.submatrix (leadIdx hb_m) (tailIdx hb_n)
/-- Definitional unfolding of `topRightBlock`. -/
theorem topRightBlock_def {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) :
    topRightBlock A hb_m hb_n = A.submatrix (leadIdx hb_m) (tailIdx hb_n) := rfl
@[simp, grind =] theorem topRightBlock_apply {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) (i : Fin b) (j : Fin (n - b)) :
    topRightBlock A hb_m hb_n i j = A (leadIdx hb_m i) (tailIdx hb_n j) := rfl

/-- Bottom-left `(m - b) × b` block `A₂₁` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def botLeftBlock {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    Matrix (Fin (m - b)) (Fin b) ℝ := A.submatrix (tailIdx hb_m) (leadIdx hb_n)
/-- Definitional unfolding of `botLeftBlock`. -/
theorem botLeftBlock_def {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    botLeftBlock A hb_m hb_n = A.submatrix (tailIdx hb_m) (leadIdx hb_n) := rfl
@[simp, grind =] theorem botLeftBlock_apply {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) (i : Fin (m - b)) (j : Fin b) :
    botLeftBlock A hb_m hb_n i j = A (tailIdx hb_m i) (leadIdx hb_n j) := rfl

/-- Bottom-right `(m - b) × (n - b)` block `A₂₂` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def botRightBlock {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    Matrix (Fin (m - b)) (Fin (n - b)) ℝ := A.submatrix (tailIdx hb_m) (tailIdx hb_n)
/-- Definitional unfolding of `botRightBlock`. -/
theorem botRightBlock_def {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) :
    botRightBlock A hb_m hb_n = A.submatrix (tailIdx hb_m) (tailIdx hb_n) := rfl
@[simp, grind =] theorem botRightBlock_apply {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) (i : Fin (m - b)) (j : Fin (n - b)) :
    botRightBlock A hb_m hb_n i j = A (tailIdx hb_m i) (tailIdx hb_n j) := rfl

/-- Reindexing `A` along `finSplitEquiv hb_m` and `finSplitEquiv hb_n` exhibits `A` as the `2 × 2`
block matrix `fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`. -/
theorem submatrix_finSplitEquiv_eq_fromBlocks {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) :
    A.submatrix (finSplitEquiv hb_m) (finSplitEquiv hb_n) =
      Matrix.fromBlocks (topLeftBlock A hb_m hb_n) (topRightBlock A hb_m hb_n)
        (botLeftBlock A hb_m hb_n) (botRightBlock A hb_m hb_n) := by
  ext (i | i) (j | j) <;> rfl

/-- Block-diagonal nuclear-norm additivity for `Matrix.fromBlocks A₁₁ 0 0 A₂₂`. -/
theorem nuclearNorm_fromBlocks_zero_offDiag {m₁ m₂ n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin m₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin m₂) (Fin n₂) ℝ) :
    Matrix.nuclearNorm (Matrix.fromBlocks A₁₁ (0 : Matrix (Fin m₁) (Fin n₂) ℝ) 0 A₂₂) =
      Matrix.nuclearNorm A₁₁ + Matrix.nuclearNorm A₂₂ :=
  Matrix.nuclearNorm_fromBlocks_zero A₁₁ A₂₂

/-- Block-diagonal nuclear-norm additivity on a partitioned matrix: if `A₁₂ = 0` and `A₂₁ = 0`,
then `‖A‖_* = ‖A₁₁‖_* + ‖A₂₂‖_*`. -/
theorem nuclearNorm_eq_add_of_offDiag_blocks_zero {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hb_m : b ≤ m} {hb_n : b ≤ n}
    (h₁₂ : topRightBlock A hb_m hb_n = 0) (h₂₁ : botLeftBlock A hb_m hb_n = 0) :
    Matrix.nuclearNorm A = Matrix.nuclearNorm (topLeftBlock A hb_m hb_n) +
      Matrix.nuclearNorm (botRightBlock A hb_m hb_n) := by
  rw [← Matrix.nuclearNorm_submatrix_equiv (finSplitEquiv hb_m) (finSplitEquiv hb_n) A,
    submatrix_finSplitEquiv_eq_fromBlocks, h₁₂, h₂₁, Matrix.nuclearNorm_fromBlocks_zero]

/-- Block pinching lower bound `‖A₁₁‖_* + ‖A₂₂‖_* ≤ ‖A‖_*` for any partitioned matrix `A`. -/
theorem nuclearNorm_blocks_add_le {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) :
    Matrix.nuclearNorm (topLeftBlock A hb_m hb_n) +
      Matrix.nuclearNorm (botRightBlock A hb_m hb_n) ≤ Matrix.nuclearNorm A := by
  rw [← Matrix.nuclearNorm_submatrix_equiv (finSplitEquiv hb_m) (finSplitEquiv hb_n) A,
    submatrix_finSplitEquiv_eq_fromBlocks]
  exact Matrix.nuclearNorm_add_le_nuclearNorm_fromBlocks _ _ _ _

private lemma schattenNorm_rpow_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {p : ℝ} (hp : 0 < p) (X : Matrix ι κ ℝ) :
    Matrix.schattenNorm p X ^ p =
      ∑ i : Fin (Fintype.card κ), ((X.toEuclideanLin).singularValues i) ^ p := by
  have hsum : 0 ≤ ∑ i : Fin (Fintype.card κ), ((X.toEuclideanLin).singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg ((X.toEuclideanLin).singularValues_nonneg i) p
  rw [Matrix.schattenNorm_def, ← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma schattenNorm_diagonal_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (d : ι → ℝ) :
    Matrix.schattenNorm p (Matrix.diagonal d) ^ p = ∑ i : ι, |d i| ^ p := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℝ := fun k ↦ |d (e k)|
  let π : Fin (Fintype.card ι) ≃ ι := (Fin.revPerm.trans (Tuple.sort f)).trans e
  have hπ : Antitone fun k : Fin (Fintype.card ι) ↦ ‖d (π k)‖ := fun _ _ hab ↦ by
    simp only [π, Equiv.trans_apply, Fin.revPerm_apply, Real.norm_eq_abs]
    exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hab)
  have hdiag (k : Fin (Fintype.card ι)) :
      ((Matrix.diagonal d).toEuclideanLin).singularValues k = |d (π k)| := by
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Real.norm_eq_abs] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun ι ℝ) d π hπ k
  rw [schattenNorm_rpow_self hp]; simp_rw [hdiag]
  exact Fintype.sum_equiv π (fun k ↦ |d (π k)| ^ p) (fun i ↦ |d i| ^ p) fun _ ↦ rfl

/-- Schatten-`p` `p`-th power additivity on block-diagonal square matrices for `0 < p`:
`‖fromBlocks A₁₁ 0 0 A₂₂‖_p^p = ‖A₁₁‖_p^p + ‖A₂₂‖_p^p`. -/
theorem schattenNorm_fromBlocks_zero_rpow {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    {p : ℝ} (hp : 0 < p) :
    Matrix.schattenNorm p (Matrix.fromBlocks A₁₁ (0 : Matrix (Fin n₁) (Fin n₂) ℝ) 0 A₂₂) ^ p =
      Matrix.schattenNorm p A₁₁ ^ p + Matrix.schattenNorm p A₂₂ ^ p := by
  obtain ⟨U₁, V₁, hA₁₁⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A₁₁
  obtain ⟨U₂, V₂, hA₂₂⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A₂₂
  let σ₁ : Fin n₁ → ℝ := fun i ↦ (A₁₁.toEuclideanLin).singularValues i
  let σ₂ : Fin n₂ → ℝ := fun j ↦ (A₂₂.toEuclideanLin).singularValues j
  let U := fromBlocksUnitary U₁ U₂; let V := fromBlocksUnitary V₁ V₂
  have hdiag : Matrix.diagonal (Sum.elim σ₁ σ₂) =
      Matrix.fromBlocks (Matrix.diagonal σ₁) (0 : Matrix _ _ ℝ) 0 (Matrix.diagonal σ₂) := by
    ext (i | i) (j | j) <;> simp [Matrix.diagonal]
  have hblk : Matrix.fromBlocks A₁₁ (0 : Matrix (Fin n₁) (Fin n₂) ℝ) 0 A₂₂ =
      (U : Matrix _ _ ℝ) * Matrix.diagonal (Sum.elim σ₁ σ₂) * (V : Matrix _ _ ℝ) := by
    conv_lhs => rw [hA₁₁, hA₂₂]
    change _ = Matrix.fromBlocks U₁.1 0 0 U₂.1 * Matrix.diagonal (Sum.elim σ₁ σ₂) *
      Matrix.fromBlocks V₁.1 0 0 V₂.1
    rw [hdiag, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [σ₁, σ₂]
  rw [hblk, Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul,
    schattenNorm_diagonal_rpow hp, Fintype.sum_sum_type, schattenNorm_rpow_self hp A₁₁,
    schattenNorm_rpow_self hp A₂₂]
  have h1 : ∑ x : Fin n₁, |Sum.elim σ₁ σ₂ (Sum.inl x)| ^ p =
      ∑ i : Fin (Fintype.card (Fin n₁)), ((A₁₁.toEuclideanLin).singularValues i) ^ p := by
    rw [Fintype.card_fin]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [σ₁, abs_of_nonneg ((A₁₁.toEuclideanLin).singularValues_nonneg i)]
  have h2 : ∑ x : Fin n₂, |Sum.elim σ₁ σ₂ (Sum.inr x)| ^ p =
      ∑ j : Fin (Fintype.card (Fin n₂)), ((A₂₂.toEuclideanLin).singularValues j) ^ p := by
    rw [Fintype.card_fin]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [σ₂, abs_of_nonneg ((A₂₂.toEuclideanLin).singularValues_nonneg j)]
  exact congrArg₂ (· + ·) h1 h2

end BlockPartition

/-! ### 5. Observation 3: Optimal Rotation Matrices, Block Annihilation, and Gap Uniqueness -/

section OptimalRotations

/-- Subspace of `ℝ^d` spanned by the leading `b` columns of `Q : Matrix (Fin d) (Fin d) ℝ`. -/
def colSpanLead {d b : ℕ} (hb : b ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (Fin d → ℝ) := LinearMap.range (Q.submatrix id (leadIdx hb)).mulVecLin
/-- Definitional unfolding of `colSpanLead`. -/
theorem colSpanLead_def {d b : ℕ} (hb : b ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ) :
    colSpanLead hb Q = LinearMap.range (Q.submatrix id (leadIdx hb)).mulVecLin := rfl
@[simp, grind =] theorem mem_colSpanLead_iff {d b : ℕ} {hb : b ≤ d} {Q : Matrix (Fin d) (Fin d) ℝ}
    {x : Fin d → ℝ} :
    x ∈ colSpanLead hb Q ↔ ∃ c : Fin b → ℝ, (Q.submatrix id (leadIdx hb)) *ᵥ c = x :=
  LinearMap.mem_range
/-- Each of the first `b` columns of `Q` belongs to `colSpanLead hb Q`. -/
theorem col_mem_colSpanLead {d b : ℕ} (hb : b ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ) (k : Fin b) :
    (fun i : Fin d ↦ Q i (leadIdx hb k)) ∈ colSpanLead hb Q :=
  ⟨Pi.single k 1, by ext i; simp [Matrix.mulVec_single]⟩
@[simp, grind =] theorem colSpanLead_zero {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    colSpanLead (Nat.zero_le d) Q = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨c, rfl⟩; ext i; simp [Matrix.mulVec, dotProduct]

/-- Predicate asserting that orthogonal matrices `U ∈ O(m)` and `V ∈ O(n)` form an optimal
rotation pair at block size `b` with respect to a full SVD `D : Matrix.FullSVD m n`, meaning their
leading `b` columns span the same subspaces as the leading `b` columns of `D.U` and `D.V`. -/
def IsOptimalRotationPair {m n : ℕ} (D : Matrix.FullSVD m n) {b : ℕ}
    (hb_m : b ≤ m) (hb_n : b ≤ n)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) : Prop :=
  colSpanLead hb_m (U : Matrix (Fin m) (Fin m) ℝ) = colSpanLead hb_m D.U ∧
    colSpanLead hb_n (V : Matrix (Fin n) (Fin n) ℝ) = colSpanLead hb_n D.V
/-- Definitional unfolding of `IsOptimalRotationPair`. -/
theorem isOptimalRotationPair_def {m n : ℕ} (D : Matrix.FullSVD m n) {b : ℕ}
    (hb_m : b ≤ m) (hb_n : b ≤ n)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    IsOptimalRotationPair D hb_m hb_n U V ↔
      colSpanLead hb_m (U : Matrix (Fin m) (Fin m) ℝ) = colSpanLead hb_m D.U ∧
        colSpanLead hb_n (V : Matrix (Fin n) (Fin n) ℝ) = colSpanLead hb_n D.V := Iff.rfl
@[simp, grind =] theorem isOptimalRotationPair_iff {m n : ℕ} {D : Matrix.FullSVD m n} {b : ℕ}
    {hb_m : b ≤ m} {hb_n : b ≤ n}
    {U : Matrix.orthogonalGroup (Fin m) ℝ} {V : Matrix.orthogonalGroup (Fin n) ℝ} :
    IsOptimalRotationPair D hb_m hb_n U V ↔
      colSpanLead hb_m (U : Matrix (Fin m) (Fin m) ℝ) = colSpanLead hb_m D.U ∧
        colSpanLead hb_n (V : Matrix (Fin n) (Fin n) ℝ) = colSpanLead hb_n D.V := Iff.rfl

/-- Every full SVD `D` of `A` directly supplies an optimal rotation pair `(D.U, D.V)`. -/
theorem isOptimalRotationPair_of_isFullSVD {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    IsOptimalRotationPair D hb_m hb_n ⟨D.U, hD.1⟩ ⟨D.V, hD.2.1⟩ := ⟨rfl, rfl⟩

/-- Unconditional existence of a full SVD and optimal rotation pair on every real `m × n` matrix.
-/
theorem exists_isOptimalRotationPair {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) :
    ∃ (D : Matrix.FullSVD m n) (U : Matrix.orthogonalGroup (Fin m) ℝ)
      (V : Matrix.orthogonalGroup (Fin n) ℝ),
      D.IsFullSVD A ∧ IsOptimalRotationPair D hb_m hb_n U V :=
  let hD := Matrix.isFullSVD_canonicalFullSVD A
  ⟨Matrix.canonicalFullSVD A, ⟨_, hD.1⟩, ⟨_, hD.2.1⟩, hD,
    isOptimalRotationPair_of_isFullSVD hD hb_m hb_n⟩

private lemma botLeftBlock_transpose_mul_eq_zero_of_colSpanLead_eq {d b : ℕ} {hb : b ≤ d}
    {Q W : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hspan : colSpanLead hb Q = colSpanLead hb W) : botLeftBlock (Qᵀ * W) hb hb = 0 := by
  have hQQ := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  ext i j
  obtain ⟨c, hc⟩ := mem_colSpanLead_iff.mp (hspan ▸ col_mem_colSpanLead hb W j)
  have hmul : (Qᵀ * W) (tailIdx hb i) (leadIdx hb j) =
      (Qᵀ *ᵥ (fun r ↦ W r (leadIdx hb j))) (tailIdx hb i) := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [botLeftBlock_apply, hmul, ← hc, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : tailIdx hb i ≠ leadIdx hb k := (leadIdx_ne_tailIdx hb k i).symm
  have hentry := congrFun (congrFun hQQ (tailIdx hb i)) (leadIdx hb k)
  have hz : (Qᵀ * Q.submatrix id (leadIdx hb)) (tailIdx hb i) k = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hne, ↓reduceIte] using hentry
  rw [hz, zero_mul]

private lemma offDiag_and_blocks_orthogonal_of_colSpanLead_eq {d b : ℕ} {hb : b ≤ d}
    {Q W : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hW : W ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hspan : colSpanLead hb Q = colSpanLead hb W) :
    topRightBlock (Qᵀ * W) hb hb = 0 ∧ botLeftBlock (Qᵀ * W) hb hb = 0 ∧
      topLeftBlock (Qᵀ * W) hb hb ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧
      botRightBlock (Qᵀ * W) hb hb ∈ Matrix.orthogonalGroup (Fin (d - b)) ℝ := by
  have h₂₁ := botLeftBlock_transpose_mul_eq_zero_of_colSpanLead_eq hQ hspan
  have h₂₁_symm := botLeftBlock_transpose_mul_eq_zero_of_colSpanLead_eq hW hspan.symm
  have h₁₂ : topRightBlock (Qᵀ * W) hb hb = 0 := by
    ext i j; have h := congrFun (congrFun h₂₁_symm j) i
    simpa only [botLeftBlock_apply, topRightBlock_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm] using h
  let M := Qᵀ * W
  have hMMt : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp
    (Submonoid.mul_mem _ (transpose_mem_orthogonalGroup ⟨Q, hQ⟩) hW)
  let e := finSplitEquiv hb
  have hsub_M : M.submatrix e e =
      Matrix.fromBlocks (topLeftBlock M hb hb) 0 0 (botRightBlock M hb hb) := by
    rw [submatrix_finSplitEquiv_eq_fromBlocks, h₁₂, h₂₁]
  have hsub_one : (1 : Matrix (Fin d) (Fin d) ℝ).submatrix e e = Matrix.fromBlocks 1 0 0 1 := by
    ext (i | i) (j | j)
    · simp [e, Matrix.one_apply, (leadIdx_injective hb).eq_iff]
    · simp [e, Matrix.one_apply, leadIdx_ne_tailIdx hb]
    · simp [e, Matrix.one_apply, (leadIdx_ne_tailIdx hb _ _).symm]
    · simp [e, Matrix.one_apply, (tailIdx_injective hb).eq_iff]
  have hprod : Matrix.fromBlocks (topLeftBlock M hb hb * (topLeftBlock M hb hb)ᵀ) 0 0
      (botRightBlock M hb hb * (botRightBlock M hb hb)ᵀ) = Matrix.fromBlocks 1 0 0 1 := by
    have h1 := congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X.submatrix e e) hMMt
    rw [submatrix_mul_of_equiv e e e, show Mᵀ.submatrix e e = (M.submatrix e e)ᵀ from rfl,
      hsub_M, hsub_one, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at h1
    simpa using h1
  obtain ⟨h11, -, -, h22⟩ := Matrix.fromBlocks_inj.mp hprod
  exact ⟨h₁₂, h₂₁, (Matrix.mem_orthogonalGroup_iff _ _).mpr h11,
    (Matrix.mem_orthogonalGroup_iff _ _).mpr h22⟩

private lemma lead_lt_min {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n) (i : Fin b) :
    i.1 < min m n := Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hb_m, lt_of_lt_of_le i.2 hb_n⟩

private lemma tail_lt_min {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (j : Fin (min (m - b) (n - b))) : b + j.1 < min m n := by
  have := (Nat.lt_min.mp j.2).1; have := (Nat.lt_min.mp j.2).2
  exact Nat.lt_min.mpr ⟨by omega, by omega⟩

private lemma submatrix_sigmaMatrix_eq_fromBlocks {m n b : ℕ} (D : Matrix.FullSVD m n)
    (hb_m : b ≤ m) (hb_n : b ≤ n) :
    D.sigmaMatrix.submatrix (finSplitEquiv hb_m) (finSplitEquiv hb_n) =
      Matrix.fromBlocks
        (Matrix.diagonal fun i : Fin b ↦ D.s ⟨i.1, lead_lt_min hb_m hb_n i⟩) 0 0
        (Matrix.rectDiagMatrix fun j : Fin (min (m - b) (n - b)) ↦
          D.s ⟨b + j.1, tail_lt_min hb_m hb_n j⟩) := by
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, finSplitEquiv_inl, Matrix.FullSVD.sigmaMatrix_apply,
      val_leadIdx, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)]
  · simp only [Matrix.submatrix_apply, finSplitEquiv_inl, finSplitEquiv_inr,
      Matrix.FullSVD.sigmaMatrix_apply, val_leadIdx, val_tailIdx, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, show i.1 ≠ b + j.1 by omega, ↓reduceDIte]
  · simp only [Matrix.submatrix_apply, finSplitEquiv_inr, finSplitEquiv_inl,
      Matrix.FullSVD.sigmaMatrix_apply, val_tailIdx, val_leadIdx, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, show b + i.1 ≠ j.1 by omega, ↓reduceDIte]
  · simp only [Matrix.submatrix_apply, finSplitEquiv_inr, Matrix.FullSVD.sigmaMatrix_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.rectDiagMatrix_apply]
    split_ifs with h1 h2
    · rfl
    · exfalso; simp only [val_tailIdx] at h1; omega
    · exfalso; simp only [val_tailIdx] at h1; omega
    · rfl

private lemma submatrix_rotated_eq_fromBlocks {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} {hb_m : b ≤ m} {hb_n : b ≤ n}
    {U : Matrix.orthogonalGroup (Fin m) ℝ} {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hD : D.IsFullSVD A) (hopt : IsOptimalRotationPair D hb_m hb_n U V) :
    let A_tilde := (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)
    let P := (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * D.U
    let Q := (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * D.V
    topLeftBlock P hb_m hb_m ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧
      botRightBlock P hb_m hb_m ∈ Matrix.orthogonalGroup (Fin (m - b)) ℝ ∧
      topLeftBlock Q hb_n hb_n ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧
      botRightBlock Q hb_n hb_n ∈ Matrix.orthogonalGroup (Fin (n - b)) ℝ ∧
      A_tilde.submatrix (finSplitEquiv hb_m) (finSplitEquiv hb_n) =
        Matrix.fromBlocks
          (topLeftBlock P hb_m hb_m *
            Matrix.diagonal (fun i : Fin b ↦ D.s ⟨i.1, lead_lt_min hb_m hb_n i⟩) *
            (topLeftBlock Q hb_n hb_n)ᵀ) 0 0
          (botRightBlock P hb_m hb_m *
            Matrix.rectDiagMatrix (fun j : Fin (min (m - b) (n - b)) ↦
              D.s ⟨b + j.1, tail_lt_min hb_m hb_n j⟩) *
            (botRightBlock Q hb_n hb_n)ᵀ) := by
  intro A_tilde P Q
  obtain ⟨hP₁₂, hP₂₁, hP₁₁, hP₂₂⟩ :=
    offDiag_and_blocks_orthogonal_of_colSpanLead_eq U.2 hD.1 hopt.1
  obtain ⟨hQ₁₂, hQ₂₁, hQ₁₁, hQ₂₂⟩ :=
    offDiag_and_blocks_orthogonal_of_colSpanLead_eq V.2 hD.2.1 hopt.2
  refine ⟨hP₁₁, hP₂₂, hQ₁₁, hQ₂₂, ?_⟩
  have hAtilde_eq : A_tilde = P * D.sigmaMatrix * Qᵀ := by
    simp only [A_tilde, P, Q, hD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  let em := finSplitEquiv hb_m; let en := finSplitEquiv hb_n
  have hP_sub : P.submatrix em em =
      Matrix.fromBlocks (topLeftBlock P hb_m hb_m) 0 0 (botRightBlock P hb_m hb_m) := by
    rw [submatrix_finSplitEquiv_eq_fromBlocks, hP₁₂, hP₂₁]
  have hQ_sub : Qᵀ.submatrix en en =
      (Matrix.fromBlocks (topLeftBlock Q hb_n hb_n) 0 0 (botRightBlock Q hb_n hb_n))ᵀ := by
    change (Q.submatrix en en)ᵀ = _; rw [submatrix_finSplitEquiv_eq_fromBlocks, hQ₁₂, hQ₂₁]
  rw [hAtilde_eq, submatrix_mul_of_equiv em en en, submatrix_mul_of_equiv em em en, hP_sub,
    submatrix_sigmaMatrix_eq_fromBlocks D hb_m hb_n, hQ_sub, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- **Off-diagonal annihilation (top-right block)**: for any optimal rotation pair `(U, V)` of a
full SVD `D` of `A`, the top-right block `(Uᵀ * A * V)₁₂` vanishes identically. -/
theorem IsOptimalRotationPair.topRightBlock_eq_zero {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} {hb_m : b ≤ m} {hb_n : b ≤ n}
    {U : Matrix.orthogonalGroup (Fin m) ℝ} {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hD : D.IsFullSVD A) (hopt : IsOptimalRotationPair D hb_m hb_n U V) :
    topRightBlock ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ))
      hb_m hb_n = 0 := by
  have hblk := (submatrix_rotated_eq_fromBlocks hD hopt).2.2.2.2
  rw [submatrix_finSplitEquiv_eq_fromBlocks] at hblk; exact (Matrix.fromBlocks_inj.mp hblk).2.1

/-- **Off-diagonal annihilation (bottom-left block)**: for any optimal rotation pair `(U, V)` of a
full SVD `D` of `A`, the bottom-left block `(Uᵀ * A * V)₂₁` vanishes identically. -/
theorem IsOptimalRotationPair.botLeftBlock_eq_zero {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} {hb_m : b ≤ m} {hb_n : b ≤ n}
    {U : Matrix.orthogonalGroup (Fin m) ℝ} {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hD : D.IsFullSVD A) (hopt : IsOptimalRotationPair D hb_m hb_n U V) :
    botLeftBlock ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ))
      hb_m hb_n = 0 := by
  have hblk := (submatrix_rotated_eq_fromBlocks hD hopt).2.2.2.2
  rw [submatrix_finSplitEquiv_eq_fromBlocks] at hblk; exact (Matrix.fromBlocks_inj.mp hblk).2.2.1

/-- **Exact nuclear-norm block decoupling**: for any optimal rotation pair `(U, V)` of `A`,
setting `A_tilde := Uᵀ * A * V`, `‖A‖_* = ‖(A_tilde)₁₁‖_* + ‖(A_tilde)₂₂‖_*`. -/
theorem IsOptimalRotationPair.nuclearNorm_eq_add {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} {hb_m : b ≤ m} {hb_n : b ≤ n}
    {U : Matrix.orthogonalGroup (Fin m) ℝ} {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hD : D.IsFullSVD A) (hopt : IsOptimalRotationPair D hb_m hb_n U V) :
    let A_tilde := (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)
    Matrix.nuclearNorm A = Matrix.nuclearNorm (topLeftBlock A_tilde hb_m hb_n) +
      Matrix.nuclearNorm (botRightBlock A_tilde hb_m hb_n) := by
  intro A_tilde
  rw [← nuclearNorm_transpose_orthogonal_mul_orthogonal U A V]
  exact nuclearNorm_eq_add_of_offDiag_blocks_zero
    (hopt.topRightBlock_eq_zero hD) (hopt.botLeftBlock_eq_zero hD)

/-- **Top-left singular-value capture**: for any optimal rotation pair `(U, V)` of `A`, the `b`
singular values of `(Uᵀ * A * V)₁₁` are the leading `b` singular values of `A`. -/
theorem IsOptimalRotationPair.singularValues_topLeftBlock {m n b : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} {hb_m : b ≤ m} {hb_n : b ≤ n}
    {U : Matrix.orthogonalGroup (Fin m) ℝ} {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hD : D.IsFullSVD A) (hopt : IsOptimalRotationPair D hb_m hb_n U V) (i : Fin b) :
    (((topLeftBlock ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ))
        hb_m hb_n).toEuclideanLin).singularValues i) =
      (A.toEuclideanLin).singularValues
        (⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hb_m, lt_of_lt_of_le i.2 hb_n⟩⟩ :
          Fin (min m n)) := by
  obtain ⟨hP₁₁, -, hQ₁₁, -, hblk⟩ := submatrix_rotated_eq_fromBlocks hD hopt
  rw [submatrix_finSplitEquiv_eq_fromBlocks] at hblk
  have h11 := (Matrix.fromBlocks_inj.mp hblk).1
  let s₁ : Fin b → ℝ := fun k ↦ D.s ⟨k.1, lead_lt_min hb_m hb_n k⟩
  let P₁ := orthogonalToUnitary ⟨_, hP₁₁⟩
  let Q₁t := orthogonalToUnitary ⟨_, transpose_mem_orthogonalGroup ⟨_, hQ₁₁⟩⟩
  have heq := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (topLeftBlock ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)) hb_m hb_n)
    s₁ (fun k ↦ hD.2.2.1 _)
    (fun a c hac ↦ hD.2.2.2.1 (show (⟨a.1, _⟩ : Fin (min m n)) ≤ ⟨c.1, _⟩ from hac))
    P₁ Q₁t h11 i
  rw [heq]; exact hD.singularValues_eq _

/-- **Bottom-right singular-value capture**: for any optimal rotation pair `(U, V)` of `A`, the
singular values of `(Uᵀ * A * V)₂₂` are the trailing singular values `σ_{b + j}(A)`. -/
theorem IsOptimalRotationPair.singularValues_botRightBlock {m n b : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} {hb_m : b ≤ m} {hb_n : b ≤ n}
    {U : Matrix.orthogonalGroup (Fin m) ℝ} {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hD : D.IsFullSVD A) (hopt : IsOptimalRotationPair D hb_m hb_n U V)
    (j : Fin (min (m - b) (n - b))) :
    (((botRightBlock ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ))
        hb_m hb_n).toEuclideanLin).singularValues j) =
      (A.toEuclideanLin).singularValues
        (⟨b + j.1, Nat.lt_min.mpr
          ⟨by have := (Nat.lt_min.mp j.2).1; omega,
           by have := (Nat.lt_min.mp j.2).2; omega⟩⟩ : Fin (min m n)) := by
  obtain ⟨-, hP₂₂, -, hQ₂₂, hblk⟩ := submatrix_rotated_eq_fromBlocks hD hopt
  rw [submatrix_finSplitEquiv_eq_fromBlocks] at hblk
  have h22 := (Matrix.fromBlocks_inj.mp hblk).2.2.2
  let s₂ : Fin (min (m - b) (n - b)) → ℝ := fun k ↦ D.s ⟨b + k.1, tail_lt_min hb_m hb_n k⟩
  let D₂ : Matrix.FullSVD (m - b) (n - b) :=
    ⟨botRightBlock ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * D.U) hb_m hb_m, s₂,
      botRightBlock ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * D.V) hb_n hb_n⟩
  have hsigma₂ : D₂.sigmaMatrix = Matrix.rectDiagMatrix s₂ := by ext; rfl
  have hD₂ : D₂.IsFullSVD
      (botRightBlock ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ))
        hb_m hb_n) :=
    ⟨hP₂₂, hQ₂₂, fun k ↦ hD.2.2.1 _,
      fun a c hac ↦ hD.2.2.2.1 (show (⟨b + a.1, _⟩ : Fin (min m n)) ≤ ⟨b + c.1, _⟩ from
        Nat.add_le_add_left hac b),
      by rw [Matrix.FullSVD.eval_def, hsigma₂]; exact h22⟩
  rw [← hD₂.singularValues_eq j]; exact hD.singularValues_eq _

private lemma colSpanLead_V_eq_of_singularValue_gap {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D₁ D₂ : Matrix.FullSVD m n} (hD₁ : D₁.IsFullSVD A) (hD₂ : D₂.IsFullSVD A)
    (hb₀ : 1 ≤ b) (hb : b < min m n) (hb_n : b ≤ n)
    (hgap : (A.toEuclideanLin).singularValues (⟨b, hb⟩ : Fin (min m n)) <
      (A.toEuclideanLin).singularValues
        (⟨b - 1, Nat.lt_of_le_of_lt (Nat.sub_le b 1) hb⟩ : Fin (min m n))) :
    colSpanLead hb_n D₁.V = colSpanLead hb_n D₂.V := by
  let μ : Fin n → ℝ := fun r ↦
    if r.1 < min m n then ((A.toEuclideanLin).singularValues r.1) ^ 2 else 0
  have hgram_eq : ∀ {D : Matrix.FullSVD m n}, D.IsFullSVD A →
      (Aᵀ * A) * D.V = D.V * Matrix.diagonal μ := fun {D} hD ↦ by
    have hU := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
    have hV := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
    have hS : D.sigmaMatrix = Matrix.rectDiagMatrix D.s := by ext; rfl
    have hSS : D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal μ := by
      rw [hS, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_rectDiagMatrix_mul]
      congr 1; funext r
      by_cases hr : r.1 < min m n
      · simp only [hr, ↓reduceDIte, ↓reduceIte, μ, star_trivial, ← sq,
          hD.singularValues_eq ⟨r.1, hr⟩]
      · simp only [hr, ↓reduceDIte, ↓reduceIte, μ]
    calc (Aᵀ * A) * D.V = (D.U * D.sigmaMatrix * D.Vᵀ)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V := by
          rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
      _ = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal μ := by
          rw [hU, Matrix.mul_one, hV, Matrix.mul_one, Matrix.mul_assoc, hSS]
  have hle : ∀ {X Y : Matrix.FullSVD m n}, X.IsFullSVD A → Y.IsFullSVD A →
      colSpanLead hb_n X.V ≤ colSpanLead hb_n Y.V := fun {X Y} hX hY ↦ by
    let W := Y.Vᵀ * X.V
    have hcomm : Matrix.diagonal μ * W = W * Matrix.diagonal μ := calc
      Matrix.diagonal μ * W = (Y.V * Matrix.diagonal μ)ᵀ * X.V := by
        simp [W, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = ((Aᵀ * A) * Y.V)ᵀ * X.V := by rw [hgram_eq hY]
      _ = Y.Vᵀ * ((Aᵀ * A) * X.V) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = W * Matrix.diagonal μ := by rw [hgram_eq hX, ← Matrix.mul_assoc]
    have hW_zero : ∀ (i : Fin (n - b)) (j : Fin b), W (tailIdx hb_n i) (leadIdx hb_n j) = 0 :=
      fun i j ↦ by
      let r := tailIdx hb_n i; let c := leadIdx hb_n j
      have hrc := congrFun (congrFun hcomm r) c
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hrc
      have hgap' : (A.toEuclideanLin).singularValues b <
          (A.toEuclideanLin).singularValues (b - 1) := hgap
      have hpos_bm1 : 0 < (A.toEuclideanLin).singularValues (b - 1) :=
        lt_of_le_of_lt ((A.toEuclideanLin).singularValues_nonneg _) hgap'
      have hc_lt : c.1 < min m n := lt_of_lt_of_le j.2 (by omega)
      have hμ_c : ((A.toEuclideanLin).singularValues (b - 1)) ^ 2 ≤ μ c := by
        simp only [μ, hc_lt, ↓reduceIte]
        exact pow_le_pow_left₀ hpos_bm1.le
          ((A.toEuclideanLin).singularValues_antitone (by dsimp [c]; omega)) 2
      have hμ_r : μ r < ((A.toEuclideanLin).singularValues (b - 1)) ^ 2 := by
        by_cases hr : r.1 < min m n
        · simp only [μ, hr, ↓reduceIte]
          have hlt := lt_of_le_of_lt
            ((A.toEuclideanLin).singularValues_antitone (show b ≤ r.1 by dsimp [r]; omega)) hgap'
          exact pow_lt_pow_left₀ hlt ((A.toEuclideanLin).singularValues_nonneg _) (by decide)
        · simp only [μ, hr, ↓reduceIte]; exact sq_pos_of_pos hpos_bm1
      have hne : μ r - μ c ≠ 0 := sub_ne_zero.mpr (lt_of_lt_of_le hμ_r hμ_c).ne
      exact (mul_eq_zero.mp (show (μ r - μ c) * W r c = 0 by linarith)).resolve_left hne
    rintro x ⟨u, rfl⟩
    have hYYt := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hY.2.1
    have hmat : Y.V.submatrix id (leadIdx hb_n) * topLeftBlock W hb_n hb_n =
        X.V.submatrix id (leadIdx hb_n) := by
      have hYW : Y.V * W = X.V := by rw [← Matrix.mul_assoc, hYYt, Matrix.one_mul]
      ext k j
      have hkj := congrFun (congrFun hYW k) (leadIdx hb_n j)
      rw [Matrix.mul_apply, ← Equiv.sum_comp (finSplitEquiv hb_n), Fintype.sum_sum_type] at hkj
      have hz : ∑ i : Fin (n - b), Y.V k (finSplitEquiv hb_n (Sum.inr i)) *
          W (finSplitEquiv hb_n (Sum.inr i)) (leadIdx hb_n j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [finSplitEquiv_inr, hW_zero i j, mul_zero]
      rw [hz, add_zero] at hkj
      simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, topLeftBlock_apply,
        finSplitEquiv_inl] using hkj
    exact ⟨topLeftBlock W hb_n hb_n *ᵥ u, by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmat]⟩
  exact le_antisymm (hle hD₁ hD₂) (hle hD₂ hD₁)

/-- **Uniqueness of the optimal leading singular subspaces under a singular-value gap**: if
`1 ≤ b < min m n` and `σ_{b+1}(A) < σ_b(A)` (`singularValues b < singularValues (b - 1)`), then
every pair of full SVDs `D₁, D₂` of `A` determines the exact same leading `b`-dimensional left and
right singular subspaces `colSpanLead hb_m D.U` and `colSpanLead hb_n D.V`. -/
theorem colSpanLead_unique_of_singularValue_gap {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D₁ D₂ : Matrix.FullSVD m n} (hD₁ : D₁.IsFullSVD A) (hD₂ : D₂.IsFullSVD A)
    (hb₀ : 1 ≤ b) (hb : b < min m n) (hb_m : b ≤ m) (hb_n : b ≤ n)
    (hgap : (A.toEuclideanLin).singularValues (⟨b, hb⟩ : Fin (min m n)) <
      (A.toEuclideanLin).singularValues
        (⟨b - 1, Nat.lt_of_le_of_lt (Nat.sub_le b 1) hb⟩ : Fin (min m n))) :
    colSpanLead hb_m D₁.U = colSpanLead hb_m D₂.U ∧
      colSpanLead hb_n D₁.V = colSpanLead hb_n D₂.V := by
  refine ⟨?_, colSpanLead_V_eq_of_singularValue_gap hD₁ hD₂ hb₀ hb hb_n hgap⟩
  have hb' : b < min n m := Nat.min_comm m n ▸ hb
  have hadj : (Aᵀ.toEuclideanLin).singularValues = (A.toEuclideanLin).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have hgap' : (Aᵀ.toEuclideanLin).singularValues (⟨b, hb'⟩ : Fin (min n m)) <
      (Aᵀ.toEuclideanLin).singularValues
        (⟨b - 1, Nat.lt_of_le_of_lt (Nat.sub_le b 1) hb'⟩ : Fin (min n m)) := by
    simpa only [hadj] using hgap
  exact colSpanLead_V_eq_of_singularValue_gap hD₁.transpose hD₂.transpose hb₀ hb' hb_m hgap'

/-- Non-vacuity witness on `Fin 3 × Fin 2` at block size `b = 1` exhibiting a rectangular matrix
with nontrivial orthogonal factors and strict singular-value gap `σ₂(A) = 2 < 5 = σ₁(A)`. -/
theorem exists_singularValue_gap_fin_three_two :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (D : Matrix.FullSVD 3 2),
      D.IsFullSVD A ∧ D.U ≠ 1 ∧ D.V ≠ 1 ∧
        (A.toEuclideanLin).singularValues (⟨1, by decide⟩ : Fin (min 3 2)) <
          (A.toEuclideanLin).singularValues (⟨0, by decide⟩ : Fin (min 3 2)) := by
  let D : Matrix.FullSVD 3 2 := ⟨witnessUTVFinThreeTwo.U.1, ![5, 2], witnessUTVFinThreeTwo.V.1⟩
  have hD : D.IsFullSVD D.eval :=
    ⟨witnessUTVFinThreeTwo.U.2, witnessUTVFinThreeTwo.V.2,
      fun i ↦ by fin_cases i <;> norm_num [D],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [D], rfl⟩
  have hw := isUTVFactorization_witnessUTVFinThreeTwo
  refine ⟨D.eval, D, hD, hw.2.2.1, hw.2.2.2, ?_⟩
  rw [← hD.singularValues_eq ⟨1, by decide⟩, ← hD.singularValues_eq ⟨0, by decide⟩]
  norm_num [D]

end OptimalRotations

end Papers.arxiv_1903_11543
