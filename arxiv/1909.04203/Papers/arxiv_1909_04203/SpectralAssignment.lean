module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Scott, Eric Mjolsness, "Novel
   diffusion-derived distance measures for graphs", arXiv:1909.04203 (v1),
   https://arxiv.org/abs/1909.04203. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Optimization.Combinatorial.Hungarian
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1909_04203.Defs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Spectral Diagonalization, LAP Upper Bounds, and Spectral Lower Bound

Formalization of the spectral basis change, rectangular Linear Assignment Problem upper bounds
and strong duality (`GDWEC.tex:969-1060`), and column-unit-norm spectral lower bound
(`GDWEC.tex:1577-1637`) from C. B. Scott and E. Mjolsness,
*Novel diffusion-derived distance measures for graphs* (`arXiv:1909.04203v1`, `GDWEC.tex`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1909_04203.IsSubpermMatrix`,
  `Papers.arxiv_1909_04203.isSubpermMatrix_iff_isFullAssignment_transpose`,
  `Papers.arxiv_1909_04203.subpermOfEmbedding`,
  `Papers.arxiv_1909_04203.isOrthoProlongation_subpermOfEmbedding`.
* `Papers.arxiv_1909_04203.sortedLapEigenvalues`,
  `Papers.arxiv_1909_04203.sortedLapEigenvectorMatrix`,
  `Papers.arxiv_1909_04203.frobenius_norm_sq_diagonal_conj`,
  `Papers.arxiv_1909_04203.linearDiffObj_eq_sum_diagonal_conj`,
  `Papers.arxiv_1909_04203.expDiffObj_eq_sum_diagonal_conj`.
* `Papers.arxiv_1909_04203.matchingLinearCost`, `Papers.arxiv_1909_04203.matchingExpCost`,
  `Papers.arxiv_1909_04203.linearDiffDistAtAlpha_le_lap`,
  `Papers.arxiv_1909_04203.linearDiffDistAtAlpha_le_fullAssignment_lap`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_le_lap`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_le_fullAssignment_lap`,
  `Papers.arxiv_1909_04203.tsgddSq_le_lap`,
  `Papers.arxiv_1909_04203.tsgddSq_le_fullAssignment_lap`,
  `Papers.arxiv_1909_04203.exists_optimal_fullAssignment_linear_lap`.
* `Papers.arxiv_1909_04203.IsUnitColMatrix`,
  `Papers.arxiv_1909_04203.isUnitColMatrix_iff_mem_unitColNormSet`,
  `Papers.arxiv_1909_04203.slbAssignmentMatrix`,
  `Papers.arxiv_1909_04203.spectralLowerBound`,
  `Papers.arxiv_1909_04203.spectralLowerBound_le_linearDiffDistAtAlpha`,
  `Papers.arxiv_1909_04203.sInf_spectralLowerBound_le_linearDiffDistSq`.

## Source correspondence

* `GDWEC.tex:969-1060`: `IsSubpermMatrix`, `isSubpermMatrix_iff_isFullAssignment_transpose`,
  `frobenius_norm_sq_diagonal_conj`, `linearDiffDistAtAlpha_le_lap`,
  `linearDiffDistAtAlpha_le_fullAssignment_lap`, `expDiffDistAtTimeAlpha_le_lap`,
  `expDiffDistAtTimeAlpha_le_fullAssignment_lap`, `tsgddSq_le_lap`,
  `tsgddSq_le_fullAssignment_lap`, `exists_optimal_fullAssignment_linear_lap`
  (Theorem 4, `thm:LAP_bound`, `eqn:diagonal`--`eqn:simple_d_tilde`).
* `GDWEC.tex:1577-1637`: `IsUnitColMatrix`, `isUnitColMatrix_iff_mem_unitColNormSet`,
  `slbAssignmentMatrix`, `spectralLowerBound_le_linearDiffDistAtAlpha`,
  `sInf_spectralLowerBound_le_linearDiffDistSq` (Section 10.1, `appndx:slb`).
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_1909_04203

/-! ### 1. Subpermutation Matrices and Rectangular Assignments -/

section SubpermutationMatrices

/-- A `{0, 1}`-valued matrix `M : Matrix V₂ V₁ ℝ` satisfying `Mᵀ * M = 1`
(`GDWEC.tex:1035-1036`). -/
def IsSubpermMatrix {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    (M : Matrix V₂ V₁ ℝ) : Prop :=
  M.transpose * M = 1 ∧ ∀ i j, M i j = 0 ∨ M i j = 1

/-- Definitional unfolding of `IsSubpermMatrix`. -/
theorem isSubpermMatrix_def {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    (M : Matrix V₂ V₁ ℝ) :
    IsSubpermMatrix M = (M.transpose * M = 1 ∧ ∀ i j, M i j = 0 ∨ M i j = 1) := by
  unfold IsSubpermMatrix
  rfl

/-- Characterization of `IsSubpermMatrix`. -/
@[simp, grind =]
theorem isSubpermMatrix_iff {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    {M : Matrix V₂ V₁ ℝ} :
    IsSubpermMatrix M ↔ M.transpose * M = 1 ∧ ∀ i j, M i j = 0 ∨ M i j = 1 := by
  rw [isSubpermMatrix_def]

/-- Every subpermutation matrix is column-orthonormal (`GDWEC.tex:943`, `1035`). -/
theorem IsSubpermMatrix.isOrthoProlongation {V₁ V₂ : Type*} [Fintype V₂]
    [DecidableEq V₁] {M : Matrix V₂ V₁ ℝ} (hM : IsSubpermMatrix M) :
    IsOrthoProlongation M := by
  rw [isOrthoProlongation_iff]
  exact (isSubpermMatrix_iff.mp hM).1

/-- Equivalence between `IsSubpermMatrix M` and `Optimization.IsFullAssignment M.transpose`
(`GDWEC.tex:1037-1041`): `M` has `{0, 1}` entries, column sums equal to `1`, and row sums at
most `1`. -/
theorem isSubpermMatrix_iff_isFullAssignment_transpose {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] {M : Matrix V₂ V₁ ℝ} :
    IsSubpermMatrix M ↔ Optimization.IsFullAssignment M.transpose := by
  classical
  rw [isSubpermMatrix_def, Optimization.isFullAssignment_def M.transpose]
  constructor
  · rintro ⟨hortho, h01⟩
    have hnonneg : ∀ i j, 0 ≤ M i j := fun i j ↦
      (h01 i j).elim (fun h ↦ by rw [h]) (fun h ↦ by rw [h]; exact zero_le_one)
    have hsq : ∀ i j, M i j * M i j = M i j := fun i j ↦
      (h01 i j).elim (fun h ↦ by rw [h, mul_zero]) (fun h ↦ by rw [h, mul_one])
    refine ⟨fun j i ↦ h01 i j, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hoff : ∀ {j₁ j₂ : V₁}, j₁ ≠ j₂ → M i j₁ * M i j₂ = 0 := by
        intro j₁ j₂ hne
        have hmul := congr_fun (congr_fun hortho j₁) j₂
        rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at hmul
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hnonneg k j₁) (hnonneg k j₂)).mp hmul i (Finset.mem_univ i)
      let s : ℝ := ∑ j : V₁, M i j
      have hs_sq : s * s = s := by
        dsimp [s]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun j₁ _ ↦ ?_).trans
          (Finset.sum_congr rfl fun j₁ _ ↦ hsq i j₁)
        exact Finset.sum_eq_single j₁ (fun _ _ hj₂ ↦ hoff hj₂.symm)
          (fun hmem ↦ (hmem (Finset.mem_univ j₁)).elim)
      rcases mul_eq_zero.mp (by linear_combination hs_sq : s * (s - 1) = 0) with hs0 | hs1
      · simp [Matrix.transpose_apply]; linarith
      · simp [Matrix.transpose_apply]; linarith
    · have hdiag := congr_fun (congr_fun hortho j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
      simpa only [Matrix.transpose_apply, hsq] using hdiag
  · intro hFull
    obtain ⟨σ, hσ, _⟩ := Optimization.existsUnique_embedding_of_isFullAssignment hFull
    have hM : ∀ i j, M i j = if σ j = i then 1 else 0 := fun i j ↦ by
      have hji := congr_fun (congr_fun hσ j) i
      simpa [Optimization.assignmentMatrix_apply, Matrix.transpose_apply] using hji.symm
    refine ⟨?_, fun i j ↦ hFull.1 j i⟩
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, hM]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim, Finset.sum_eq_single (σ j₁)]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr fun heq ↦ (hj heq).elim]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : σ j₁ = i
      · subst h1
        have h2 : σ j₂ ≠ σ j₁ := fun h ↦ hj (σ.injective h.symm)
        simp [h2]
      · simp [h1]

/-- The `{0, 1}` subpermutation matrix `M : Matrix V₂ V₁ ℝ` associated with an injective
matching `σ : V₁ ↪ V₂`, with `M i j = 1` iff `σ j = i`. -/
def subpermOfEmbedding {V₁ V₂ : Type*} [DecidableEq V₂] (σ : V₁ ↪ V₂) : Matrix V₂ V₁ ℝ :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0

/-- Definitional unfolding of `subpermOfEmbedding`. -/
theorem subpermOfEmbedding_def {V₁ V₂ : Type*} [DecidableEq V₂] (σ : V₁ ↪ V₂) :
    subpermOfEmbedding σ = Matrix.of fun i j ↦ if σ j = i then 1 else 0 := by
  unfold subpermOfEmbedding
  rfl

/-- Entrywise formula for `subpermOfEmbedding`. -/
@[simp, grind =]
theorem subpermOfEmbedding_apply {V₁ V₂ : Type*} [DecidableEq V₂] (σ : V₁ ↪ V₂)
    (i : V₂) (j : V₁) :
    subpermOfEmbedding σ i j = if σ j = i then 1 else 0 := by
  unfold subpermOfEmbedding
  rfl

/-- `(subpermOfEmbedding σ)ᵀ` coincides with `Optimization.assignmentMatrix σ`. -/
theorem subpermOfEmbedding_transpose {V₁ V₂ : Type*} [DecidableEq V₂] (σ : V₁ ↪ V₂) :
    (subpermOfEmbedding σ).transpose = Matrix.of (Optimization.assignmentMatrix σ) := by
  ext j i
  simp [Optimization.assignmentMatrix_apply]

/-- Every injective matching `σ : V₁ ↪ V₂` induces a subpermutation matrix. -/
theorem isSubpermMatrix_subpermOfEmbedding {V₁ V₂ : Type*} [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (σ : V₁ ↪ V₂) :
    IsSubpermMatrix (subpermOfEmbedding σ) := by
  have : Fintype V₁ := Fintype.ofInjective σ σ.injective
  rw [isSubpermMatrix_iff_isFullAssignment_transpose]
  have htr : (subpermOfEmbedding σ).transpose = Optimization.assignmentMatrix σ := by
    funext j i
    simp [Optimization.assignmentMatrix_apply]
  rw [htr]
  exact Optimization.isFullAssignment_assignmentMatrix σ

/-- Every `subpermOfEmbedding σ` satisfies `IsOrthoProlongation`. -/
theorem isOrthoProlongation_subpermOfEmbedding {V₁ V₂ : Type*} [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (σ : V₁ ↪ V₂) :
    IsOrthoProlongation (subpermOfEmbedding σ) :=
  (isSubpermMatrix_subpermOfEmbedding σ).isOrthoProlongation

/-- Bijection between subpermutation matrices `Matrix V₂ V₁ ℝ` and embeddings `V₁ ↪ V₂`. -/
theorem existsUnique_embedding_of_isSubpermMatrix {V₁ V₂ : Type*} [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {M : Matrix V₂ V₁ ℝ} (hM : IsSubpermMatrix M) :
    ∃! σ : V₁ ↪ V₂, subpermOfEmbedding σ = M := by
  have hM' := isSubpermMatrix_iff.mp hM
  have hrow_ex : ∀ j : V₁, ∃ i : V₂, M i j = 1 := by
    intro j
    have hdiag := congrFun (congrFun hM'.1 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
    by_contra hall
    push Not at hall
    have h0 : ∑ i : V₂, M.transpose j i * M i j = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hM'.2 i j with hi | hi
      · simp [hi]
      · exact absurd hi (hall i)
    linarith
  let f : V₁ → V₂ := fun j ↦ Classical.choose (hrow_ex j)
  have hf_spec : ∀ j : V₁, M (f j) j = 1 := fun j ↦ Classical.choose_spec (hrow_ex j)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfeq
    by_contra hjne
    have hoff := congrFun (congrFun hM'.1 j₁) j₂
    rw [Matrix.mul_apply, Matrix.one_apply_ne hjne] at hoff
    have hnonneg : ∀ i : V₂, 0 ≤ M.transpose j₁ i * M i j₂ := fun i ↦ by
      have h1 : 0 ≤ M i j₁ :=
        (hM'.2 i j₁).elim (fun h ↦ by rw [h]) (fun h ↦ by rw [h]; norm_num)
      have h2 : 0 ≤ M i j₂ :=
        (hM'.2 i j₂).elim (fun h ↦ by rw [h]) (fun h ↦ by rw [h]; norm_num)
      exact mul_nonneg h1 h2
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hoff
      (f j₁) (Finset.mem_univ _)
    simp only [Matrix.transpose_apply] at hterm
    have h1 := hf_spec j₁
    have h2 := hf_spec j₂
    rw [← hfeq] at h2
    rw [h1, h2, mul_one] at hterm
    norm_num at hterm
  have : Fintype V₁ := Fintype.ofInjective f hf_inj
  have hFull := isSubpermMatrix_iff_isFullAssignment_transpose.mp hM
  obtain ⟨σ, hσ, huniq⟩ := Optimization.existsUnique_embedding_of_isFullAssignment hFull
  refine ⟨σ, ?_, fun τ hτ ↦ huniq τ ?_⟩
  · ext i j
    have hji := congr_fun (congr_fun hσ j) i
    simpa [Optimization.assignmentMatrix_apply, Matrix.transpose_apply] using hji
  · funext j i
    have hij := congr_fun (congr_fun hτ i) j
    simpa [Optimization.assignmentMatrix_apply, Matrix.transpose_apply] using hij

/-- Weighted Frobenius sum against `(subpermOfEmbedding σ i j) ^ 2` collapses to
`∑ j, c (σ j) j`. -/
theorem sum_subpermOfEmbedding_sq_mul {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (σ : V₁ ↪ V₂) (c : V₂ → V₁ → ℝ) :
    ∑ i : V₂, ∑ j : V₁, (subpermOfEmbedding σ i j) ^ 2 * c i j = ∑ j : V₁, c (σ j) j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro i _ hi; simp [hi.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end SubpermutationMatrices

/-! ### 2. Spectral Diagonalization and LAP Upper Bounds -/

section SpectralDiagonalization

private def finRevEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private noncomputable def spectralIndexEquiv (V : Type*) [Fintype V] :
    Fin (Fintype.card V) ≃ V :=
  (finRevEquiv (Fintype.card V)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))

/-- Sorted (monotone nondecreasing) eigenvalues `λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{n-1} ≤ 0` of the negative
combinatorial Laplacian `paperLaplacian G` (`GDWEC.tex:980`, `1115`). -/
noncomputable def sortedLapEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fin (Fintype.card V) → ℝ :=
  fun i ↦ (isHermitian_paperLaplacian G).eigenvalues₀ (Fin.rev i)

/-- Definitional unfolding of `sortedLapEigenvalues`. -/
theorem sortedLapEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sortedLapEigenvalues G = fun i ↦ (isHermitian_paperLaplacian G).eigenvalues₀ (Fin.rev i) := by
  unfold sortedLapEigenvalues
  rfl

/-- Entrywise formula for `sortedLapEigenvalues`. -/
@[simp, grind =]
theorem sortedLapEigenvalues_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    sortedLapEigenvalues G i = (isHermitian_paperLaplacian G).eigenvalues₀ (Fin.rev i) := by
  unfold sortedLapEigenvalues
  rfl

/-- `sortedLapEigenvalues G` is monotone nondecreasing. -/
theorem monotone_sortedLapEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone (sortedLapEigenvalues G) := by
  intro i j hij
  rw [sortedLapEigenvalues_apply, sortedLapEigenvalues_apply]
  exact (isHermitian_paperLaplacian G).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every eigenvalue of `paperLaplacian G = -(G.lapMatrix ℝ)` is non-positive. -/
theorem sortedLapEigenvalues_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    sortedLapEigenvalues G i ≤ 0 := by
  let hL := isHermitian_paperLaplacian G
  have hpsd := posSemidef_neg_paperLaplacian G
  let v : V := spectralIndexEquiv V i
  have hv_eq : sortedLapEigenvalues G i = hL.eigenvalues v := by
    rw [sortedLapEigenvalues_apply]
    dsimp [v, spectralIndexEquiv, finRevEquiv]
    exact (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL (Fin.rev i)).symm
  rw [hv_eq, hL.eigenvalues_eq v]
  let x : V → ℝ := ⇑(hL.eigenvectorBasis v)
  have hnonneg : 0 ≤ RCLike.re (dotProduct (star x) ((-paperLaplacian G).mulVec x)) :=
    hpsd.re_dotProduct_nonneg x
  rw [Matrix.neg_mulVec, dotProduct_neg, map_neg] at hnonneg
  linarith

/-- Orthogonal matrix `U : Matrix V (Fin (Fintype.card V)) ℝ` of eigenvectors of
`paperLaplacian G` ordered to match `sortedLapEigenvalues G` (`GDWEC.tex:980`). -/
noncomputable def sortedLapEigenvectorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V (Fin (Fintype.card V)) ℝ :=
  Matrix.of fun v i ↦
    ((isHermitian_paperLaplacian G).eigenvectorUnitary : Matrix V V ℝ) v (spectralIndexEquiv V i)

/-- Left orthogonality `Uᵀ * U = 1` of `sortedLapEigenvectorMatrix G`. -/
theorem sortedLapEigenvectorMatrix_transpose_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (sortedLapEigenvectorMatrix G).transpose * sortedLapEigenvectorMatrix G = 1 := by
  let hL := isHermitian_paperLaplacian G
  let U₀ : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  have hU₀ : star U₀ * U₀ = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ v : V, (sortedLapEigenvectorMatrix G).transpose i v *
      sortedLapEigenvectorMatrix G v j = (star U₀ * U₀) (spectralIndexEquiv V i)
        (spectralIndexEquiv V j) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [sortedLapEigenvectorMatrix, U₀, Matrix.star_apply]
  rw [hsum, hU₀, Matrix.one_apply]
  simp [(spectralIndexEquiv V).injective.eq_iff]

/-- Right orthogonality `U * Uᵀ = 1` of `sortedLapEigenvectorMatrix G`. -/
theorem sortedLapEigenvectorMatrix_mul_transpose_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sortedLapEigenvectorMatrix G * (sortedLapEigenvectorMatrix G).transpose = 1 := by
  let hL := isHermitian_paperLaplacian G
  let U₀ : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  have hU₀ : U₀ * star U₀ = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  ext v w
  rw [Matrix.mul_apply]
  have hsum : ∑ i : Fin (Fintype.card V), sortedLapEigenvectorMatrix G v i *
      (sortedLapEigenvectorMatrix G).transpose i w = (U₀ * star U₀) v w := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (spectralIndexEquiv V)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sortedLapEigenvectorMatrix, U₀, Matrix.star_apply]
  rw [hsum, hU₀]

private theorem mul_diagonal_reindex {V : Type*} [Fintype V] [DecidableEq V]
    (U₀ : Matrix V V ℝ) (d : V → ℝ) :
    U₀ * Matrix.diagonal d * star U₀ =
      Matrix.of (fun v i ↦ U₀ v (spectralIndexEquiv V i)) *
        Matrix.diagonal (fun i ↦ d (spectralIndexEquiv V i)) *
          (Matrix.of (fun v i ↦ U₀ v (spectralIndexEquiv V i))).transpose := by
  ext v w
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (spectralIndexEquiv V)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_diagonal, Matrix.star_apply]

/-- Spectral decomposition `L(G) = U * diag(sortedLapEigenvalues G) * Uᵀ` (`GDWEC.tex:980`). -/
theorem paperLaplacian_eq_sorted_spectral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    paperLaplacian G = sortedLapEigenvectorMatrix G *
      Matrix.diagonal (sortedLapEigenvalues G) * (sortedLapEigenvectorMatrix G).transpose := by
  let hL := isHermitian_paperLaplacian G
  let U₀ : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  have hspec : paperLaplacian G = U₀ * Matrix.diagonal hL.eigenvalues * star U₀ := by
    simpa [U₀, hL, Unitary.conjStarAlgAut_star_apply] using hL.spectral_theorem
  have heig : (fun i ↦ hL.eigenvalues (spectralIndexEquiv V i)) = sortedLapEigenvalues G := by
    funext i
    rw [sortedLapEigenvalues_apply]
    exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL (Fin.rev i)
  rw [hspec, mul_diagonal_reindex U₀ hL.eigenvalues, heig]
  rfl

/-- Spectral decomposition of `lapExpKernel G c = U * diag(exp(c * λ)) * Uᵀ`. -/
theorem lapExpKernel_eq_sorted_spectral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    lapExpKernel G c = sortedLapEigenvectorMatrix G *
      Matrix.diagonal (fun i ↦ Real.exp (c * sortedLapEigenvalues G i)) *
        (sortedLapEigenvectorMatrix G).transpose := by
  let hL := isHermitian_paperLaplacian G
  let U₀ : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  have hU₀_mul : U₀ * star U₀ = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hU₀_star : star U₀ * U₀ = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hU₀_unit : IsUnit U₀ := ⟨⟨U₀, star U₀, hU₀_mul, hU₀_star⟩, rfl⟩
  have hinv : U₀⁻¹ = star U₀ := Matrix.inv_eq_right_inv hU₀_mul
  have hspec : paperLaplacian G = U₀ * Matrix.diagonal hL.eigenvalues * star U₀ := by
    simpa [U₀, hL, Unitary.conjStarAlgAut_star_apply] using hL.spectral_theorem
  have hsmul : c • paperLaplacian G =
      U₀ * Matrix.diagonal (fun u ↦ c * hL.eigenvalues u) * U₀⁻¹ := by
    rw [hinv]
    refine (congrArg (fun M ↦ c • M) hspec).trans ?_
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext u₁ u₂
    by_cases hu : u₁ = u₂ <;> simp [hu]
  have hexp : lapExpKernel G c =
      U₀ * Matrix.diagonal (fun u ↦ Real.exp (c * hL.eigenvalues u)) * star U₀ := by
    rw [lapExpKernel_def, hsmul, Matrix.exp_conj U₀ _ hU₀_unit, Matrix.exp_diagonal, hinv]
    congr 2
    ext u₁ u₂
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [Matrix.diagonal_apply_eq]
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : V ↦ ℝ) u₁) (continuous_apply u₁) _
    · simp [Matrix.diagonal_apply_ne _ hu]
  have heig : (fun i ↦ Real.exp (c * hL.eigenvalues (spectralIndexEquiv V i))) =
      fun i ↦ Real.exp (c * sortedLapEigenvalues G i) := by
    funext i
    rw [sortedLapEigenvalues_apply]
    dsimp [spectralIndexEquiv, finRevEquiv]
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL (Fin.rev i)]
  rw [hexp, mul_diagonal_reindex U₀ (fun u ↦ Real.exp (c * hL.eigenvalues u)), heig]
  rfl

private theorem frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    ‖B‖ ^ 2 = (B.transpose * B).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private theorem frobenius_norm_sq_ortho_conj {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {U₁ : Matrix V₁ ι₁ ℝ} {U₂ : Matrix V₂ ι₂ ℝ}
    (hU₁_mul : U₁ * U₁.transpose = 1) (hU₂_mul : U₂ * U₂.transpose = 1)
    (B : Matrix V₂ V₁ ℝ) :
    ‖U₂.transpose * B * U₁‖ ^ 2 = ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
  calc ((U₂.transpose * B * U₁).transpose * (U₂.transpose * B * U₁)).trace
      = (U₁.transpose * (B.transpose * (U₂ * U₂.transpose) * B) * U₁).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (U₁.transpose * (B.transpose * B) * U₁).trace := by rw [hU₂_mul, Matrix.mul_one]
    _ = ((U₁ * U₁.transpose) * (B.transpose * B)).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (B.transpose * B).trace := by rw [hU₁_mul, Matrix.one_mul]

/-- Orthogonal basis transformation `P' = U₂ᵀ * P * U₁` preserves `IsOrthoProlongation`
(`GDWEC.tex:987`). -/
theorem isOrthoProlongation_conj_iff {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq ι₁]
    {U₁ : Matrix V₁ ι₁ ℝ} {U₂ : Matrix V₂ ι₂ ℝ}
    (hU₁_tr : U₁.transpose * U₁ = 1) (hU₁_mul : U₁ * U₁.transpose = 1)
    (hU₂_mul : U₂ * U₂.transpose = 1) (P : Matrix V₂ V₁ ℝ) :
    IsOrthoProlongation (U₂.transpose * P * U₁) ↔ IsOrthoProlongation P := by
  rw [isOrthoProlongation_iff, isOrthoProlongation_iff]
  have hprod : (U₂.transpose * P * U₁).transpose * (U₂.transpose * P * U₁) =
      U₁.transpose * (P.transpose * P) * U₁ := by
    calc (U₂.transpose * P * U₁).transpose * (U₂.transpose * P * U₁)
        = U₁.transpose * (P.transpose * (U₂ * U₂.transpose) * P) * U₁ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = U₁.transpose * (P.transpose * P) * U₁ := by rw [hU₂_mul, Matrix.mul_one]
  rw [hprod]
  constructor
  · intro h
    calc P.transpose * P
        = (U₁ * U₁.transpose) * (P.transpose * P) * (U₁ * U₁.transpose) := by
            rw [hU₁_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U₁ * (U₁.transpose * (P.transpose * P) * U₁) * U₁.transpose := by
            simp only [Matrix.mul_assoc]
      _ = U₁ * (1 : Matrix ι₁ ι₁ ℝ) * U₁.transpose := by rw [h]
      _ = 1 := by rw [Matrix.mul_one, hU₁_mul]
  · intro h
    rw [h, Matrix.mul_one, hU₁_tr]

private theorem frobenius_norm_sq_diagonal_comm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (P' : Matrix ι₂ ι₁ ℝ) (d₁ : ι₁ → ℝ) (d₂ : ι₂ → ℝ) :
    ‖P' * Matrix.diagonal d₁ - Matrix.diagonal d₂ * P'‖ ^ 2 =
      ∑ i : ι₂, ∑ j : ι₁, (P' i j) ^ 2 * (d₁ j - d₂ i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Spectral diagonalization of `‖(1/α) • (P * L₁) - α • (L₂ * P)‖_F^2` under orthogonal basis
change `P' = U₂ᵀ * P * U₁` (`eqn:diagonal`–`eqn:simple_d_tilde`, `GDWEC.tex:984-1015`). -/
theorem frobenius_norm_sq_diagonal_conj {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {U₁ : Matrix V₁ ι₁ ℝ} {U₂ : Matrix V₂ ι₂ ℝ}
    {lam₁ : ι₁ → ℝ} {lam₂ : ι₂ → ℝ}
    (hU₁_tr : U₁.transpose * U₁ = 1) (hU₁_mul : U₁ * U₁.transpose = 1)
    (hU₂_tr : U₂.transpose * U₂ = 1) (hU₂_mul : U₂ * U₂.transpose = 1)
    (hL₁ : L₁ = U₁ * Matrix.diagonal lam₁ * U₁.transpose)
    (hL₂ : L₂ = U₂ * Matrix.diagonal lam₂ * U₂.transpose)
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    ‖(1 / α) • (P * L₁) - α • (L₂ * P)‖ ^ 2 =
      ∑ i : ι₂, ∑ j : ι₁,
        ((U₂.transpose * P * U₁) i j) ^ 2 * ((1 / α) * lam₁ j - α * lam₂ i) ^ 2 := by
  rw [← frobenius_norm_sq_ortho_conj hU₁_mul hU₂_mul]
  let P' : Matrix ι₂ ι₁ ℝ := U₂.transpose * P * U₁
  have hmat : U₂.transpose * ((1 / α) • (P * L₁) - α • (L₂ * P)) * U₁ =
      P' * Matrix.diagonal (fun j ↦ (1 / α) * lam₁ j) -
        Matrix.diagonal (fun i ↦ α * lam₂ i) * P' := by
    rw [hL₁, hL₂, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : U₂.transpose * ((1 / α) • (P * (U₁ * Matrix.diagonal lam₁ * U₁.transpose))) * U₁ =
        P' * Matrix.diagonal (fun j ↦ (1 / α) * lam₁ j) := by
      calc U₂.transpose * ((1 / α) • (P * (U₁ * Matrix.diagonal lam₁ * U₁.transpose))) * U₁
          = (1 / α) • ((U₂.transpose * P * U₁) * Matrix.diagonal lam₁ *
              (U₁.transpose * U₁)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (1 / α) • (P' * Matrix.diagonal lam₁) := by rw [hU₁_tr, Matrix.mul_one]
        _ = P' * Matrix.diagonal (fun j ↦ (1 / α) * lam₁ j) := by
              ext i j; simp [Matrix.mul_diagonal, mul_left_comm]
    have h2 : U₂.transpose * (α • ((U₂ * Matrix.diagonal lam₂ * U₂.transpose) * P)) * U₁ =
        Matrix.diagonal (fun i ↦ α * lam₂ i) * P' := by
      calc U₂.transpose * (α • ((U₂ * Matrix.diagonal lam₂ * U₂.transpose) * P)) * U₁
          = α • ((U₂.transpose * U₂) * Matrix.diagonal lam₂ * (U₂.transpose * P * U₁)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = α • (Matrix.diagonal lam₂ * P') := by rw [hU₂_tr, Matrix.one_mul]
        _ = Matrix.diagonal (fun i ↦ α * lam₂ i) * P' := by
              ext i j; simp [Matrix.diagonal_mul, mul_assoc]
    rw [h1, h2]
  rw [hmat, frobenius_norm_sq_diagonal_comm]

/-- Spectral diagonalization of `linearDiffObj G₁ G₂ α P` in the sorted eigenbases of `G₁, G₂`
(`GDWEC.tex:1010-1015`). -/
theorem linearDiffObj_eq_sum_diagonal_conj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    linearDiffObj G₁ G₂ α P =
      ∑ i : Fin (Fintype.card V₂), ∑ j : Fin (Fintype.card V₁),
        (((sortedLapEigenvectorMatrix G₂).transpose * P * sortedLapEigenvectorMatrix G₁) i j) ^ 2 *
          ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2 := by
  rw [linearDiffObj_def]
  exact frobenius_norm_sq_diagonal_conj
    (sortedLapEigenvectorMatrix_transpose_mul_self G₁)
    (sortedLapEigenvectorMatrix_mul_transpose_self G₁)
    (sortedLapEigenvectorMatrix_transpose_mul_self G₂)
    (sortedLapEigenvectorMatrix_mul_transpose_self G₂)
    (paperLaplacian_eq_sorted_spectral G₁)
    (paperLaplacian_eq_sorted_spectral G₂) α P

/-- Spectral diagonalization of `expDiffObj G₁ G₂ t α P` in the sorted eigenbases of `G₁, G₂`
(`GDWEC.tex:1051-1057`). -/
theorem expDiffObj_eq_sum_diagonal_conj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    expDiffObj G₁ G₂ t α P =
      ∑ i : Fin (Fintype.card V₂), ∑ j : Fin (Fintype.card V₁),
        (((sortedLapEigenvectorMatrix G₂).transpose * P * sortedLapEigenvectorMatrix G₁) i j) ^ 2 *
          (Real.exp ((t / α) * sortedLapEigenvalues G₁ j) -
            Real.exp (α * t * sortedLapEigenvalues G₂ i)) ^ 2 := by
  let U₁ := sortedLapEigenvectorMatrix G₁
  let U₂ := sortedLapEigenvectorMatrix G₂
  let d₁ : Fin (Fintype.card V₁) → ℝ := fun j ↦ Real.exp ((t / α) * sortedLapEigenvalues G₁ j)
  let d₂ : Fin (Fintype.card V₂) → ℝ := fun i ↦ Real.exp (α * t * sortedLapEigenvalues G₂ i)
  rw [expDiffObj_def, ← frobenius_norm_sq_ortho_conj
    (sortedLapEigenvectorMatrix_mul_transpose_self G₁)
    (sortedLapEigenvectorMatrix_mul_transpose_self G₂)]
  have hmat : U₂.transpose * (P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (α * t) * P) * U₁ =
      (U₂.transpose * P * U₁) * Matrix.diagonal d₁ -
        Matrix.diagonal d₂ * (U₂.transpose * P * U₁) := by
    rw [lapExpKernel_eq_sorted_spectral G₁ (t / α), lapExpKernel_eq_sorted_spectral G₂ (α * t),
      Matrix.mul_sub, Matrix.sub_mul]
    have h1 : U₂.transpose * (P * (U₁ * Matrix.diagonal d₁ * U₁.transpose)) * U₁ =
        (U₂.transpose * P * U₁) * Matrix.diagonal d₁ := by
      calc U₂.transpose * (P * (U₁ * Matrix.diagonal d₁ * U₁.transpose)) * U₁
          = (U₂.transpose * P * U₁) * Matrix.diagonal d₁ * (U₁.transpose * U₁) := by
              simp only [Matrix.mul_assoc]
        _ = (U₂.transpose * P * U₁) * Matrix.diagonal d₁ := by
              rw [sortedLapEigenvectorMatrix_transpose_mul_self G₁, Matrix.mul_one]
    have h2 : U₂.transpose * ((U₂ * Matrix.diagonal d₂ * U₂.transpose) * P) * U₁ =
        Matrix.diagonal d₂ * (U₂.transpose * P * U₁) := by
      calc U₂.transpose * ((U₂ * Matrix.diagonal d₂ * U₂.transpose) * P) * U₁
          = (U₂.transpose * U₂) * Matrix.diagonal d₂ * (U₂.transpose * P * U₁) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d₂ * (U₂.transpose * P * U₁) := by
              rw [sortedLapEigenvectorMatrix_transpose_mul_self G₂, Matrix.one_mul]
    exact congrArg₂ Sub.sub h1 h2
  rw [hmat, frobenius_norm_sq_diagonal_comm]

/-- Linear LAP cost `f_σ(α) = ∑_j ((1/α) λ₁(j) - α λ₂(σ(j)))^2` of an eigenvalue matching
`σ : Fin n₁ ↪ Fin n₂` (`GDWEC.tex:974-976`, `1063-1064`). -/
noncomputable def matchingLinearCost {n₁ n₂ : ℕ} (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) : ℝ → ℝ :=
  fun α ↦ ∑ j : Fin n₁, ((1 / α) * lam₁ j - α * lam₂ (σ j)) ^ 2

/-- Definitional unfolding of `matchingLinearCost`. -/
theorem matchingLinearCost_def {n₁ n₂ : ℕ} (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) :
    matchingLinearCost lam₁ lam₂ σ =
      fun α ↦ ∑ j : Fin n₁, ((1 / α) * lam₁ j - α * lam₂ (σ j)) ^ 2 := by
  unfold matchingLinearCost
  rfl

/-- Evaluation formula for `matchingLinearCost`. -/
@[simp, grind =]
theorem matchingLinearCost_apply {n₁ n₂ : ℕ} (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) (α : ℝ) :
    matchingLinearCost lam₁ lam₂ σ α =
      ∑ j : Fin n₁, ((1 / α) * lam₁ j - α * lam₂ (σ j)) ^ 2 := by
  unfold matchingLinearCost
  rfl

/-- Exponential LAP cost `∑_j (exp((t/α) λ₁(j)) - exp(α t λ₂(σ(j))))^2` of an eigenvalue
matching `σ : Fin n₁ ↪ Fin n₂` (`GDWEC.tex:874-876`, `1053-1056`). -/
noncomputable def matchingExpCost {n₁ n₂ : ℕ} (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) (t : ℝ) : ℝ → ℝ :=
  fun α ↦ ∑ j : Fin n₁, (Real.exp ((t / α) * lam₁ j) - Real.exp (α * t * lam₂ (σ j))) ^ 2

/-- Definitional unfolding of `matchingExpCost`. -/
theorem matchingExpCost_def {n₁ n₂ : ℕ} (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) (t : ℝ) :
    matchingExpCost lam₁ lam₂ σ t =
      fun α ↦ ∑ j : Fin n₁, (Real.exp ((t / α) * lam₁ j) - Real.exp (α * t * lam₂ (σ j))) ^ 2 := by
  unfold matchingExpCost
  rfl

/-- Evaluation formula for `matchingExpCost`. -/
@[simp, grind =]
theorem matchingExpCost_apply {n₁ n₂ : ℕ} (lam₁ : Fin n₁ → ℝ) (lam₂ : Fin n₂ → ℝ)
    (σ : Fin n₁ ↪ Fin n₂) (t α : ℝ) :
    matchingExpCost lam₁ lam₂ σ t α =
      ∑ j : Fin n₁, (Real.exp ((t / α) * lam₁ j) - Real.exp (α * t * lam₂ (σ j))) ^ 2 := by
  unfold matchingExpCost
  rfl

private noncomputable def spectralProlongationOfEmbedding {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂)) : Matrix V₂ V₁ ℝ :=
  sortedLapEigenvectorMatrix G₂ * subpermOfEmbedding σ * (sortedLapEigenvectorMatrix G₁).transpose

private theorem conj_spectralProlongationOfEmbedding {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂)) :
    (sortedLapEigenvectorMatrix G₂).transpose * spectralProlongationOfEmbedding G₁ G₂ σ *
      sortedLapEigenvectorMatrix G₁ = subpermOfEmbedding σ := by
  dsimp [spectralProlongationOfEmbedding]
  calc (sortedLapEigenvectorMatrix G₂).transpose *
        (sortedLapEigenvectorMatrix G₂ * subpermOfEmbedding σ *
          (sortedLapEigenvectorMatrix G₁).transpose) * sortedLapEigenvectorMatrix G₁
      = ((sortedLapEigenvectorMatrix G₂).transpose * sortedLapEigenvectorMatrix G₂) *
          subpermOfEmbedding σ *
          ((sortedLapEigenvectorMatrix G₁).transpose * sortedLapEigenvectorMatrix G₁) := by
          simp only [Matrix.mul_assoc]
    _ = subpermOfEmbedding σ := by
          rw [sortedLapEigenvectorMatrix_transpose_mul_self G₂,
            sortedLapEigenvectorMatrix_transpose_mul_self G₁, Matrix.one_mul, Matrix.mul_one]

private theorem isOrthoProlongation_spectralProlongationOfEmbedding {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂)) :
    IsOrthoProlongation (spectralProlongationOfEmbedding G₁ G₂ σ) := by
  rw [← isOrthoProlongation_conj_iff
    (sortedLapEigenvectorMatrix_transpose_mul_self G₁)
    (sortedLapEigenvectorMatrix_mul_transpose_self G₁)
    (sortedLapEigenvectorMatrix_mul_transpose_self G₂),
    conj_spectralProlongationOfEmbedding]
  exact isOrthoProlongation_subpermOfEmbedding σ

/-- Every spectral matching `σ` yields an upper bound on `linearDiffDistAtAlpha`
(`GDWEC.tex:1018-1031`). -/
theorem linearDiffDistAtAlpha_le_matchingLinearCost {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂)) (α : ℝ) :
    linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α ≤
      matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ α := by
  rw [linearDiffDistAtAlpha_def]
  let P := spectralProlongationOfEmbedding G₁ G₂ σ
  have hmem : matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ α ∈
      {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, IsOrthoProlongation P ∧ r = linearDiffObj G₁ G₂ α P} := by
    refine ⟨P, isOrthoProlongation_spectralProlongationOfEmbedding G₁ G₂ σ, ?_⟩
    rw [linearDiffObj_eq_sum_diagonal_conj, conj_spectralProlongationOfEmbedding,
      sum_subpermOfEmbedding_sq_mul, matchingLinearCost_apply]
  exact csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ linearDiffObj_nonneg G₁ G₂ α Q⟩ hmem

/-- **Linear LAP Upper Bound (`thm:LAP_bound`, `GDWEC.tex:969-1050`)**: when `|V₁| ≤ |V₂|`,
`linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α` is bounded above by the minimum linear
assignment cost over all injective eigenvalue matchings `σ : Fin |V₁| ↪ Fin |V₂|`. -/
theorem linearDiffDistAtAlpha_le_lap {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) (α : ℝ) :
    linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨Fin.castLEEmb hcard⟩)
        (fun σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂) ↦
          matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ α) :=
  (Finset.le_inf'_iff _ _).mpr fun σ _ ↦ linearDiffDistAtAlpha_le_matchingLinearCost G₁ G₂ σ α

/-- Every spectral matching `σ` yields an upper bound on `expDiffDistAtTimeAlpha`. -/
theorem expDiffDistAtTimeAlpha_le_matchingExpCost {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂)) (t α : ℝ) :
    expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ t α ≤
      matchingExpCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ t α := by
  rw [expDiffDistAtTimeAlpha_def]
  let P := spectralProlongationOfEmbedding G₁ G₂ σ
  have hmem : matchingExpCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ t α ∈
      {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, IsOrthoProlongation P ∧ r = expDiffObj G₁ G₂ t α P} := by
    refine ⟨P, isOrthoProlongation_spectralProlongationOfEmbedding G₁ G₂ σ, ?_⟩
    rw [expDiffObj_eq_sum_diagonal_conj, conj_spectralProlongationOfEmbedding,
      sum_subpermOfEmbedding_sq_mul, matchingExpCost_apply]
  exact csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁ G₂ t α Q⟩ hmem

/-- **Exponential LAP Upper Bound (`GDWEC.tex:1051-1057`)**: when `|V₁| ≤ |V₂|`,
`expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ t α` is bounded above by the minimum
exponential assignment cost over all injective eigenvalue matchings `σ : Fin |V₁| ↪ Fin |V₂|`. -/
theorem expDiffDistAtTimeAlpha_le_lap {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) (t α : ℝ) :
    expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ t α ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨Fin.castLEEmb hcard⟩)
        (fun σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂) ↦
          matchingExpCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ t α) :=
  (Finset.le_inf'_iff _ _).mpr fun σ _ ↦ expDiffDistAtTimeAlpha_le_matchingExpCost G₁ G₂ σ t α

/-- Every full assignment matrix `ρ : Fin |V₁| → Fin |V₂| → ℝ` yields an upper bound on
`linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α` (`GDWEC.tex:969-1050`). -/
theorem linearDiffDistAtAlpha_le_fullAssignment_lap {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {ρ : Fin (Fintype.card V₁) → Fin (Fintype.card V₂) → ℝ}
    (hρ : Optimization.IsFullAssignment ρ) (α : ℝ) :
    linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α ≤
      ∑ j : Fin (Fintype.card V₁), ∑ i : Fin (Fintype.card V₂),
        ρ j i * ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2 := by
  obtain ⟨σ, rfl⟩ := Optimization.isFullAssignment_iff_exists_assignmentMatrix.mp hρ
  rw [Optimization.sum_assignmentMatrix_mul]
  exact linearDiffDistAtAlpha_le_matchingLinearCost G₁ G₂ σ α

/-- Every full assignment matrix `ρ : Fin |V₁| → Fin |V₂| → ℝ` yields an upper bound on
`expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ t α` (`GDWEC.tex:1051-1057`). -/
theorem expDiffDistAtTimeAlpha_le_fullAssignment_lap {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {ρ : Fin (Fintype.card V₁) → Fin (Fintype.card V₂) → ℝ}
    (hρ : Optimization.IsFullAssignment ρ) (t α : ℝ) :
    expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ t α ≤
      ∑ j : Fin (Fintype.card V₁), ∑ i : Fin (Fintype.card V₂),
        ρ j i * (Real.exp ((t / α) * sortedLapEigenvalues G₁ j) -
          Real.exp (α * t * sortedLapEigenvalues G₂ i)) ^ 2 := by
  obtain ⟨σ, rfl⟩ := Optimization.isFullAssignment_iff_exists_assignmentMatrix.mp hρ
  rw [Optimization.sum_assignmentMatrix_mul]
  exact expDiffDistAtTimeAlpha_le_matchingExpCost G₁ G₂ σ t α

private theorem tsgddSq_le_matchingLinearCost {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂)) (r : ℝ) :
    tsgddSq IsOrthoProlongation r G₁ G₂ ≤
      ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ^ (-2 * r) *
        matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ
          (((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) := by
  rw [tsgddSq_def]
  let P := spectralProlongationOfEmbedding G₁ G₂ σ
  have hscale : 0 ≤ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ^ (-2 * r) :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have hmem :
      ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ^ (-2 * r) *
          matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ
            (((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) ∈
        {v : ℝ | ∃ P : Matrix V₂ V₁ ℝ, IsOrthoProlongation P ∧ v = tsgddObj r G₁ G₂ P} := by
    refine ⟨P, isOrthoProlongation_spectralProlongationOfEmbedding G₁ G₂ σ, ?_⟩
    rw [tsgddObj_def, linearDiffObj_eq_sum_diagonal_conj, conj_spectralProlongationOfEmbedding,
      sum_subpermOfEmbedding_sq_mul, matchingLinearCost_apply]
  exact csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ by
    rw [tsgddObj_def]
    exact mul_nonneg hscale (linearDiffObj_nonneg G₁ G₂ _ Q)⟩ hmem

/-- **TSGDD LAP Upper Bound (`GDWEC.tex:1051`)**: when `|V₁| ≤ |V₂|`, the squared Time-Scaled
Graph Diffusion Distance `tsgddSq IsOrthoProlongation r G₁ G₂` is bounded above by the scaled
minimum linear assignment cost over all injective eigenvalue matchings `σ : Fin |V₁| ↪ Fin |V₂|`
at `α = (|V₁| / |V₂|)^r`. -/
theorem tsgddSq_le_lap {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) (r : ℝ) :
    tsgddSq IsOrthoProlongation r G₁ G₂ ≤
      ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ^ (-2 * r) *
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨Fin.castLEEmb hcard⟩)
          (fun σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂) ↦
            matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ
              (((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r)) := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨Fin.castLEEmb hcard⟩)
    (fun σ : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂) ↦
      matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ
        (((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r))
  rw [hσ]
  exact tsgddSq_le_matchingLinearCost G₁ G₂ σ r

/-- Every full assignment matrix `ρ : Fin |V₁| → Fin |V₂| → ℝ` yields a scaled LAP upper bound on
`tsgddSq IsOrthoProlongation r G₁ G₂` (`GDWEC.tex:1051`). -/
theorem tsgddSq_le_fullAssignment_lap {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {ρ : Fin (Fintype.card V₁) → Fin (Fintype.card V₂) → ℝ}
    (hρ : Optimization.IsFullAssignment ρ) (r : ℝ) :
    tsgddSq IsOrthoProlongation r G₁ G₂ ≤
      ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ^ (-2 * r) *
        ∑ j : Fin (Fintype.card V₁), ∑ i : Fin (Fintype.card V₂),
          ρ j i * ((1 / ((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) *
            sortedLapEigenvalues G₁ j -
            ((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r *
            sortedLapEigenvalues G₂ i) ^ 2 := by
  obtain ⟨σ, rfl⟩ := Optimization.isFullAssignment_iff_exists_assignmentMatrix.mp hρ
  rw [Optimization.sum_assignmentMatrix_mul]
  exact tsgddSq_le_matchingLinearCost G₁ G₂ σ r

/-- **Primal-Dual RLAP Existence and Strong Duality (`GDWEC.tex:969-1050`)**: when
`|V₁| ≤ |V₂|`, there exist an optimal full assignment `ρ : Fin |V₁| → Fin |V₂| → ℝ` and
dual potentials `(u, v)` achieving zero duality gap and minimum RLAP cost, and upper-bounding
`linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α`. -/
theorem exists_optimal_fullAssignment_linear_lap {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) (α : ℝ) :
    ∃ (ρ : Fin (Fintype.card V₁) → Fin (Fintype.card V₂) → ℝ)
      (u : Fin (Fintype.card V₁) → ℝ) (v : Fin (Fintype.card V₂) → ℝ),
      Optimization.IsFullAssignment ρ ∧
        (∀ j, 0 ≤ u j) ∧
        (∀ i, v i ≤ 0) ∧
        (∀ j i, u j + v i ≤
          ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2) ∧
        (∑ j, ∑ i, ρ j i *
          ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2 =
            ∑ j, u j + ∑ i, v i) ∧
        (∀ ρ', Optimization.IsFullAssignment ρ' →
          ∑ j, ∑ i, ρ j i *
            ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2 ≤
          ∑ j, ∑ i, ρ' j i *
            ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2) ∧
        linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α ≤
          ∑ j, ∑ i, ρ j i *
            ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2 := by
  let n₁ := Fintype.card V₁
  let n₂ := Fintype.card V₂
  let c : Fin n₁ → Fin n₂ → ℝ :=
    fun j i ↦ ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2
  have hc_nonneg : ∀ j i, 0 ≤ c j i := fun j i ↦ sq_nonneg _
  let M : ℝ := ∑ j : Fin n₁, ∑ i : Fin n₂, c j i
  have hc_le_M : ∀ j i, c j i ≤ M := fun j i ↦
    (Finset.single_le_sum (fun i' _ ↦ hc_nonneg j i') (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦ hc_nonneg j' i')
        (Finset.mem_univ j))
  let w : Fin n₁ → Fin n₂ → ℝ := fun j i ↦ M - c j i
  have hw_nonneg : ∀ j i, 0 ≤ w j i := fun j i ↦ sub_nonneg.mpr (hc_le_M j i)
  have hcard' : Fintype.card (Fin n₁) ≤ Fintype.card (Fin n₂) := by simpa using hcard
  obtain ⟨σ, u', v', huv', _, heq'⟩ :=
    Optimization.exists_optimal_bipartite_assignment_of_nonneg hw_nonneg hcard'
  have hcs := (Optimization.bipartite_assignment_complementary_slackness_iff huv' σ).mp heq'
  let ρ : Fin n₁ → Fin n₂ → ℝ := Optimization.assignmentMatrix σ
  let u : Fin n₁ → ℝ := fun j ↦ M - u' j
  let v : Fin n₂ → ℝ := fun i ↦ -v' i
  have hρ : Optimization.IsFullAssignment ρ := Optimization.isFullAssignment_assignmentMatrix σ
  have hu_nonneg : ∀ j, 0 ≤ u j := fun j ↦ by
    have hj := hcs.1 j
    dsimp [w] at hj
    have hvσ : 0 ≤ v' (σ j) := huv'.1 (σ j)
    have hcσ : 0 ≤ c j (σ j) := hc_nonneg j (σ j)
    dsimp [u]
    linarith
  have hv_nonpos : ∀ i, v i ≤ 0 := fun i ↦ neg_nonpos.mpr (huv'.1 i)
  have hdual : ∀ j i, u j + v i ≤ c j i := fun j i ↦ by
    have hij := huv'.2 j i
    dsimp [w] at hij
    dsimp [u, v]
    linarith
  have hstrong : ∑ j, ∑ i, ρ j i * c j i = ∑ j, u j + ∑ i, v i := by
    rw [Optimization.sum_assignmentMatrix_mul]
    have hsum_w : ∑ j : Fin n₁, w j (σ j) = (n₁ : ℝ) * M - ∑ j : Fin n₁, c j (σ j) := by
      simp [w, Finset.sum_sub_distrib]
    have hsum_u : ∑ j : Fin n₁, u j = (n₁ : ℝ) * M - ∑ j : Fin n₁, u' j := by
      simp [u, Finset.sum_sub_distrib]
    have hsum_v : ∑ i : Fin n₂, v i = - ∑ i : Fin n₂, v' i := by
      simp [v, Finset.sum_neg_distrib]
    linarith
  have hopt : ∀ ρ', Optimization.IsFullAssignment ρ' →
      ∑ j, ∑ i, ρ j i * c j i ≤ ∑ j, ∑ i, ρ' j i * c j i := by
    intro ρ' hρ'
    rw [hstrong]
    have hfeas : Optimization.IsDualAssignmentFeasible
        (fun j i ↦ -c j i) (fun j ↦ -u j) (fun i ↦ -v i) :=
      ⟨fun i ↦ neg_nonneg.mpr (hv_nonpos i), fun j i ↦ by linarith [hdual j i]⟩
    have hweak := Optimization.isFullAssignment_weak_duality hfeas hρ'
    simp only [mul_neg, Finset.sum_neg_distrib] at hweak
    linarith
  exact ⟨ρ, u, v, hρ, hu_nonneg, hv_nonpos, hdual, hstrong, hopt,
    linearDiffDistAtAlpha_le_fullAssignment_lap G₁ G₂ hρ α⟩

end SpectralDiagonalization

/-! ### 3. Spectral Lower Bound (Section 10.1, `appndx:slb`) -/

section SpectralLowerBound

/-- Relaxed column unit-norm constraint `∀ j, ∑ i, (P i j)^2 = 1` (`eqn:p_const_l1`,
`GDWEC.tex:1609`). -/
def IsUnitColMatrix {V₁ V₂ : Type*} [Fintype V₂] (P : Matrix V₂ V₁ ℝ) : Prop :=
  ∀ j : V₁, ∑ i : V₂, (P i j) ^ 2 = 1

/-- Definitional unfolding of `IsUnitColMatrix`. -/
theorem isUnitColMatrix_def {V₁ V₂ : Type*} [Fintype V₂] (P : Matrix V₂ V₁ ℝ) :
    IsUnitColMatrix P = (∀ j : V₁, ∑ i : V₂, (P i j) ^ 2 = 1) := by
  unfold IsUnitColMatrix
  rfl

/-- Characterization of `IsUnitColMatrix`. -/
@[simp, grind =]
theorem isUnitColMatrix_iff {V₁ V₂ : Type*} [Fintype V₂] {P : Matrix V₂ V₁ ℝ} :
    IsUnitColMatrix P ↔ ∀ j : V₁, ∑ i : V₂, (P i j) ^ 2 = 1 := by
  rw [isUnitColMatrix_def]

/-- `IsUnitColMatrix P` coincides with membership in `Matrix.unitColNormSet V₂ V₁`. -/
theorem isUnitColMatrix_iff_mem_unitColNormSet {V₁ V₂ : Type*} [Fintype V₂]
    {P : Matrix V₂ V₁ ℝ} :
    IsUnitColMatrix P ↔ P ∈ Matrix.unitColNormSet V₂ V₁ := by
  rw [isUnitColMatrix_iff, Matrix.mem_unitColNormSet_iff]

/-- Every column-orthonormal matrix satisfies `IsUnitColMatrix` (`GDWEC.tex:1608-1613`). -/
theorem isUnitColMatrix_of_isOrthoProlongation {V₁ V₂ : Type*} [Fintype V₂]
    [DecidableEq V₁] {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) :
    IsUnitColMatrix P := by
  rw [isUnitColMatrix_iff_mem_unitColNormSet]
  exact Matrix.stiefelMatrixSet_subset_unitColNormSet V₂ V₁
    (isOrthoProlongation_iff_mem_stiefelMatrixSet.mp hP)

private noncomputable def slbArgmin {ι₁ ι₂ : Type*} [Fintype ι₂] [Nonempty ι₂]
    (lam₁ : ι₁ → ℝ) (lam₂ : ι₂ → ℝ) (α : ℝ) (j : ι₁) : ι₂ :=
  Classical.choose <| Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : ι₂ ↦ ((1 / α) * lam₁ j - α * lam₂ i) ^ 2)

private theorem slbArgmin_spec {ι₁ ι₂ : Type*} [Fintype ι₂] [Nonempty ι₂]
    (lam₁ : ι₁ → ℝ) (lam₂ : ι₂ → ℝ) (α : ℝ) (j : ι₁) :
    ((1 / α) * lam₁ j - α * lam₂ (slbArgmin lam₁ lam₂ α j)) ^ 2 =
      Finset.univ.inf' Finset.univ_nonempty (fun i : ι₂ ↦ ((1 / α) * lam₁ j - α * lam₂ i) ^ 2) :=
  (Classical.choose_spec <| Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : ι₂ ↦ ((1 / α) * lam₁ j - α * lam₂ i) ^ 2)).2.symm

/-- The spectral lower bound assignment matrix `P^{(SLB)}` assigning each column `j` to a
closest eigenvalue index `i = argmin_k ((1/α) λ₁(j) - α λ₂(k))^2` (`GDWEC.tex:1617-1623`). -/
noncomputable def slbAssignmentMatrix {ι₁ ι₂ : Type*} [Fintype ι₂] [Nonempty ι₂]
    (lam₁ : ι₁ → ℝ) (lam₂ : ι₂ → ℝ) (α : ℝ) : Matrix ι₂ ι₁ ℝ := by
  classical
  exact Matrix.of fun i j ↦ if i = slbArgmin lam₁ lam₂ α j then 1 else 0

/-- `slbAssignmentMatrix` satisfies the relaxed unit-column constraint (`GDWEC.tex:1625`). -/
theorem isUnitColMatrix_slbAssignmentMatrix {ι₁ ι₂ : Type*} [Fintype ι₂]
    [Nonempty ι₂] (lam₁ : ι₁ → ℝ) (lam₂ : ι₂ → ℝ) (α : ℝ) :
    IsUnitColMatrix (slbAssignmentMatrix lam₁ lam₂ α) := by
  classical
  rw [isUnitColMatrix_iff]
  intro j
  rw [Finset.sum_eq_single (slbArgmin lam₁ lam₂ α j)]
  · simp [slbAssignmentMatrix]
  · intro i _ hi; simp [slbAssignmentMatrix, hi]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Spectral objective value achieved by `slbAssignmentMatrix` (`GDWEC.tex:1625-1635`). -/
theorem slbAssignmentMatrix_cost_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₂]
    (lam₁ : ι₁ → ℝ) (lam₂ : ι₂ → ℝ) (α : ℝ) :
    ∑ i : ι₂, ∑ j : ι₁,
      (slbAssignmentMatrix lam₁ lam₂ α i j) ^ 2 * ((1 / α) * lam₁ j - α * lam₂ i) ^ 2 =
        ∑ j : ι₁, Finset.univ.inf' Finset.univ_nonempty
          (fun i : ι₂ ↦ ((1 / α) * lam₁ j - α * lam₂ i) ^ 2) := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (slbArgmin lam₁ lam₂ α j)]
  · have hself : slbAssignmentMatrix lam₁ lam₂ α (slbArgmin lam₁ lam₂ α j) j = 1 := by
      simp [slbAssignmentMatrix]
    rw [hself, one_pow, one_mul, slbArgmin_spec]
  · intro i _ hi
    have hzero : slbAssignmentMatrix lam₁ lam₂ α i j = 0 := by simp [slbAssignmentMatrix, hi]
    rw [hzero, zero_pow two_ne_zero, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- `slbAssignmentMatrix` minimizes the diagonalized objective over all `IsUnitColMatrix`
matrices (`GDWEC.tex:1625-1636`). -/
theorem slbAssignmentMatrix_le_of_isUnitColMatrix {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₂] (lam₁ : ι₁ → ℝ) (lam₂ : ι₂ → ℝ) (α : ℝ)
    {M : Matrix ι₂ ι₁ ℝ} (hM : IsUnitColMatrix M) :
    ∑ i : ι₂, ∑ j : ι₁,
      (slbAssignmentMatrix lam₁ lam₂ α i j) ^ 2 * ((1 / α) * lam₁ j - α * lam₂ i) ^ 2 ≤
        ∑ i : ι₂, ∑ j : ι₁, (M i j) ^ 2 * ((1 / α) * lam₁ j - α * lam₂ i) ^ 2 := by
  rw [slbAssignmentMatrix_cost_eq, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : ι₂ ↦ ((1 / α) * lam₁ j - α * lam₂ i) ^ 2)
  calc m = (∑ i : ι₂, (M i j) ^ 2) * m := by rw [isUnitColMatrix_iff.mp hM j, one_mul]
    _ = ∑ i : ι₂, (M i j) ^ 2 * m := Finset.sum_mul _ _ _
    _ ≤ ∑ i : ι₂, (M i j) ^ 2 * ((1 / α) * lam₁ j - α * lam₂ i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Nearest-eigenvalue spectral lower bound `∑_j min_i ((1/α) λ₁(j) - α λ₂(i))^2`
(`GDWEC.tex:1625-1637`). -/
noncomputable def spectralLowerBound {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) : ℝ :=
  ∑ j : Fin (Fintype.card V₁),
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp Fintype.card_pos))
      (fun i : Fin (Fintype.card V₂) ↦
        ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2)

/-- Definitional unfolding of `spectralLowerBound`. -/
theorem spectralLowerBound_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) :
    spectralLowerBound G₁ G₂ α =
      ∑ j : Fin (Fintype.card V₁),
        Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp Fintype.card_pos))
          (fun i : Fin (Fintype.card V₂) ↦
            ((1 / α) * sortedLapEigenvalues G₁ j - α * sortedLapEigenvalues G₂ i) ^ 2) := by
  unfold spectralLowerBound
  rfl

/-- `spectralLowerBound G₁ G₂ α` equals `linearDiffObj` at the rotated `slbAssignmentMatrix`
(`GDWEC.tex:1635`). -/
theorem spectralLowerBound_eq_linearDiffObj_rotated {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) :
    linearDiffObj G₁ G₂ α
        (sortedLapEigenvectorMatrix G₂ *
          @slbAssignmentMatrix _ _ _ (Fin.pos_iff_nonempty.mp Fintype.card_pos)
            (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) α *
          (sortedLapEigenvectorMatrix G₁).transpose) =
      spectralLowerBound G₁ G₂ α := by
  have : Nonempty (Fin (Fintype.card V₂)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  rw [linearDiffObj_eq_sum_diagonal_conj, spectralLowerBound_def]
  have hconj :
      (sortedLapEigenvectorMatrix G₂).transpose *
          (sortedLapEigenvectorMatrix G₂ *
            slbAssignmentMatrix (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) α *
            (sortedLapEigenvectorMatrix G₁).transpose) *
          sortedLapEigenvectorMatrix G₁ =
        slbAssignmentMatrix (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) α := by
    calc (sortedLapEigenvectorMatrix G₂).transpose *
          (sortedLapEigenvectorMatrix G₂ *
            slbAssignmentMatrix (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) α *
            (sortedLapEigenvectorMatrix G₁).transpose) *
          sortedLapEigenvectorMatrix G₁
        = ((sortedLapEigenvectorMatrix G₂).transpose * sortedLapEigenvectorMatrix G₂) *
            slbAssignmentMatrix (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) α *
            ((sortedLapEigenvectorMatrix G₁).transpose * sortedLapEigenvectorMatrix G₁) := by
            simp only [Matrix.mul_assoc]
      _ = slbAssignmentMatrix (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) α := by
            rw [sortedLapEigenvectorMatrix_transpose_mul_self G₂,
              sortedLapEigenvectorMatrix_transpose_mul_self G₁, Matrix.one_mul, Matrix.mul_one]
  rw [hconj]
  simpa using slbAssignmentMatrix_cost_eq (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) α

/-- For every column-orthonormal `P`, `spectralLowerBound G₁ G₂ α ≤ linearDiffObj G₁ G₂ α P`
(`GDWEC.tex:1628-1636`). -/
theorem spectralLowerBound_le_linearDiffObj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) :
    spectralLowerBound G₁ G₂ α ≤ linearDiffObj G₁ G₂ α P := by
  have : Nonempty (Fin (Fintype.card V₂)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  have hP' : IsOrthoProlongation
      ((sortedLapEigenvectorMatrix G₂).transpose * P * sortedLapEigenvectorMatrix G₁) :=
    (isOrthoProlongation_conj_iff
      (sortedLapEigenvectorMatrix_transpose_mul_self G₁)
      (sortedLapEigenvectorMatrix_mul_transpose_self G₁)
      (sortedLapEigenvectorMatrix_mul_transpose_self G₂) P).mpr hP
  have hunit := isUnitColMatrix_of_isOrthoProlongation hP'
  rw [spectralLowerBound_def, linearDiffObj_eq_sum_diagonal_conj]
  simpa only [slbAssignmentMatrix_cost_eq] using
    slbAssignmentMatrix_le_of_isUnitColMatrix (sortedLapEigenvalues G₁)
      (sortedLapEigenvalues G₂) α hunit

/-- **Spectral Lower Bound (`appndx:slb`, `GDWEC.tex:1627-1637`)**: when `|V₁| ≤ |V₂|` and `V₂`
is nonempty, `spectralLowerBound G₁ G₂ α ≤ linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α`. -/
theorem spectralLowerBound_le_linearDiffDistAtAlpha {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) (α : ℝ) :
    spectralLowerBound G₁ G₂ α ≤ linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α := by
  rw [linearDiffDistAtAlpha_def]
  let P₀ := spectralProlongationOfEmbedding G₁ G₂ (Fin.castLEEmb hcard)
  have hne : {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ,
      IsOrthoProlongation P ∧ r = linearDiffObj G₁ G₂ α P}.Nonempty :=
    ⟨linearDiffObj G₁ G₂ α P₀, P₀,
      isOrthoProlongation_spectralProlongationOfEmbedding G₁ G₂ (Fin.castLEEmb hcard), rfl⟩
  exact le_csInf hne fun _ ⟨P, hP, hr⟩ ↦ hr ▸ spectralLowerBound_le_linearDiffObj G₁ G₂ α hP

/-- **Infimum Spectral Lower Bound (`appndx:slb`, `GDWEC.tex:1628-1636`)**: when `|V₁| ≤ |V₂|`
and `V₂` is nonempty, `sInf {r | ∃ α > 0, r = spectralLowerBound G₁ G₂ α}` lower-bounds
`linearDiffDistSq IsOrthoProlongation G₁ G₂`. -/
theorem sInf_spectralLowerBound_le_linearDiffDistSq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) :
    sInf {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = spectralLowerBound G₁ G₂ α} ≤
      linearDiffDistSq IsOrthoProlongation G₁ G₂ := by
  rw [linearDiffDistSq_def]
  have hlb_bdd : BddBelow {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = spectralLowerBound G₁ G₂ α} := by
    refine ⟨0, fun _ ⟨α, _, hr⟩ ↦ hr ▸ ?_⟩
    rw [spectralLowerBound_def]
    exact Finset.sum_nonneg fun j _ ↦
      (Finset.le_inf'_iff _ _).mpr fun i _ ↦ sq_nonneg _
  have hdist_ne : {r : ℝ | ∃ α : ℝ, 0 < α ∧
      r = linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α}.Nonempty :=
    ⟨linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1, 1, zero_lt_one, rfl⟩
  refine le_csInf hdist_ne fun _ ⟨α, hα, hr⟩ ↦ hr ▸ ?_
  exact (csInf_le hlb_bdd ⟨α, hα, rfl⟩).trans
    (spectralLowerBound_le_linearDiffDistAtAlpha G₁ G₂ hcard α)

end SpectralLowerBound

end Papers.arxiv_1909_04203
