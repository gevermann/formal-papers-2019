module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Martin Halwaß, "A note on
   the singular value decomposition of (skew-)involutory and (skew-)coninvolutory matrices",
   arXiv:1905.11106, https://arxiv.org/abs/1905.11106. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_11106.InvolutorySVD

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Skew-Involutory Matrices: Canonical Block Forms, SVD, and Eigendecomposition

Section 3 (lines 643–685) of Heike Faßbender and Martin Halwaß, *"On the
singular value decomposition of (skew-)involutory and (skew-)coninvolutory matrices"*
(`arXiv:1905.11106`), formalized under standard Lean axioms.

## Main declarations

- **Transfer from involutory matrices and single-triplet collapse**:
  `singularValues_I_smul`, `singularValues_neg_I_smul`, `svd_I_smul_of_svd`,
  `IsInvolutory.ordered_svd_I_smul`,
  `IsSkewInvolutory.singularValue_eq_one_of_isSingularTriplet_neg_I_smul`,
  `IsSkewInvolutory.singularValue_eq_one_of_isSingularTriplet_I_smul`,
  `IsSkewInvolutory.singularValue_eq_one_of_eq_I_smul`,
  `IsSkewInvolutory.singularValue_eq_one_of_eq_neg_I_smul`,
  `IsSkewInvolutory.eq_one_of_isFullSingularTriplet_neg_I_smul`,
  `IsSkewInvolutory.eq_one_of_isFullSingularTriplet_I_smul`,
  `IsSkewInvolutory.singularOneSubspace_eq`, `eigenspace_neg_I_smul_one`,
  and `eigenspace_neg_I_smul_neg_one`.
- **Canonical block matrices**: `skewInvolSignVec`, `skewInvolTBlock`, `skewInvolT`,
  `skewInvolTFourBlock`, `skewInvolTSigma`, `skewInvolZFactor`, `skewInvolZ`, plus
  `skewInvolT_mem_unitaryGroup`, `skewInvolT_isSkewInvolutory`,
  `skewInvolTSigma_isSkewInvolutory`, `skewInvolZ_mul_skewInvolT_mul_inv`,
  `skewInvolT_isConj_diag`, and `skewInvolT_charpoly`.
- **Canonical SVD and eigendecomposition of skew-involutory matrices**:
  `IsSkewInvolutoryBlockTriplets`, `skewInvolCanonicalSVD_triplets`,
  `skewInvolCanonicalSVD_eq_TSigma`, `skewInvolCanonicalSVD_eq_Z_T_Z_inv`,
  `skewInvolCanonicalSVD_charpoly`, `skewInvolCanonicalSVD_isConj_diag`,
  `skewInvolCanonicalSVD_cor`, `exists_skewInvolutory_canonical_svd_with_pairs`,
  `exists_skewInvolutory_canonical_svd`, and
  `IsSkewInvolutory.exists_unitarilySimilar_skewInvolTSigma_and_isConj_diag`.
- **Explicit `6 × 6` non-normal example**: `skewWitnessA6`, `skewWitnessA6_def`, and
  `skewWitnessA6_isSkewInvolutory_nonnormal_and_canonical_svd` (`6 × 6` non-normal
  skew-involutory matrix realizing `ν = 1, μ = 1, η₁ = 1, η₂ = 1`).
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix Polynomial
open scoped ComplexOrder InnerProductSpace

section Helpers

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  mem_unitaryGroup_iff.mp U.property

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  mem_unitaryGroup_iff'.mp U.property

private lemma coe_unitary_inv {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)⁻¹ = (U : Matrix n n ℂ)ᴴ :=
  (Matrix.inv_eq_right_inv (unitary_mul_conj U)).trans (star_eq_conjTranspose _)

private lemma involT_apply_eq (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i j : Fin n) :
    involT ν μ δ η h ε₁ ε₂ i j =
      if involSwapPerm ν μ δ η ((involBlockEquiv ν μ δ η h).symm i) =
        (involBlockEquiv ν μ δ η h).symm j
      then (involSignVec ε₁ ε₂ ((involBlockEquiv ν μ δ η h).symm i) : ℂ) else 0 := by
  rw [involT_def, involTReal_def]
  simp only [reindex_apply, submatrix_apply, map_apply]
  change ((if involSwapPerm ν μ δ η ((involBlockEquiv ν μ δ η h).symm i) =
      (involBlockEquiv ν μ δ η h).symm j
    then involSignVec ε₁ ε₂ ((involBlockEquiv ν μ δ η h).symm i) else 0 : ℝ) : ℂ) = _
  split_ifs <;> simp

private lemma involSigmaVec_1 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inl j) = s j := rfl
private lemma involSigmaVec_2 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inl j)) = 1 := rfl
private lemma involSigmaVec_3 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin δ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inr (Sum.inl i))) = 1 := rfl
private lemma involSigmaVec_4 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =
      (s j)⁻¹ := rfl
private lemma involSigmaVec_5 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = 1 := rfl
private lemma involSigmaVec_6 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin η) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = 1 := rfl
private lemma involSwapPerm_1 (ν μ δ η : ℕ) (j : Fin ν) :
    involSwapPerm ν μ δ η (Sum.inl j) = Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) := rfl
private lemma involSwapPerm_2 (ν μ δ η : ℕ) (j : Fin μ) :
    involSwapPerm ν μ δ η (Sum.inr (Sum.inl j)) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) := rfl
private lemma involSwapPerm_3 (ν μ δ η : ℕ) (i : Fin δ) :
    involSwapPerm ν μ δ η (Sum.inr (Sum.inr (Sum.inl i))) = Sum.inr (Sum.inr (Sum.inl i)) := rfl
private lemma involSwapPerm_4 (ν μ δ η : ℕ) (j : Fin ν) :
    involSwapPerm ν μ δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = Sum.inl j := rfl
private lemma involSwapPerm_5 (ν μ δ η : ℕ) (j : Fin μ) :
    involSwapPerm ν μ δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
      Sum.inr (Sum.inl j) := rfl
private lemma involSwapPerm_6 (ν μ δ η : ℕ) (i : Fin η) :
    involSwapPerm ν μ δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) := rfl
private lemma involSignVec_1 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (j : Fin ν) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (Sum.inl j) = 1 := rfl
private lemma involSignVec_2 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (j : Fin μ) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (Sum.inr (Sum.inl j)) = 1 := rfl
private lemma involSignVec_3 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i : Fin δ) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (Sum.inr (Sum.inr (Sum.inl i))) = ε₁ i := rfl
private lemma involSignVec_4 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (j : Fin ν) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = 1 := rfl
private lemma involSignVec_5 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (j : Fin μ) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = 1 := rfl
private lemma involSignVec_6 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i : Fin η) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = ε₂ i := rfl
private lemma involSixToFour_1 (ν μ δ η : ℕ) (i : Fin ν) :
    involSixToFourEquiv ν μ δ η (Sum.inl i) = Sum.inl (finSumFinEquiv (Sum.inl i)) := rfl
private lemma involSixToFour_2 (ν μ δ η : ℕ) (i : Fin μ) :
    involSixToFourEquiv ν μ δ η (Sum.inr (Sum.inl i)) =
      Sum.inl (finSumFinEquiv (Sum.inr i)) := rfl
private lemma involSixToFour_3 (ν μ δ η : ℕ) (i : Fin δ) :
    involSixToFourEquiv ν μ δ η (Sum.inr (Sum.inr (Sum.inl i))) = Sum.inr (Sum.inl i) := rfl
private lemma involSixToFour_4 (ν μ δ η : ℕ) (i : Fin ν) :
    involSixToFourEquiv ν μ δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =
      Sum.inr (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl i)))) := rfl
private lemma involSixToFour_5 (ν μ δ η : ℕ) (i : Fin μ) :
    involSixToFourEquiv ν μ δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =
      Sum.inr (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr i)))) := rfl
private lemma involSixToFour_6 (ν μ δ η : ℕ) (i : Fin η) :
    involSixToFourEquiv ν μ δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
      Sum.inr (Sum.inr (Sum.inr i)) := rfl
private lemma singularValues_unitary_mul {n : ℕ} (W : unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (toEuclideanLin ((W : Matrix (Fin n) (Fin n) ℂ) * M)).singularValues i =
      (toEuclideanLin M).singularValues i := by
  obtain ⟨U₀, V₀, σ, hσ, hanti, hM⟩ := exists_ordered_svd M
  have hWM : (W : Matrix (Fin n) (Fin n) ℂ) * M =
      ((W * U₀ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun k ↦ (σ k : ℂ)) * (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hM, UnitaryGroup.mul_val]; simp only [Matrix.mul_assoc]
  rw [singularValues_eq_of_ordered_svd hσ hanti hWM i,
    singularValues_eq_of_ordered_svd hσ hanti hM i]

private lemma isConj_smul {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ)
    {M N : Matrix n n ℂ} (h : IsConj M N) : IsConj (c • M) (c • N) := by
  rcases h with ⟨u, hu⟩; refine ⟨u, ?_⟩; rw [SemiconjBy] at hu ⊢
  rw [Matrix.mul_smul, hu, Matrix.smul_mul]

private lemma isConj_charpoly_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (h : IsConj M N) : M.charpoly = N.charpoly := by
  rcases h with ⟨u, hu⟩
  have hM : M = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * N * (u : Matrix (Fin n) (Fin n) ℂ) := by
    calc M = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * ((u : Matrix (Fin n) (Fin n) ℂ) * M) := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * N * (u : Matrix (Fin n) (Fin n) ℂ) := by
          rw [hu.eq, Matrix.mul_assoc]
  rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end Helpers

/-! ### 1. Transfer from Involutory Matrices and Single-Triplet Collapse -/

section TransferAndCollapse

/-- Scaling a unitary matrix by `Complex.I` preserves membership in `unitaryGroup`. -/
theorem I_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (V : unitaryGroup n ℂ) : Complex.I • (V : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Complex.star_def,
    Complex.conj_I, smul_mul_smul_comm, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact unitary_mul_conj V

/-- Scaling a unitary matrix by `-Complex.I` preserves membership in `unitaryGroup`. -/
theorem neg_I_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (V : unitaryGroup n ℂ) : (-Complex.I) • (V : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, smul_mul_smul_comm, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul]
  exact unitary_mul_conj V

/-- Multiplying a matrix by `Complex.I` preserves its ordered singular values. -/
theorem singularValues_I_smul {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    (toEuclideanLin (Complex.I • C)).singularValues = (toEuclideanLin C).singularValues := by
  have hlin : toEuclideanLin (Complex.I • C) = Complex.I • toEuclideanLin C := by
    ext x; simp [toLpLin_apply]
  rw [hlin, LinearMap.singularValues_smul, Complex.norm_I, one_smul]

/-- Multiplying a matrix by `-Complex.I` preserves its ordered singular values. -/
theorem singularValues_neg_I_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (toEuclideanLin ((-Complex.I) • A)).singularValues = (toEuclideanLin A).singularValues := by
  have hlin : toEuclideanLin ((-Complex.I) • A) = (-Complex.I) • toEuclideanLin A := by
    ext x; simp [toLpLin_apply]
  rw [hlin, LinearMap.singularValues_smul, norm_neg, Complex.norm_I, one_smul]

/-- SVD transfer under `A = Complex.I • C`: if `C = U * M * Vᴴ`, then
`((-Complex.I) • V)ᴴ = Complex.I • Vᴴ` and `A = U * M * (Complex.I • Vᴴ) =
U * M * ((-Complex.I) • V)ᴴ` with `(-Complex.I) • V` unitary. -/
theorem svd_I_smul_of_svd {n : Type*} [Fintype n] [DecidableEq n]
    {A C M : Matrix n n ℂ} {U V : unitaryGroup n ℂ}
  (hAC : A = Complex.I • C) (hC : C = (U : Matrix n n ℂ) * M * (V : Matrix n n ℂ)ᴴ) :
    let V' : unitaryGroup n ℂ :=
      ⟨(-Complex.I) • (V : Matrix n n ℂ), neg_I_smul_mem_unitaryGroup V⟩
    (V' : Matrix n n ℂ)ᴴ = Complex.I • (V : Matrix n n ℂ)ᴴ ∧
      A = (U : Matrix n n ℂ) * M * (Complex.I • (V : Matrix n n ℂ)ᴴ) ∧
      A = (U : Matrix n n ℂ) * M * (V' : Matrix n n ℂ)ᴴ := by
  intro V'
  have hVh : (V' : Matrix n n ℂ)ᴴ = Complex.I • (V : Matrix n n ℂ)ᴴ := by
    change ((-Complex.I) • (V : Matrix n n ℂ))ᴴ = _
    rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  have hA1 : A = (U : Matrix n n ℂ) * M * (Complex.I • (V : Matrix n n ℂ)ᴴ) := by
    rw [hAC, hC, Matrix.mul_smul]
  exact ⟨hVh, hA1, hVh.symm ▸ hA1⟩

/-- Ordered-SVD transfer from an involutory matrix `C` to the skew-involutory matrix
`A = Complex.I • C`, preserving the singular values `σ`. -/
theorem IsInvolutory.ordered_svd_I_smul {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℂ}
    (hC : IsInvolutory C) (hAC : A = Complex.I • C)
    {U V : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hC_svd : C = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    let V' : unitaryGroup (Fin n) ℂ :=
      ⟨(-Complex.I) • (V : Matrix (Fin n) (Fin n) ℂ), neg_I_smul_mem_unitaryGroup V⟩
    IsSkewInvolutory A ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (Complex.I • (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      (∀ i : Fin n, (toEuclideanLin A).singularValues i = σ i) := by
  intro V'
  obtain ⟨_, hA1, hA2⟩ := svd_I_smul_of_svd hAC hC_svd
  exact ⟨hAC ▸ hC.I_smul, hA1, hA2, fun i ↦ singularValues_eq_of_ordered_svd hσ hanti hA2 i⟩

section Collapse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a skew-involutory matrix `A`, `(u, v, σ)` is a singular triplet iff `(v, -u, σ⁻¹)` is. -/
theorem IsSkewInvolutory.isSingularTriplet_neg_right_iff {A : Matrix n n ℂ}
    (hA : IsSkewInvolutory A) {u v : n → ℂ} {σ : ℝ} :
    IsSingularTriplet A u v σ ↔ IsSingularTriplet A v (-u) σ⁻¹ := by
  rw [hA.isSingularTriplet_iff, ← isSingularTriplet_neg_iff, neg_neg]

/-- For a skew-involutory matrix `A`, `(u, v, σ)` is a full singular triplet iff
`(v, -u, σ⁻¹)` is. -/
theorem IsSkewInvolutory.isFullSingularTriplet_neg_right_iff {A : Matrix n n ℂ}
    (hA : IsSkewInvolutory A) {u v : n → ℂ} {σ : ℝ} :
    IsFullSingularTriplet A u v σ ↔ IsFullSingularTriplet A v (-u) σ⁻¹ := by
  rw [hA.isFullSingularTriplet_iff, ← isFullSingularTriplet_neg_iff, neg_neg]

/-- On singular value `1`, `(u, v, 1)` is a singular triplet of a skew-involutory matrix `A` iff
`(-v, u, 1)` is. -/
theorem IsSkewInvolutory.isSingularTriplet_one_iff {A : Matrix n n ℂ}
    (hA : IsSkewInvolutory A) {u v : n → ℂ} :
    IsSingularTriplet A u v 1 ↔ IsSingularTriplet A (-v) u 1 := by
  simpa using hA.isSingularTriplet_iff (u := u) (v := v) (σ := 1)

/-- Single-triplet collapse (`v = -I • u`, i.e. `u = I • v`): if `(u, (-Complex.I) • u, σ)` is a
singular triplet of a skew-involutory matrix `A`, then `σ = 1` and `A *ᵥ u = Complex.I • u`. -/
theorem IsSkewInvolutory.singularValue_eq_one_of_isSingularTriplet_neg_I_smul
    {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) {u : n → ℂ} {σ : ℝ}
    (h : IsSingularTriplet A u ((-Complex.I) • u) σ) :
    σ = 1 ∧ A *ᵥ u = Complex.I • u := by
  rcases Papers.arxiv_1905_11106.isSingularTriplet_iff.mp h with ⟨hu, _, hσ, hAv⟩
  have hne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hAu : A *ᵥ u = ((σ : ℂ) * Complex.I) • u := by
    have hI := congrArg (Complex.I • ·) hAv
    rwa [Matrix.mulVec_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
      smul_smul, mul_comm Complex.I] at hI
  have hsq : -u = -((σ ^ 2 : ℂ) • u) := by
    calc -u = (A * A) *ᵥ u := by rw [hA.mul_self, Matrix.neg_mulVec, Matrix.one_mulVec]
      _ = A *ᵥ (((σ : ℂ) * Complex.I) • u) := by rw [← Matrix.mulVec_mulVec, hAu]
      _ = -((σ ^ 2 : ℂ) • u) := by
        rw [Matrix.mulVec_smul, hAu, smul_smul, ← neg_smul]
        congr 1; linear_combination (σ : ℂ) ^ 2 * Complex.I_sq
  have hsq' : u = (σ ^ 2 : ℂ) • u := neg_inj.mp hsq
  have hσsq : (σ ^ 2 : ℂ) = 1 := sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hsq', sub_self])).resolve_right hne)
  have hσ1 : σ = 1 := (sq_eq_one_iff.mp (by exact_mod_cast hσsq)).resolve_right (by linarith)
  exact ⟨hσ1, by simpa [hσ1] using hAu⟩

/-- Single-triplet collapse (`v = I • u`, i.e. `u = -I • v`): if `(u, Complex.I • u, σ)` is a
singular triplet of a skew-involutory matrix `A`, then `σ = 1` and `A *ᵥ u = (-Complex.I) • u`. -/
theorem IsSkewInvolutory.singularValue_eq_one_of_isSingularTriplet_I_smul
    {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) {u : n → ℂ} {σ : ℝ}
    (h : IsSingularTriplet A u (Complex.I • u) σ) :
    σ = 1 ∧ A *ᵥ u = (-Complex.I) • u := by
  have hneg : IsSingularTriplet (-A) u ((-Complex.I) • u) σ := by
    rcases Papers.arxiv_1905_11106.isSingularTriplet_iff.mp h with ⟨hu, hv, hσ, hAv⟩
    refine Papers.arxiv_1905_11106.isSingularTriplet_iff.mpr ⟨hu, by simpa [neg_smul] using hv,
      hσ, ?_⟩
    rw [Matrix.neg_mulVec, neg_smul, Matrix.mulVec_neg, neg_neg, hAv]
  obtain ⟨hσ1, hnegAu⟩ := hA.neg.singularValue_eq_one_of_isSingularTriplet_neg_I_smul hneg
  exact ⟨hσ1, by simpa [Matrix.neg_mulVec, neg_smul] using congrArg Neg.neg hnegAu⟩

/-- Single-triplet collapse under `u = Complex.I • v`. -/
theorem IsSkewInvolutory.singularValue_eq_one_of_eq_I_smul
    {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) {u v : n → ℂ} {σ : ℝ}
    (h : IsSingularTriplet A u v σ) (huv : u = Complex.I • v) :
    σ = 1 ∧ A *ᵥ u = Complex.I • u ∧ v = (-Complex.I) • u := by
  have hvu : v = (-Complex.I) • u := by
    rw [huv, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [hvu] at h
  obtain ⟨hσ1, hAu⟩ := hA.singularValue_eq_one_of_isSingularTriplet_neg_I_smul h
  exact ⟨hσ1, hAu, hvu⟩

/-- Single-triplet collapse under `u = (-Complex.I) • v`. -/
theorem IsSkewInvolutory.singularValue_eq_one_of_eq_neg_I_smul
    {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) {u v : n → ℂ} {σ : ℝ}
    (h : IsSingularTriplet A u v σ) (huv : u = (-Complex.I) • v) :
    σ = 1 ∧ A *ᵥ u = (-Complex.I) • u ∧ v = Complex.I • u := by
  have hvu : v = Complex.I • u := by
    rw [huv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [hvu] at h
  obtain ⟨hσ1, hAu⟩ := hA.singularValue_eq_one_of_isSingularTriplet_I_smul h
  exact ⟨hσ1, hAu, hvu⟩

/-- Full-triplet `+I` collapse: if `(u, (-Complex.I) • u, σ)` is a full singular triplet of a
skew-involutory matrix `A`, then `σ = 1`, `A *ᵥ u = Complex.I • u`, and
`Aᴴ *ᵥ u = (-Complex.I) • u`. -/
theorem IsSkewInvolutory.eq_one_of_isFullSingularTriplet_neg_I_smul
    {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) {u : n → ℂ} {σ : ℝ}
    (h : IsFullSingularTriplet A u ((-Complex.I) • u) σ) :
    σ = 1 ∧ A *ᵥ u = Complex.I • u ∧ Aᴴ *ᵥ u = (-Complex.I) • u := by
  obtain ⟨hσ, hAu⟩ := hA.singularValue_eq_one_of_isSingularTriplet_neg_I_smul h.isSingularTriplet
  exact ⟨hσ, hAu, by simpa [hσ] using h.2⟩

/-- Full-triplet `-I` collapse: if `(u, Complex.I • u, σ)` is a full singular triplet of a
skew-involutory matrix `A`, then `σ = 1`, `A *ᵥ u = (-Complex.I) • u`, and
`Aᴴ *ᵥ u = Complex.I • u`. -/
theorem IsSkewInvolutory.eq_one_of_isFullSingularTriplet_I_smul
    {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) {u : n → ℂ} {σ : ℝ}
    (h : IsFullSingularTriplet A u (Complex.I • u) σ) :
    σ = 1 ∧ A *ᵥ u = (-Complex.I) • u ∧ Aᴴ *ᵥ u = Complex.I • u := by
  obtain ⟨hσ, hAu⟩ := hA.singularValue_eq_one_of_isSingularTriplet_I_smul h.isSingularTriplet
  exact ⟨hσ, hAu, by simpa [hσ] using h.2⟩

end Collapse

/-- For a skew-involutory matrix `A`, the `σ = 1` singular subspace
`ker (toEuclideanLin (A * Aᴴ - 1))` coincides with `ker (toEuclideanLin (Aᴴ * A - 1))`. -/
theorem IsSkewInvolutory.singularOneSubspace_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewInvolutory A) :
    LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) =
      LinearMap.ker (toEuclideanLin (Aᴴ * A - 1)) := by
  let C := (-Complex.I) • A
  have hC : IsInvolutory C := hA.neg_I_smul
  have hL : C * Cᴴ = A * Aᴴ := by
    dsimp [C]; rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hR : Cᴴ * C = Aᴴ * A := by
    dsimp [C]; rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      smul_mul_smul_comm, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have heq := hC.singularOneSubspace_eq; rwa [hL, hR] at heq

/-- The `+1` eigenspace of `(-Complex.I) • A` coincides with the `Complex.I` eigenspace of `A`. -/
theorem eigenspace_neg_I_smul_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.End.eigenspace (toEuclideanLin ((-Complex.I) • A)) 1 =
      Module.End.eigenspace (toEuclideanLin A) Complex.I := by
  ext x; simp only [Module.End.mem_eigenspace_iff, one_smul]
  have hlin : toEuclideanLin ((-Complex.I) • A) x = (-Complex.I) • toEuclideanLin A x := by
    ext i; simp [toLpLin_apply]
  rw [hlin]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa [smul_smul, mul_neg, Complex.I_mul_I] using congrArg (Complex.I • ·) hx
  · rw [hx, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- The `-1` eigenspace of `(-Complex.I) • A` coincides with the `-Complex.I` eigenspace
of `A`. -/
theorem eigenspace_neg_I_smul_neg_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.End.eigenspace (toEuclideanLin ((-Complex.I) • A)) (-1) =
      Module.End.eigenspace (toEuclideanLin A) (-Complex.I) := by
  ext x; simp only [Module.End.mem_eigenspace_iff, neg_one_smul]
  have hlin : toEuclideanLin ((-Complex.I) • A) x = (-Complex.I) • toEuclideanLin A x := by
    ext i; simp [toLpLin_apply]
  rw [hlin]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa [smul_smul, mul_neg, Complex.I_mul_I, neg_smul] using congrArg (Complex.I • ·) hx
  · rw [hx, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]

end TransferAndCollapse

/-! ### 2. Canonical Block Matrices `skewInvolT`, `skewInvolTSigma`, `skewInvolZ` -/

section CanonicalBlockForms

/-- Complex sign/phase entries on the six-block index type for the canonical matrix
`skewInvolT`: `+1` on the top `(ν, μ)` blocks, `-1` on the bottom `(ν, μ)` blocks,
`Complex.I * ε₁` on `δ`, and `Complex.I * ε₂` on `η`. -/
def skewInvolSignVec {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl i)) => Complex.I * (ε₁ i : ℂ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Complex.I * (ε₂ i : ℂ)

/-- Definitional expansion of `skewInvolSignVec`. -/
theorem skewInvolSignVec_def {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolSignVec (ν := ν) (μ := μ) ε₁ ε₂ = fun x ↦ match x with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr (Sum.inl i)) => Complex.I * (ε₁ i : ℂ)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => -1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => -1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Complex.I * (ε₂ i : ℂ) := by
  funext x; rcases x with _ | _ | _ | _ | _ | _ <;> rfl

@[simp, grind =] theorem skewInvolSignVec_b1 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (j : Fin ν) : skewInvolSignVec (ν := ν) (μ := μ) ε₁ ε₂ (Sum.inl j) = 1 := by rfl
@[simp, grind =] theorem skewInvolSignVec_b2 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (j : Fin μ) : skewInvolSignVec (ν := ν) (μ := μ) ε₁ ε₂ (Sum.inr (Sum.inl j)) = 1 := by rfl
@[simp, grind =] theorem skewInvolSignVec_b3 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (i : Fin δ) : skewInvolSignVec (ν := ν) (μ := μ) ε₁ ε₂ (Sum.inr (Sum.inr (Sum.inl i))) =
      Complex.I * (ε₁ i : ℂ) := by rfl
@[simp, grind =] theorem skewInvolSignVec_b4 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (j : Fin ν) : skewInvolSignVec (ν := ν) (μ := μ) ε₁ ε₂
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = -1 := by rfl
@[simp, grind =] theorem skewInvolSignVec_b5 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (j : Fin μ) : skewInvolSignVec (ν := ν) (μ := μ) ε₁ ε₂
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = -1 := by rfl
@[simp, grind =] theorem skewInvolSignVec_b6 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (i : Fin η) : skewInvolSignVec (ν := ν) (μ := μ) ε₁ ε₂
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = Complex.I * (ε₂ i : ℂ) := by rfl

/-- Six-block skew-involutory canonical matrix `T` prior to reindexing to `Fin n`. -/
def skewInvolTBlock (ν μ δ η : ℕ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Matrix (Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η)
      (Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) ℂ :=
  Matrix.of fun i j ↦ if involSwapPerm ν μ δ η i = j then skewInvolSignVec ε₁ ε₂ i else 0

/-- Definitional expansion of `skewInvolTBlock`. -/
theorem skewInvolTBlock_def (ν μ δ η : ℕ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolTBlock ν μ δ η ε₁ ε₂ = Matrix.of fun i j ↦
      if involSwapPerm ν μ δ η i = j then skewInvolSignVec ε₁ ε₂ i else 0 := by rfl

@[simp, grind =] theorem skewInvolTBlock_apply (ν μ δ η : ℕ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (i j : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    skewInvolTBlock ν μ δ η ε₁ ε₂ i j =
      if involSwapPerm ν μ δ η i = j then skewInvolSignVec ε₁ ε₂ i else 0 := by rfl

/-- Canonical skew-involutory matrix `T` satisfying `U = V * skewInvolT`, with `+I_{ν+μ}` in the
top-right block and `-I_{ν+μ}` in the bottom-left block. -/
def skewInvolT (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
    (skewInvolTBlock ν μ δ η ε₁ ε₂)

/-- Definitional expansion of `skewInvolT`. -/
theorem skewInvolT_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolT ν μ δ η h ε₁ ε₂ =
      Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
        (skewInvolTBlock ν μ δ η ε₁ ε₂) := by rfl

@[simp, grind =] theorem skewInvolT_apply (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i j : Fin n) :
    skewInvolT ν μ δ η h ε₁ ε₂ i j =
      if involSwapPerm ν μ δ η ((involBlockEquiv ν μ δ η h).symm i) =
        (involBlockEquiv ν μ δ η h).symm j
      then skewInvolSignVec ε₁ ε₂ ((involBlockEquiv ν μ δ η h).symm i) else 0 := by rfl

/-- Four-block presentation of `skewInvolT` on `Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η` (`k = ν + μ`),
with `+I_k` in block `(1, 3)`, `I • D_δ` in `(2, 2)`, `-I_k` in `(3, 1)`, and `I • E_η` in
`(4, 4)`. -/
def skewInvolTFourBlock (k δ η : ℕ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Matrix (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) ℂ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i = j then Complex.I * (ε₁ i : ℂ) else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => if i = j then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) =>
        if i = j then Complex.I * (ε₂ i : ℂ) else 0
    | _, _ => 0

/-- Definitional expansion of `skewInvolTFourBlock`. -/
theorem skewInvolTFourBlock_def (k δ η : ℕ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolTFourBlock k δ η ε₁ ε₂ = Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i = j then Complex.I * (ε₁ i : ℂ) else 0
      | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => if i = j then -1 else 0
      | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) =>
          if i = j then Complex.I * (ε₂ i : ℂ) else 0
      | _, _ => 0 := by rfl

/-- `skewInvolT` coincides with `skewInvolTFourBlock (ν + μ) δ η ε₁ ε₂` reindexed by
`involFourBlockEquiv`. -/
theorem skewInvolT_eq_reindex_four (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let e4 := involFourBlockEquiv (ν + μ) δ η h
    skewInvolT ν μ δ η h ε₁ ε₂ =
      Matrix.reindex e4 e4 (skewInvolTFourBlock (ν + μ) δ η ε₁ ε₂) := by
  intro e4
  rw [skewInvolT_def, ← involFourBlockEquiv_comp_sixToFour ν μ δ η h]
  let g := involSixToFourEquiv ν μ δ η
  change Matrix.reindex (g.trans e4) (g.trans e4) _ = Matrix.reindex e4 e4 _
  ext a b
  simp only [reindex_apply, submatrix_apply, Equiv.symm_trans_apply, skewInvolTFourBlock]
  rcases hr : g.symm (e4.symm a) with r1 | (r2 | (r3 | (r4 | (r5 | r6)))) <;>
    rcases hc : g.symm (e4.symm b) with c1 | (c2 | (c3 | (c4 | (c5 | c6)))) <;>
    have ha : e4.symm a = g (g.symm (e4.symm a)) := (g.apply_symm_apply _).symm <;>
    have hb : e4.symm b = g (g.symm (e4.symm b)) := (g.apply_symm_apply _).symm <;>
    rw [hr] at ha <;> rw [hc] at hb <;> rw [ha, hb] <;> dsimp only [g] <;>
    simp only [skewInvolTBlock_apply, involSwapPerm_1, involSwapPerm_2, involSwapPerm_3,
      involSwapPerm_4, involSwapPerm_5, involSwapPerm_6, skewInvolSignVec_b1,
      skewInvolSignVec_b2, skewInvolSignVec_b3, skewInvolSignVec_b4, skewInvolSignVec_b5,
      skewInvolSignVec_b6, involSixToFour_1, involSixToFour_2, involSixToFour_3,
      involSixToFour_4, involSixToFour_5, involSixToFour_6, of_apply, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, ↓reduceIte, finSumFinEquiv, Equiv.coe_fn_mk,
      Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  all_goals split_ifs <;> first | rfl | omega

private def skewPhaseVecV {ν μ δ η : ℕ} :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℂ
  | Sum.inl _ => -Complex.I
  | Sum.inr (Sum.inl _) => -Complex.I
  | Sum.inr (Sum.inr (Sum.inl _)) => -Complex.I
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => -Complex.I

private def skewPhaseVecU {ν μ δ η : ℕ} :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℂ :=
  fun x ↦ Complex.I * skewPhaseVecV x

private lemma skewPhaseVecV_star_mul_self {ν μ δ η : ℕ}
    (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    star (skewPhaseVecV x) * skewPhaseVecV x = 1 := by
  rcases x with _ | _ | _ | _ | _ | _ <;> simp [skewPhaseVecV, Complex.conj_I, Complex.I_mul_I]

private lemma skewPhaseVecU_star_mul_self {ν μ δ η : ℕ}
    (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    star (skewPhaseVecU x) * skewPhaseVecU x = 1 := by
  rcases x with _ | _ | _ | _ | _ | _ <;>
    simp [skewPhaseVecU, skewPhaseVecV, Complex.conj_I, Complex.I_mul_I]

private def skewPhaseUnitaryV (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    unitaryGroup (Fin n) ℂ :=
  let e := involBlockEquiv ν μ δ η h
  ⟨diagonal fun i ↦ skewPhaseVecV (e.symm i), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact skewPhaseVecV_star_mul_self (e.symm i)⟩

private def skewPhaseUnitaryU (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    unitaryGroup (Fin n) ℂ :=
  let e := involBlockEquiv ν μ δ η h
  ⟨diagonal fun i ↦ skewPhaseVecU (e.symm i), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact skewPhaseVecU_star_mul_self (e.symm i)⟩

private lemma coe_skewPhaseUnitaryU_eq_I_smul (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) :
    (skewPhaseUnitaryU ν μ δ η h : Matrix (Fin n) (Fin n) ℂ) =
      Complex.I • (skewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  change diagonal (fun k ↦ Complex.I * skewPhaseVecV ((involBlockEquiv ν μ δ η h).symm k)) i j =
    (Complex.I • diagonal (fun k ↦ skewPhaseVecV ((involBlockEquiv ν μ δ η h).symm k))) i j
  by_cases hij : i = j <;> simp [hij]

private lemma skewInvolT_eq_conj_I_smul_involT (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let DV := (skewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ)
    skewInvolT ν μ δ η h ε₁ ε₂ = DVᴴ * (Complex.I • involT ν μ δ η h ε₁ ε₂) * DV := by
  intro DV
  let e := involBlockEquiv ν μ δ η h
  have hDV : DV = diagonal fun i ↦ skewPhaseVecV (e.symm i) := rfl
  have hDVh : DVᴴ = diagonal fun i ↦ star (skewPhaseVecV (e.symm i)) := by
    rw [hDV, diagonal_conjTranspose]; rfl
  ext i j
  rw [hDVh, hDV, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, involT_apply_eq, skewInvolT_apply]
  dsimp only [e]
  by_cases hsw : involSwapPerm ν μ δ η ((involBlockEquiv ν μ δ η h).symm i) =
      (involBlockEquiv ν μ δ η h).symm j
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hsw h0,
      ite_eq_left_iff.mpr fun h0 ↦ absurd hsw h0, ← hsw]
    rcases (involBlockEquiv ν μ δ η h).symm i with a | a | a | a | a | a
    · rw [involSwapPerm_1, involSignVec_1, skewInvolSignVec_b1]
      simp [skewPhaseVecV, Complex.conj_I, Complex.I_mul_I]
    · rw [involSwapPerm_2, involSignVec_2, skewInvolSignVec_b2]
      simp [skewPhaseVecV, Complex.conj_I, Complex.I_mul_I]
    · rw [involSwapPerm_3, involSignVec_3, skewInvolSignVec_b3]
      simp [skewPhaseVecV, Complex.conj_I]
      linear_combination (ε₁ a : ℂ) * Complex.I * Complex.I_sq
    · rw [involSwapPerm_4, involSignVec_4, skewInvolSignVec_b4]
      simp [skewPhaseVecV, Complex.I_mul_I]
    · rw [involSwapPerm_5, involSignVec_5, skewInvolSignVec_b5]
      simp [skewPhaseVecV, Complex.I_mul_I]
    · rw [involSwapPerm_6, involSignVec_6, skewInvolSignVec_b6]
      simp [skewPhaseVecV, Complex.conj_I]
      linear_combination (ε₂ a : ℂ) * Complex.I * Complex.I_sq
  · simp [hsw]

private lemma skewInvolT_isConj_I_smul_involT (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    IsConj (skewInvolT ν μ δ η h ε₁ ε₂) (Complex.I • involT ν μ δ η h ε₁ ε₂) := by
  let DV := skewPhaseUnitaryV ν μ δ η h
  refine IsUnitarilyHCongruent.isConj (isUnitarilyHCongruent_iff.mpr ⟨star DV, ?_⟩)
  change skewInvolT ν μ δ η h ε₁ ε₂ =
    (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Complex.I • involT ν μ δ η h ε₁ ε₂) *
      (DV : Matrix (Fin n) (Fin n) ℂ)ᴴᴴ
  rw [conjTranspose_conjTranspose]
  exact skewInvolT_eq_conj_I_smul_involT ν μ δ η h ε₁ ε₂

/-- `skewInvolT` is skew-Hermitian for any real sign vectors `ε₁, ε₂`. -/
@[simp, grind =] theorem skewInvolT_conjTranspose (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (skewInvolT ν μ δ η h ε₁ ε₂)ᴴ = -skewInvolT ν μ δ η h ε₁ ε₂ := by
  rw [skewInvolT_eq_conj_I_smul_involT ν μ δ η h ε₁ ε₂]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
    Complex.star_def, Complex.conj_I, involT_conjTranspose, neg_smul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]

/-- `skewInvolT` is skew-involutory when `ε₁` and `ε₂` take values in `{1, -1}`. -/
theorem skewInvolT_isSkewInvolutory (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    IsSkewInvolutory (skewInvolT ν μ δ η h ε₁ ε₂) :=
  ((involT_isInvolutory ν μ δ η h hε₁ hε₂).I_smul).isConj
    (skewInvolT_isConj_I_smul_involT ν μ δ η h ε₁ ε₂)

/-- Product formula `skewInvolT * skewInvolT = -1` under `±1` signs. -/
theorem skewInvolT_mul_self (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    skewInvolT ν μ δ η h ε₁ ε₂ * skewInvolT ν μ δ η h ε₁ ε₂ = -1 :=
  (skewInvolT_isSkewInvolutory ν μ δ η h hε₁ hε₂).mul_self

/-- `skewInvolT` is unitary when `ε₁` and `ε₂` take values in `{1, -1}`. -/
theorem skewInvolT_mem_unitaryGroup (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    skewInvolT ν μ δ η h ε₁ ε₂ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, skewInvolT_conjTranspose, Matrix.mul_neg,
    skewInvolT_mul_self ν μ δ η h hε₁ hε₂, neg_neg]

/-- Canonical complex skew-involutory matrix product `T * Σ`. -/
noncomputable def skewInvolTSigma (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  skewInvolT ν μ δ η h ε₁ ε₂ * involSigma ν μ δ η h s

/-- Definitional expansion of `skewInvolTSigma`. -/
theorem skewInvolTSigma_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolTSigma ν μ δ η h s ε₁ ε₂ =
      skewInvolT ν μ δ η h ε₁ ε₂ * involSigma ν μ δ η h s := by rfl

@[simp, grind =] theorem skewInvolTSigma_apply (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (i j : Fin n) :
    skewInvolTSigma ν μ δ η h s ε₁ ε₂ i j =
      if involSwapPerm ν μ δ η ((involBlockEquiv ν μ δ η h).symm i) =
        (involBlockEquiv ν μ δ η h).symm j
      then skewInvolSignVec ε₁ ε₂ ((involBlockEquiv ν μ δ η h).symm i) *
        (involSigmaVec s ((involBlockEquiv ν μ δ η h).symm j) : ℂ)
      else 0 := by
  rw [skewInvolTSigma_def, involSigma_def, mul_diagonal, skewInvolT_apply]
  split_ifs <;> simp

private lemma skewInvolTSigma_eq_conj_I_smul_involTSigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let DV := (skewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ)
    skewInvolTSigma ν μ δ η h s ε₁ ε₂ =
      DVᴴ * (Complex.I • involTSigma ν μ δ η h s ε₁ ε₂) * DV := by
  intro DV
  let e := involBlockEquiv ν μ δ η h
  have hcomm : DV * involSigma ν μ δ η h s = involSigma ν μ δ η h s * DV := by
    rw [involSigma_def]
    change diagonal (fun i ↦ skewPhaseVecV (e.symm i)) * diagonal _ =
      diagonal _ * diagonal (fun i ↦ skewPhaseVecV (e.symm i))
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
  calc skewInvolTSigma ν μ δ η h s ε₁ ε₂
      = DVᴴ * (Complex.I • involT ν μ δ η h ε₁ ε₂) * (DV * involSigma ν μ δ η h s) := by
        rw [skewInvolTSigma_def, skewInvolT_eq_conj_I_smul_involT, Matrix.mul_assoc]
    _ = DVᴴ * (Complex.I • involT ν μ δ η h ε₁ ε₂) * (involSigma ν μ δ η h s * DV) := by
        rw [hcomm]
    _ = DVᴴ * (Complex.I • involTSigma ν μ δ η h s ε₁ ε₂) * DV := by
        rw [involTSigma_def]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- `skewInvolTSigma` is skew-involutory when `s` has nonzero entries and `ε₁, ε₂` are `±1`. -/
theorem skewInvolTSigma_isSkewInvolutory (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, s j ≠ 0) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    IsSkewInvolutory (skewInvolTSigma ν μ δ η h s ε₁ ε₂) := by
  let DV := skewPhaseUnitaryV ν μ δ η h
  have hconj : IsConj (skewInvolTSigma ν μ δ η h s ε₁ ε₂)
      (Complex.I • involTSigma ν μ δ η h s ε₁ ε₂) := by
    refine IsUnitarilyHCongruent.isConj (isUnitarilyHCongruent_iff.mpr ⟨star DV, ?_⟩)
    change skewInvolTSigma ν μ δ η h s ε₁ ε₂ =
      (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Complex.I • involTSigma ν μ δ η h s ε₁ ε₂) *
        (DV : Matrix (Fin n) (Fin n) ℂ)ᴴᴴ
    rw [conjTranspose_conjTranspose]
    exact skewInvolTSigma_eq_conj_I_smul_involTSigma ν μ δ η h s ε₁ ε₂
  exact ((involTSigma_isInvolutory ν μ δ η h hs hε₁ hε₂).I_smul).isConj hconj

/-- Diagonal similarity factor `Z₀ = diag(S^{-1/2}, I_μ, I_δ, S^{1/2}, I_μ, I_η)` for
skew-involutory matrices (`involZDiag`). -/
noncomputable def skewInvolZFactor (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℂ := involZDiag ν μ δ η h s

/-- Definitional expansion of `skewInvolZFactor`. -/
theorem skewInvolZFactor_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) : skewInvolZFactor ν μ δ η h s = involZDiag ν μ δ η h s := by rfl

@[simp, grind =] theorem skewInvolZFactor_apply (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (i j : Fin n) :
    skewInvolZFactor ν μ δ η h s i j =
      if i = j then (involZVec s ((involBlockEquiv ν μ δ η h).symm i) : ℂ) else 0 := by
  rw [skewInvolZFactor_def, involZDiag_def, diagonal_apply]

/-- Full similarity factor `Z = V * skewInvolZFactor` satisfying `A = Z * skewInvolT * Z⁻¹`. -/
noncomputable def skewInvolZ (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolZFactor ν μ δ η h s

/-- Definitional expansion of `skewInvolZ`. -/
theorem skewInvolZ_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) :
    skewInvolZ ν μ δ η h V s = (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolZFactor ν μ δ η h s := by
  rfl

/-- `skewInvolZ` coincides with `involZ`. -/
theorem skewInvolZ_eq_involZ (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) :
    skewInvolZ ν μ δ η h V s = involZ ν μ δ η h V s := by
  rw [skewInvolZ_def, skewInvolZFactor_def, involZ_def]

@[simp, grind =] theorem skewInvolZ_apply (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) (i j : Fin n) :
    skewInvolZ ν μ δ η h V s i j =
      (V : Matrix (Fin n) (Fin n) ℂ) i j *
        (involZVec s ((involBlockEquiv ν μ δ η h).symm j) : ℂ) := by
  rw [skewInvolZ_def, skewInvolZFactor_def, involZDiag_def, mul_diagonal]

/-- `skewInvolZFactor` is invertible when `s` has positive entries. -/
theorem isUnit_skewInvolZFactor (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) : IsUnit (skewInvolZFactor ν μ δ η h s) :=
  isUnit_involZDiag ν μ δ η h hs

/-- `skewInvolZ` is invertible when `s` has positive entries. -/
theorem isUnit_skewInvolZ (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) :
    IsUnit (skewInvolZ ν μ δ η h V s) := by
  rw [skewInvolZ_eq_involZ]; exact isUnit_involZ ν μ δ η h V hs

/-- Diagonal similarity identity `Z₀ * skewInvolT * Z₀⁻¹ = skewInvolTSigma`. -/
theorem skewInvolZFactor_mul_skewInvolT_mul_inv (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolZFactor ν μ δ η h s * skewInvolT ν μ δ η h ε₁ ε₂ *
        (skewInvolZFactor ν μ δ η h s)⁻¹ =
      skewInvolTSigma ν μ δ η h s ε₁ ε₂ := by
  let e := involBlockEquiv ν μ δ η h
  let DV := (skewPhaseUnitaryV ν μ δ η h : Matrix (Fin n) (Fin n) ℂ)
  let Z₀ := involZDiag ν μ δ η h s
  have hZ_det : IsUnit Z₀.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_involZDiag ν μ δ η h hs)
  have hcomm0 : Z₀ * DV = DV * Z₀ := by
    change Z₀ * diagonal (fun i ↦ skewPhaseVecV (e.symm i)) =
      diagonal (fun i ↦ skewPhaseVecV (e.symm i)) * Z₀
    dsimp only [Z₀]; rw [involZDiag_def, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hcomm1 : Z₀ * DVᴴ = DVᴴ * Z₀ := by
    change Z₀ * (diagonal fun i ↦ skewPhaseVecV (e.symm i))ᴴ =
      (diagonal fun i ↦ skewPhaseVecV (e.symm i))ᴴ * Z₀
    dsimp only [Z₀]
    rw [involZDiag_def, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hcomm2 : DV * Z₀⁻¹ = Z₀⁻¹ * DV := by
    calc DV * Z₀⁻¹ = (Z₀⁻¹ * Z₀) * DV * Z₀⁻¹ := by rw [Matrix.nonsing_inv_mul _ hZ_det, one_mul]
      _ = Z₀⁻¹ * (DV * Z₀) * Z₀⁻¹ := by rw [Matrix.mul_assoc Z₀⁻¹, hcomm0]
      _ = Z₀⁻¹ * DV * (Z₀ * Z₀⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Z₀⁻¹ * DV := by rw [Matrix.mul_nonsing_inv _ hZ_det, mul_one]
  rw [skewInvolZFactor_def, skewInvolT_eq_conj_I_smul_involT ν μ δ η h ε₁ ε₂,
    skewInvolTSigma_eq_conj_I_smul_involTSigma ν μ δ η h s ε₁ ε₂]
  calc Z₀ * (DVᴴ * (Complex.I • involT ν μ δ η h ε₁ ε₂) * DV) * Z₀⁻¹
      = (Z₀ * DVᴴ) * (Complex.I • involT ν μ δ η h ε₁ ε₂) * (DV * Z₀⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = DVᴴ * (Complex.I • (Z₀ * involT ν μ δ η h ε₁ ε₂ * Z₀⁻¹)) * DV := by
        rw [hcomm1, hcomm2]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = DVᴴ * (Complex.I • involTSigma ν μ δ η h s ε₁ ε₂) * DV := by
        dsimp only [Z₀]; rw [involZDiag_mul_involT_mul_inv ν μ δ η h hs ε₁ ε₂]

/-- Full similarity identity `Z * skewInvolT * Z⁻¹ = V * skewInvolTSigma * Vᴴ`. -/
theorem skewInvolZ_mul_skewInvolT_mul_inv (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (V : unitaryGroup (Fin n) ℂ)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    skewInvolZ ν μ δ η h V s * skewInvolT ν μ δ η h ε₁ ε₂ * (skewInvolZ ν μ δ η h V s)⁻¹ =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have hinv : (skewInvolZ ν μ δ η h V s)⁻¹ =
      (skewInvolZFactor ν μ δ η h s)⁻¹ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [skewInvolZ_def, Matrix.mul_inv_rev, coe_unitary_inv]
  rw [hinv, skewInvolZ_def, ← skewInvolZFactor_mul_skewInvolT_mul_inv ν μ δ η h hs ε₁ ε₂]
  simp only [Matrix.mul_assoc]

/-- Diagonalization of `skewInvolT`: `skewInvolT` is similar to
`diag(-I • I_{ν + μ + η₂}, I • I_{ν + μ + η₁})`. -/
theorem skewInvolT_isConj_diag (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    IsConj (skewInvolT ν μ δ η h ε₁ ε₂) (diagonal fun i : Fin n ↦
      if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then -Complex.I else Complex.I) := by
  have hconj1 := skewInvolT_isConj_I_smul_involT ν μ δ η h ε₁ ε₂
  have hconj2 := isConj_smul Complex.I (involT_isConj_diag ν μ δ η h hε₁ hε₂)
  have hdiag : (Complex.I • diagonal fun i : Fin n ↦
        if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then (-1 : ℂ) else 1) =
      diagonal fun i : Fin n ↦
        if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then -Complex.I else Complex.I := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]; split_ifs <;> ring
    · simp [hij]
  exact hconj1.trans (hdiag ▸ hconj2)

/-- Characteristic polynomial of `skewInvolT`:
`(skewInvolT ...).charpoly = (X + C Complex.I) ^ (ν + μ + η₂) * (X - C Complex.I) ^ (ν + μ + η₁)`.
-/
theorem skewInvolT_charpoly (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    (skewInvolT ν μ δ η h ε₁ ε₂).charpoly =
      (X + C Complex.I) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - C Complex.I) ^ (ν + μ + involPosSignCount ε₁ ε₂) := by
  let k := ν + μ + involNegSignCount ε₁ ε₂
  have hsum : k + (ν + μ + involPosSignCount ε₁ ε₂) = n := by
    have hsign := involPosSignCount_add_involNegSignCount hε₁ hε₂
    dsimp [k]; omega
  rw [isConj_charpoly_eq (skewInvolT_isConj_diag ν μ δ η h hε₁ hε₂), charpoly_diagonal]
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < k
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hS₁_card : S₁.card = k := by
    have hbij : S₁.card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ hij ↦ Fin.ext hij)
        (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hS₂_card : S₂.card = ν + μ + involPosSignCount ε₁ ε₂ := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin, hS₁_card] at htot; omega
  rw [← hunion, Finset.prod_union hdisj]
  have hp1 : ∏ i ∈ S₁,
      (X - C (if (i : ℕ) < k then -Complex.I else Complex.I)) = (X + C Complex.I) ^ k := by
    have hcongr : ∏ i ∈ S₁, (X - C (if (i : ℕ) < k then -Complex.I else Complex.I)) =
        ∏ _i ∈ S₁, (X + C Complex.I) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (Finset.mem_filter.mp hi).2 h0,
          map_neg, sub_neg_eq_add]
    rw [hcongr, Finset.prod_const, hS₁_card]
  have hp2 : ∏ i ∈ S₂,
      (X - C (if (i : ℕ) < k then -Complex.I else Complex.I)) =
      (X - C Complex.I) ^ (ν + μ + involPosSignCount ε₁ ε₂) := by
    have hcongr : ∏ i ∈ S₂, (X - C (if (i : ℕ) < k then -Complex.I else Complex.I)) =
        ∏ _i ∈ S₂, (X - C Complex.I) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_const, hS₂_card]
  rw [hp1, hp2]

end CanonicalBlockForms

/-! ### 3. Canonical SVD and Eigendecomposition of Skew-Involutory Matrices -/

section CanonicalSVDAndEigendecomposition

/-- Six-block paired and single full singular triplet property for `(U, V, s, ε₁, ε₂)` of a
skew-involutory matrix `A`:
- blocks `1, 4`: paired triplets `(u_j, v_j, s_j)` and `(v_j, -u_j, s_j⁻¹)`,
- blocks `2, 5`: paired `σ = 1` triplets `(ũ_j, ṽ_j, 1)` and `(ṽ_j, -ũ_j, 1)`,
- blocks `3, 6`: single `σ = 1` triplets `(û_i, (-I * ε₁ i) • û_i, 1)` and
  `(û_{δ+i}, (-I * ε₂ i) • û_{δ+i}, 1)`. -/
def IsSkewInvolutoryBlockTriplets {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (U V : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  let e := involBlockEquiv ν μ δ η h
  let Umat : Matrix (Fin n) (Fin n) ℂ := U; let Vmat : Matrix (Fin n) (Fin n) ℂ := V
  let b1 (j : Fin ν) := e (Sum.inl j); let b2 (j : Fin μ) := e (Sum.inr (Sum.inl j))
  let b3 (i : Fin δ) := e (Sum.inr (Sum.inr (Sum.inl i)))
  let b4 (j : Fin ν) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
  let b5 (j : Fin μ) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
  let b6 (i : Fin η) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
  (∀ j : Fin ν,
    IsFullSingularTriplet A (Umat.col (b1 j)) (Vmat.col (b1 j)) (s j) ∧
    IsFullSingularTriplet A (Vmat.col (b1 j)) (-Umat.col (b1 j)) ((s j)⁻¹) ∧
    Umat.col (b4 j) = Vmat.col (b1 j) ∧ Vmat.col (b4 j) = -Umat.col (b1 j)) ∧
  (∀ j : Fin μ,
    IsFullSingularTriplet A (Umat.col (b2 j)) (Vmat.col (b2 j)) 1 ∧
    IsFullSingularTriplet A (Vmat.col (b2 j)) (-Umat.col (b2 j)) 1 ∧
    Umat.col (b5 j) = Vmat.col (b2 j) ∧ Vmat.col (b5 j) = -Umat.col (b2 j)) ∧
  (∀ i : Fin δ,
    Vmat.col (b3 i) = (-Complex.I * (ε₁ i : ℂ)) • Umat.col (b3 i) ∧
    IsFullSingularTriplet A (Umat.col (b3 i)) ((-Complex.I * (ε₁ i : ℂ)) • Umat.col (b3 i)) 1) ∧
  (∀ i : Fin η,
    Vmat.col (b6 i) = (-Complex.I * (ε₂ i : ℂ)) • Umat.col (b6 i) ∧
    IsFullSingularTriplet A (Umat.col (b6 i)) ((-Complex.I * (ε₂ i : ℂ)) • Umat.col (b6 i)) 1)

/-- Characterization of `IsSkewInvolutoryBlockTriplets`. -/
@[simp, grind =] theorem isSkewInvolutoryBlockTriplets_iff {n ν μ δ η : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (U V : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsSkewInvolutoryBlockTriplets h s ε₁ ε₂ U V A ↔
      (let e := involBlockEquiv ν μ δ η h
      let Umat : Matrix (Fin n) (Fin n) ℂ := U; let Vmat : Matrix (Fin n) (Fin n) ℂ := V
      let b1 (j : Fin ν) := e (Sum.inl j); let b2 (j : Fin μ) := e (Sum.inr (Sum.inl j))
      let b3 (i : Fin δ) := e (Sum.inr (Sum.inr (Sum.inl i)))
      let b4 (j : Fin ν) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      let b5 (j : Fin μ) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
      let b6 (i : Fin η) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
      (∀ j : Fin ν,
        IsFullSingularTriplet A (Umat.col (b1 j)) (Vmat.col (b1 j)) (s j) ∧
        IsFullSingularTriplet A (Vmat.col (b1 j)) (-Umat.col (b1 j)) ((s j)⁻¹) ∧
        Umat.col (b4 j) = Vmat.col (b1 j) ∧ Vmat.col (b4 j) = -Umat.col (b1 j)) ∧
      (∀ j : Fin μ,
        IsFullSingularTriplet A (Umat.col (b2 j)) (Vmat.col (b2 j)) 1 ∧
        IsFullSingularTriplet A (Vmat.col (b2 j)) (-Umat.col (b2 j)) 1 ∧
        Umat.col (b5 j) = Vmat.col (b2 j) ∧ Vmat.col (b5 j) = -Umat.col (b2 j)) ∧
      (∀ i : Fin δ,
        Vmat.col (b3 i) = (-Complex.I * (ε₁ i : ℂ)) • Umat.col (b3 i) ∧
        IsFullSingularTriplet A (Umat.col (b3 i))
          ((-Complex.I * (ε₁ i : ℂ)) • Umat.col (b3 i)) 1) ∧
      (∀ i : Fin η,
        Vmat.col (b6 i) = (-Complex.I * (ε₂ i : ℂ)) • Umat.col (b6 i) ∧
        IsFullSingularTriplet A (Umat.col (b6 i))
          ((-Complex.I * (ε₂ i : ℂ)) • Umat.col (b6 i)) 1)) := by rfl

/-- Definitional expansion of `IsSkewInvolutoryBlockTriplets`. -/
theorem isSkewInvolutoryBlockTriplets_def {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (U V : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsSkewInvolutoryBlockTriplets h s ε₁ ε₂ U V A =
      (let e := involBlockEquiv ν μ δ η h
      let Umat : Matrix (Fin n) (Fin n) ℂ := U; let Vmat : Matrix (Fin n) (Fin n) ℂ := V
      let b1 (j : Fin ν) := e (Sum.inl j); let b2 (j : Fin μ) := e (Sum.inr (Sum.inl j))
      let b3 (i : Fin δ) := e (Sum.inr (Sum.inr (Sum.inl i)))
      let b4 (j : Fin ν) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      let b5 (j : Fin μ) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
      let b6 (i : Fin η) := e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
      (∀ j : Fin ν,
        IsFullSingularTriplet A (Umat.col (b1 j)) (Vmat.col (b1 j)) (s j) ∧
        IsFullSingularTriplet A (Vmat.col (b1 j)) (-Umat.col (b1 j)) ((s j)⁻¹) ∧
        Umat.col (b4 j) = Vmat.col (b1 j) ∧ Vmat.col (b4 j) = -Umat.col (b1 j)) ∧
      (∀ j : Fin μ,
        IsFullSingularTriplet A (Umat.col (b2 j)) (Vmat.col (b2 j)) 1 ∧
        IsFullSingularTriplet A (Vmat.col (b2 j)) (-Umat.col (b2 j)) 1 ∧
        Umat.col (b5 j) = Vmat.col (b2 j) ∧ Vmat.col (b5 j) = -Umat.col (b2 j)) ∧
      (∀ i : Fin δ,
        Vmat.col (b3 i) = (-Complex.I * (ε₁ i : ℂ)) • Umat.col (b3 i) ∧
        IsFullSingularTriplet A (Umat.col (b3 i))
          ((-Complex.I * (ε₁ i : ℂ)) • Umat.col (b3 i)) 1) ∧
      (∀ i : Fin η,
        Vmat.col (b6 i) = (-Complex.I * (ε₂ i : ℂ)) • Umat.col (b6 i) ∧
        IsFullSingularTriplet A (Umat.col (b6 i))
          ((-Complex.I * (ε₂ i : ℂ)) • Umat.col (b6 i)) 1)) :=
  propext (isSkewInvolutoryBlockTriplets_iff h s ε₁ ε₂ U V A)

/-- Deduces `IsSkewInvolutoryBlockTriplets` across all six blocks from any canonical SVD
`U = V * skewInvolT ...` and `A = U * involSigma ... * Vᴴ`. -/
theorem skewInvolCanonicalSVD_triplets {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 ≤ s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    IsSkewInvolutoryBlockTriplets h s ε₁ ε₂ U V A := by
  rw [isSkewInvolutoryBlockTriplets_iff]; dsimp only
  let e := involBlockEquiv ν μ δ η h
  have hTsq := skewInvolT_mul_self ν μ δ η h hε₁ hε₂
  have hVU : (V : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (-skewInvolT ν μ δ η h ε₁ ε₂) := by
    calc (V : Matrix (Fin n) (Fin n) ℂ)
        = (V : Matrix (Fin n) (Fin n) ℂ) * (-(-1 : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [neg_neg, Matrix.mul_one]
      _ = (V : Matrix (Fin n) (Fin n) ℂ) *
            (-(skewInvolT ν μ δ η h ε₁ ε₂ * skewInvolT ν μ δ η h ε₁ ε₂)) := by rw [hTsq]
      _ = (U : Matrix (Fin n) (Fin n) ℂ) * (-skewInvolT ν μ δ η h ε₁ ε₂) := by
          rw [← Matrix.mul_neg, ← Matrix.mul_assoc, hUV]
  have hcol_rel (X Y T : Matrix (Fin n) (Fin n) ℂ) (f : _ → ℂ)
      (hXY : X = Y * T)
      (hT_entry : ∀ a b : Fin n, T a b =
        if involSwapPerm ν μ δ η (e.symm a) = e.symm b then f (e.symm a) else 0)
      (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
      X.col (e x) = f (involSwapPerm ν μ δ η x) • Y.col (e (involSwapPerm ν μ δ η x)) := by
    ext r
    simp only [col_apply, Pi.smul_apply, smul_eq_mul]
    rw [congr_fun₂ hXY r (e x), Matrix.mul_apply, ← e.sum_comp,
      Finset.sum_eq_single (involSwapPerm ν μ δ η x)]
    · have hsw : involSwapPerm ν μ δ η (involSwapPerm ν μ δ η x) = x := by
        rcases x with a | (a | (a | (a | (a | a)))) <;> rfl
      rw [hT_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsw,
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), mul_comm]
    · intro z _ hz
      have hne : involSwapPerm ν μ δ η z ≠ x := by
        intro hzx; apply hz; subst hzx; rcases z with a | (a | (a | (a | (a | a)))) <;> rfl
      rw [hT_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), mul_zero]
    · simp
  have hT_col := hcol_rel (U : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (skewInvolT ν μ δ η h ε₁ ε₂) (skewInvolSignVec ε₁ ε₂) hUV
    (fun a b ↦ skewInvolT_apply ν μ δ η h ε₁ ε₂ a b)
  have hV_col := hcol_rel (V : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (-skewInvolT ν μ δ η h ε₁ ε₂) (fun z ↦ -skewInvolSignVec ε₁ ε₂ z) hVU
    (fun a b ↦ by
      rw [Matrix.neg_apply, skewInvolT_apply]
      dsimp only [e]; split_ifs <;> simp)
  have hσ_nn : ∀ i : Fin n, 0 ≤ involSigmaVec s (e.symm i) := fun i ↦ by
    rcases e.symm i with j | j | j | j | j | j
    · rw [involSigmaVec_1]; exact hs j
    · rw [involSigmaVec_2]; exact zero_le_one
    · rw [involSigmaVec_3]; exact zero_le_one
    · rw [involSigmaVec_4]; exact inv_nonneg.mpr (hs j)
    · rw [involSigmaVec_5]; exact zero_le_one
    · rw [involSigmaVec_6]; exact zero_le_one
  have htrip (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
      IsFullSingularTriplet A ((U : Matrix (Fin n) (Fin n) ℂ).col (e x))
        ((V : Matrix (Fin n) (Fin n) ℂ).col (e x)) (involSigmaVec s x) := by
    simpa only [involSigma_def, e.symm_apply_apply] using
      IsFullSingularTriplet.of_svd hσ_nn hA (e x)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h4 := htrip (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    have hU4 := hT_col (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    have hV4 := hV_col (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    rw [involSwapPerm_4, skewInvolSignVec_b1, one_smul] at hU4
    rw [involSwapPerm_4, skewInvolSignVec_b1, neg_one_smul] at hV4
    rw [hU4, hV4] at h4
    exact ⟨htrip (Sum.inl j), h4, hU4, hV4⟩
  · have h5 := htrip (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    have hU5 := hT_col (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    have hV5 := hV_col (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    rw [involSwapPerm_5, skewInvolSignVec_b2, one_smul] at hU5
    rw [involSwapPerm_5, skewInvolSignVec_b2, neg_one_smul] at hV5
    rw [hU5, hV5] at h5
    exact ⟨htrip (Sum.inr (Sum.inl j)), h5, hU5, hV5⟩
  · have h3 := htrip (Sum.inr (Sum.inr (Sum.inl i)))
    have hV3 := hV_col (Sum.inr (Sum.inr (Sum.inl i)))
    rw [involSwapPerm_3, skewInvolSignVec_b3, ← neg_mul] at hV3
    rw [hV3] at h3; exact ⟨hV3, h3⟩
  · have h6 := htrip (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
    have hV6 := hV_col (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
    rw [involSwapPerm_6, skewInvolSignVec_b6, ← neg_mul] at hV6
    rw [hV6] at h6; exact ⟨hV6, h6⟩

/-- From `U = V * skewInvolT ...` and `A = U * involSigma ... * Vᴴ`, deduces
`A = V * skewInvolTSigma ... * Vᴴ` and `IsUnitarilyHCongruent A (skewInvolTSigma ...)`. -/
theorem skewInvolCanonicalSVD_eq_TSigma {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A = (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyHCongruent A (skewInvolTSigma ν μ δ η h s ε₁ ε₂) := by
  have hTS : A = (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTSigma ν μ δ η h s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [skewInvolTSigma_def, ← Matrix.mul_assoc _ (skewInvolT ν μ δ η h ε₁ ε₂), ← hUV, hA]
  exact ⟨hTS, isUnitarilyHCongruent_iff.mpr ⟨V, hTS⟩⟩

/-- Similarity factorization `A = skewInvolZ ... * skewInvolT ... * (skewInvolZ ...)⁻¹`. -/
theorem skewInvolCanonicalSVD_eq_Z_T_Z_inv {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A = skewInvolZ ν μ δ η h V s * skewInvolT ν μ δ η h ε₁ ε₂ *
        (skewInvolZ ν μ δ η h V s)⁻¹ ∧
      IsUnit (skewInvolZ ν μ δ η h V s) ∧ IsConj A (skewInvolT ν μ δ η h ε₁ ε₂) := by
  have hTS := (skewInvolCanonicalSVD_eq_TSigma h hUV hA).1
  have hZ_eq : A = skewInvolZ ν μ δ η h V s * skewInvolT ν μ δ η h ε₁ ε₂ *
      (skewInvolZ ν μ δ η h V s)⁻¹ := by
    rw [hTS, skewInvolZ_mul_skewInvolT_mul_inv ν μ δ η h V hs ε₁ ε₂]
  have hZ_unit := isUnit_skewInvolZ ν μ δ η h V hs
  have hconj : IsConj A (skewInvolT ν μ δ η h ε₁ ε₂) := by
    obtain ⟨Zunit, hZ_eq_unit⟩ := hZ_unit
    have hZdet : IsUnit (Zunit : Matrix (Fin n) (Fin n) ℂ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ⟨Zunit, rfl⟩
    refine IsConj.symm ⟨Zunit, ?_⟩
    rw [SemiconjBy]
    calc (Zunit : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂
        = (Zunit : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂ *
            ((Zunit : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (Zunit : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one]
      _ = ((Zunit : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂ *
            (Zunit : Matrix (Fin n) (Fin n) ℂ)⁻¹) * (Zunit : Matrix (Fin n) (Fin n) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = A * (Zunit : Matrix (Fin n) (Fin n) ℂ) := by rw [hZ_eq_unit, ← hZ_eq]
  exact ⟨hZ_eq, hZ_unit, hconj⟩

/-- Characteristic polynomial of `A` from a skew-involutory canonical SVD. -/
theorem skewInvolCanonicalSVD_charpoly {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A.charpoly = (skewInvolT ν μ δ η h ε₁ ε₂).charpoly ∧
      A.charpoly = (X + C Complex.I) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - C Complex.I) ^ (ν + μ + involPosSignCount ε₁ ε₂) := by
  have hchar := isConj_charpoly_eq (skewInvolCanonicalSVD_eq_Z_T_Z_inv h hs hUV hA).2.2
  exact ⟨hchar, hchar.trans (skewInvolT_charpoly ν μ δ η h hε₁ hε₂)⟩

/-- Diagonalization of `A` to `diag(-I • I_{ν + μ + η₂}, I • I_{ν + μ + η₁})`. -/
theorem skewInvolCanonicalSVD_isConj_diag {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    IsConj A
      (diagonal fun i : Fin n ↦
        if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then -Complex.I else Complex.I) :=
  (skewInvolCanonicalSVD_eq_Z_T_Z_inv h hs hUV hA).2.2.trans
    (skewInvolT_isConj_diag ν μ δ η h hε₁ hε₂)

/-- Complete canonical-form and eigendecomposition package deduced from any skew-involutory
canonical SVD `U = V * skewInvolT ...` and `A = U * involSigma ... * Vᴴ`. -/
theorem skewInvolCanonicalSVD_cor {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A = (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyHCongruent A (skewInvolTSigma ν μ δ η h s ε₁ ε₂) ∧
      IsSkewInvolutory (skewInvolTSigma ν μ δ η h s ε₁ ε₂) ∧ IsSkewInvolutory A ∧
      A = skewInvolZ ν μ δ η h V s * skewInvolT ν μ δ η h ε₁ ε₂ *
        (skewInvolZ ν μ δ η h V s)⁻¹ ∧
      A.charpoly = (skewInvolT ν μ δ η h ε₁ ε₂).charpoly ∧
      A.charpoly = (X + C Complex.I) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - C Complex.I) ^ (ν + μ + involPosSignCount ε₁ ε₂) ∧
      IsConj A
        (diagonal fun i : Fin n ↦
          if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then -Complex.I else Complex.I) := by
  obtain ⟨hTS, hHC⟩ := skewInvolCanonicalSVD_eq_TSigma h hUV hA
  have hTS_skew := skewInvolTSigma_isSkewInvolutory ν μ δ η h (fun j ↦ (hs j).ne') hε₁ hε₂
  obtain ⟨hZ_eq, _, _⟩ := skewInvolCanonicalSVD_eq_Z_T_Z_inv h hs hUV hA
  obtain ⟨hch1, hch2⟩ := skewInvolCanonicalSVD_charpoly h hs hε₁ hε₂ hUV hA
  exact ⟨hTS, hHC, hTS_skew, hTS_skew.isConj hHC.isConj, hZ_eq, hch1, hch2,
    skewInvolCanonicalSVD_isConj_diag h hs hε₁ hε₂ hUV hA⟩

/-- **Parameterized canonical SVD and eigendecomposition of a skew-involutory matrix**: for a
skew-involutory matrix `A`, with `V₁ := ker (toEuclideanLin (A * Aᴴ - 1))` and `d_{+I}, d_{-I}`
the dimensions of the `+I` and `-I` eigenspaces of `A` on `V₁`, for any `μ ≤ min d_{+I} d_{-I}`
there exists a canonical SVD with `μ` paired `1`-singular triplets, `d_{+I} - μ` single `+I`
triplets, and `d_{-I} - μ` single `-I` triplets. -/
theorem exists_skewInvolutory_canonical_svd_with_pairs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewInvolutory A) (μ : ℕ)
    (hμ : μ ≤ min
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin A) Complex.I))
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin A) (-Complex.I)))) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    let V₁ := LinearMap.ker (toEuclideanLin (A * Aᴴ - 1))
    let dPos := Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) Complex.I)
    let dNeg := Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) (-Complex.I))
    ∃ (δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      involPosSignCount ε₁ ε₂ = dPos - μ ∧ involNegSignCount ε₁ ε₂ = dNeg - μ ∧
      (U : Matrix (Fin n) (Fin n) ℂ) =
        (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyHCongruent A (skewInvolTSigma ν μ δ η h s ε₁ ε₂) ∧
      IsSkewInvolutoryBlockTriplets h s ε₁ ε₂ U V A ∧
      A = skewInvolZ ν μ δ η h V s * skewInvolT ν μ δ η h ε₁ ε₂ * (skewInvolZ ν μ δ η h V s)⁻¹ ∧
      A.charpoly = (X + C Complex.I) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - C Complex.I) ^ (ν + μ + involPosSignCount ε₁ ε₂) ∧
      IsConj A (diagonal fun i : Fin n ↦
        if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then -Complex.I else Complex.I) := by
  intro ν V₁ dPos dNeg
  let C := (-Complex.I) • A
  have hC : IsInvolutory C := hA.neg_I_smul
  have hAC : A = Complex.I • C := by
    dsimp [C]; rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hCC : C * Cᴴ = A * Aᴴ := by
    dsimp [C]
    rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hdPos_eq :
      Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (C * Cᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin C) 1) = dPos := by
    rw [hCC, eigenspace_neg_I_smul_one]
  have hdNeg_eq :
      Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (C * Cᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin C) (-1)) = dNeg := by
    rw [hCC, eigenspace_neg_I_smul_neg_one]
  have hμC : μ ≤ min
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (C * Cᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin C) 1))
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (C * Cᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin C) (-1))) := by
    rwa [hdPos_eq, hdNeg_eq]
  have hν_eq :
      (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin C).singularValues i).card = ν := by
    dsimp [C, ν]; rw [singularValues_neg_I_smul]
  have hres := exists_involutory_canonical_svd_with_pairs hC μ hμC
  dsimp only at hres
  rw [hν_eq, hdPos_eq, hdNeg_eq] at hres
  obtain ⟨δ, η, h, s, ε₁, ε₂, UC, VC, hpar, hs_anti, hs_gt, hε₁, hε₂,
      hposC, hnegC, hUC_VC, hC_svd, _, _⟩ := hres
  let DU := skewPhaseUnitaryU ν μ δ η h; let DV := skewPhaseUnitaryV ν μ δ η h
  let U : unitaryGroup (Fin n) ℂ := UC * DU; let V : unitaryGroup (Fin n) ℂ := VC * DV
  have hDU_eq : (DU : Matrix (Fin n) (Fin n) ℂ) =
      Complex.I • (DV : Matrix (Fin n) (Fin n) ℂ) := coe_skewPhaseUnitaryU_eq_I_smul ν μ δ η h
  have hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂ := by
    change (UC : Matrix (Fin n) (Fin n) ℂ) * (DU : Matrix (Fin n) (Fin n) ℂ) =
      (VC : Matrix (Fin n) (Fin n) ℂ) * (DV : Matrix (Fin n) (Fin n) ℂ) *
        skewInvolT ν μ δ η h ε₁ ε₂
    rw [skewInvolT_eq_conj_I_smul_involT ν μ δ η h ε₁ ε₂]
    have hVC1 : (VC : Matrix (Fin n) (Fin n) ℂ) *
        ((DV : Matrix (Fin n) (Fin n) ℂ) * (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
        (VC : Matrix (Fin n) (Fin n) ℂ) := by rw [unitary_mul_conj DV, Matrix.mul_one]
    calc (UC : Matrix (Fin n) (Fin n) ℂ) * (DU : Matrix (Fin n) (Fin n) ℂ)
        = (VC : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ *
            (Complex.I • (DV : Matrix (Fin n) (Fin n) ℂ)) := by rw [hUC_VC, hDU_eq]
      _ = (VC : Matrix (Fin n) (Fin n) ℂ) * (DV : Matrix (Fin n) (Fin n) ℂ) *
            ((DV : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Complex.I • involT ν μ δ η h ε₁ ε₂) *
              (DV : Matrix (Fin n) (Fin n) ℂ)) := by
          conv_lhs => rw [← hVC1]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hA_svd : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hcomm : (DV : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s =
        involSigma ν μ δ η h s * (DV : Matrix (Fin n) (Fin n) ℂ) := by
      rw [involSigma_def]
      change diagonal _ * diagonal _ = diagonal _ * diagonal _
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
    change A = ((UC : Matrix (Fin n) (Fin n) ℂ) * (DU : Matrix (Fin n) (Fin n) ℂ)) *
      involSigma ν μ δ η h s *
      ((VC : Matrix (Fin n) (Fin n) ℂ) * (DV : Matrix (Fin n) (Fin n) ℂ))ᴴ
    calc A = Complex.I • ((UC : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
            ((DV : Matrix (Fin n) (Fin n) ℂ) * (DV : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            (VC : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
          rw [hAC, hC_svd, unitary_mul_conj DV, Matrix.mul_one]
      _ = Complex.I • ((UC : Matrix (Fin n) (Fin n) ℂ) *
            (involSigma ν μ δ η h s * (DV : Matrix (Fin n) (Fin n) ℂ)) *
            ((DV : Matrix (Fin n) (Fin n) ℂ)ᴴ * (VC : Matrix (Fin n) (Fin n) ℂ)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = ((UC : Matrix (Fin n) (Fin n) ℂ) * (DU : Matrix (Fin n) (Fin n) ℂ)) *
            involSigma ν μ δ η h s *
            ((VC : Matrix (Fin n) (Fin n) ℂ) * (DV : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
          rw [← hcomm, conjTranspose_mul, hDU_eq]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_trans zero_lt_one (hs_gt j)
  obtain ⟨hTS, hHC, _, _, hZ_eq, _, hch2, hdiag⟩ :=
    skewInvolCanonicalSVD_cor h hs_pos hε₁ hε₂ hUV hA_svd
  have htrip := skewInvolCanonicalSVD_triplets h (fun j ↦ (hs_pos j).le) hε₁ hε₂ hUV hA_svd
  exact ⟨δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂,
    hposC, hnegC, hUV, hA_svd, hTS, hHC, htrip, hZ_eq, hch2, hdiag⟩

/-- **Canonical SVD and eigendecomposition of a skew-involutory matrix**: every skew-involutory
`n × n` complex matrix `A` admits a canonical SVD `A = U * involSigma ν μ δ η h s * Vᴴ` with
`U = V * skewInvolT ν μ δ η h ε₁ ε₂`, `A = V * skewInvolTSigma ν μ δ η h s ε₁ ε₂ * Vᴴ`, paired
and single full singular triplets across all six blocks, similarity
`A = skewInvolZ ... * skewInvolT ... * (skewInvolZ ...)⁻¹`, and diagonalization to
`diag(-I • I_{ν + μ + η₂}, I • I_{ν + μ + η₁})`. -/
theorem exists_skewInvolutory_canonical_svd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewInvolutory A) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (μ δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) =
        (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolT ν μ δ η h ε₁ ε₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyHCongruent A (skewInvolTSigma ν μ δ η h s ε₁ ε₂) ∧
      IsSkewInvolutoryBlockTriplets h s ε₁ ε₂ U V A ∧
      A = skewInvolZ ν μ δ η h V s * skewInvolT ν μ δ η h ε₁ ε₂ * (skewInvolZ ν μ δ η h V s)⁻¹ ∧
      A.charpoly = (X + C Complex.I) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - C Complex.I) ^ (ν + μ + involPosSignCount ε₁ ε₂) ∧
      IsConj A (diagonal fun i : Fin n ↦
        if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then -Complex.I else Complex.I) := by
  obtain ⟨δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂, _, _,
      hUV, hA_svd, hTS, hHC, htrip, hZ_eq, hch2, hdiag⟩ :=
    exists_skewInvolutory_canonical_svd_with_pairs hA 0 (Nat.zero_le _)
  exact ⟨0, δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂,
    hUV, hA_svd, hTS, hHC, htrip, hZ_eq, hch2, hdiag⟩

/-- Unitary similarity to `skewInvolTSigma` and diagonalization to
`diag(-I • I_{ν + μ + η₂}, I • I_{ν + μ + η₁})` for any skew-involutory matrix `A`. -/
theorem IsSkewInvolutory.exists_unitarilySimilar_skewInvolTSigma_and_isConj_diag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsSkewInvolutory A) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (μ δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) * skewInvolTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyHCongruent A (skewInvolTSigma ν μ δ η h s ε₁ ε₂) ∧
      IsSkewInvolutory (skewInvolTSigma ν μ δ η h s ε₁ ε₂) ∧
      A = skewInvolZ ν μ δ η h V s * skewInvolT ν μ δ η h ε₁ ε₂ * (skewInvolZ ν μ δ η h V s)⁻¹ ∧
      IsUnit (skewInvolZ ν μ δ η h V s) ∧
      A.charpoly = (X + C Complex.I) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - C Complex.I) ^ (ν + μ + involPosSignCount ε₁ ε₂) ∧
      IsConj A (diagonal fun i : Fin n ↦
        if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then -Complex.I else Complex.I) := by
  obtain ⟨μ, δ, η, h, s, ε₁, ε₂, _, V, hpar, hs_anti, hs_gt, hε₁, hε₂,
      _, _, hTS, hHC, _, hZ_eq, hch2, hdiag⟩ := exists_skewInvolutory_canonical_svd hA
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_trans zero_lt_one (hs_gt j)
  exact ⟨μ, δ, η, h, s, ε₁, ε₂, V, hpar, hs_anti, hs_gt, hε₁, hε₂, hTS, hHC,
    skewInvolTSigma_isSkewInvolutory _ μ δ η h (fun j ↦ (hs_pos j).ne') hε₁ hε₂,
    hZ_eq, isUnit_skewInvolZ _ μ δ η h V hs_pos, hch2, hdiag⟩

end CanonicalSVDAndEigendecomposition

/-! ### 4. Explicit `6 × 6` Non-Normal Skew-Involutory Example -/

section Witness6x6

/-- Explicit `6 × 6` non-normal skew-involutory matrix
`skewInvolTSigma 1 1 1 1 rfl ![2] ![1] ![-1]` with `ν = 1`, `μ = 1`, `δ = 1`, `η = 1`, `s = ![2]`,
`ε₁ = ![1]`, and `ε₂ = ![-1]`. -/
noncomputable def skewWitnessA6 : Matrix (Fin 6) (Fin 6) ℂ :=
  skewInvolTSigma 1 1 1 1 rfl (![(2 : ℝ)] : Fin 1 → ℝ) (![(1 : ℝ)] : Fin 1 → ℝ)
    (![(-1 : ℝ)] : Fin 1 → ℝ)

/-- Definitional expansion of `skewWitnessA6`. -/
theorem skewWitnessA6_def : skewWitnessA6 =
    skewInvolTSigma 1 1 1 1 rfl (![(2 : ℝ)] : Fin 1 → ℝ) (![(1 : ℝ)] : Fin 1 → ℝ)
      (![(-1 : ℝ)] : Fin 1 → ℝ) := by rfl

/-- `skewWitnessA6` is a `6 × 6` non-normal skew-involutory matrix realizing `ν = 1`, `μ = 1`,
`δ = 1`, `η = 1`, `η₁ = 1`, `η₂ = 1`, and simultaneously satisfying every assertion of the
canonical SVD and eigendecomposition. -/
theorem skewWitnessA6_isSkewInvolutory_nonnormal_and_canonical_svd :
    let s : Fin 1 → ℝ := ![(2 : ℝ)]; let ε₁ : Fin 1 → ℝ := ![(1 : ℝ)]
    let ε₂ : Fin 1 → ℝ := ![(-1 : ℝ)]
    let U : unitaryGroup (Fin 6) ℂ :=
      ⟨skewInvolT 1 1 1 1 rfl ε₁ ε₂, skewInvolT_mem_unitaryGroup 1 1 1 1 rfl
        (fun i ↦ by fin_cases i; exact Or.inl rfl) (fun i ↦ by fin_cases i; exact Or.inr rfl)⟩
    let V : unitaryGroup (Fin 6) ℂ := 1
    IsSkewInvolutory skewWitnessA6 ∧
    skewWitnessA6ᴴ * skewWitnessA6 ≠ skewWitnessA6 * skewWitnessA6ᴴ ∧
    (Finset.univ.filter fun i : Fin 6 ↦
      1 < (toEuclideanLin skewWitnessA6).singularValues i).card = 1 ∧
    involPosSignCount ε₁ ε₂ = 1 ∧ involNegSignCount ε₁ ε₂ = 1 ∧
    (U : Matrix (Fin 6) (Fin 6) ℂ) =
      (V : Matrix (Fin 6) (Fin 6) ℂ) * skewInvolT 1 1 1 1 rfl ε₁ ε₂ ∧
    skewWitnessA6 = (U : Matrix (Fin 6) (Fin 6) ℂ) * involSigma 1 1 1 1 rfl s *
      (V : Matrix (Fin 6) (Fin 6) ℂ)ᴴ ∧
    skewWitnessA6 = (V : Matrix (Fin 6) (Fin 6) ℂ) * skewInvolTSigma 1 1 1 1 rfl s ε₁ ε₂ *
      (V : Matrix (Fin 6) (Fin 6) ℂ)ᴴ ∧
    IsSkewInvolutoryBlockTriplets (μ := 1) rfl s ε₁ ε₂ U V skewWitnessA6 ∧
    skewWitnessA6 = skewInvolZ 1 1 1 1 rfl V s * skewInvolT 1 1 1 1 rfl ε₁ ε₂ *
      (skewInvolZ 1 1 1 1 rfl V s)⁻¹ ∧
    skewWitnessA6.charpoly = (X + C Complex.I) ^ 3 * (X - C Complex.I) ^ 3 ∧
    IsConj skewWitnessA6
      (diagonal fun i : Fin 6 ↦ if (i : ℕ) < 3 then -Complex.I else Complex.I) := by
  dsimp only
  let s : Fin 1 → ℝ := ![(2 : ℝ)]; let ε₁ : Fin 1 → ℝ := ![(1 : ℝ)]
  let ε₂ : Fin 1 → ℝ := ![(-1 : ℝ)]
  have hs_pos : ∀ j : Fin 1, 0 < s j := fun j ↦ by fin_cases j; norm_num [s]
  have hε₁ : ∀ i : Fin 1, ε₁ i = 1 ∨ ε₁ i = -1 := fun i ↦ by fin_cases i; exact Or.inl rfl
  have hε₂ : ∀ i : Fin 1, ε₂ i = 1 ∨ ε₂ i = -1 := fun i ↦ by fin_cases i; exact Or.inr rfl
  let U : unitaryGroup (Fin 6) ℂ :=
    ⟨skewInvolT 1 1 1 1 rfl ε₁ ε₂, skewInvolT_mem_unitaryGroup 1 1 1 1 rfl hε₁ hε₂⟩
  let V : unitaryGroup (Fin 6) ℂ := 1
  have hUV : (U : Matrix (Fin 6) (Fin 6) ℂ) =
      (V : Matrix (Fin 6) (Fin 6) ℂ) * skewInvolT 1 1 1 1 rfl ε₁ ε₂ := by simp [U, V]
  have hA_svd : skewWitnessA6 = (U : Matrix (Fin 6) (Fin 6) ℂ) * involSigma 1 1 1 1 rfl s *
      (V : Matrix (Fin 6) (Fin 6) ℂ)ᴴ := by
    rw [skewWitnessA6_def, skewInvolTSigma_def]; simp [U, V, s, ε₁, ε₂]
  obtain ⟨hTS, _, _, hA_skew, hZ_eq, _, hch2, hdiag⟩ :=
    skewInvolCanonicalSVD_cor (μ := 1) rfl hs_pos hε₁ hε₂ hUV hA_svd
  have htrip := skewInvolCanonicalSVD_triplets (μ := 1) rfl (fun j ↦ (hs_pos j).le)
    hε₁ hε₂ hUV hA_svd
  have hw6 := witnessA6_isInvolutory_nonnormal_and_canonical_svd
  have hpos1 : involPosSignCount ε₁ ε₂ = 1 := hw6.2.2.2.1
  have hneg1 : involNegSignCount ε₁ ε₂ = 1 := hw6.2.2.2.2.1
  let e := involBlockEquiv 1 1 1 1 rfl
  have he0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr (by ext; simp [e])
  have he1 : e.symm 1 = Sum.inr (Sum.inl 0) := e.symm_apply_eq.mpr (by ext; simp [e])
  have he2 : e.symm 2 = Sum.inr (Sum.inr (Sum.inl 0)) := e.symm_apply_eq.mpr (by ext; simp [e])
  have he3 : e.symm 3 = Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))) :=
    e.symm_apply_eq.mpr (by ext; simp [e])
  have he4 : e.symm 4 = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) :=
    e.symm_apply_eq.mpr (by ext; simp [e])
  have he5 : e.symm 5 = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))) :=
    e.symm_apply_eq.mpr (by ext; simp [e])
  have hnonnormal : skewWitnessA6ᴴ * skewWitnessA6 ≠ skewWitnessA6 * skewWitnessA6ᴴ := by
    intro h
    have hA_entry : ∀ j : Fin 6, skewWitnessA6 j 0 = if j = 3 then (-2 : ℂ) else 0 := fun j ↦ by
      fin_cases j <;>
        simp [skewWitnessA6_def, skewInvolTSigma_apply, e, he0, he1, he2, he3, he4, he5,
          involSwapPerm_1, involSwapPerm_2, involSwapPerm_3, involSwapPerm_4,
          involSwapPerm_5, involSwapPerm_6, involSigmaVec_1]
    have hA_row0 : ∀ j : Fin 6,
        skewWitnessA6 0 j = if j = 3 then ((2 : ℝ)⁻¹ : ℂ) else 0 := fun j ↦ by
      fin_cases j <;>
        simp [skewWitnessA6_def, skewInvolTSigma_apply, e, he0, he1, he2, he3, he4, he5,
          involSwapPerm_1, involSigmaVec_4]
    have hL : (skewWitnessA6ᴴ * skewWitnessA6) 0 0 = 4 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 3]
      · simp [conjTranspose_apply, hA_entry]; norm_num
      · intro j _ hj; simp [conjTranspose_apply, hA_entry, hj]
      · simp
    have hR : (skewWitnessA6 * skewWitnessA6ᴴ) 0 0 = ((4 : ℝ)⁻¹ : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 3]
      · simp [conjTranspose_apply, hA_row0]; norm_num
      · intro j _ hj; simp [conjTranspose_apply, hA_row0, hj]
      · simp
    have h00' := congr_fun₂ h 0 0; rw [hL, hR] at h00'; norm_num at h00'
  have hsv_eq : ∀ i : Fin 6, (toEuclideanLin skewWitnessA6).singularValues i =
      (toEuclideanLin witnessA6).singularValues i := fun i ↦ by
    let Uinv : unitaryGroup (Fin 6) ℂ :=
      ⟨involT 1 1 1 1 rfl ε₁ ε₂, involT_mem_unitaryGroup 1 1 1 1 rfl hε₁ hε₂⟩
    have h1 : skewWitnessA6 = (U : Matrix (Fin 6) (Fin 6) ℂ) * involSigma 1 1 1 1 rfl s := by
      rw [skewWitnessA6_def, skewInvolTSigma_def]
    have h2 : witnessA6 = (Uinv : Matrix (Fin 6) (Fin 6) ℂ) * involSigma 1 1 1 1 rfl s := by
      rw [witnessA6_def, involTSigma_def]
    rw [h1, h2, singularValues_unitary_mul, singularValues_unitary_mul]
  have hν_eq : (Finset.univ.filter fun i : Fin 6 ↦
      1 < (toEuclideanLin skewWitnessA6).singularValues i).card = 1 := by
    simp_rw [hsv_eq]; exact hw6.2.2.1
  rw [hpos1, hneg1] at hch2; rw [hneg1] at hdiag
  exact ⟨hA_skew, hnonnormal, hν_eq, hpos1, hneg1, hUV, hA_svd, hTS, htrip, hZ_eq, hch2, hdiag⟩

end Witness6x6

end Papers.arxiv_1905_11106
