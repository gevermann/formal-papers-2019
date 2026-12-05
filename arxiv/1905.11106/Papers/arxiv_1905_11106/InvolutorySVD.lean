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

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1905_11106.InvolutorySVDMod

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Data.Fin.Rev
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Involutory Matrices: Canonical SVD Theorem and Eigendecomposition

Section 2 (lines 308–475) of Heike Faßbender and Martin Halwaß, *"On the singular value
decomposition of (skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106`), under
standard Lean axioms.

## Main declarations

- **Ordered-SVD column modification** (re-exported from `InvolutorySVDMod`):
  `involutory_ordered_svd_simple_block_step`, `involutory_ordered_svd_multiplicity_block_step`,
  plus `exists_involutory_canonical_svd_from_ordered_svd_with_pairs`,
  `exists_involutory_canonical_svd_from_ordered_svd`.
- **Canonical SVD (Theorem 3)**: `IsInvolutory.singularOneSubspace_eq`,
  `IsInvolutory.singularOneSubspace_restrict_properties`,
  `exists_involutory_canonical_svd_with_pairs`, `exists_involutory_canonical_svd`.
- **Canonical SVD identities and eigendecomposition (Corollary 4)**:
  `involCanonicalSVD_triplets`, `involCanonicalSVD_eq_TSigma`, `involCanonicalSVD_eq_Z_T_Z_inv`,
  `involCanonicalSVD_charpoly`, `involCanonicalSVD_isConj_diag`, `involCanonicalSVD_cor1`,
  `IsInvolutory.exists_unitarilySimilar_involTSigma_and_isConj_diag`.
- **Non-vacuity witness**: `witnessA6`, `witnessA6_def`,
  `witnessA6_isInvolutory_nonnormal_and_canonical_svd` (`6 × 6` non-normal involutory matrix with
  `ν = 1, μ = 1, η₁ = 1, η₂ = 1`).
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

private lemma unitaryOfOrthonormal_mem {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) :
    Matrix.of (fun i j : Fin n ↦ (v j).ofLp i) ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext j k
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp hv j k]
  simp [conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]

private def unitaryOfOrthonormal {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j ↦ (v j).ofLp i, unitaryOfOrthonormal_mem v hv⟩

private lemma unitaryOfOrthonormal_col {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) (j : Fin n) :
    (unitaryOfOrthonormal v hv : Matrix (Fin n) (Fin n) ℂ).col j = (v j).ofLp := rfl

private lemma orthonormal_cols_of_unitary {n m : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    Orthonormal ℂ (fun j : Fin m ↦ WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℂ).col (f j))) := by
  rw [orthonormal_iff_ite]; intro i j
  simp only [← hf.eq_iff, ← Matrix.one_apply (α := ℂ), ← unitary_conj_mul U, Matrix.mul_apply,
    PiLp.inner_apply, conjTranspose_apply, col_apply, RCLike.inner_apply, RCLike.star_def,
    mul_comm]

private lemma eq_mul_diagonal_mul_conjTranspose_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U V : unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ↔
      ∀ j : Fin n, A *ᵥ (V : Matrix (Fin n) (Fin n) ℂ).col j =
        d j • (U : Matrix (Fin n) (Fin n) ℂ).col j := by
  have hVmul :
      A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ↔
        A * (V : Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, Matrix.mul_assoc, Matrix.mul_assoc, unitary_conj_mul V, Matrix.mul_one]
    · rw [← Matrix.mul_one A, ← unitary_mul_conj V, ← Matrix.mul_assoc, h]
  rw [hVmul]
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · ext i; have hij := congr_fun₂ h i j
    rw [Matrix.mul_apply, mul_diagonal] at hij
    simpa [mulVec, dotProduct, col_apply, mul_comm] using hij
  · ext i j; have hij := congr_fun (h j) i
    rw [Matrix.mul_apply, mul_diagonal]
    simpa [mulVec, dotProduct, col_apply, mul_comm] using hij

private lemma involT_apply (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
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

private lemma involPosSignCount_eq {δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involPosSignCount ε₁ ε₂ =
      (Finset.univ.filter fun i ↦ ε₁ i = 1).card +
        (Finset.univ.filter fun i ↦ ε₂ i = 1).card := rfl

private lemma inner_hermitian_eigenvector_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) {x y : EuclideanSpace ℂ (Fin n)}
    (hx : H *ᵥ x.ofLp = μ₁ • x.ofLp) (hy : H *ᵥ y.ofLp = μ₂ • y.ofLp) :
    ⟪x, y⟫_ℂ = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hx' : toEuclideanLin H x = μ₁ • x := congrArg (WithLp.toLp 2) hx
    have hy' : toEuclideanLin H y = μ₂ • y := congrArg (WithLp.toLp 2) hy
    have hadj (u v : EuclideanSpace ℂ (Fin n)) :
        ⟪toEuclideanLin H u, v⟫_ℂ = ⟪u, toEuclideanLin H v⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
    have hL : ⟪toEuclideanLin H x, y⟫_ℂ = star μ₁ * ⟪x, y⟫_ℂ := by
      rw [hx', inner_smul_left, starRingEnd_apply]
    have hR : ⟪toEuclideanLin H x, y⟫_ℂ = μ₂ * ⟪x, y⟫_ℂ := by rw [hadj, hy', inner_smul_right]
    have hμ₁_real : star μ₁ = μ₁ := by
      have hself := hadj x x
      rw [hx', inner_smul_left, inner_smul_right, starRingEnd_apply] at hself
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hx0) hself
    rw [hμ₁_real] at hL
    have hdiff : (μ₁ - μ₂) * ⟪x, y⟫_ℂ = 0 := by rw [sub_mul, ← hL, ← hR, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private lemma filter_antitone_mem_iff {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ (i : ℕ) < S.card := by
  refine ⟨fun hi ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge; rw [not_lt] at hge
    have hcard := Finset.card_le_card (fun j hj ↦ hdown j i (Finset.mem_Iic.mp hj) hi)
    have hic := Fin.card_Iic i; omega
  · by_contra hni
    have hcard := Finset.card_le_card (s := S) (t := Finset.Iio i) fun j hj ↦
      Finset.mem_Iio.mpr <| by by_contra hge; exact hni (hdown i j (not_lt.mp hge) hj)
    rw [Fin.card_Iio] at hcard; omega

private lemma mem_ker_toEuclideanLin_sub_one_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ LinearMap.ker (toEuclideanLin (M - 1)) ↔ M *ᵥ x.ofLp = x.ofLp := by
  rw [LinearMap.mem_ker, toLpLin_apply, sub_mulVec, one_mulVec]
  exact ⟨fun hx ↦ sub_eq_zero.mp (congrArg WithLp.ofLp hx),
    fun hx ↦ congrArg (WithLp.toLp 2) (sub_eq_zero.mpr hx)⟩

end Helpers

/-! ### 2. The `σ = 1` Singular Subspace and Canonical SVD (Theorem 3) -/

section CanonicalSVD

private lemma isHermitian_mul_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A * Aᴴ).IsHermitian := by rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

private lemma isHermitian_conjTranspose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * A).IsHermitian := by rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

/-- For an involutory matrix `A`, the `σ = 1` singular subspace `ker (toEuclideanLin (A * Aᴴ - 1))`
coincides with `ker (toEuclideanLin (Aᴴ * A - 1))`. -/
theorem IsInvolutory.singularOneSubspace_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) :
    LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) =
      LinearMap.ker (toEuclideanLin (Aᴴ * A - 1)) := by
  have hsub : ∀ {B : Matrix (Fin n) (Fin n) ℂ}, IsInvolutory B →
      LinearMap.ker (toEuclideanLin (B * Bᴴ - 1)) ≤
        LinearMap.ker (toEuclideanLin (Bᴴ * B - 1)) := by
    intro B hB x hx
    rw [mem_ker_toEuclideanLin_sub_one_iff] at hx ⊢
    have hBeq : Bᴴ *ᵥ x.ofLp = B *ᵥ x.ofLp := by
      have h1 := congrArg (B *ᵥ ·) hx
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hB.mul_self, Matrix.one_mul] using h1
    calc (Bᴴ * B) *ᵥ x.ofLp = Bᴴ *ᵥ (B *ᵥ x.ofLp) := (mulVec_mulVec _ _ _).symm
      _ = Bᴴ *ᵥ (Bᴴ *ᵥ x.ofLp) := by rw [hBeq]
      _ = (Bᴴ * Bᴴ) *ᵥ x.ofLp := mulVec_mulVec _ _ _
      _ = x.ofLp := by rw [hB.conjTranspose.mul_self, one_mulVec]
  exact le_antisymm (hsub hA)
    (by simpa only [conjTranspose_conjTranspose] using hsub hA.conjTranspose)

/-- On the `σ = 1` singular subspace `V₁ := ker (toEuclideanLin (A * Aᴴ - 1))` of an involutory
matrix `A`, `A` preserves `V₁`, agrees with `Aᴴ`, restricts to a self-adjoint unitary involution
`T₁ : V₁ →ₗ[ℂ] V₁`, and decomposes `V₁` orthogonally into the `+1` and `-1` eigenspaces. -/
theorem IsInvolutory.singularOneSubspace_restrict_properties {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) :
    let V₁ := LinearMap.ker (toEuclideanLin (A * Aᴴ - 1))
    (∀ x ∈ V₁, toEuclideanLin A x ∈ V₁ ∧ toEuclideanLin Aᴴ x = toEuclideanLin A x) ∧
    (∃ (hinv : ∀ x ∈ V₁, toEuclideanLin A x ∈ V₁),
      let T₁ : ↥V₁ →ₗ[ℂ] ↥V₁ := (toEuclideanLin A).restrict hinv
      (∀ x y : ↥V₁, ⟪T₁ x, y⟫_ℂ = ⟪x, T₁ y⟫_ℂ) ∧ T₁ ∘ₗ T₁ = LinearMap.id ∧
      (∀ x y : ↥V₁, ⟪T₁ x, T₁ y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      Module.finrank ℂ ↥(Module.End.eigenspace T₁ 1) =
        Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) 1) ∧
      Module.finrank ℂ ↥(Module.End.eigenspace T₁ (-1)) =
        Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) (-1)) ∧
      Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) 1) +
        Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) (-1)) =
        Module.finrank ℂ ↥V₁) := by
  intro V₁
  have hinv_and_adj : ∀ x ∈ V₁,
      toEuclideanLin A x ∈ V₁ ∧ toEuclideanLin Aᴴ x = toEuclideanLin A x := by
    intro x hx
    have hx' : (A * Aᴴ) *ᵥ x.ofLp = x.ofLp := (mem_ker_toEuclideanLin_sub_one_iff _ x).mp hx
    have hBeq : Aᴴ *ᵥ x.ofLp = A *ᵥ x.ofLp := by
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hA.mul_self, Matrix.one_mul] using
        congrArg (A *ᵥ ·) hx'
    have hx_left : (Aᴴ * A) *ᵥ x.ofLp = x.ofLp := by
      rw [← mem_ker_toEuclideanLin_sub_one_iff (Aᴴ * A) x, ← hA.singularOneSubspace_eq]; exact hx
    refine ⟨(mem_ker_toEuclideanLin_sub_one_iff (A * Aᴴ) _).mpr ?_, congrArg (WithLp.toLp 2) hBeq⟩
    calc (A * Aᴴ) *ᵥ (toEuclideanLin A x).ofLp
        = A *ᵥ ((Aᴴ * A) *ᵥ x.ofLp) := by
          simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec, Matrix.mul_assoc]
      _ = (toEuclideanLin A x).ofLp := by rw [hx_left]; rfl
  have hinv : ∀ x ∈ V₁, toEuclideanLin A x ∈ V₁ := fun x hx ↦ (hinv_and_adj x hx).1
  refine ⟨hinv_and_adj, hinv, ?_⟩
  let T₁ : ↥V₁ →ₗ[ℂ] ↥V₁ := (toEuclideanLin A).restrict hinv
  have hTsymm : ∀ x y : ↥V₁, ⟪T₁ x, y⟫_ℂ = ⟪x, T₁ y⟫_ℂ := fun x y ↦ by
    change ⟪toEuclideanLin A (x : EuclideanSpace ℂ (Fin n)), (y : EuclideanSpace ℂ (Fin n))⟫_ℂ =
      ⟪(x : EuclideanSpace ℂ (Fin n)), toEuclideanLin A (y : EuclideanSpace ℂ (Fin n))⟫_ℂ
    rw [← (hinv_and_adj y.1 y.2).2, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint]
  have hTinv : T₁ ∘ₗ T₁ = LinearMap.id := by
    ext x i
    change (A *ᵥ (A *ᵥ (x : EuclideanSpace ℂ (Fin n)).ofLp)) i =
      (x : EuclideanSpace ℂ (Fin n)).ofLp i
    rw [mulVec_mulVec, hA.mul_self, one_mulVec]
  have hTunit : ∀ x y : ↥V₁, ⟪T₁ x, T₁ y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
    rw [hTsymm x (T₁ y), show T₁ (T₁ y) = y from LinearMap.congr_fun hTinv y]
  have heig_iso (μ : ℂ) :
      Module.End.eigenspace T₁ μ ≃ₗ[ℂ]
        (V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) μ :
          Submodule ℂ (EuclideanSpace ℂ (Fin n))) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, by
        rw [Module.End.mem_eigenspace_iff] at hx
        exact Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hx)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨v, hv₁, hvμ⟩ ↦ ⟨⟨v, hv₁⟩, by
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hvμ
        exact Module.End.mem_eigenspace_iff.mpr (Subtype.ext hvμ)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsup : Module.End.eigenspace T₁ 1 ⊔ Module.End.eigenspace T₁ (-1) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hTT : T₁ (T₁ x) = x := LinearMap.congr_fun hTinv x
    have hx1 : (2 : ℂ)⁻¹ • (x + T₁ x) ∈ Module.End.eigenspace T₁ 1 := by
      rw [Module.End.mem_eigenspace_iff, map_smul, map_add, one_smul, hTT, add_comm]
    have hx2 : (2 : ℂ)⁻¹ • (x - T₁ x) ∈ Module.End.eigenspace T₁ (-1) := by
      rw [Module.End.mem_eigenspace_iff, map_smul, map_sub, neg_one_smul, hTT,
        ← neg_sub (T₁ x) x, smul_neg]
      exact (neg_neg _).symm
    have hsum : (2 : ℂ)⁻¹ • (x + T₁ x) + (2 : ℂ)⁻¹ • (x - T₁ x) = x := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]; norm_num
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hx1) (Submodule.mem_sup_right hx2)
  have hdisj : Module.End.eigenspace T₁ 1 ⊓ Module.End.eigenspace T₁ (-1) = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, one_smul] at hx1
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, neg_one_smul] at hx2
    have hzero : (2 : ℂ) • x = 0 := by
      rw [two_smul, show x + x = x + (-x) from congrArg (x + ·) (hx1.symm.trans hx2),
        add_neg_cancel]
    exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Module.End.eigenspace T₁ 1) (Module.End.eigenspace T₁ (-1))
  rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, (heig_iso 1).finrank_eq,
    (heig_iso (-1)).finrank_eq] at hdim
  exact ⟨hTsymm, hTinv, hTunit, (heig_iso 1).finrank_eq, (heig_iso (-1)).finrank_eq, hdim.symm⟩

/-- Six-block paired and single full singular triplet property for `(U, V, s, ε₁, ε₂)` of an
involutory matrix `A` (Theorem 3). -/
def IsInvolutoryBlockTriplets {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (U V : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  let e := involBlockEquiv ν μ δ η h
  let Umat : Matrix (Fin n) (Fin n) ℂ := U; let Vmat : Matrix (Fin n) (Fin n) ℂ := V
  (∀ j : Fin ν,
    IsFullSingularTriplet A (Umat.col (e (Sum.inl j))) (Vmat.col (e (Sum.inl j))) (s j) ∧
    IsFullSingularTriplet A (Vmat.col (e (Sum.inl j))) (Umat.col (e (Sum.inl j))) ((s j)⁻¹) ∧
    Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = Vmat.col (e (Sum.inl j)) ∧
    Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = Umat.col (e (Sum.inl j))) ∧
  (∀ j : Fin μ,
    IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inl j))))
      (Vmat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
    IsFullSingularTriplet A (Vmat.col (e (Sum.inr (Sum.inl j))))
      (Umat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
    Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
      Vmat.col (e (Sum.inr (Sum.inl j))) ∧
    Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
      Umat.col (e (Sum.inr (Sum.inl j)))) ∧
  (∀ i : Fin δ,
    Vmat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) =
      (ε₁ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) ∧
    IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))
      ((ε₁ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inl i))))) 1) ∧
  (∀ i : Fin η,
    Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
      (ε₂ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) ∧
    IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
      ((ε₂ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))) 1)

/-- Characterization of `IsInvolutoryBlockTriplets`. -/
@[simp] theorem isInvolutoryBlockTriplets_iff {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (U V : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsInvolutoryBlockTriplets h s ε₁ ε₂ U V A ↔
      (let e := involBlockEquiv ν μ δ η h
      let Umat : Matrix (Fin n) (Fin n) ℂ := U; let Vmat : Matrix (Fin n) (Fin n) ℂ := V
      (∀ j : Fin ν,
        IsFullSingularTriplet A (Umat.col (e (Sum.inl j))) (Vmat.col (e (Sum.inl j))) (s j) ∧
        IsFullSingularTriplet A (Vmat.col (e (Sum.inl j))) (Umat.col (e (Sum.inl j))) ((s j)⁻¹) ∧
        Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = Vmat.col (e (Sum.inl j)) ∧
        Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = Umat.col (e (Sum.inl j))) ∧
      (∀ j : Fin μ,
        IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inl j))))
          (Vmat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
        IsFullSingularTriplet A (Vmat.col (e (Sum.inr (Sum.inl j))))
          (Umat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
        Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
          Vmat.col (e (Sum.inr (Sum.inl j))) ∧
        Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
          Umat.col (e (Sum.inr (Sum.inl j)))) ∧
      (∀ i : Fin δ,
        Vmat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) =
          (ε₁ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) ∧
        IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))
          ((ε₁ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inl i))))) 1) ∧
      (∀ i : Fin η,
        Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
          (ε₂ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) ∧
        IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
          ((ε₂ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))) 1)) :=
  Iff.rfl

/-- Definitional expansion of `IsInvolutoryBlockTriplets`. -/
theorem isInvolutoryBlockTriplets_def {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (U V : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsInvolutoryBlockTriplets h s ε₁ ε₂ U V A =
      (let e := involBlockEquiv ν μ δ η h
      let Umat : Matrix (Fin n) (Fin n) ℂ := U; let Vmat : Matrix (Fin n) (Fin n) ℂ := V
      (∀ j : Fin ν,
        IsFullSingularTriplet A (Umat.col (e (Sum.inl j))) (Vmat.col (e (Sum.inl j))) (s j) ∧
        IsFullSingularTriplet A (Vmat.col (e (Sum.inl j))) (Umat.col (e (Sum.inl j))) ((s j)⁻¹) ∧
        Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = Vmat.col (e (Sum.inl j)) ∧
        Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = Umat.col (e (Sum.inl j))) ∧
      (∀ j : Fin μ,
        IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inl j))))
          (Vmat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
        IsFullSingularTriplet A (Vmat.col (e (Sum.inr (Sum.inl j))))
          (Umat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
        Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
          Vmat.col (e (Sum.inr (Sum.inl j))) ∧
        Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
          Umat.col (e (Sum.inr (Sum.inl j)))) ∧
      (∀ i : Fin δ,
        Vmat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) =
          (ε₁ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) ∧
        IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))
          ((ε₁ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inl i))))) 1) ∧
      (∀ i : Fin η,
        Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
          (ε₂ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) ∧
        IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
          ((ε₂ i : ℂ) • Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))) 1)) :=
  propext (isInvolutoryBlockTriplets_iff h s ε₁ ε₂ U V A)

/-- All column-pairing and `IsFullSingularTriplet` properties of Theorem 3 deduced
from any canonical SVD satisfying `U = V * involT ...` and `A = U * involSigma ... * Vᴴ`. -/
theorem involCanonicalSVD_triplets {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 ≤ s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    IsInvolutoryBlockTriplets h s ε₁ ε₂ U V A := by
  dsimp only [IsInvolutoryBlockTriplets]
  let e := involBlockEquiv ν μ δ η h
  let Umat : Matrix (Fin n) (Fin n) ℂ := U; let Vmat : Matrix (Fin n) (Fin n) ℂ := V
  have hTsq : involT ν μ δ η h ε₁ ε₂ * involT ν μ δ η h ε₁ ε₂ = 1 :=
    (involT_isInvolutory ν μ δ η h hε₁ hε₂).mul_self
  have hUV' : Umat = Vmat * involT ν μ δ η h ε₁ ε₂ := hUV
  have hVU : Vmat = Umat * involT ν μ δ η h ε₁ ε₂ := by
    rw [hUV', Matrix.mul_assoc, hTsq, Matrix.mul_one]
  have hT_col (X Y : Matrix (Fin n) (Fin n) ℂ) (hXY : X = Y * involT ν μ δ η h ε₁ ε₂)
      (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
      X.col (e x) = (involSignVec ε₁ ε₂ x : ℂ) • Y.col (e (involSwapPerm ν μ δ η x)) := by
    ext r
    have hmul := congr_fun₂ hXY r (e x)
    simp only [col_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmul, Matrix.mul_apply, ← e.sum_comp]
    rw [Finset.sum_eq_single (involSwapPerm ν μ δ η x)]
    · have hsw : involSwapPerm ν μ δ η (involSwapPerm ν μ δ η x) = x := by
        rcases x with a | (a | (a | (a | (a | a)))) <;> rfl
      have hsg : involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (involSwapPerm ν μ δ η x) =
          involSignVec ε₁ ε₂ x := by
        rcases x with a | (a | (a | (a | (a | a)))) <;> rfl
      have hentry : involT ν μ δ η h ε₁ ε₂ (e (involSwapPerm ν μ δ η x)) (e x) =
          (involSignVec ε₁ ε₂ x : ℂ) := by
        rw [involT_apply]; dsimp only [e]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsw,
          ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), hsg]
      rw [hentry, mul_comm]
    · intro z _ hz
      have hne : involSwapPerm ν μ δ η z ≠ x := by
        intro hzx; apply hz; subst hzx
        rcases z with a | (a | (a | (a | (a | a)))) <;> rfl
      have hentry : involT ν μ δ η h ε₁ ε₂ (e z) (e x) = 0 := by
        rw [involT_apply]; dsimp only [e]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)]
      rw [hentry, mul_zero]
    · simp
  have hσ_nn : ∀ i : Fin n, 0 ≤ involSigmaVec s (e.symm i) := fun i ↦ by
    rcases e.symm i with j | j | j | j | j | j
    · rw [involSigmaVec_1]; exact hs j
    · rw [involSigmaVec_2]; exact zero_le_one
    · rw [involSigmaVec_3]; exact zero_le_one
    · rw [involSigmaVec_4]; exact inv_nonneg.mpr (hs j)
    · rw [involSigmaVec_5]; exact zero_le_one
    · rw [involSigmaVec_6]; exact zero_le_one
  have htrip : ∀ x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η,
      IsFullSingularTriplet A (Umat.col (e x)) (Vmat.col (e x)) (involSigmaVec s x) := fun x ↦ by
    simpa only [involSigma_def, e.symm_apply_apply] using
      IsFullSingularTriplet.of_svd hσ_nn hA (e x)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := htrip (Sum.inl j)
    have h4 := htrip (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    have hU4 := hT_col Umat Vmat hUV' (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    have hV4 := hT_col Vmat Umat hVU (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    rw [involSwapPerm_4, involSignVec_4, Complex.ofReal_one, one_smul] at hU4 hV4
    rw [hU4, hV4] at h4
    exact ⟨h1, h4, hU4, hV4⟩
  · have h2 := htrip (Sum.inr (Sum.inl j))
    have h5 := htrip (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    have hU5 := hT_col Umat Vmat hUV' (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    have hV5 := hT_col Vmat Umat hVU (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    rw [involSwapPerm_5, involSignVec_5, Complex.ofReal_one, one_smul] at hU5 hV5
    rw [hU5, hV5] at h5
    exact ⟨h2, h5, hU5, hV5⟩
  · have h3 := htrip (Sum.inr (Sum.inr (Sum.inl i)))
    have hV3 := hT_col Vmat Umat hVU (Sum.inr (Sum.inr (Sum.inl i)))
    rw [involSwapPerm_3, involSignVec_3] at hV3
    rw [hV3] at h3
    exact ⟨hV3, h3⟩
  · have h6 := htrip (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
    have hV6 := hT_col Vmat Umat hVU (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
    rw [involSwapPerm_6, involSignVec_6] at hV6
    rw [hV6] at h6
    exact ⟨hV6, h6⟩

private lemma build_canonical_svd_from_V1 {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    {U₀ V₀ : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hsvd : A = (U₀ : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    {μ : ℕ}
    (hμ : μ ≤ min
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin A) 1))
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin A) (-1))))
    {ν : ℕ} (hSgt_mem : ∀ i : Fin n, 1 < σ i ↔ (i : ℕ) < ν) (h2ν : 2 * ν ≤ n)
    (hfinrank_V₁ : Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1))) = n - 2 * ν) :
    let V₁ := LinearMap.ker (toEuclideanLin (A * Aᴴ - 1))
    let dPos := Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) 1);
    let dNeg := Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) (-1))
    ∃ (δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ)
      (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧ Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      involPosSignCount ε₁ ε₂ = dPos - μ ∧ involNegSignCount ε₁ ε₂ = dNeg - μ ∧
      (∀ j : Fin ν,
        s j = σ ⟨j, by omega⟩ ∧
        (U : Matrix (Fin n) (Fin n) ℂ).col (involBlockEquiv ν μ δ η h (Sum.inl j)) =
          (U₀ : Matrix (Fin n) (Fin n) ℂ).col ⟨j, by omega⟩ ∧
        (V : Matrix (Fin n) (Fin n) ℂ).col (involBlockEquiv ν μ δ η h (Sum.inl j)) =
          (V₀ : Matrix (Fin n) (Fin n) ℂ).col ⟨j, by omega⟩) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) *
        involSigma ν μ δ η h s * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) *
        involTSigma ν μ δ η h s ε₁ ε₂ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  intro V₁ dPos dNeg
  have hV₁_props := hA.singularOneSubspace_restrict_properties; have hinv_adj := hV₁_props.1
  have hdim_V₁ : dPos + dNeg = Module.finrank ℂ ↥V₁ := by
    rcases hV₁_props.2 with ⟨_, _, _, _, _, _, hdim⟩; exact hdim
  have hd_sum : dPos + dNeg = n - 2 * ν := hdim_V₁.trans hfinrank_V₁
  let Vpos := V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) 1
  let Vneg := V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) (-1)
  let bPos : OrthonormalBasis (Fin dPos) ℂ ↥Vpos := stdOrthonormalBasis ℂ ↥Vpos
  let bNeg : OrthonormalBasis (Fin dNeg) ℂ ↥Vneg := stdOrthonormalBasis ℂ ↥Vneg
  let p : Fin dPos → EuclideanSpace ℂ (Fin n) := fun i ↦ (bPos i : EuclideanSpace ℂ (Fin n))
  let q : Fin dNeg → EuclideanSpace ℂ (Fin n) := fun i ↦ (bNeg i : EuclideanSpace ℂ (Fin n))
  have hp_mem (i : Fin dPos) : p i ∈ V₁ := (bPos i).2.1
  have hq_mem (i : Fin dNeg) : q i ∈ V₁ := (bNeg i).2.1
  have hp_eig (i : Fin dPos) : A *ᵥ (p i).ofLp = (p i).ofLp := by
    simpa [toLpLin_apply] using congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp (bPos i).2.2)
  have hq_eig (i : Fin dNeg) : A *ᵥ (q i).ofLp = -(q i).ofLp := by
    simpa [toLpLin_apply, neg_one_smul] using
      congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp (bNeg i).2.2)
  have hp_adj (i : Fin dPos) : Aᴴ *ᵥ (p i).ofLp = (p i).ofLp := by
    simpa [toLpLin_apply, hp_eig i] using congrArg WithLp.ofLp (hinv_adj (p i) (hp_mem i)).2
  have hq_adj (i : Fin dNeg) : Aᴴ *ᵥ (q i).ofLp = -(q i).ofLp := by
    simpa [toLpLin_apply, hq_eig i] using congrArg WithLp.ofLp (hinv_adj (q i) (hq_mem i)).2
  have hp_ortho : Orthonormal ℂ p := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [p, Submodule.coe_inner] using orthonormal_iff_ite.mp bPos.orthonormal i j
  have hq_ortho : Orthonormal ℂ q := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [q, Submodule.coe_inner] using orthonormal_iff_ite.mp bNeg.orthonormal i j
  have hpq_ortho (i : Fin dPos) (j : Fin dNeg) : ⟪p i, q j⟫_ℂ = 0 := by
    have h1 : ⟪toEuclideanLin A (p i), q j⟫_ℂ = ⟪p i, q j⟫_ℂ := by
      rw [show toEuclideanLin A (p i) = p i from congrArg (WithLp.toLp 2) (hp_eig i)]
    have h2 : ⟪toEuclideanLin A (p i), q j⟫_ℂ = -⟪p i, q j⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
        show toEuclideanLin Aᴴ (q j) = -q j from congrArg (WithLp.toLp 2) (hq_adj j),
        inner_neg_right]
    have hsum : (2 : ℂ) * ⟪p i, q j⟫_ℂ = 0 := by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2)
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  let ιGt : Fin ν → Fin n := fun j ↦ ⟨j, by omega⟩
  have hιGt_inj : Function.Injective ιGt := fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
  let uGt : Fin ν → EuclideanSpace ℂ (Fin n) := fun j ↦
    WithLp.toLp 2 ((U₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j))
  let vGt : Fin ν → EuclideanSpace ℂ (Fin n) := fun j ↦
    WithLp.toLp 2 ((V₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j))
  have huGt_ortho : Orthonormal ℂ uGt := orthonormal_cols_of_unitary U₀ ιGt hιGt_inj
  have hvGt_ortho : Orthonormal ℂ vGt := orthonormal_cols_of_unitary V₀ ιGt hιGt_inj
  have huGt_gram (j : Fin ν) :
      (A * Aᴴ) *ᵥ (uGt j).ofLp = ((σ (ιGt j) ^ 2 : ℝ) : ℂ) • (uGt j).ofLp := by
    have ht := IsFullSingularTriplet.of_svd hσ hsvd (ιGt j)
    calc (A * Aᴴ) *ᵥ (U₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)
        = A *ᵥ (Aᴴ *ᵥ (U₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)) := (mulVec_mulVec _ _ _).symm
      _ = A *ᵥ ((σ (ιGt j) : ℂ) • (V₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)) := by rw [ht.2]
      _ = ((σ (ιGt j) ^ 2 : ℝ) : ℂ) • (U₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j) := by
          rw [Matrix.mulVec_smul, ht.1.2.2.2, smul_smul]; congr 1; push_cast; ring
  have huGt_vGt_ortho (i j : Fin ν) : ⟪uGt i, vGt j⟫_ℂ = 0 := by
    have hts := hA.isFullSingularTriplet_iff.mp (IsFullSingularTriplet.of_svd hσ hsvd (ιGt j))
    have h2 : (A * Aᴴ) *ᵥ (vGt j).ofLp =
        (((σ (ιGt j))⁻¹ ^ 2 : ℝ) : ℂ) • (vGt j).ofLp := by
      calc (A * Aᴴ) *ᵥ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)
          = A *ᵥ (Aᴴ *ᵥ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)) := (mulVec_mulVec _ _ _).symm
        _ = A *ᵥ ((((σ (ιGt j))⁻¹ : ℝ) : ℂ) • (U₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)) := by
            rw [hts.2]
        _ = (((σ (ιGt j))⁻¹ ^ 2 : ℝ) : ℂ) • (V₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j) := by
            rw [Matrix.mulVec_smul, hts.1.2.2.2, smul_smul]; congr 1; push_cast; ring
    refine inner_hermitian_eigenvector_eq_zero (isHermitian_mul_conjTranspose A) ?_
      (huGt_gram i) h2
    intro hsq
    have hsq' : σ (ιGt i) ^ 2 = ((σ (ιGt j))⁻¹) ^ 2 := by exact_mod_cast hsq
    have hgt1 : 1 < σ (ιGt i) := (hSgt_mem (ιGt i)).mpr i.isLt
    have hgt2 : 1 < σ (ιGt j) := (hSgt_mem (ιGt j)).mpr j.isLt
    have hinv_lt : (σ (ιGt j))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt2
    have hinv_nn : 0 ≤ (σ (ιGt j))⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  have huGt_V₁_ortho (j : Fin ν) {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ V₁) :
      ⟪uGt j, x⟫_ℂ = 0 := by
    have hx' : (A * Aᴴ) *ᵥ x.ofLp = (1 : ℂ) • x.ofLp := by
      simpa using (mem_ker_toEuclideanLin_sub_one_iff (A * Aᴴ) x).mp hx
    refine inner_hermitian_eigenvector_eq_zero (isHermitian_mul_conjTranspose A) ?_
      (huGt_gram j) hx'
    intro hsq
    have hsq' : σ (ιGt j) ^ 2 = 1 := by exact_mod_cast hsq
    have hgt : 1 < σ (ιGt j) := (hSgt_mem (ιGt j)).mpr j.isLt
    nlinarith
  have hvGt_V₁_ortho (j : Fin ν) {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ V₁) :
      ⟪vGt j, x⟫_ℂ = 0 := by
    have hx_left : (Aᴴ * A) *ᵥ x.ofLp = (1 : ℂ) • x.ofLp := by
      rw [one_smul, ← mem_ker_toEuclideanLin_sub_one_iff (Aᴴ * A) x, ← hA.singularOneSubspace_eq]
      exact hx
    have ht := IsFullSingularTriplet.of_svd hσ hsvd (ιGt j)
    have hv_gram : (Aᴴ * A) *ᵥ (vGt j).ofLp =
        ((σ (ιGt j) ^ 2 : ℝ) : ℂ) • (vGt j).ofLp := by
      calc (Aᴴ * A) *ᵥ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)
          = Aᴴ *ᵥ (A *ᵥ (V₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)) := (mulVec_mulVec _ _ _).symm
        _ = Aᴴ *ᵥ ((σ (ιGt j) : ℂ) • (U₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j)) := by
            rw [ht.1.2.2.2]
        _ = ((σ (ιGt j) ^ 2 : ℝ) : ℂ) • (V₀ : Matrix (Fin n) (Fin n) ℂ).col (ιGt j) := by
            rw [Matrix.mulVec_smul, ht.2, smul_smul]; congr 1; push_cast; ring
    refine inner_hermitian_eigenvector_eq_zero (isHermitian_conjTranspose_mul A) ?_ hv_gram hx_left
    intro hsq
    have hsq' : σ (ιGt j) ^ 2 = 1 := by exact_mod_cast hsq
    have hgt : 1 < σ (ιGt j) := (hSgt_mem (ιGt j)).mpr j.isLt
    nlinarith
  have hμ_pos : μ ≤ dPos := le_trans hμ (min_le_left _ _)
  have hμ_neg : μ ≤ dNeg := le_trans hμ (min_le_right _ _)
  let rem := (dPos - μ) + (dNeg - μ)
  let η : ℕ := rem / 2
  let δ : ℕ := η + rem % 2
  have hδη_sum : δ + η = rem := by dsimp [δ, η]; omega
  have hdim_sum : ν + μ + δ + (ν + μ + η) = n := by omega
  have hpar_eq : δ = η + n % 2 := by
    have hn_rem : n = 2 * (ν + μ + η) + rem % 2 := by omega
    have hmod : n % 2 = rem % 2 := by omega
    rw [hmod]
  have hpar : (Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2 :=
    ⟨fun hn ↦ by rw [hpar_eq, Nat.even_iff.mp hn, add_zero],
      fun hn ↦ by rw [hpar_eq, Nat.odd_iff.mp hn], hpar_eq⟩
  let r2Inv : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hr2_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hr2_csq : star r2Inv * r2Inv = (2 : ℂ)⁻¹ := by
    have h1 : star r2Inv * r2Inv = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [r2Inv]
    rw [h1, hr2_sq, Complex.ofReal_inv, Complex.ofReal_ofNat]
  let uTilde : Fin μ → EuclideanSpace ℂ (Fin n) := fun j ↦
    r2Inv • (p ⟨j, by omega⟩ + q ⟨j, by omega⟩)
  let vTilde : Fin μ → EuclideanSpace ℂ (Fin n) := fun j ↦
    r2Inv • (p ⟨j, by omega⟩ - q ⟨j, by omega⟩)
  let eRem : Fin δ ⊕ Fin η ≃ Fin (dPos - μ) ⊕ Fin (dNeg - μ) :=
    finSumFinEquiv.trans ((finCongr hδη_sum).trans finSumFinEquiv.symm)
  let uHatAll : Fin δ ⊕ Fin η → EuclideanSpace ℂ (Fin n) := fun k ↦
    match eRem k with
    | Sum.inl a => p ⟨μ + a, by omega⟩
    | Sum.inr b => q ⟨μ + b, by omega⟩
  let epsAll : Fin δ ⊕ Fin η → ℝ := fun k ↦
    match eRem k with
    | Sum.inl _ => 1
    | Sum.inr _ => -1
  let ε₁ : Fin δ → ℝ := fun i ↦ epsAll (Sum.inl i)
  let ε₂ : Fin η → ℝ := fun i ↦ epsAll (Sum.inr i)
  have hε₁_pm : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1 := fun i ↦ by
    dsimp [ε₁, epsAll]; cases eRem (Sum.inl i) <;> simp
  have hε₂_pm : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1 := fun i ↦ by
    dsimp [ε₂, epsAll]; cases eRem (Sum.inr i) <;> simp
  have hpos_count : involPosSignCount ε₁ ε₂ = dPos - μ := by
    rw [involPosSignCount_eq]
    have hsplit : (Finset.univ.filter fun i : Fin δ ↦ ε₁ i = 1).card +
        (Finset.univ.filter fun i : Fin η ↦ ε₂ i = 1).card =
        (Finset.univ.filter fun k : Fin δ ⊕ Fin η ↦ epsAll k = 1).card := by
      have hdisj : Disjoint
          ((Finset.univ.filter fun i : Fin δ ↦ ε₁ i = 1).image (Sum.inl : Fin δ → Fin δ ⊕ Fin η))
          ((Finset.univ.filter fun i : Fin η ↦ ε₂ i = 1).image
            (Sum.inr : Fin η → Fin δ ⊕ Fin η)) := by
        simp [Finset.disjoint_left]
      rw [← Finset.card_image_of_injective (s := Finset.univ.filter fun i : Fin δ ↦ ε₁ i = 1)
          (Sum.inl_injective : Function.Injective (Sum.inl : Fin δ → Fin δ ⊕ Fin η)),
        ← Finset.card_image_of_injective (s := Finset.univ.filter fun i : Fin η ↦ ε₂ i = 1)
          (Sum.inr_injective : Function.Injective (Sum.inr : Fin η → Fin δ ⊕ Fin η)),
        ← Finset.card_union_of_disjoint hdisj]
      congr 1; ext (i | i) <;> simp [ε₁, ε₂]
    rw [hsplit]
    have hbij : (Finset.univ.filter fun k : Fin δ ⊕ Fin η ↦ epsAll k = 1).card =
        (Finset.univ.filter fun y : Fin (dPos - μ) ⊕ Fin (dNeg - μ) ↦ y.isLeft).card := by
      refine Finset.card_bij (fun k _ ↦ eRem k) ?_ (fun _ _ _ _ h ↦ eRem.injective h) ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rcases he : eRem k with a | b
        · simp
        · simp [epsAll, he] at hk; norm_num at hk
      · intro y hy
        refine ⟨eRem.symm y, ?_, eRem.apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, epsAll] at hy ⊢
        rw [eRem.apply_symm_apply]; cases y <;> simp_all
    rw [hbij]
    have hsub : Finset.univ.filter (fun y : Fin (dPos - μ) ⊕ Fin (dNeg - μ) ↦ y.isLeft) =
        Finset.univ.image Sum.inl := by ext (a | b) <;> simp
    rw [hsub, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hneg_count : involNegSignCount ε₁ ε₂ = dNeg - μ := by
    have htot := involPosSignCount_add_involNegSignCount hε₁_pm hε₂_pm; omega
  have huTilde_mem (j : Fin μ) : uTilde j ∈ V₁ :=
    V₁.smul_mem _ (V₁.add_mem (hp_mem _) (hq_mem _))
  have hvTilde_mem (j : Fin μ) : vTilde j ∈ V₁ :=
    V₁.smul_mem _ (V₁.sub_mem (hp_mem _) (hq_mem _))
  have huHat_mem (k : Fin δ ⊕ Fin η) : uHatAll k ∈ V₁ := by
    dsimp [uHatAll]; cases eRem k <;> [exact hp_mem _; exact hq_mem _]
  have hqp_ortho (i : Fin dNeg) (j : Fin dPos) : ⟪q i, p j⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hpq_ortho, map_zero]
  have hr2_csq' : r2Inv * starRingEnd ℂ r2Inv = 2⁻¹ := by
    rw [mul_comm]; exact hr2_csq
  have huTilde_inner (j₁ j₂ : Fin μ) :
      ⟪uTilde j₁, uTilde j₂⟫_ℂ = if j₁ = j₂ then 1 else 0 := by
    simp only [uTilde, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hpq_ortho, hqp_ortho, add_zero, zero_add, orthonormal_iff_ite.mp hp_ortho,
      orthonormal_iff_ite.mp hq_ortho, Fin.mk.injEq]
    by_cases h : (j₁ : ℕ) = j₂
    · have hj : j₁ = j₂ := Fin.ext h; subst hj
      simp only [↓reduceIte]
      ring_nf; rw [hr2_csq']; norm_num
    · simp [h, Fin.ext_iff]
  have hvTilde_inner (j₁ j₂ : Fin μ) :
      ⟪vTilde j₁, vTilde j₂⟫_ℂ = if j₁ = j₂ then 1 else 0 := by
    simp only [vTilde, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hpq_ortho, hqp_ortho, sub_zero, zero_sub, orthonormal_iff_ite.mp hp_ortho,
      orthonormal_iff_ite.mp hq_ortho, Fin.mk.injEq]
    by_cases h : (j₁ : ℕ) = j₂
    · have hj : j₁ = j₂ := Fin.ext h; subst hj
      simp only [↓reduceIte]
      ring_nf; rw [hr2_csq']; norm_num
    · simp [h, Fin.ext_iff]
  have huTilde_vTilde_inner (j₁ j₂ : Fin μ) : ⟪uTilde j₁, vTilde j₂⟫_ℂ = 0 := by
    simp only [uTilde, vTilde, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      hpq_ortho, hqp_ortho, zero_add, orthonormal_iff_ite.mp hp_ortho,
      orthonormal_iff_ite.mp hq_ortho, Fin.mk.injEq]
    by_cases h : (j₁ : ℕ) = j₂ <;> simp [h]
  have huHat_inner (k₁ k₂ : Fin δ ⊕ Fin η) :
      ⟪uHatAll k₁, uHatAll k₂⟫_ℂ = if k₁ = k₂ then 1 else 0 := by
    dsimp [uHatAll]
    rcases he1 : eRem k₁ with a₁ | b₁ <;> rcases he2 : eRem k₂ with a₂ | b₂
    · rw [orthonormal_iff_ite.mp hp_ortho]
      have hiff : (⟨μ + a₁, by omega⟩ : Fin dPos) = ⟨μ + a₂, by omega⟩ ↔ k₁ = k₂ := by
        rw [Fin.mk.injEq, Nat.add_left_cancel_iff]
        exact ⟨fun h ↦ eRem.injective (by rw [he1, he2]; congr 1; exact Fin.ext h),
          fun h ↦ by subst h; rw [he1] at he2; cases he2; rfl⟩
      simp [hiff]
    · have hne : k₁ ≠ k₂ := fun h ↦ by subst h; rw [he1] at he2; cases he2
      simp [hpq_ortho, hne]
    · have hne : k₁ ≠ k₂ := fun h ↦ by subst h; rw [he1] at he2; cases he2
      simp [hqp_ortho, hne]
    · rw [orthonormal_iff_ite.mp hq_ortho]
      have hiff : (⟨μ + b₁, by omega⟩ : Fin dNeg) = ⟨μ + b₂, by omega⟩ ↔ k₁ = k₂ := by
        rw [Fin.mk.injEq, Nat.add_left_cancel_iff]
        exact ⟨fun h ↦ eRem.injective (by rw [he1, he2]; congr 1; exact Fin.ext h),
          fun h ↦ by subst h; rw [he1] at he2; cases he2; rfl⟩
      simp [hiff]
  have hpq_uHat_inner (j : Fin μ) (k : Fin δ ⊕ Fin η) :
      ⟪p ⟨j, by omega⟩, uHatAll k⟫_ℂ = 0 ∧ ⟪q ⟨j, by omega⟩, uHatAll k⟫_ℂ = 0 := by
    dsimp [uHatAll]; cases eRem k with
    | inl a =>
      have hne : (⟨j, by omega⟩ : Fin dPos) ≠ ⟨μ + a, by omega⟩ := by
        simp only [ne_eq, Fin.mk.injEq]; omega
      exact ⟨by simp [orthonormal_iff_ite.mp hp_ortho, hne], hqp_ortho _ _⟩
    | inr b =>
      have hne : (⟨j, by omega⟩ : Fin dNeg) ≠ ⟨μ + b, by omega⟩ := by
        simp only [ne_eq, Fin.mk.injEq]; omega
      exact ⟨hpq_ortho _ _, by simp [orthonormal_iff_ite.mp hq_ortho, hne]⟩
  have huTilde_uHat_inner (j : Fin μ) (k : Fin δ ⊕ Fin η) : ⟪uTilde j, uHatAll k⟫_ℂ = 0 := by
    simp [uTilde, inner_smul_left, inner_add_left, (hpq_uHat_inner j k).1, (hpq_uHat_inner j k).2]
  have hvTilde_uHat_inner (j : Fin μ) (k : Fin δ ⊕ Fin η) : ⟪vTilde j, uHatAll k⟫_ℂ = 0 := by
    simp [vTilde, inner_smul_left, inner_sub_left, (hpq_uHat_inner j k).1, (hpq_uHat_inner j k).2]
  let uBlk : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → EuclideanSpace ℂ (Fin n) := fun x ↦
    match x with
    | Sum.inl j => uGt j
    | Sum.inr (Sum.inl j) => uTilde j
    | Sum.inr (Sum.inr (Sum.inl i)) => uHatAll (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => vGt j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => vTilde j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => uHatAll (Sum.inr i)
  let vBlk : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → EuclideanSpace ℂ (Fin n) := fun x ↦
    match x with
    | Sum.inl j => vGt j
    | Sum.inr (Sum.inl j) => vTilde j
    | Sum.inr (Sum.inr (Sum.inl i)) => (ε₁ i : ℂ) • uHatAll (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => uGt j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => uTilde j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => (ε₂ i : ℂ) • uHatAll (Sum.inr i)
  have huBlk_ortho : Orthonormal ℂ uBlk := by
    rw [orthonormal_iff_ite]; intro x y
    have hgt_v_zero (a b : Fin ν) : ⟪vGt a, uGt b⟫_ℂ = 0 := by
      rw [← inner_conj_symm, huGt_vGt_ortho, map_zero]
    have hV1_gt (a : Fin ν) {z} (hz : z ∈ V₁) : ⟪z, uGt a⟫_ℂ = 0 := by
      rw [← inner_conj_symm, huGt_V₁_ortho a hz, map_zero]
    have hV1_vgt (a : Fin ν) {z} (hz : z ∈ V₁) : ⟪z, vGt a⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hvGt_V₁_ortho a hz, map_zero]
    have hvuT (a b : Fin μ) : ⟪vTilde a, uTilde b⟫_ℂ = 0 := by
      rw [← inner_conj_symm, huTilde_vTilde_inner, map_zero]
    have huH_uT (a : Fin δ ⊕ Fin η) (b : Fin μ) : ⟪uHatAll a, uTilde b⟫_ℂ = 0 := by
      rw [← inner_conj_symm, huTilde_uHat_inner, map_zero]
    have huH_vT (a : Fin δ ⊕ Fin η) (b : Fin μ) : ⟪uHatAll a, vTilde b⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hvTilde_uHat_inner, map_zero]
    rcases x with i | (i | (i | (i | (i | i)))) <;>
      rcases y with j | (j | (j | (j | (j | j)))) <;>
      dsimp only [uBlk] <;>
      simp [orthonormal_iff_ite.mp huGt_ortho, orthonormal_iff_ite.mp hvGt_ortho,
        huGt_vGt_ortho, hgt_v_zero, huGt_V₁_ortho, hvGt_V₁_ortho, hV1_gt, hV1_vgt,
        huTilde_mem, hvTilde_mem, huHat_mem, huTilde_inner, hvTilde_inner,
        huTilde_vTilde_inner, hvuT, huHat_inner, huTilde_uHat_inner, hvTilde_uHat_inner,
        huH_uT, huH_vT]
  have hvBlk_eq (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
      vBlk x = (involSignVec ε₁ ε₂ x : ℂ) • uBlk (involSwapPerm ν μ δ η x) := by
    rcases x with a | a | a | a | a | a
    · rw [involSwapPerm_1, involSignVec_1]; simp [vBlk, uBlk]
    · rw [involSwapPerm_2, involSignVec_2]; simp [vBlk, uBlk]
    · rw [involSwapPerm_3, involSignVec_3]
    · rw [involSwapPerm_4, involSignVec_4]; simp [vBlk, uBlk]
    · rw [involSwapPerm_5, involSignVec_5]; simp [vBlk, uBlk]
    · rw [involSwapPerm_6, involSignVec_6]
  have hsign_sq (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
      involSignVec (ν := ν) (μ := μ) ε₁ ε₂ x * involSignVec (ν := ν) (μ := μ) ε₁ ε₂ x = 1 := by
    rcases x with a | a | a | a | a | a
    · rw [involSignVec_1]; norm_num
    · rw [involSignVec_2]; norm_num
    · rw [involSignVec_3]; rcases hε₁_pm a with ha | ha <;> simp [ha]
    · rw [involSignVec_4]; norm_num
    · rw [involSignVec_5]; norm_num
    · rw [involSignVec_6]; rcases hε₂_pm a with ha | ha <;> simp [ha]
  have hvBlk_ortho : Orthonormal ℂ vBlk := by
    rw [orthonormal_iff_ite]; intro x y
    rw [hvBlk_eq x, hvBlk_eq y, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp huBlk_ortho]
    by_cases h : x = y
    · subst h
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, hsign_sq,
        Complex.ofReal_one, ↓reduceIte, mul_one]
    · have hsw : involSwapPerm ν μ δ η x ≠ involSwapPerm ν μ δ η y :=
        (involSwapPerm ν μ δ η).injective.ne h
      simp [h, hsw]
  let e := involBlockEquiv ν μ δ η hdim_sum
  let U := unitaryOfOrthonormal (uBlk ∘ e.symm) (huBlk_ortho.comp e.symm e.symm.injective)
  let V := unitaryOfOrthonormal (vBlk ∘ e.symm) (hvBlk_ortho.comp e.symm e.symm.injective)
  have hU_col (x) : (U : Matrix (Fin n) (Fin n) ℂ).col (e x) = (uBlk x).ofLp := by
    rw [unitaryOfOrthonormal_col]; simp [e.symm_apply_apply]
  have hV_col (x) : (V : Matrix (Fin n) (Fin n) ℂ).col (e x) = (vBlk x).ofLp := by
    rw [unitaryOfOrthonormal_col]; simp [e.symm_apply_apply]
  have hUV_eq : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η hdim_sum ε₁ ε₂ := by
    ext r c
    obtain ⟨x, rfl⟩ := e.surjective c
    rw [Matrix.mul_apply, ← e.sum_comp, Finset.sum_eq_single (involSwapPerm ν μ δ η x)]
    · have hsw : involSwapPerm ν μ δ η (involSwapPerm ν μ δ η x) = x := by
        rcases x with a | (a | (a | (a | (a | a)))) <;> rfl
      have hsg : involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (involSwapPerm ν μ δ η x) =
          involSignVec ε₁ ε₂ x := by
        rcases x with a | (a | (a | (a | (a | a)))) <;> rfl
      have hVc := congr_fun (hV_col (involSwapPerm ν μ δ η x)) r
      have hUc := congr_fun (hU_col x) r
      simp only [col_apply] at hVc hUc
      rw [hUc, hVc, involT_apply]; dsimp only [e]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsw,
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), hsg,
        hvBlk_eq (involSwapPerm ν μ δ η x), hsw, hsg, PiLp.smul_apply, smul_eq_mul,
        mul_comm ((involSignVec ε₁ ε₂ x : ℂ)), mul_assoc, ← Complex.ofReal_mul, hsign_sq,
        Complex.ofReal_one, mul_one]
    · intro z _ hz
      have hne : involSwapPerm ν μ δ η z ≠ x := by
        intro hzx; apply hz; subst hzx
        rcases z with a | (a | (a | (a | (a | a)))) <;> rfl
      rw [involT_apply]; dsimp only [e]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), mul_zero]
    · simp
  let s : Fin ν → ℝ := fun j ↦ σ (ιGt j)
  have hs_anti : Antitone s := fun i j hij ↦ hanti (Fin.mk_le_mk.mpr hij)
  have hs_gt : ∀ j, 1 < s j := fun j ↦ (hSgt_mem (ιGt j)).mpr j.isLt
  have hA_svd : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η hdim_sum s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [involSigma_def, eq_mul_diagonal_mul_conjTranspose_iff]
    intro c
    obtain ⟨x, rfl⟩ := e.surjective c
    rw [e.symm_apply_apply, hU_col x, hV_col x]
    have huT_mv (j : Fin μ) : A *ᵥ (uTilde j).ofLp = (vTilde j).ofLp := by
      simp only [uTilde, vTilde, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
        Matrix.mulVec_smul, Matrix.mulVec_add, hp_eig, hq_eig]
      rw [sub_eq_add_neg]
    have hvT_mv (j : Fin μ) : A *ᵥ (vTilde j).ofLp = (uTilde j).ofLp := by
      simp only [uTilde, vTilde, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
        Matrix.mulVec_smul, Matrix.mulVec_sub, hp_eig, hq_eig, sub_neg_eq_add]
    have huHat_mv (k : Fin δ ⊕ Fin η) :
        A *ᵥ (uHatAll k).ofLp = (epsAll k : ℂ) • (uHatAll k).ofLp := by
      dsimp [uHatAll, epsAll]
      cases eRem k
      · simp [hp_eig]
      · simp [hq_eig]
    rcases x with j | j | i | j | j | i
    · rw [involSigmaVec_1]; dsimp only [vBlk, uBlk, s]
      exact (IsFullSingularTriplet.of_svd hσ hsvd (ιGt j)).1.2.2.2
    · rw [involSigmaVec_2, Complex.ofReal_one, one_smul]; exact hvT_mv j
    · rw [involSigmaVec_3, Complex.ofReal_one, one_smul]; dsimp only [vBlk, uBlk]
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, huHat_mv (Sum.inl i), smul_smul]
      change ((ε₁ i : ℂ) * (ε₁ i : ℂ)) • (uHatAll (Sum.inl i)).ofLp = _
      rcases hε₁_pm i with hi | hi <;> simp [hi]
    · rw [involSigmaVec_4]; dsimp only [vBlk, uBlk, s]
      exact (hA.isFullSingularTriplet_iff.mp (IsFullSingularTriplet.of_svd hσ hsvd (ιGt j))).1.2.2.2
    · rw [involSigmaVec_5, Complex.ofReal_one, one_smul]; exact huT_mv j
    · rw [involSigmaVec_6, Complex.ofReal_one, one_smul]; dsimp only [vBlk, uBlk]
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, huHat_mv (Sum.inr i), smul_smul]
      change ((ε₂ i : ℂ) * (ε₂ i : ℂ)) • (uHatAll (Sum.inr i)).ofLp = _
      rcases hε₂_pm i with hi | hi <;> simp [hi]
  have hA_TS : A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η hdim_sum s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [involTSigma_def, ← Matrix.mul_assoc _ (involT ν μ δ η hdim_sum ε₁ ε₂), ← hUV_eq, hA_svd]
  refine ⟨δ, η, hdim_sum, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁_pm, hε₂_pm,
    hpos_count, hneg_count, ?_, hUV_eq, hA_svd, hA_TS⟩
  exact fun j ↦ ⟨rfl, (by simpa [e, uBlk, uGt, ιGt] using hU_col (Sum.inl j)),
    (by simpa [e, vBlk, vGt, ιGt] using hV_col (Sum.inl j))⟩

private lemma unitary_col_basis_repr {n : ℕ} (U₀ : unitaryGroup (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    x = ∑ i : Fin n,
      ⟪WithLp.toLp 2 ((U₀ : Matrix (Fin n) (Fin n) ℂ).col i), x⟫_ℂ •
        WithLp.toLp 2 ((U₀ : Matrix (Fin n) (Fin n) ℂ).col i) := by
  ext r
  have hx : x.ofLp r =
      (((U₀ : Matrix (Fin n) (Fin n) ℂ) * (U₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ) *ᵥ x.ofLp) r := by
    rw [unitary_mul_conj U₀, one_mulVec]
  rw [hx, ← mulVec_mulVec]
  simp [mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def,
    conjTranspose_apply, col_apply, mul_comm, Finset.mul_sum]

/-- From any ordered SVD `(U₀, V₀, σ)` of an involutory matrix `A`, constructs a canonical SVD
matching Theorem 3 for any chosen number `μ ≤ min d₊ d₋` of paired `1`-singular
triplets, preserving the first `ν` column pairs of `(U₀, V₀)`. -/
theorem exists_involutory_canonical_svd_from_ordered_svd_with_pairs {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    {U₀ V₀ : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hsvd : A = (U₀ : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    (μ : ℕ)
    (hμ : μ ≤ min
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin A) 1))
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin A) (-1)))) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    let V₁ := LinearMap.ker (toEuclideanLin (A * Aᴴ - 1))
    let dPos := Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) 1);
    let dNeg := Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) (-1))
    ∃ (δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      involPosSignCount ε₁ ε₂ = dPos - μ ∧ involNegSignCount ε₁ ε₂ = dNeg - μ ∧
      (∀ j : Fin ν,
        s j = σ ⟨j, lt_of_lt_of_le j.isLt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ ∧
        (U : Matrix (Fin n) (Fin n) ℂ).col (involBlockEquiv ν μ δ η h (Sum.inl j)) =
          (U₀ : Matrix (Fin n) (Fin n) ℂ).col
            ⟨j, lt_of_lt_of_le j.isLt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ ∧
        (V : Matrix (Fin n) (Fin n) ℂ).col (involBlockEquiv ν μ δ η h (Sum.inl j)) =
          (V₀ : Matrix (Fin n) (Fin n) ℂ).col
            ⟨j, lt_of_lt_of_le j.isLt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  classical
  intro ν V₁ dPos dNeg
  have hσ_eq : ∀ i, σ i = (toEuclideanLin A).singularValues i := fun i ↦
    (singularValues_eq_of_ordered_svd hσ hanti hsvd i).symm
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ hσ_eq i ▸ hA.singularValue_pos i
  have hσ_rev : ∀ i, σ (Fin.rev i) = (σ i)⁻¹ := fun i ↦ by
    rw [hσ_eq (Fin.rev i), hσ_eq i, hA.singularValue_rev_eq_inv i]
  let Sgt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 < σ i
  have hSgt_card : Sgt.card = ν := by
    congr 1; ext i; simp [Sgt, hσ_eq]
  have hSgt_mem (i : Fin n) : 1 < σ i ↔ (i : ℕ) < ν := by
    have hdown : ∀ a b : Fin n, a ≤ b → b ∈ Sgt → a ∈ Sgt := fun a b hab hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (hanti hab)⟩
    rw [← hSgt_card, ← filter_antitone_mem_iff hdown i]
    simp [Sgt]
  have hlt_card : (Finset.univ.filter fun i : Fin n ↦ σ i < 1).card = ν := by
    rw [← hSgt_card]
    refine Finset.card_bij (fun i _ ↦ Fin.rev i)
      (fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, by rw [hσ_rev, one_lt_inv₀ (hσ_pos i)]; exact hi.2⟩)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨Fin.rev j, by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, by rw [hσ_rev]; exact inv_lt_one_of_one_lt₀ hj.2⟩,
        Fin.rev_rev j⟩)
  have hdisj_gt_lt : Disjoint Sgt (Finset.univ.filter fun i : Fin n ↦ σ i < 1) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
  have h2ν : 2 * ν ≤ n := by
    have hle := Finset.card_le_univ (Sgt ∪ Finset.univ.filter fun i : Fin n ↦ σ i < 1)
    rw [Finset.card_union_of_disjoint hdisj_gt_lt, hSgt_card, hlt_card, Fintype.card_fin] at hle
    omega
  let uBasis : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦
    WithLp.toLp 2 ((U₀ : Matrix (Fin n) (Fin n) ℂ).col i)
  have huBasis_ortho : Orthonormal ℂ uBasis :=
    orthonormal_cols_of_unitary U₀ id Function.injective_id
  have huBasis_repr : ∀ x : EuclideanSpace ℂ (Fin n),
      x = ∑ i : Fin n, ⟪uBasis i, x⟫_ℂ • uBasis i := unitary_col_basis_repr U₀
  have huBasis_gram (i : Fin n) :
      (A * Aᴴ) *ᵥ (uBasis i).ofLp = ((σ i ^ 2 : ℝ) : ℂ) • (uBasis i).ofLp := by
    have ht := IsFullSingularTriplet.of_svd hσ hsvd i
    calc (A * Aᴴ) *ᵥ (U₀ : Matrix (Fin n) (Fin n) ℂ).col i
        = A *ᵥ (Aᴴ *ᵥ (U₀ : Matrix (Fin n) (Fin n) ℂ).col i) := (mulVec_mulVec _ _ _).symm
      _ = A *ᵥ ((σ i : ℂ) • (V₀ : Matrix (Fin n) (Fin n) ℂ).col i) := by rw [ht.2]
      _ = ((σ i ^ 2 : ℝ) : ℂ) • (U₀ : Matrix (Fin n) (Fin n) ℂ).col i := by
          rw [Matrix.mulVec_smul, ht.1.2.2.2, smul_smul]; congr 1; push_cast; ring
  let Meq : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ σ i = 1
  have hMeq_card : Meq.card = n - 2 * ν := by
    have hcompl : Meq = (Sgt ∪ Finset.univ.filter fun i : Fin n ↦ σ i < 1)ᶜ := by
      ext i; simp only [Meq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_union, Sgt, not_or, not_lt]
      exact ⟨fun hi ↦ ⟨hi.le, hi.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
    rw [hcompl, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_gt_lt,
      hSgt_card, hlt_card]
    omega
  have hV₁_mem_iff (x : EuclideanSpace ℂ (Fin n)) :
      x ∈ V₁ ↔ ∀ i : Fin n, σ i ≠ 1 → ⟪uBasis i, x⟫_ℂ = 0 := by
    rw [mem_ker_toEuclideanLin_sub_one_iff]
    constructor
    · intro hx i hi
      have hx1 : (A * Aᴴ) *ᵥ x.ofLp = (1 : ℂ) • x.ofLp := by simpa using hx
      refine inner_hermitian_eigenvector_eq_zero (isHermitian_mul_conjTranspose A) ?_
        (huBasis_gram i) hx1
      intro hsq
      have hsq' : σ i ^ 2 = 1 := by exact_mod_cast hsq
      exact hi ((sq_eq_one_iff.mp hsq').resolve_right (by linarith [hσ_pos i]))
    · intro horth
      have hlin : toEuclideanLin (A * Aᴴ) x = x := by
        have h1 : toEuclideanLin (A * Aᴴ) x =
            ∑ i : Fin n, ⟪uBasis i, x⟫_ℂ • toEuclideanLin (A * Aᴴ) (uBasis i) := by
          conv_lhs => rw [huBasis_repr x]
          rw [map_sum]; simp only [map_smul]
        rw [h1]
        have h2 : ∑ i : Fin n, ⟪uBasis i, x⟫_ℂ • toEuclideanLin (A * Aᴴ) (uBasis i) =
            ∑ i : Fin n, ⟪uBasis i, x⟫_ℂ • uBasis i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : toEuclideanLin (A * Aᴴ) (uBasis i) =
              ((σ i ^ 2 : ℝ) : ℂ) • uBasis i := congrArg (WithLp.toLp 2) (huBasis_gram i)
          rw [hi]
          by_cases hσi : σ i = 1
          · simp [hσi]
          · simp [horth i hσi]
        rw [h2, ← huBasis_repr x]
      exact congrArg WithLp.ofLp hlin
  have hfinrank_V₁ : Module.finrank ℂ ↥V₁ = n - 2 * ν := by
    let fV₁ : ↥V₁ →ₗ[ℂ] ({i : Fin n // σ i = 1} → ℂ) :=
      { toFun := fun x i ↦ ⟪uBasis i.1, x.1⟫_ℂ
        map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
        map_smul' := fun _ _ ↦ funext fun _ ↦ inner_smul_right _ _ _ }
    have hfV₁_inj : Function.Injective fV₁ := by
      intro x y hxy
      apply Subtype.ext
      rw [huBasis_repr x.1, huBasis_repr y.1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : σ i = 1
      · exact congrArg (· • uBasis i) (congr_fun hxy ⟨i, hi⟩)
      · rw [(hV₁_mem_iff x.1).mp x.2 i hi, (hV₁_mem_iff y.1).mp y.2 i hi]
    have hfV₁_surj : Function.Surjective fV₁ := by
      intro c
      have hmem : (∑ i : {i : Fin n // σ i = 1}, c i • uBasis i.1) ∈ V₁ := by
        refine (hV₁_mem_iff _).mpr fun j hj ↦ ?_
        simp only [inner_sum, inner_smul_right]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : j ≠ i.1 := fun h ↦ hj (h ▸ i.2)
        rw [orthonormal_iff_ite.mp huBasis_ortho j i.1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      refine ⟨⟨∑ i : {i : Fin n // σ i = 1}, c i • uBasis i.1, hmem⟩, funext fun i ↦ ?_⟩
      simp only [fV₁, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right,
        orthonormal_iff_ite.mp huBasis_ortho]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hne : (i : Fin n) ≠ (j : Fin n) := fun h ↦ hj (Subtype.ext h.symm)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      · simp
    rw [(LinearEquiv.ofBijective fV₁ ⟨hfV₁_inj, hfV₁_surj⟩).finrank_eq,
      Module.finrank_pi, Fintype.card_subtype]
    exact hMeq_card
  exact build_canonical_svd_from_V1 hA hσ hanti hsvd hμ hSgt_mem h2ν hfinrank_V₁

/-- **Column-modification derivation from any ordered SVD (lines 308–343)**:
given any ordered SVD `(U₀, V₀, σ)` of an involutory matrix `A`, produces canonical paired SVD
parameters `(μ, δ, η, h, s, ε₁, ε₂, U, V)` satisfying Theorem 3. -/
theorem exists_involutory_canonical_svd_from_ordered_svd {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    {U₀ V₀ : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hsvd : A = (U₀ : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (μ δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      (∀ j : Fin ν,
        s j = σ ⟨j, lt_of_lt_of_le j.isLt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ ∧
        (U : Matrix (Fin n) (Fin n) ℂ).col (involBlockEquiv ν μ δ η h (Sum.inl j)) =
          (U₀ : Matrix (Fin n) (Fin n) ℂ).col
            ⟨j, lt_of_lt_of_le j.isLt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ ∧
        (V : Matrix (Fin n) (Fin n) ℂ).col (involBlockEquiv ν μ δ η h (Sum.inl j)) =
          (V₀ : Matrix (Fin n) (Fin n) ℂ).col
            ⟨j, lt_of_lt_of_le j.isLt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  intro ν
  obtain ⟨δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂, _, _, hfirst, hUV, hA_svd,
    hA_TS⟩ :=
    exists_involutory_canonical_svd_from_ordered_svd_with_pairs hA hσ hanti hsvd 0 (Nat.zero_le _)
  exact ⟨0, δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂, hfirst, hUV, hA_svd, hA_TS⟩

/-- **Theorem 3 (Parameterized paired-`1` form)**:
for an involutory matrix `A`, with `V₁ := ker (toEuclideanLin (A * Aᴴ - 1))` and `d₊, d₋` the
dimensions of the `+1` and `-1` eigenspaces of `A` on `V₁`, for any `μ ≤ min d₊ d₋` there exists a
canonical SVD with exactly `μ` paired singular triplets at `1`, `d₊ - μ` single `+1` triplets, and
`d₋ - μ` single `-1` triplets. -/
theorem exists_involutory_canonical_svd_with_pairs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) (μ : ℕ)
    (hμ : μ ≤ min
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin A) 1))
      (Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) ⊓
        Module.End.eigenspace (toEuclideanLin A) (-1)))) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    let V₁ := LinearMap.ker (toEuclideanLin (A * Aᴴ - 1))
    let dPos := Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) 1);
    let dNeg := Module.finrank ℂ ↥(V₁ ⊓ Module.End.eigenspace (toEuclideanLin A) (-1))
    ∃ (δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      involPosSignCount ε₁ ε₂ = dPos - μ ∧ involNegSignCount ε₁ ε₂ = dNeg - μ ∧
      (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsInvolutoryBlockTriplets h s ε₁ ε₂ U V A := by
  obtain ⟨U₀, V₀, σ, hσ, hanti, hsvd⟩ := exists_ordered_svd A
  obtain ⟨δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂, hpos, hneg, _, hUV, hA_svd,
    hA_TS⟩ :=
    exists_involutory_canonical_svd_from_ordered_svd_with_pairs hA hσ hanti hsvd μ hμ
  exact ⟨δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂, hpos, hneg, hUV, hA_svd, hA_TS,
    involCanonicalSVD_triplets h (fun j ↦ (lt_trans zero_lt_one (hs_gt j)).le) hε₁ hε₂ hUV hA_svd⟩

/-- **Theorem 3 (SVD of an involutory matrix)**:
every involutory `n × n` complex matrix `A` admits a canonical SVD
`A = U * involSigma ν μ δ η h s * Vᴴ` with `U = V * involT ν μ δ η h ε₁ ε₂`,
`A = V * involTSigma ν μ δ η h s ε₁ ε₂ * Vᴴ`, `δ = η` when `n` is even and `δ = η + 1` when `n`
is odd, and paired/single full singular triplets across all six blocks. -/
theorem exists_involutory_canonical_svd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (μ δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsInvolutoryBlockTriplets h s ε₁ ε₂ U V A := by
  obtain ⟨δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂, _, _, hUV, hA_svd, hA_TS,
    htrip⟩ := exists_involutory_canonical_svd_with_pairs hA 0 (Nat.zero_le _)
  exact ⟨0, δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂, hUV, hA_svd, hA_TS, htrip⟩

end CanonicalSVD

/-! ### 3. Corollary 4 and Canonical Form Identities (lines 378–475) -/

section CanonicalFormIdentities

/-- From any canonical SVD `U = V * involT ...` and `A = U * involSigma ... * Vᴴ`, deduces
Eq. (2.2): `A = V * involTSigma ... * Vᴴ` and
`IsUnitarilyHCongruent A (involTSigma ...)`. -/
theorem involCanonicalSVD_eq_TSigma {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyHCongruent A (involTSigma ν μ δ η h s ε₁ ε₂) := by
  have hTS : A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [involTSigma_def, ← Matrix.mul_assoc _ (involT ν μ δ η h ε₁ ε₂), ← hUV, hA]
  exact ⟨hTS, ⟨V, hTS⟩⟩

/-- From any canonical SVD with `∀ j, 0 < s j`, proves the similarity factorization
`A = involZ ... V s * involT ... * (involZ ... V s)⁻¹` (lines 419–440). -/
theorem involCanonicalSVD_eq_Z_T_Z_inv {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A = involZ ν μ δ η h V s * involT ν μ δ η h ε₁ ε₂ * (involZ ν μ δ η h V s)⁻¹ ∧
      IsUnit (involZ ν μ δ η h V s) ∧ IsConj A (involT ν μ δ η h ε₁ ε₂) := by
  have hTS := (involCanonicalSVD_eq_TSigma h hUV hA).1
  have hZ_eq : A = involZ ν μ δ η h V s * involT ν μ δ η h ε₁ ε₂ * (involZ ν μ δ η h V s)⁻¹ := by
    rw [hTS, involZ_mul_involT_mul_inv ν μ δ η h V hs ε₁ ε₂]
  have hZ_unit := isUnit_involZ ν μ δ η h V hs
  have hconj : IsConj A (involT ν μ δ η h ε₁ ε₂) := by
    obtain ⟨Zunit, hZ_eq_unit⟩ := hZ_unit
    have hZdet : IsUnit (Zunit : Matrix (Fin n) (Fin n) ℂ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ⟨Zunit, rfl⟩
    refine IsConj.symm ⟨Zunit, ?_⟩
    rw [SemiconjBy]
    calc (Zunit : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂
        = (Zunit : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ *
            ((Zunit : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (Zunit : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one]
      _ = ((Zunit : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ *
            (Zunit : Matrix (Fin n) (Fin n) ℂ)⁻¹) * (Zunit : Matrix (Fin n) (Fin n) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = A * (Zunit : Matrix (Fin n) (Fin n) ℂ) := by rw [hZ_eq_unit, ← hZ_eq]
  exact ⟨hZ_eq, hZ_unit, hconj⟩

/-- Characteristic polynomial of `A` from a canonical SVD (line 461):
`A.charpoly = (involT ...).charpoly = (X + 1) ^ (ν + μ + η₂) * (X - 1) ^ (ν + μ + η₁)`. -/
theorem involCanonicalSVD_charpoly {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A.charpoly = (involT ν μ δ η h ε₁ ε₂).charpoly ∧
      A.charpoly = (X + 1) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - 1) ^ (ν + μ + involPosSignCount ε₁ ε₂) := by
  obtain ⟨hZ_eq, hZ_unit, _⟩ := involCanonicalSVD_eq_Z_T_Z_inv h hs hUV hA
  have hZdet : IsUnit (involZ ν μ δ η h V s).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ_unit
  have hchar : A.charpoly = (involT ν μ δ η h ε₁ ε₂).charpoly := by
    conv_lhs => rw [hZ_eq]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul]
  exact ⟨hchar, hchar.trans (involT_charpoly ν μ δ η h hε₁ hε₂)⟩

/-- Diagonalization of `A` from a canonical SVD (Corollary 4, Eq. (2.3)):
`IsConj A (diagonal fun i : Fin n ↦ if (i : ℕ) < ν + μ + η₂ then -1 else 1)`. -/
theorem involCanonicalSVD_isConj_diag {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    IsConj A
      (diagonal fun i : Fin n ↦
        if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then (-1 : ℂ) else 1) :=
  (involCanonicalSVD_eq_Z_T_Z_inv h hs hUV hA).2.2.trans (involT_isConj_diag ν μ δ η h hε₁ hε₂)

/-- **Corollary 4 (Canonical Form, Eigendecomposition)**:
for any canonical SVD `U = V * involT ...`, `A = U * involSigma ... * Vᴴ` of `A` with positive
`s` and `±1` signs `ε₁, ε₂`, `A` is unitarily similar to the real involutory matrix
`involTSigma ...`, satisfies `A = involZ ... V s * involT ... * (involZ ... V s)⁻¹`, has
characteristic polynomial `(X + 1) ^ (ν + μ + η₂) * (X - 1) ^ (ν + μ + η₁)`, and is similar to
`diag(-I_{ν+μ+η₂}, I_{ν+μ+η₁})`. -/
theorem involCanonicalSVD_cor1 {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * involSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyHCongruent A (involTSigma ν μ δ η h s ε₁ ε₂) ∧
      IsInvolutory (involTSigma ν μ δ η h s ε₁ ε₂) ∧ IsInvolutory A ∧
      A = involZ ν μ δ η h V s * involT ν μ δ η h ε₁ ε₂ * (involZ ν μ δ η h V s)⁻¹ ∧
      A.charpoly = (involT ν μ δ η h ε₁ ε₂).charpoly ∧
      A.charpoly = (X + 1) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - 1) ^ (ν + μ + involPosSignCount ε₁ ε₂) ∧
      IsConj A
        (diagonal fun i : Fin n ↦
          if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then (-1 : ℂ) else 1) := by
  obtain ⟨hTS, hHC⟩ := involCanonicalSVD_eq_TSigma h hUV hA
  have hTS_inv : IsInvolutory (involTSigma ν μ δ η h s ε₁ ε₂) :=
    involTSigma_isInvolutory ν μ δ η h (fun j ↦ (hs j).ne') hε₁ hε₂
  have hA_inv : IsInvolutory A := hTS_inv.isConj hHC.isConj
  obtain ⟨hZ_eq, _, _⟩ := involCanonicalSVD_eq_Z_T_Z_inv h hs hUV hA
  obtain ⟨hch1, hch2⟩ := involCanonicalSVD_charpoly h hs hε₁ hε₂ hUV hA
  exact ⟨hTS, hHC, hTS_inv, hA_inv, hZ_eq, hch1, hch2,
    involCanonicalSVD_isConj_diag h hs hε₁ hε₂ hUV hA⟩

/-- Unconditional combination of Theorem 3 and Corollary 4:
every involutory matrix `A` is unitarily similar to a canonical real involutory matrix
`involTSigma ν μ δ η h s ε₁ ε₂`, admits `A = Z * T * Z⁻¹`, and is diagonalizable to
`diag(-I_{ν+μ+η₂}, I_{ν+μ+η₁})`. -/
theorem IsInvolutory.exists_unitarilySimilar_involTSigma_and_isConj_diag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (μ δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyHCongruent A (involTSigma ν μ δ η h s ε₁ ε₂) ∧
      IsInvolutory (involTSigma ν μ δ η h s ε₁ ε₂) ∧
      A = involZ ν μ δ η h V s * involT ν μ δ η h ε₁ ε₂ * (involZ ν μ δ η h V s)⁻¹ ∧
      A.charpoly = (X + 1) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - 1) ^ (ν + μ + involPosSignCount ε₁ ε₂) ∧
      IsConj A
        (diagonal fun i : Fin n ↦
          if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then (-1 : ℂ) else 1) := by
  intro ν
  obtain ⟨μ, δ, η, h, s, ε₁, ε₂, U, V, hpar, hs_anti, hs_gt, hε₁, hε₂, hUV, hA_svd, _, _⟩ :=
    exists_involutory_canonical_svd hA
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_trans zero_lt_one (hs_gt j)
  obtain ⟨hTS, hHC, hTS_inv, _, hZ_eq, _, hch2, hdiag⟩ :=
    involCanonicalSVD_cor1 h hs_pos hε₁ hε₂ hUV hA_svd
  exact ⟨μ, δ, η, h, s, ε₁, ε₂, V, hpar, hs_anti, hs_gt, hε₁, hε₂, hTS, hHC, hTS_inv, hZ_eq, hch2,
    hdiag⟩

end CanonicalFormIdentities

/-! ### 4. Non-Vacuity `6 × 6` Non-Normal Involutory Witness -/

section Witness6x6

/-- Explicit `6 × 6` non-normal involutory matrix `T * Σ` with `ν = 1`, `μ = 1`, `δ = 1`, `η = 1`,
`s = ![2]`, `ε₁ = ![1]`, and `ε₂ = ![-1]`. -/
noncomputable def witnessA6 : Matrix (Fin 6) (Fin 6) ℂ :=
  involTSigma 1 1 1 1 rfl (![(2 : ℝ)] : Fin 1 → ℝ) (![(1 : ℝ)] : Fin 1 → ℝ)
    (![(-1 : ℝ)] : Fin 1 → ℝ)

/-- Definitional expansion of `witnessA6`. -/
theorem witnessA6_def : witnessA6 =
    involTSigma 1 1 1 1 rfl (![(2 : ℝ)] : Fin 1 → ℝ) (![(1 : ℝ)] : Fin 1 → ℝ)
      (![(-1 : ℝ)] : Fin 1 → ℝ) := by rfl

/-- Non-vacuity witness: `witnessA6` is a `6 × 6` non-normal involutory matrix realizing
`ν = 1`, `μ = 1`, `δ = 1`, `η = 1`, `η₁ = 1`, `η₂ = 1`, and simultaneously satisfying every
assertion of Theorem 3 and Corollary 4. -/
theorem witnessA6_isInvolutory_nonnormal_and_canonical_svd :
    let s : Fin 1 → ℝ := ![(2 : ℝ)]
    let ε₁ : Fin 1 → ℝ := ![(1 : ℝ)]
    let ε₂ : Fin 1 → ℝ := ![(-1 : ℝ)]
    let U : unitaryGroup (Fin 6) ℂ :=
      ⟨involT 1 1 1 1 rfl ε₁ ε₂, involT_mem_unitaryGroup 1 1 1 1 rfl
        (fun i ↦ by fin_cases i; exact Or.inl rfl) (fun i ↦ by fin_cases i; exact Or.inr rfl)⟩
    let V : unitaryGroup (Fin 6) ℂ := 1
    IsInvolutory witnessA6 ∧
    witnessA6ᴴ * witnessA6 ≠ witnessA6 * witnessA6ᴴ ∧
    (Finset.univ.filter fun i : Fin 6 ↦ 1 < (toEuclideanLin witnessA6).singularValues i).card = 1 ∧
    involPosSignCount ε₁ ε₂ = 1 ∧ involNegSignCount ε₁ ε₂ = 1 ∧
    (U : Matrix (Fin 6) (Fin 6) ℂ) = (V : Matrix (Fin 6) (Fin 6) ℂ) * involT 1 1 1 1 rfl ε₁ ε₂ ∧
    witnessA6 = (U : Matrix (Fin 6) (Fin 6) ℂ) * involSigma 1 1 1 1 rfl s *
      (V : Matrix (Fin 6) (Fin 6) ℂ)ᴴ ∧
    witnessA6 = (V : Matrix (Fin 6) (Fin 6) ℂ) * involTSigma 1 1 1 1 rfl s ε₁ ε₂ *
      (V : Matrix (Fin 6) (Fin 6) ℂ)ᴴ ∧
    witnessA6 = involZ 1 1 1 1 rfl V s * involT 1 1 1 1 rfl ε₁ ε₂ * (involZ 1 1 1 1 rfl V s)⁻¹ ∧
    witnessA6.charpoly = (X + 1) ^ 3 * (X - 1) ^ 3 ∧
    IsConj witnessA6 (diagonal fun i : Fin 6 ↦ if (i : ℕ) < 3 then (-1 : ℂ) else 1) := by
  dsimp only
  let s : Fin 1 → ℝ := ![(2 : ℝ)]
  let ε₁ : Fin 1 → ℝ := ![(1 : ℝ)]
  let ε₂ : Fin 1 → ℝ := ![(-1 : ℝ)]
  have hs_pos : ∀ j : Fin 1, 0 < s j := fun j ↦ by fin_cases j; norm_num [s]
  have hε₁ : ∀ i : Fin 1, ε₁ i = 1 ∨ ε₁ i = -1 := fun i ↦ by fin_cases i; exact Or.inl rfl
  have hε₂ : ∀ i : Fin 1, ε₂ i = 1 ∨ ε₂ i = -1 := fun i ↦ by fin_cases i; exact Or.inr rfl
  let U : unitaryGroup (Fin 6) ℂ :=
    ⟨involT 1 1 1 1 rfl ε₁ ε₂, involT_mem_unitaryGroup 1 1 1 1 rfl hε₁ hε₂⟩
  let V : unitaryGroup (Fin 6) ℂ := 1
  have hUV : (U : Matrix (Fin 6) (Fin 6) ℂ) =
      (V : Matrix (Fin 6) (Fin 6) ℂ) * involT 1 1 1 1 rfl ε₁ ε₂ := by simp [U, V]
  have hA_svd : witnessA6 = (U : Matrix (Fin 6) (Fin 6) ℂ) * involSigma 1 1 1 1 rfl s *
      (V : Matrix (Fin 6) (Fin 6) ℂ)ᴴ := by
    rw [witnessA6_def, involTSigma_def]; simp [U, V, s, ε₁, ε₂]
  obtain ⟨hTS, _, _, hA_inv, hZ_eq, _, hch2, hdiag⟩ :=
    involCanonicalSVD_cor1 (μ := 1) rfl hs_pos hε₁ hε₂ hUV hA_svd
  have hpos1 : involPosSignCount ε₁ ε₂ = 1 := by
    rw [involPosSignCount_eq]; simp [ε₁, ε₂]; norm_num
  have hneg1 : involNegSignCount ε₁ ε₂ = 1 := by
    have htot := involPosSignCount_add_involNegSignCount hε₁ hε₂; omega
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
  have hnonnormal : witnessA6ᴴ * witnessA6 ≠ witnessA6 * witnessA6ᴴ := by
    intro h
    have hA_val : ∀ i j : Fin 6, witnessA6 i j =
        if involSwapPerm 1 1 1 1 (e.symm i) = e.symm j then
          (involSignVec ε₁ ε₂ (e.symm i) : ℂ) * (involSigmaVec s (e.symm j) : ℂ)
        else 0 := fun i j ↦ by
      rw [witnessA6_def, involTSigma_def, involSigma_def, mul_diagonal, involT_apply]
      dsimp only [e]; split_ifs <;> simp [s, ε₁, ε₂]
    have hA_entry : ∀ j : Fin 6, witnessA6 j 0 = if j = 3 then (2 : ℂ) else 0 := fun j ↦ by
      fin_cases j <;>
        simp [hA_val, he0, he1, he2, he3, he4, he5, involSwapPerm_1, involSwapPerm_2,
          involSwapPerm_3, involSwapPerm_4, involSwapPerm_5, involSwapPerm_6, involSignVec_4,
          involSigmaVec_1, s]
    have hA_row0 : ∀ j : Fin 6, witnessA6 0 j = if j = 3 then ((2 : ℝ)⁻¹ : ℂ) else 0 := fun j ↦ by
      fin_cases j <;>
        simp [hA_val, he0, he1, he2, he3, he4, he5, involSwapPerm_1, involSignVec_1,
          involSigmaVec_4, s]
    have hL : (witnessA6ᴴ * witnessA6) 0 0 = 4 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 3]
      · simp [conjTranspose_apply, hA_entry]; norm_num
      · intro j _ hj; simp [conjTranspose_apply, hA_entry, hj]
      · simp
    have hR : (witnessA6 * witnessA6ᴴ) 0 0 = ((4 : ℝ)⁻¹ : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 3]
      · simp [conjTranspose_apply, hA_row0]; norm_num
      · intro j _ hj; simp [conjTranspose_apply, hA_row0, hj]
      · simp
    have h00' := congr_fun₂ h 0 0; rw [hL, hR] at h00'; norm_num at h00'
  let π : Equiv.Perm (Fin 6) := Equiv.swap 3 5
  let Pπ : unitaryGroup (Fin 6) ℂ := ⟨π.permMatrix ℂ, permMatrix_mem_unitary π⟩
  let dOrd : Fin 6 → ℝ := ![2, 1, 1, 1, 1, (2 : ℝ)⁻¹]
  have hdOrd_nonneg : ∀ i, 0 ≤ dOrd i := fun i ↦ by fin_cases i <;> norm_num [dOrd]
  have hdOrd_anti : Antitone dOrd := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [dOrd] <;> norm_num
  have hA_ord : witnessA6 = ((U * Pπ : unitaryGroup (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ) *
      diagonal (fun i ↦ (dOrd i : ℂ)) * (Pπ : Matrix (Fin 6) (Fin 6) ℂ)ᴴ := by
    have hsig_eq : involSigma 1 1 1 1 rfl s =
        (Pπ : Matrix (Fin 6) (Fin 6) ℂ) * diagonal (fun i ↦ (dOrd i : ℂ)) *
          (Pπ : Matrix (Fin 6) (Fin 6) ℂ)ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [involSigma_def, e, he0, he1, he2, he3, he4, he5,
          involSigmaVec_1, involSigmaVec_2, involSigmaVec_3, involSigmaVec_4,
          involSigmaVec_5, involSigmaVec_6, s, dOrd, Pπ, π,
          Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_def,
          Matrix.mul_apply, Fin.sum_univ_six, Option.mem_def]
    rw [hA_svd, hsig_eq, show (V : Matrix (Fin 6) (Fin 6) ℂ) = 1 from rfl,
      Matrix.conjTranspose_one, Matrix.mul_one, UnitaryGroup.mul_val]; simp only [Matrix.mul_assoc]
  have hsv_eq : ∀ i : Fin 6, (toEuclideanLin witnessA6).singularValues i = dOrd i :=
    singularValues_eq_of_ordered_svd hdOrd_nonneg hdOrd_anti hA_ord
  have hν_eq : (Finset.univ.filter fun i : Fin 6 ↦
      1 < (toEuclideanLin witnessA6).singularValues i).card = 1 := by
    have hf : Finset.univ.filter (fun i : Fin 6 ↦ 1 < (toEuclideanLin witnessA6).singularValues i) =
        {0} := by ext i; fin_cases i <;> simp [hsv_eq, dOrd]; norm_num
    rw [hf, Finset.card_singleton]
  rw [hpos1, hneg1] at hch2; rw [hneg1] at hdiag
  exact ⟨hA_inv, hnonnormal, hν_eq, hpos1, hneg1, hUV, hA_svd, hTS, hZ_eq, hch2, hdiag⟩

end Witness6x6

end Papers.arxiv_1905_11106
