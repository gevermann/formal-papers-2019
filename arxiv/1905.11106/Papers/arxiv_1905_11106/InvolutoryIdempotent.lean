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

public import Papers.arxiv_1905_11106.Householder
public import Papers.arxiv_1905_11106.InvolutorySVD

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Involutory Matrices: Explicit SVDs of Associated Idempotent Projectors

Section 2 Remark (lines 477–578) of Heike Faßbender and Martin Halwaß, *"On the singular value
decomposition of (skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106`), under
standard Lean axioms.

Given a canonical SVD `A = V * involTSigma ... * Vᴴ` of an involutory matrix `A`, the associated
idempotent spectral projectors `B₊ = idempotentPlus A = (1/2) • (1 + A)` and
`B₋ = idempotentMinus A = (1/2) • (1 - A)` rewrite as
`B₊ = (1/2) • (V * T * (T + Σ) * Vᴴ)` and `B₋ = (1/2) • (V * T * (T - Σ) * Vᴴ)`.
Real orthogonal block permutations `P₁`, `P₂` reduce `T ± Σ` to a block-diagonal real symmetric
matrix with `2 × 2` blocks `[[±σ_j, 1], [1, ±σ_j⁻¹]]`, `[[±1, 1], [1, ±1]]`, and `1 × 1` blocks
`D_δ ± I_δ`, `E_η ± I_η`, which are then orthogonally diagonalized by real orthogonal matrices
`X₊` and `X₋` to yield explicit SVDs of `B₊` and `B₋`.

## Repairs to compiled source typos

1. **Sign of the `2 × 2` orthogonal diagonalizer in the `+` case (lines 542–548)**:
   With `c = √(σ / (σ + σ⁻¹))` and `s = c / σ`, the source matrix `[[c, s], [-s, c]]` conjugates
   `diag(+(σ + σ⁻¹), 0)` to `[[σ, -1], [-1, σ⁻¹]]` rather than `[[σ, 1], [1, σ⁻¹]]`; using its
   transpose `[[c, -s], [s, c]]` gives the exact identity for `+`, while `[[c, s], [-s, c]]` works
   verbatim for `-`.
2. **Sign and nonnegativity in the `T - Σ` SVD (lines 570–574)**:
   Setting `Y = -X` flips the sign of *all* diagonal blocks, so `T - Σ` factors as
   `(P₁ * P₂ * X₋) * diag(Ŝ, Î, I_δ - D_δ, I_η - E_η) * (P₁ * P₂ * (-X₋))ᵀ`, with nonnegative
   diagonal blocks `I_δ - D_δ` and `I_η - E_η` (entries in `{0, 2}` rather than `{-2, 0}`).

## Main declarations

- `idempotentPlus_eq_half_V_T_add_sigma` and `idempotentMinus_eq_half_V_T_sub_sigma`.
- `idempGroupedEquiv`, `idempInterlacedEquiv`, `idempPermP1`, `idempPermP2`,
  `idempPermP1_transpose_mul_involTReal_add_sigma`,
  `idempPermP1_transpose_mul_involTReal_sub_sigma`,
  `idempPermP12_transpose_mul_involTReal_add_sigma`, and
  `idempPermP12_transpose_mul_involTReal_sub_sigma`.
- `idempBlock2Plus`, `idempBlock2Minus`, `idempOrtho2Plus`, `idempOrtho2Minus`,
  `idempOrtho2Plus_mul_diag_mul_transpose`, `idempOrtho2Minus_mul_diag_mul_transpose`,
  `idempOrthoXPlus`, `idempOrthoXMinus`, `idempOrthoXPlus_diag_involTReal_add_sigma`, and
  `idempOrthoXMinus_diag_involTReal_sub_sigma`.
- `idempSVDPlusU`, `idempSVDPlusV`, `idempSVDPlusSigmaVec`, `idempSVDPlus_eq`,
  `idempSVDMinusU`, `idempSVDMinusV`, `idempSVDMinusSigmaVec`, `idempSVDMinus_eq`,
  `IsInvolutory.exists_idempotentPlus_and_idempotentMinus_svd`, and
  `witnessA6_idempotentPlus_and_idempotentMinus_svd`.
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix
open scoped ComplexOrder

section Helpers

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.property

private lemma orthogonal_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (P : orthogonalGroup n ℝ) : (P : Matrix n n ℝ) * (P : Matrix n n ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp P.property

private lemma map_ofReal_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_add {m n : Type*} (A B : Matrix m n ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by ext i j; simp

private lemma map_ofReal_sub {m n : Type*} (A B : Matrix m n ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by ext i j; simp

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by ext i j; simp [conjTranspose_apply]

private lemma map_ofReal_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (diagonal d).map Complex.ofReal = diagonal fun i ↦ (d i : ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private def unitaryOfOrthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (P : orthogonalGroup n ℝ) : unitaryGroup n ℂ :=
  ⟨(P : Matrix n n ℝ).map Complex.ofReal, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, map_ofReal_conjTranspose, ← map_ofReal_mul,
      orthogonal_mul_transpose P, map_ofReal_one]⟩

private lemma reindex_perm_mem_orthogonalGroup {α : Type*} [DecidableEq α] {n : ℕ}
    (e₁ e₂ : α ≃ Fin n) :
    Matrix.reindex e₁ e₂ (1 : Matrix α α ℝ) ∈ orthogonalGroup (Fin n) ℝ := by
  have : Finite α := Finite.of_equiv (Fin n) e₁.symm
  let _ : Fintype α := Fintype.ofFinite α
  rw [mem_orthogonalGroup_iff, reindex_apply, transpose_submatrix, transpose_one,
    submatrix_mul_equiv, Matrix.mul_one, submatrix_one_equiv]

private lemma multiset_singularValues_eq_of_unitary_svd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {U V : unitaryGroup (Fin n) ℂ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    Finset.univ.val.map (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) =
      Finset.univ.val.map d := by
  let π : Equiv.Perm (Fin n) := Tuple.sortDesc d
  have hπ_eq : ∀ k : Fin n, (toEuclideanLin A).singularValues k = d (π k) := fun k ↦ by
    have hU := Matrix.singularValues_toEuclideanLin_unitary_mul
      (diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) U
    have hV := Matrix.singularValues_toEuclideanLin_mul_unitary
      (diagonal (fun i ↦ (d i : ℂ))) (star V)
    have hSV : (toEuclideanLin A).singularValues k =
        (toEuclideanLin (diagonal fun i ↦ (d i : ℂ))).singularValues k := by
      rw [hA, Matrix.mul_assoc, hU]
      have hVs : ((star V : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
      rw [← hVs, hV]
    have hnorm (j : Fin n) : ‖(d j : ℂ)‖ = d j := Complex.norm_of_nonneg (hd j)
    have hanti : Antitone fun i : Fin n ↦ ‖(d (π i) : ℂ)‖ := fun i j hij ↦ by
      dsimp only; rw [hnorm, hnorm]; exact Tuple.antitone_sortDesc d hij
    have hdiag := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℂ)
      (fun i ↦ (d i : ℂ)) π hanti k
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at hdiag
    rw [hSV, hdiag, hnorm]
  have hperm : Multiset.map (⇑π) Finset.univ.val = Finset.univ.val :=
    congrArg Finset.val (Finset.univ_map_equiv_to_embedding π)
  rw [show (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) = d ∘ π from funext hπ_eq,
    ← Multiset.map_map, hperm]

private lemma involTBlock_entry {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (x y : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    involTBlock ν μ δ η ε₁ ε₂ x y =
      if involSwapPerm ν μ δ η x = y then involSignVec ε₁ ε₂ x else 0 := rfl

private lemma involSigmaVec_1 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inl j) = s j := rfl
private lemma involSigmaVec_2 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inl j)) = 1 := rfl
private lemma involSigmaVec_3 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin δ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inr (Sum.inl i))) = 1 := rfl
private lemma involSigmaVec_4 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inr (.inr (.inr (.inl j)))) = (s j)⁻¹ := rfl
private lemma involSigmaVec_5 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inr (.inr (.inr (.inr (.inl j))))) = 1 := rfl
private lemma involSigmaVec_6 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin η) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (.inr (.inr (.inr (.inr (.inr i))))) = 1 := rfl
private lemma involSwapPerm_1 (ν μ δ η : ℕ) (j : Fin ν) :
    involSwapPerm ν μ δ η (.inl j) = .inr (.inr (.inr (.inl j))) := rfl
private lemma involSwapPerm_2 (ν μ δ η : ℕ) (j : Fin μ) :
    involSwapPerm ν μ δ η (.inr (.inl j)) = .inr (.inr (.inr (.inr (.inl j)))) := rfl
private lemma involSwapPerm_3 (ν μ δ η : ℕ) (i : Fin δ) :
    involSwapPerm ν μ δ η (.inr (.inr (.inl i))) = .inr (.inr (.inl i)) := rfl
private lemma involSwapPerm_4 (ν μ δ η : ℕ) (j : Fin ν) :
    involSwapPerm ν μ δ η (.inr (.inr (.inr (.inl j)))) = .inl j := rfl
private lemma involSwapPerm_5 (ν μ δ η : ℕ) (j : Fin μ) :
    involSwapPerm ν μ δ η (.inr (.inr (.inr (.inr (.inl j))))) = .inr (.inl j) := rfl
private lemma involSwapPerm_6 (ν μ δ η : ℕ) (i : Fin η) :
    involSwapPerm ν μ δ η (.inr (.inr (.inr (.inr (.inr i))))) =
      .inr (.inr (.inr (.inr (.inr i)))) := rfl
private lemma involSignVec_1 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (j : Fin ν) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (.inl j) = 1 := rfl
private lemma involSignVec_2 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (j : Fin μ) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (.inr (.inl j)) = 1 := rfl
private lemma involSignVec_3 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i : Fin δ) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (.inr (.inr (.inl i))) = ε₁ i := rfl
private lemma involSignVec_4 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (j : Fin ν) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (.inr (.inr (.inr (.inl j)))) = 1 := rfl
private lemma involSignVec_5 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (j : Fin μ) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (.inr (.inr (.inr (.inr (.inl j))))) = 1 := rfl
private lemma involSignVec_6 {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i : Fin η) :
    involSignVec (ν := ν) (μ := μ) ε₁ ε₂ (.inr (.inr (.inr (.inr (.inr i))))) = ε₂ i := rfl

end Helpers

/-! ### 1. Algebraic Reduction `B = (1/2) • (V * T * (T ± Σ) * Vᴴ)` (lines 478–501) -/

section AlgebraicReduction

/-- Given `A = V * involTSigma ... * Vᴴ`, the `+1`-idempotent projector `idempotentPlus A`
rewrites as `((2 : ℂ)⁻¹) • (V * T * (T + Σ) * Vᴴ)` using `T * T = 1` (line 479). -/
theorem idempotentPlus_eq_half_V_T_add_sigma {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hA : A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    idempotentPlus A = ((2 : ℂ)⁻¹) •
      ((V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ *
        (involT ν μ δ η h ε₁ ε₂ + involSigma ν μ δ η h s) *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
  have hTsq : involT ν μ δ η h ε₁ ε₂ * involT ν μ δ η h ε₁ ε₂ = 1 :=
    (involT_isInvolutory ν μ δ η h hε₁ hε₂).mul_self
  rw [idempotentPlus_def, hA, involTSigma_def]
  congr 1
  calc (1 : Matrix (Fin n) (Fin n) ℂ) + (V : Matrix (Fin n) (Fin n) ℂ) *
          (involT ν μ δ η h ε₁ ε₂ * involSigma ν μ δ η h s) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ
      = (V : Matrix (Fin n) (Fin n) ℂ) *
          (1 + involT ν μ δ η h ε₁ ε₂ * involSigma ν μ δ η h s) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, unitary_mul_conj V]
    _ = (V : Matrix (Fin n) (Fin n) ℂ) *
          (involT ν μ δ η h ε₁ ε₂ * (involT ν μ δ η h ε₁ ε₂ + involSigma ν μ δ η h s)) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        congr 2; rw [Matrix.mul_add, hTsq]
    _ = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ *
          (involT ν μ δ η h ε₁ ε₂ + involSigma ν μ δ η h s) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by simp only [Matrix.mul_assoc]

/-- Given `A = V * involTSigma ... * Vᴴ`, the `(-1)`-idempotent projector `idempotentMinus A`
rewrites as `((2 : ℂ)⁻¹) • (V * T * (T - Σ) * Vᴴ)` using `T * T = 1` (line 479). -/
theorem idempotentMinus_eq_half_V_T_sub_sigma {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hA : A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    idempotentMinus A = ((2 : ℂ)⁻¹) •
      ((V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ *
        (involT ν μ δ η h ε₁ ε₂ - involSigma ν μ δ η h s) *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
  have hTsq : involT ν μ δ η h ε₁ ε₂ * involT ν μ δ η h ε₁ ε₂ = 1 :=
    (involT_isInvolutory ν μ δ η h hε₁ hε₂).mul_self
  rw [idempotentMinus_def, hA, involTSigma_def]
  congr 1
  calc (1 : Matrix (Fin n) (Fin n) ℂ) - (V : Matrix (Fin n) (Fin n) ℂ) *
          (involT ν μ δ η h ε₁ ε₂ * involSigma ν μ δ η h s) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ
      = (V : Matrix (Fin n) (Fin n) ℂ) *
          (1 - involT ν μ δ η h ε₁ ε₂ * involSigma ν μ δ η h s) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_mul_conj V]
    _ = (V : Matrix (Fin n) (Fin n) ℂ) *
          (involT ν μ δ η h ε₁ ε₂ * (involT ν μ δ η h ε₁ ε₂ - involSigma ν μ δ η h s)) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        congr 2; rw [Matrix.mul_sub, hTsq]
    _ = (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ *
          (involT ν μ δ η h ε₁ ε₂ - involSigma ν μ δ η h s) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by simp only [Matrix.mul_assoc]

end AlgebraicReduction

/-! ### 2. Block Permutation Matrices `P₁` and `P₂` (lines 502–539) -/

section BlockPermutations

/-- Grouped six-block index equivalence splitting `Fin n` into blocks `(ν, ν, μ, μ, δ, η)`. -/
def idempGroupedEquiv (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η ≃ Fin n :=
  let e1 : Fin δ ⊕ Fin η ≃ Fin (δ + η) := finSumFinEquiv
  let e2 : Fin μ ⊕ Fin (δ + η) ≃ Fin (μ + (δ + η)) := finSumFinEquiv
  let e3 : Fin μ ⊕ Fin (μ + (δ + η)) ≃ Fin (μ + (μ + (δ + η))) := finSumFinEquiv
  let e4 : Fin ν ⊕ Fin (μ + (μ + (δ + η))) ≃ Fin (ν + (μ + (μ + (δ + η)))) := finSumFinEquiv
  let e5 : Fin ν ⊕ Fin (ν + (μ + (μ + (δ + η)))) ≃ Fin (ν + (ν + (μ + (μ + (δ + η))))) :=
    finSumFinEquiv
  (Equiv.sumCongr (.refl _) (.sumCongr (.refl _) (.sumCongr (.refl _) (.sumCongr (.refl _) e1))))
    |>.trans ((Equiv.sumCongr (.refl _) (.sumCongr (.refl _) (.sumCongr (.refl _) e2)))
      |>.trans ((Equiv.sumCongr (.refl _) (.sumCongr (.refl _) e3))
        |>.trans ((Equiv.sumCongr (.refl _) e4).trans (e5.trans (finCongr (by omega))))))

/-- Interlaced block index equivalence splitting `Fin n` into `Fin ν × Fin 2`, `Fin μ × Fin 2`,
`Fin δ`, and `Fin η`. -/
def idempInterlacedEquiv (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η ≃ Fin n :=
  let e1 : Fin δ ⊕ Fin η ≃ Fin (δ + η) := finSumFinEquiv
  let e2 : (Fin μ × Fin 2) ⊕ Fin (δ + η) ≃ Fin (μ * 2 + (δ + η)) :=
    (Equiv.sumCongr finProdFinEquiv (.refl _)).trans finSumFinEquiv
  let e3 : (Fin ν × Fin 2) ⊕ Fin (μ * 2 + (δ + η)) ≃ Fin (ν * 2 + (μ * 2 + (δ + η))) :=
    (Equiv.sumCongr finProdFinEquiv (.refl _)).trans finSumFinEquiv
  (Equiv.sumCongr (.refl _) (.sumCongr (.refl _) e1)).trans
    ((Equiv.sumCongr (.refl _) e2).trans (e3.trans (finCongr (by omega))))

/-- Index map from the canonical six-block layout `(ν, μ, δ, ν, μ, η)` to the grouped layout
`(ν, ν, μ, μ, δ, η)` underlying `P₁` (lines 503–511). -/
def idempP1IndexEquiv (ν μ δ η : ℕ) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η ≃
      Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η where
  toFun
    | .inl i => .inl i
    | .inr (.inl i) => .inr (.inr (.inl i))
    | .inr (.inr (.inl i)) => .inr (.inr (.inr (.inr (.inl i))))
    | .inr (.inr (.inr (.inl i))) => .inr (.inl i)
    | .inr (.inr (.inr (.inr (.inl i)))) => .inr (.inr (.inr (.inl i)))
    | .inr (.inr (.inr (.inr (.inr i)))) => .inr (.inr (.inr (.inr (.inr i))))
  invFun
    | .inl i => .inl i
    | .inr (.inl i) => .inr (.inr (.inr (.inl i)))
    | .inr (.inr (.inl i)) => .inr (.inl i)
    | .inr (.inr (.inr (.inl i))) => .inr (.inr (.inr (.inr (.inl i))))
    | .inr (.inr (.inr (.inr (.inl i)))) => .inr (.inr (.inl i))
    | .inr (.inr (.inr (.inr (.inr i)))) => .inr (.inr (.inr (.inr (.inr i))))
  left_inv x := by rcases x with i | (i | (i | (i | (i | i)))) <;> rfl
  right_inv y := by rcases y with i | (i | (i | (i | (i | i)))) <;> rfl

/-- Index map from the grouped layout `(ν, ν, μ, μ, δ, η)` to the interlaced layout
`((Fin ν × Fin 2), (Fin μ × Fin 2), δ, η)` underlying `P₂` (lines 524–538). -/
def idempP2IndexEquiv (ν μ δ η : ℕ) :
    Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η ≃
      (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η where
  toFun
    | .inl i => .inl (i, 0)
    | .inr (.inl i) => .inl (i, 1)
    | .inr (.inr (.inl i)) => .inr (.inl (i, 0))
    | .inr (.inr (.inr (.inl i))) => .inr (.inl (i, 1))
    | .inr (.inr (.inr (.inr (.inl i)))) => .inr (.inr (.inl i))
    | .inr (.inr (.inr (.inr (.inr i)))) => .inr (.inr (.inr i))
  invFun
    | .inl (i, b) => if b = 0 then .inl i else .inr (.inl i)
    | .inr (.inl (i, b)) => if b = 0 then .inr (.inr (.inl i)) else .inr (.inr (.inr (.inl i)))
    | .inr (.inr (.inl i)) => .inr (.inr (.inr (.inr (.inl i))))
    | .inr (.inr (.inr i)) => .inr (.inr (.inr (.inr (.inr i))))
  left_inv x := by rcases x with i | (i | (i | (i | (i | i)))) <;> rfl
  right_inv y := by
    rcases y with ⟨i, b⟩ | (⟨i, b⟩ | (i | i))
    · fin_cases b <;> rfl
    · fin_cases b <;> rfl
    · rfl
    · rfl

/-- Real orthogonal permutation matrix `P₁` grouping `(ν, μ, δ, ν, μ, η)` into
`(ν, ν, μ, μ, δ, η)` (lines 503–511). -/
def idempPermP1 (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.reindex (involBlockEquiv ν μ δ η h)
      ((idempP1IndexEquiv ν μ δ η).trans (idempGroupedEquiv ν μ δ η h)) (1 : Matrix _ _ ℝ),
    reindex_perm_mem_orthogonalGroup _ _⟩

/-- Definitional expansion of `(idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)`. -/
theorem coe_idempPermP1_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex (involBlockEquiv ν μ δ η h)
        ((idempP1IndexEquiv ν μ δ η).trans (idempGroupedEquiv ν μ δ η h)) (1 : Matrix _ _ ℝ) := by
  rfl

/-- Real orthogonal permutation matrix `P₂` interlacing `(ν, ν, μ, μ, δ, η)` into
`((Fin ν × Fin 2), (Fin μ × Fin 2), δ, η)` (lines 524–538). -/
def idempPermP2 (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.reindex (idempGroupedEquiv ν μ δ η h)
      ((idempP2IndexEquiv ν μ δ η).trans (idempInterlacedEquiv ν μ δ η h)) (1 : Matrix _ _ ℝ),
    reindex_perm_mem_orthogonalGroup _ _⟩

/-- Definitional expansion of `(idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)`. -/
theorem coe_idempPermP2_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex (idempGroupedEquiv ν μ δ η h)
        ((idempP2IndexEquiv ν μ δ η).trans (idempInterlacedEquiv ν μ δ η h))
        (1 : Matrix _ _ ℝ) := by rfl

/-- Product `P₁ * P₂` directly reindexes from the canonical six-block layout to the interlaced
block layout. -/
theorem idempPermP1_mul_idempPermP2 (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex (involBlockEquiv ν μ δ η h)
        (((idempP1IndexEquiv ν μ δ η).trans (idempP2IndexEquiv ν μ δ η)).trans
          (idempInterlacedEquiv ν μ δ η h)) (1 : Matrix _ _ ℝ) := by
  let e0 := involBlockEquiv ν μ δ η h
  let e1 := idempGroupedEquiv ν μ δ η h
  let e2 := idempInterlacedEquiv ν μ δ η h
  let g1 := idempP1IndexEquiv ν μ δ η
  let g2 := idempP2IndexEquiv ν μ δ η
  rw [coe_idempPermP1_def, coe_idempPermP2_def]
  change Matrix.reindex e0 (g1.trans e1) (1 : Matrix _ _ ℝ) *
      Matrix.reindex e1 (g2.trans e2) (1 : Matrix _ _ ℝ) =
    Matrix.reindex e0 ((g1.trans g2).trans e2) (1 : Matrix _ _ ℝ)
  ext i j
  rw [Matrix.mul_apply, ← e1.sum_comp]
  simp only [reindex_apply, submatrix_apply, Matrix.one_apply, Equiv.symm_trans_apply,
    Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (g2.symm (e2.symm j))]
  · by_cases hij : e0.symm i = g1.symm (g2.symm (e2.symm j)) <;> simp [hij]
  · intro x _ hx; simp [hx]
  · simp

/-- Real `2 × 2` symmetric block `[[+σ, 1], [1, +σ⁻¹]]` in `(P₁ P₂)ᵀ (T + Σ) (P₁ P₂)`. -/
noncomputable def idempBlock2Plus (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ, 1; 1, σ⁻¹]

/-- Definitional expansion of `idempBlock2Plus`. -/
theorem idempBlock2Plus_def (σ : ℝ) : idempBlock2Plus σ = !![σ, 1; 1, σ⁻¹] := by rfl

/-- Real `2 × 2` symmetric block `[[-σ, 1], [1, -σ⁻¹]]` in `(P₁ P₂)ᵀ (T - Σ) (P₁ P₂)`. -/
noncomputable def idempBlock2Minus (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-σ, 1; 1, -σ⁻¹]

/-- Definitional expansion of `idempBlock2Minus`. -/
theorem idempBlock2Minus_def (σ : ℝ) : idempBlock2Minus σ = !![-σ, 1; 1, -σ⁻¹] := by rfl

/-- Grouped six-block form of `P₁ᵀ * (T + Σ) * P₁` on
`Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η` (lines 514–522). -/
noncomputable def idempGroupedBlockPlus {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Matrix (Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η)
      (Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl i, .inl j => if i = j then s i else 0
    | .inl i, .inr (.inl j) => if i = j then 1 else 0
    | .inr (.inl i), .inl j => if i = j then 1 else 0
    | .inr (.inl i), .inr (.inl j) => if i = j then (s i)⁻¹ else 0
    | .inr (.inr (.inl i)), .inr (.inr (.inl j)) => if i = j then 1 else 0
    | .inr (.inr (.inl i)), .inr (.inr (.inr (.inl j))) => if i = j then 1 else 0
    | .inr (.inr (.inr (.inl i))), .inr (.inr (.inl j)) => if i = j then 1 else 0
    | .inr (.inr (.inr (.inl i))), .inr (.inr (.inr (.inl j))) => if i = j then 1 else 0
    | .inr (.inr (.inr (.inr (.inl i)))), .inr (.inr (.inr (.inr (.inl j)))) =>
        if i = j then ε₁ i + 1 else 0
    | .inr (.inr (.inr (.inr (.inr i)))), .inr (.inr (.inr (.inr (.inr j)))) =>
        if i = j then ε₂ i + 1 else 0
    | _, _ => 0

/-- Grouped six-block form of `P₁ᵀ * (T - Σ) * P₁` on
`Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η` (lines 514–522). -/
noncomputable def idempGroupedBlockMinus {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Matrix (Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η)
      (Fin ν ⊕ Fin ν ⊕ Fin μ ⊕ Fin μ ⊕ Fin δ ⊕ Fin η) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl i, .inl j => if i = j then -s i else 0
    | .inl i, .inr (.inl j) => if i = j then 1 else 0
    | .inr (.inl i), .inl j => if i = j then 1 else 0
    | .inr (.inl i), .inr (.inl j) => if i = j then -(s i)⁻¹ else 0
    | .inr (.inr (.inl i)), .inr (.inr (.inl j)) => if i = j then -1 else 0
    | .inr (.inr (.inl i)), .inr (.inr (.inr (.inl j))) => if i = j then 1 else 0
    | .inr (.inr (.inr (.inl i))), .inr (.inr (.inl j)) => if i = j then 1 else 0
    | .inr (.inr (.inr (.inl i))), .inr (.inr (.inr (.inl j))) => if i = j then -1 else 0
    | .inr (.inr (.inr (.inr (.inl i)))), .inr (.inr (.inr (.inr (.inl j)))) =>
        if i = j then ε₁ i - 1 else 0
    | .inr (.inr (.inr (.inr (.inr i)))), .inr (.inr (.inr (.inr (.inr j)))) =>
        if i = j then ε₂ i - 1 else 0
    | _, _ => 0

/-- Interlaced block-diagonal matrix `diag(S̃₊, Ĩ₊, D_δ + I_δ, E_η + I_η)` on
`(Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η` (lines 527–538). -/
noncomputable def idempInterlacedBlockPlus {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Matrix ((Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η)
      ((Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl (i, a), .inl (j, b) => if i = j then idempBlock2Plus (s i) a b else 0
    | .inr (.inl (i, a)), .inr (.inl (j, b)) => if i = j then idempBlock2Plus 1 a b else 0
    | .inr (.inr (.inl i)), .inr (.inr (.inl j)) => if i = j then ε₁ i + 1 else 0
    | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => if i = j then ε₂ i + 1 else 0
    | _, _ => 0

/-- Interlaced block-diagonal matrix `diag(S̃₋, Ĩ₋, D_δ - I_δ, E_η - I_η)` on
`(Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η` (lines 527–538). -/
noncomputable def idempInterlacedBlockMinus {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Matrix ((Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η)
      ((Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl (i, a), .inl (j, b) => if i = j then idempBlock2Minus (s i) a b else 0
    | .inr (.inl (i, a)), .inr (.inl (j, b)) => if i = j then idempBlock2Minus 1 a b else 0
    | .inr (.inr (.inl i)), .inr (.inr (.inl j)) => if i = j then ε₁ i - 1 else 0
    | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => if i = j then ε₂ i - 1 else 0
    | _, _ => 0

private lemma reindex_perm_conj {α β : Type*} [DecidableEq α] {n : ℕ}
    (eA : α ≃ Fin n) (eB : β ≃ Fin n) (g : α ≃ β) (M : Matrix α α ℝ) :
    (Matrix.reindex eA (g.trans eB) (1 : Matrix α α ℝ))ᵀ *
        Matrix.reindex eA eA M *
        Matrix.reindex eA (g.trans eB) (1 : Matrix α α ℝ) =
      Matrix.reindex eB eB (Matrix.reindex g g M) := by
  have : Finite α := Finite.of_equiv (Fin n) eA.symm
  let _ : Fintype α := Fintype.ofFinite α
  rw [reindex_apply, reindex_apply, reindex_apply, reindex_apply, transpose_submatrix,
    transpose_one, submatrix_mul_equiv, Matrix.one_mul, submatrix_mul_equiv, Matrix.mul_one]
  ext i j
  simp only [submatrix_apply, Equiv.symm_trans_apply]

private lemma involTReal_add_sigma_reindex (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s =
      Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
        (involTBlock ν μ δ η ε₁ ε₂ + diagonal (involSigmaVec s)) := by
  rw [involTReal_def, involSigmaReal_def]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [reindex_apply, submatrix_apply]
  · have hne : (involBlockEquiv ν μ δ η h).symm i ≠ (involBlockEquiv ν μ δ η h).symm j :=
      (involBlockEquiv ν μ δ η h).symm.injective.ne hij
    simp [reindex_apply, submatrix_apply, hij, hne]

private lemma involTReal_sub_sigma_reindex (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s =
      Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
        (involTBlock ν μ δ η ε₁ ε₂ - diagonal (involSigmaVec s)) := by
  rw [involTReal_def, involSigmaReal_def]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [reindex_apply, submatrix_apply]
  · have hne : (involBlockEquiv ν μ δ η h).symm i ≠ (involBlockEquiv ν μ δ η h).symm j :=
      (involBlockEquiv ν μ δ η h).symm.injective.ne hij
    simp [reindex_apply, submatrix_apply, hij, hne]

@[simp] private lemma idempP1_symm_1 {ν μ δ η : ℕ} (i : Fin ν) :
    (idempP1IndexEquiv ν μ δ η).symm (.inl i) = .inl i := rfl
@[simp] private lemma idempP1_symm_2 {ν μ δ η : ℕ} (i : Fin ν) :
    (idempP1IndexEquiv ν μ δ η).symm (.inr (.inl i)) = .inr (.inr (.inr (.inl i))) := rfl
@[simp] private lemma idempP1_symm_3 {ν μ δ η : ℕ} (i : Fin μ) :
    (idempP1IndexEquiv ν μ δ η).symm (.inr (.inr (.inl i))) = .inr (.inl i) := rfl
@[simp] private lemma idempP1_symm_4 {ν μ δ η : ℕ} (i : Fin μ) :
    (idempP1IndexEquiv ν μ δ η).symm (.inr (.inr (.inr (.inl i)))) =
      .inr (.inr (.inr (.inr (.inl i)))) := rfl
@[simp] private lemma idempP1_symm_5 {ν μ δ η : ℕ} (i : Fin δ) :
    (idempP1IndexEquiv ν μ δ η).symm (.inr (.inr (.inr (.inr (.inl i))))) =
      .inr (.inr (.inl i)) := rfl
@[simp] private lemma idempP1_symm_6 {ν μ δ η : ℕ} (i : Fin η) :
    (idempP1IndexEquiv ν μ δ η).symm (.inr (.inr (.inr (.inr (.inr i))))) =
      .inr (.inr (.inr (.inr (.inr i)))) := rfl

/-- First block permutation identity (lines 514–522, `+` case):
`P₁ᵀ * (involTReal + involSigmaReal) * P₁` equals the reindexed grouped block matrix. -/
theorem idempPermP1_transpose_mul_involTReal_add_sigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) *
        (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex (idempGroupedEquiv ν μ δ η h) (idempGroupedEquiv ν μ δ η h)
        (idempGroupedBlockPlus s ε₁ ε₂) := by
  rw [coe_idempPermP1_def, involTReal_add_sigma_reindex, reindex_perm_conj]
  congr 1; ext r c
  simp only [reindex_apply, submatrix_apply, Matrix.add_apply, involTBlock_entry, diagonal_apply]
  rcases r with i | (i | (i | (i | (i | i)))) <;>
    rcases c with j | (j | (j | (j | (j | j)))) <;>
    simp [idempGroupedBlockPlus, involSwapPerm_1, involSwapPerm_2, involSwapPerm_3,
      involSwapPerm_4, involSwapPerm_5, involSwapPerm_6, involSignVec_1, involSignVec_2,
      involSignVec_3, involSignVec_4, involSignVec_5, involSignVec_6, involSigmaVec_1,
      involSigmaVec_2, involSigmaVec_3, involSigmaVec_4, involSigmaVec_5, involSigmaVec_6] <;>
    split_ifs <;> simp

/-- First block permutation identity (lines 514–522, `-` case):
`P₁ᵀ * (involTReal - involSigmaReal) * P₁` equals the reindexed grouped block matrix. -/
theorem idempPermP1_transpose_mul_involTReal_sub_sigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) *
        (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex (idempGroupedEquiv ν μ δ η h) (idempGroupedEquiv ν μ δ η h)
        (idempGroupedBlockMinus s ε₁ ε₂) := by
  rw [coe_idempPermP1_def, involTReal_sub_sigma_reindex, reindex_perm_conj]
  congr 1; ext r c
  simp only [reindex_apply, submatrix_apply, Matrix.sub_apply, involTBlock_entry, diagonal_apply]
  rcases r with i | (i | (i | (i | (i | i)))) <;>
    rcases c with j | (j | (j | (j | (j | j)))) <;>
    simp [idempGroupedBlockMinus, involSwapPerm_1, involSwapPerm_2, involSwapPerm_3,
      involSwapPerm_4, involSwapPerm_5, involSwapPerm_6, involSignVec_1, involSignVec_2,
      involSignVec_3, involSignVec_4, involSignVec_5, involSignVec_6, involSigmaVec_1,
      involSigmaVec_2, involSigmaVec_3, involSigmaVec_4, involSigmaVec_5, involSigmaVec_6] <;>
    split_ifs <;> simp

/-- Combined block permutation identity (lines 531–538, `+` case):
`(P₁ * P₂)ᵀ * (involTReal + involSigmaReal) * (P₁ * P₂)` equals the reindexed interlaced
block-diagonal matrix with `2 × 2` blocks `idempBlock2Plus (s j)`, `idempBlock2Plus 1`, and
`1 × 1` blocks `D_δ + I_δ`, `E_η + I_η`. -/
theorem idempPermP12_transpose_mul_involTReal_add_sigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) *
        ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
          (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)) =
      Matrix.reindex (idempInterlacedEquiv ν μ δ η h) (idempInterlacedEquiv ν μ δ η h)
        (idempInterlacedBlockPlus s ε₁ ε₂) := by
  have hassoc :
      ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
          (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) *
        ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
          (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)) =
      (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) *
          (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hassoc, idempPermP1_transpose_mul_involTReal_add_sigma, coe_idempPermP2_def,
    reindex_perm_conj]
  congr 1; ext r c
  rcases r with ⟨i, a⟩ | (⟨i, a⟩ | (i | i)) <;> rcases c with ⟨j, b⟩ | (⟨j, b⟩ | (j | j)) <;>
    (try fin_cases a) <;> (try fin_cases b) <;>
    simp [idempInterlacedBlockPlus, idempGroupedBlockPlus, idempP2IndexEquiv, idempBlock2Plus,
      reindex_apply, submatrix_apply]

/-- Combined block permutation identity (lines 531–538, `-` case):
`(P₁ * P₂)ᵀ * (involTReal - involSigmaReal) * (P₁ * P₂)` equals the reindexed interlaced
block-diagonal matrix with `2 × 2` blocks `idempBlock2Minus (s j)`, `idempBlock2Minus 1`, and
`1 × 1` blocks `D_δ - I_δ`, `E_η - I_η`. -/
theorem idempPermP12_transpose_mul_involTReal_sub_sigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) *
        ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
          (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)) =
      Matrix.reindex (idempInterlacedEquiv ν μ δ η h) (idempInterlacedEquiv ν μ δ η h)
        (idempInterlacedBlockMinus s ε₁ ε₂) := by
  have hassoc :
      ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
          (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) *
        ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
          (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)) =
      (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) *
          (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hassoc, idempPermP1_transpose_mul_involTReal_sub_sigma, coe_idempPermP2_def,
    reindex_perm_conj]
  congr 1; ext r c
  rcases r with ⟨i, a⟩ | (⟨i, a⟩ | (i | i)) <;> rcases c with ⟨j, b⟩ | (⟨j, b⟩ | (j | j)) <;>
    (try fin_cases a) <;> (try fin_cases b) <;>
    simp [idempInterlacedBlockMinus, idempGroupedBlockMinus, idempP2IndexEquiv, idempBlock2Minus,
      reindex_apply, submatrix_apply]

/-- Complex-lifted combined block permutation identity for `involT + involSigma`. -/
theorem idempPermP12_conjTranspose_mul_involT_add_sigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let P12ℂ := ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
      (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal
    P12ℂᴴ * (involT ν μ δ η h ε₁ ε₂ + involSigma ν μ δ η h s) * P12ℂ =
      (Matrix.reindex (idempInterlacedEquiv ν μ δ η h) (idempInterlacedEquiv ν μ δ η h)
        (idempInterlacedBlockPlus s ε₁ ε₂)).map Complex.ofReal := by
  intro P12ℂ
  have hreal := congrArg (Matrix.map · Complex.ofReal)
    (idempPermP12_transpose_mul_involTReal_add_sigma ν μ δ η h s ε₁ ε₂)
  rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_add, ← map_ofReal_conjTranspose,
    ← involT_def, ← involSigma_eq_map_ofReal] at hreal
  exact hreal

/-- Complex-lifted combined block permutation identity for `involT - involSigma`. -/
theorem idempPermP12_conjTranspose_mul_involT_sub_sigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let P12ℂ := ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
      (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal
    P12ℂᴴ * (involT ν μ δ η h ε₁ ε₂ - involSigma ν μ δ η h s) * P12ℂ =
      (Matrix.reindex (idempInterlacedEquiv ν μ δ η h) (idempInterlacedEquiv ν μ δ η h)
        (idempInterlacedBlockMinus s ε₁ ε₂)).map Complex.ofReal := by
  intro P12ℂ
  have hreal := congrArg (Matrix.map · Complex.ofReal)
    (idempPermP12_transpose_mul_involTReal_sub_sigma ν μ δ η h s ε₁ ε₂)
  rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_sub, ← map_ofReal_conjTranspose,
    ← involT_def, ← involSigma_eq_map_ofReal] at hreal
  exact hreal

end BlockPermutations

/-! ### 3. Repaired `2 × 2` Orthogonal Diagonalization and Full `X` Matrix (lines 540–559) -/

section OrthogonalDiagonalization

/-- Cosine parameter `c(σ) = √(σ / (σ + σ⁻¹))` for the `2 × 2` orthogonal diagonalization
(line 548). -/
noncomputable def idempCos (σ : ℝ) : ℝ := Real.sqrt (σ / (σ + σ⁻¹))

/-- Sine parameter `s(σ) = c(σ) / σ` for the `2 × 2` orthogonal diagonalization (line 548). -/
noncomputable def idempSin (σ : ℝ) : ℝ := idempCos σ / σ

/-- Definitional expansion of `idempCos`. -/
theorem idempCos_def (σ : ℝ) : idempCos σ = Real.sqrt (σ / (σ + σ⁻¹)) := by rfl

/-- Definitional expansion of `idempSin`. -/
theorem idempSin_def (σ : ℝ) : idempSin σ = idempCos σ / σ := by rfl

/-- Arithmetic identities for `c = idempCos σ` and `s = idempSin σ` when `σ > 0`:
`c² + s² = 1`, `c² * (σ + σ⁻¹) = σ`, `c * s * (σ + σ⁻¹) = 1`, and `s² * (σ + σ⁻¹) = σ⁻¹`. -/
theorem idempCos_idempSin_identities {σ : ℝ} (hσ : 0 < σ) :
    idempCos σ ^ 2 + idempSin σ ^ 2 = 1 ∧
      idempCos σ ^ 2 * (σ + σ⁻¹) = σ ∧
      idempCos σ * idempSin σ * (σ + σ⁻¹) = 1 ∧
      idempSin σ ^ 2 * (σ + σ⁻¹) = σ⁻¹ := by
  have hden : 0 < σ + σ⁻¹ := add_pos hσ (inv_pos.mpr hσ)
  have hσne : σ ≠ 0 := hσ.ne'
  have hdenne : σ + σ⁻¹ ≠ 0 := hden.ne'
  have hc2 : idempCos σ ^ 2 = σ / (σ + σ⁻¹) := by
    rw [idempCos_def, Real.sq_sqrt (div_nonneg hσ.le hden.le)]
  have hs2 : idempSin σ ^ 2 = σ⁻¹ / (σ + σ⁻¹) := by
    rw [idempSin_def, div_pow, hc2]; field_simp [hσne, hdenne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc2, hs2]; field_simp [hσne, hdenne]
  · rw [hc2]; field_simp [hdenne]
  · rw [idempSin_def, show idempCos σ * (idempCos σ / σ) * (σ + σ⁻¹) =
        idempCos σ ^ 2 * (σ + σ⁻¹) / σ by ring, hc2]
    field_simp [hσne, hdenne]
  · rw [hs2]; field_simp [hσne, hdenne]

/-- Repaired `2 × 2` real orthogonal matrix `[[c, -s], [s, c]]` diagonalizing
`idempBlock2Plus σ = [[σ, 1], [1, σ⁻¹]]` (repairing the off-diagonal sign in lines 542–548;
the source matrix `[[c, s], [-s, c]]` yields `[[σ, -1], [-1, σ⁻¹]]`). -/
noncomputable def idempOrtho2Plus (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![idempCos σ, -idempSin σ; idempSin σ, idempCos σ]

/-- Definitional expansion of `idempOrtho2Plus`. -/
theorem idempOrtho2Plus_def (σ : ℝ) :
    idempOrtho2Plus σ = !![idempCos σ, -idempSin σ; idempSin σ, idempCos σ] := by rfl

/-- `2 × 2` real orthogonal matrix `[[c, s], [-s, c]]` diagonalizing
`idempBlock2Minus σ = [[-σ, 1], [1, -σ⁻¹]]` (matching lines 542–548 verbatim for `-`). -/
noncomputable def idempOrtho2Minus (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![idempCos σ, idempSin σ; -idempSin σ, idempCos σ]

/-- Definitional expansion of `idempOrtho2Minus`. -/
theorem idempOrtho2Minus_def (σ : ℝ) :
    idempOrtho2Minus σ = !![idempCos σ, idempSin σ; -idempSin σ, idempCos σ] := by rfl

/-- For `σ > 0`, `idempOrtho2Plus σ` is real orthogonal. -/
theorem idempOrtho2Plus_mem_orthogonalGroup {σ : ℝ} (hσ : 0 < σ) :
    idempOrtho2Plus σ ∈ orthogonalGroup (Fin 2) ℝ := by
  have h1 := (idempCos_idempSin_identities hσ).1
  rw [mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [idempOrtho2Plus_def, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- For `σ > 0`, `idempOrtho2Minus σ` is real orthogonal. -/
theorem idempOrtho2Minus_mem_orthogonalGroup {σ : ℝ} (hσ : 0 < σ) :
    idempOrtho2Minus σ ∈ orthogonalGroup (Fin 2) ℝ := by
  have h1 := (idempCos_idempSin_identities hσ).1
  rw [mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [idempOrtho2Minus_def, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Repaired `2 × 2` orthogonal diagonalization for `+` (lines 542–548):
`[[c, -s], [s, c]] * diag(σ + σ⁻¹, 0) * [[c, s], [-s, c]] = [[σ, 1], [1, σ⁻¹]]`. -/
theorem idempOrtho2Plus_mul_diag_mul_transpose {σ : ℝ} (hσ : 0 < σ) :
    idempOrtho2Plus σ * diagonal ![(σ + σ⁻¹), (0 : ℝ)] * (idempOrtho2Plus σ)ᵀ =
      idempBlock2Plus σ := by
  obtain ⟨_, h2, h3, h4⟩ := idempCos_idempSin_identities hσ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [idempOrtho2Plus_def, idempBlock2Plus_def, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_two] <;> nlinarith

/-- Similarity form of the repaired `2 × 2` orthogonal diagonalization for `+`:
`X₊ᵀ * [[σ, 1], [1, σ⁻¹]] * X₊ = diag(σ + σ⁻¹, 0)`. -/
theorem idempOrtho2Plus_transpose_mul_block_mul {σ : ℝ} (hσ : 0 < σ) :
    (idempOrtho2Plus σ)ᵀ * idempBlock2Plus σ * idempOrtho2Plus σ =
      diagonal ![(σ + σ⁻¹), (0 : ℝ)] := by
  have hmul : (idempOrtho2Plus σ)ᵀ * idempOrtho2Plus σ = 1 :=
    (mem_orthogonalGroup_iff' _ _).mp (idempOrtho2Plus_mem_orthogonalGroup hσ)
  rw [← idempOrtho2Plus_mul_diag_mul_transpose hσ]
  calc (idempOrtho2Plus σ)ᵀ *
        (idempOrtho2Plus σ * diagonal ![σ + σ⁻¹, (0 : ℝ)] * (idempOrtho2Plus σ)ᵀ) *
        idempOrtho2Plus σ
      = ((idempOrtho2Plus σ)ᵀ * idempOrtho2Plus σ) * diagonal ![σ + σ⁻¹, (0 : ℝ)] *
          ((idempOrtho2Plus σ)ᵀ * idempOrtho2Plus σ) := by simp only [Matrix.mul_assoc]
    _ = diagonal ![σ + σ⁻¹, (0 : ℝ)] := by rw [hmul, Matrix.one_mul, Matrix.mul_one]

/-- `2 × 2` orthogonal diagonalization for `-` (lines 542–548):
`[[c, s], [-s, c]] * diag(-(σ + σ⁻¹), 0) * [[c, -s], [s, c]] = [[-σ, 1], [1, -σ⁻¹]]`. -/
theorem idempOrtho2Minus_mul_diag_mul_transpose {σ : ℝ} (hσ : 0 < σ) :
    idempOrtho2Minus σ * diagonal ![-(σ + σ⁻¹), (0 : ℝ)] * (idempOrtho2Minus σ)ᵀ =
      idempBlock2Minus σ := by
  obtain ⟨_, h2, h3, h4⟩ := idempCos_idempSin_identities hσ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [idempOrtho2Minus_def, idempBlock2Minus_def, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_two] <;> nlinarith

/-- Similarity form of the `2 × 2` orthogonal diagonalization for `-`:
`X₋ᵀ * [[-σ, 1], [1, -σ⁻¹]] * X₋ = diag(-(σ + σ⁻¹), 0)`. -/
theorem idempOrtho2Minus_transpose_mul_block_mul {σ : ℝ} (hσ : 0 < σ) :
    (idempOrtho2Minus σ)ᵀ * idempBlock2Minus σ * idempOrtho2Minus σ =
      diagonal ![-(σ + σ⁻¹), (0 : ℝ)] := by
  have hmul : (idempOrtho2Minus σ)ᵀ * idempOrtho2Minus σ = 1 :=
    (mem_orthogonalGroup_iff' _ _).mp (idempOrtho2Minus_mem_orthogonalGroup hσ)
  rw [← idempOrtho2Minus_mul_diag_mul_transpose hσ]
  calc (idempOrtho2Minus σ)ᵀ *
        (idempOrtho2Minus σ * diagonal ![-(σ + σ⁻¹), (0 : ℝ)] * (idempOrtho2Minus σ)ᵀ) *
        idempOrtho2Minus σ
      = ((idempOrtho2Minus σ)ᵀ * idempOrtho2Minus σ) * diagonal ![-(σ + σ⁻¹), (0 : ℝ)] *
          ((idempOrtho2Minus σ)ᵀ * idempOrtho2Minus σ) := by simp only [Matrix.mul_assoc]
    _ = diagonal ![-(σ + σ⁻¹), (0 : ℝ)] := by rw [hmul, Matrix.one_mul, Matrix.mul_one]

/-- Block-diagonal real orthogonal matrix on `(Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η`
from `2 × 2` orthogonal blocks `Qν j` and `Qμ j` and identities on `Fin δ` and `Fin η`. -/
noncomputable def idempBlockDiag2 {ν μ δ η : ℕ}
    (Qν : Fin ν → Matrix (Fin 2) (Fin 2) ℝ) (Qμ : Fin μ → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix ((Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η)
      ((Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (i, a), Sum.inl (j, b) => if i = j then Qν i a b else 0
    | Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b)) => if i = j then Qμ i a b else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) => if i = j then 1 else 0
    | _, _ => 0

private lemma idempBlockDiag2_transpose {ν μ δ η : ℕ}
    (Qν : Fin ν → Matrix (Fin 2) (Fin 2) ℝ) (Qμ : Fin μ → Matrix (Fin 2) (Fin 2) ℝ) :
    (idempBlockDiag2 (δ := δ) (η := η) Qν Qμ)ᵀ =
      idempBlockDiag2 (fun i ↦ (Qν i)ᵀ) (fun i ↦ (Qμ i)ᵀ) := by
  ext r c
  rcases r with ⟨i, a⟩ | (⟨i, a⟩ | (i | i)) <;> rcases c with ⟨j, b⟩ | (⟨j, b⟩ | (j | j)) <;>
    simp only [transpose_apply, idempBlockDiag2, of_apply]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · by_cases hij : i = j <;> simp [hij, eq_comm]
  · by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma idempBlockDiag2_mul {ν μ δ η : ℕ}
    (Aν Bν : Fin ν → Matrix (Fin 2) (Fin 2) ℝ) (Aμ Bμ : Fin μ → Matrix (Fin 2) (Fin 2) ℝ)
    (dδ₁ dδ₂ : Fin δ → ℝ) (dη₁ dη₂ : Fin η → ℝ) :
    (Matrix.of fun r c : (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η ↦ match r, c with
      | Sum.inl (i, a), Sum.inl (j, b) => if i = j then Aν i a b else 0
      | Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b)) => if i = j then Aμ i a b else 0
      | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j)) => if i = j then dδ₁ i else 0
      | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) => if i = j then dη₁ i else 0
      | _, _ => 0) *
    (Matrix.of fun r c : (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η ↦ match r, c with
      | Sum.inl (i, a), Sum.inl (j, b) => if i = j then Bν i a b else 0
      | Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b)) => if i = j then Bμ i a b else 0
      | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j)) => if i = j then dδ₂ i else 0
      | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) => if i = j then dη₂ i else 0
      | _, _ => 0) =
    Matrix.of fun r c : (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η ↦ match r, c with
      | .inl (i, a), .inl (j, b) => if i = j then (Aν i * Bν i) a b else 0
      | .inr (.inl (i, a)), .inr (.inl (j, b)) => if i = j then (Aμ i * Bμ i) a b else 0
      | .inr (.inr (.inl i)), .inr (.inr (.inl j)) => if i = j then dδ₁ i * dδ₂ i else 0
      | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => if i = j then dη₁ i * dη₂ i else 0
      | _, _ => 0 := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rcases r with ⟨i, a⟩ | (⟨i, a⟩ | (i | i)) <;> rcases c with ⟨j, b⟩ | (⟨j, b⟩ | (j | j)) <;>
    simp only [of_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] <;>
    (rw [Finset.sum_eq_single i]
     · by_cases hij : i = j
       · subst hij; simp [Matrix.mul_apply]
       · simp [hij]
     · intro k _ hk; simp [Ne.symm hk]
     · simp)

private lemma idempBlockDiag2_mem_orthogonalGroup {ν μ δ η : ℕ}
    {Qν : Fin ν → Matrix (Fin 2) (Fin 2) ℝ} {Qμ : Fin μ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQν : ∀ j, Qν j ∈ orthogonalGroup (Fin 2) ℝ)
    (hQμ : ∀ j, Qμ j ∈ orthogonalGroup (Fin 2) ℝ) :
    idempBlockDiag2 (δ := δ) (η := η) Qν Qμ ∈
      orthogonalGroup ((Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η) ℝ := by
  rw [mem_orthogonalGroup_iff, idempBlockDiag2_transpose]
  have hmul := idempBlockDiag2_mul (δ := δ) (η := η) Qν (fun j ↦ (Qν j)ᵀ) Qμ (fun j ↦ (Qμ j)ᵀ)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
  change _ = 1
  rw [idempBlockDiag2, idempBlockDiag2, hmul]
  ext r c
  rcases r with ⟨i, a⟩ | (⟨i, a⟩ | (i | i)) <;> rcases c with ⟨j, b⟩ | (⟨j, b⟩ | (j | j)) <;>
    simp only [of_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq, mul_one, ↓reduceIte]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, (mem_orthogonalGroup_iff _ _).mp (hQν i), Matrix.one_apply, true_and]
    · simp [hij]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, (mem_orthogonalGroup_iff _ _).mp (hQμ i), Matrix.one_apply, true_and]
    · simp [hij]

/-- Full real orthogonal diagonalizer `X₊ ∈ O(n)` for `(P₁ * P₂)ᵀ * (T + Σ) * (P₁ * P₂)`
(repaired `+` case of lines 549–559). -/
noncomputable def idempOrthoXPlus (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) : orthogonalGroup (Fin n) ℝ :=
  let e := idempInterlacedEquiv ν μ δ η h
  ⟨Matrix.reindex e e (idempBlockDiag2 (fun j ↦ idempOrtho2Plus (s j))
      (fun _ ↦ idempOrtho2Plus 1)),
    (mem_orthogonalGroup_iff _ _).mpr <| by
      rw [reindex_apply, transpose_submatrix, submatrix_mul_equiv,
        (mem_orthogonalGroup_iff _ _).mp (idempBlockDiag2_mem_orthogonalGroup
          (fun j ↦ idempOrtho2Plus_mem_orthogonalGroup (hs j))
          (fun _ ↦ idempOrtho2Plus_mem_orthogonalGroup zero_lt_one)),
        submatrix_one_equiv]⟩

/-- Full real orthogonal diagonalizer `X₋ ∈ O(n)` for `(P₁ * P₂)ᵀ * (T - Σ) * (P₁ * P₂)`
(lines 549–559, `-` case). -/
noncomputable def idempOrthoXMinus (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) : orthogonalGroup (Fin n) ℝ :=
  let e := idempInterlacedEquiv ν μ δ η h
  ⟨Matrix.reindex e e (idempBlockDiag2 (fun j ↦ idempOrtho2Minus (s j))
      (fun _ ↦ idempOrtho2Minus 1)),
    (mem_orthogonalGroup_iff _ _).mpr <| by
      rw [reindex_apply, transpose_submatrix, submatrix_mul_equiv,
        (mem_orthogonalGroup_iff _ _).mp (idempBlockDiag2_mem_orthogonalGroup
          (fun j ↦ idempOrtho2Minus_mem_orthogonalGroup (hs j))
          (fun _ ↦ idempOrtho2Minus_mem_orthogonalGroup zero_lt_one)),
        submatrix_one_equiv]⟩

/-- Diagonal entries `diag(Ŝ, Î, D_δ + I_δ, E_η + I_η)` of `X₊ᵀ (P₁ P₂)ᵀ (T + Σ) (P₁ P₂) X₊`
on the interlaced index type (lines 551–559). -/
noncomputable def idempDiagPlusVec {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η → ℝ
  | Sum.inl (j, b) => if b = 0 then s j + (s j)⁻¹ else 0
  | Sum.inr (Sum.inl (_, b)) => if b = 0 then 2 else 0
  | Sum.inr (Sum.inr (Sum.inl i)) => ε₁ i + 1
  | Sum.inr (Sum.inr (Sum.inr i)) => ε₂ i + 1

/-- Signed diagonal entries `diag(-Ŝ, -Î, D_δ - I_δ, E_η - I_η)` of
`X₋ᵀ (P₁ P₂)ᵀ (T - Σ) (P₁ P₂) X₋` on the interlaced index type (lines 551–559, `-` case). -/
noncomputable def idempDiagMinusSignedVec {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η → ℝ
  | Sum.inl (j, b) => if b = 0 then -(s j + (s j)⁻¹) else 0
  | Sum.inr (Sum.inl (_, b)) => if b = 0 then -2 else 0
  | Sum.inr (Sum.inr (Sum.inl i)) => ε₁ i - 1
  | Sum.inr (Sum.inr (Sum.inr i)) => ε₂ i - 1

/-- Repaired nonnegative diagonal entries `diag(Ŝ, Î, I_δ - D_δ, I_η - E_η)` for the
`T - Σ` SVD (repairing lines 572–574 where `D_δ - I_δ` and `E_η - I_η` had negative `-2`
entries and contradicted `Y = -X`). -/
noncomputable def idempDiagMinusPosVec {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η → ℝ
  | Sum.inl (j, b) => if b = 0 then s j + (s j)⁻¹ else 0
  | Sum.inr (Sum.inl (_, b)) => if b = 0 then 2 else 0
  | Sum.inr (Sum.inr (Sum.inl i)) => 1 - ε₁ i
  | Sum.inr (Sum.inr (Sum.inr i)) => 1 - ε₂ i

/-- Pointwise relation `-idempDiagMinusSignedVec = idempDiagMinusPosVec`. -/
theorem neg_idempDiagMinusSignedVec {ν μ δ η : ℕ} (s : Fin ν → ℝ)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
    (x : (Fin ν × Fin 2) ⊕ (Fin μ × Fin 2) ⊕ Fin δ ⊕ Fin η) :
    -idempDiagMinusSignedVec s ε₁ ε₂ x = idempDiagMinusPosVec s ε₁ ε₂ x := by
  rcases x with ⟨j, b⟩ | (⟨j, b⟩ | (i | i))
  · fin_cases b <;> simp [idempDiagMinusSignedVec, idempDiagMinusPosVec]
  · fin_cases b <;> simp [idempDiagMinusSignedVec, idempDiagMinusPosVec]
  · simp [idempDiagMinusSignedVec, idempDiagMinusPosVec]
  · simp [idempDiagMinusSignedVec, idempDiagMinusPosVec]

/-- Full orthogonal diagonalization of `T + Σ` (lines 551–559, `+` case):
`X₊ᵀ (P₁ P₂)ᵀ (involTReal + involSigmaReal) (P₁ P₂) X₊ = diag(Ŝ, Î, D_δ + I_δ, E_η + I_η)`. -/
theorem idempOrthoXPlus_diag_involTReal_add_sigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let e := idempInterlacedEquiv ν μ δ η h
    let P12 : Matrix (Fin n) (Fin n) ℝ :=
      (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)
    let X : Matrix (Fin n) (Fin n) ℝ := idempOrthoXPlus ν μ δ η h hs
    Xᵀ * P12ᵀ * (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) * P12 * X =
      diagonal fun i ↦ idempDiagPlusVec s ε₁ ε₂ (e.symm i) := by
  intro e P12 X
  have hP := idempPermP12_transpose_mul_involTReal_add_sigma ν μ δ η h s ε₁ ε₂
  have hstep : Xᵀ * P12ᵀ * (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) * P12 * X =
      Xᵀ * (P12ᵀ * (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) * P12) * X := by
    simp only [Matrix.mul_assoc]
  rw [hstep, hP]
  change (Matrix.reindex e e (idempBlockDiag2 (fun j ↦ idempOrtho2Plus (s j))
      (fun _ ↦ idempOrtho2Plus 1)))ᵀ *
      Matrix.reindex e e (idempInterlacedBlockPlus s ε₁ ε₂) *
      Matrix.reindex e e (idempBlockDiag2 (fun j ↦ idempOrtho2Plus (s j))
        (fun _ ↦ idempOrtho2Plus 1)) = _
  simp only [reindex_apply, transpose_submatrix]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, idempBlockDiag2_transpose]
  have h1 := idempBlockDiag2_mul (μ := μ) (δ := δ) (η := η)
    (fun j ↦ (idempOrtho2Plus (s j))ᵀ) (fun j ↦ idempBlock2Plus (s j))
    (fun _ ↦ (idempOrtho2Plus 1)ᵀ) (fun _ ↦ idempBlock2Plus 1)
    (fun _ ↦ 1) (fun i ↦ ε₁ i + 1) (fun _ ↦ 1) (fun i ↦ ε₂ i + 1)
  have h2 := idempBlockDiag2_mul (μ := μ) (δ := δ) (η := η)
    (fun j ↦ (idempOrtho2Plus (s j))ᵀ * idempBlock2Plus (s j)) (fun j ↦ idempOrtho2Plus (s j))
    (fun _ ↦ (idempOrtho2Plus 1)ᵀ * idempBlock2Plus 1) (fun _ ↦ idempOrtho2Plus 1)
    (fun i ↦ 1 * (ε₁ i + 1)) (fun _ ↦ 1) (fun i ↦ 1 * (ε₂ i + 1)) (fun _ ↦ 1)
  have hblk :
      idempBlockDiag2 (μ := μ) (δ := δ) (η := η) (fun j ↦ (idempOrtho2Plus (s j))ᵀ)
          (fun _ ↦ (idempOrtho2Plus 1)ᵀ) *
        idempInterlacedBlockPlus (μ := μ) s ε₁ ε₂ *
        idempBlockDiag2 (μ := μ) (δ := δ) (η := η) (fun j ↦ idempOrtho2Plus (s j))
          (fun _ ↦ idempOrtho2Plus 1) =
      diagonal (idempDiagPlusVec (μ := μ) s ε₁ ε₂) := by
    rw [idempBlockDiag2, idempInterlacedBlockPlus, h1, idempBlockDiag2, h2]
    ext r c
    rcases r with ⟨i, a⟩ | (⟨i, a⟩ | (i | i)) <;> rcases c with ⟨j, b⟩ | (⟨j, b⟩ | (j | j)) <;>
      simp only [of_apply, diagonal_apply, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, ↓reduceIte, one_mul, mul_one]
    · by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, idempOrtho2Plus_transpose_mul_block_mul (hs i), true_and]
        fin_cases a <;> fin_cases b <;> simp [idempDiagPlusVec]
      · simp [hij]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, idempOrtho2Plus_transpose_mul_block_mul zero_lt_one,
          true_and]; fin_cases a <;> fin_cases b <;> simp [idempDiagPlusVec]; norm_num
      · simp [hij]
    · by_cases hij : i = j <;> simp [hij, idempDiagPlusVec]
    · by_cases hij : i = j <;> simp [hij, idempDiagPlusVec]
  rw [hblk]; ext i j; by_cases hij : i = j <;> simp [hij, e.symm.injective.ne]

/-- Full orthogonal diagonalization of `T - Σ` (lines 551–559, `-` case):
`X₋ᵀ (P₁ P₂)ᵀ (involTReal - involSigmaReal) (P₁ P₂) X₋ = diag(-Ŝ, -Î, D_δ - I_δ, E_η - I_η)`. -/
theorem idempOrthoXMinus_diag_involTReal_sub_sigma (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let e := idempInterlacedEquiv ν μ δ η h
    let P12 : Matrix (Fin n) (Fin n) ℝ :=
      (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)
    let X : Matrix (Fin n) (Fin n) ℝ := idempOrthoXMinus ν μ δ η h hs
    Xᵀ * P12ᵀ * (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) * P12 * X =
      diagonal fun i ↦ idempDiagMinusSignedVec s ε₁ ε₂ (e.symm i) := by
  intro e P12 X
  have hP := idempPermP12_transpose_mul_involTReal_sub_sigma ν μ δ η h s ε₁ ε₂
  have hstep : Xᵀ * P12ᵀ * (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) * P12 * X =
      Xᵀ * (P12ᵀ * (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) * P12) * X := by
    simp only [Matrix.mul_assoc]
  rw [hstep, hP]
  change (Matrix.reindex e e (idempBlockDiag2 (fun j ↦ idempOrtho2Minus (s j))
      (fun _ ↦ idempOrtho2Minus 1)))ᵀ *
      Matrix.reindex e e (idempInterlacedBlockMinus s ε₁ ε₂) *
      Matrix.reindex e e (idempBlockDiag2 (fun j ↦ idempOrtho2Minus (s j))
        (fun _ ↦ idempOrtho2Minus 1)) = _
  simp only [reindex_apply, transpose_submatrix]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, idempBlockDiag2_transpose]
  have h1 := idempBlockDiag2_mul (μ := μ) (δ := δ) (η := η)
    (fun j ↦ (idempOrtho2Minus (s j))ᵀ) (fun j ↦ idempBlock2Minus (s j))
    (fun _ ↦ (idempOrtho2Minus 1)ᵀ) (fun _ ↦ idempBlock2Minus 1)
    (fun _ ↦ 1) (fun i ↦ ε₁ i - 1) (fun _ ↦ 1) (fun i ↦ ε₂ i - 1)
  have h2 := idempBlockDiag2_mul (μ := μ) (δ := δ) (η := η)
    (fun j ↦ (idempOrtho2Minus (s j))ᵀ * idempBlock2Minus (s j)) (fun j ↦ idempOrtho2Minus (s j))
    (fun _ ↦ (idempOrtho2Minus 1)ᵀ * idempBlock2Minus 1) (fun _ ↦ idempOrtho2Minus 1)
    (fun i ↦ 1 * (ε₁ i - 1)) (fun _ ↦ 1) (fun i ↦ 1 * (ε₂ i - 1)) (fun _ ↦ 1)
  have hblk :
      idempBlockDiag2 (μ := μ) (δ := δ) (η := η) (fun j ↦ (idempOrtho2Minus (s j))ᵀ)
          (fun _ ↦ (idempOrtho2Minus 1)ᵀ) *
        idempInterlacedBlockMinus (μ := μ) s ε₁ ε₂ *
        idempBlockDiag2 (μ := μ) (δ := δ) (η := η) (fun j ↦ idempOrtho2Minus (s j))
          (fun _ ↦ idempOrtho2Minus 1) =
      diagonal (idempDiagMinusSignedVec (μ := μ) s ε₁ ε₂) := by
    rw [idempBlockDiag2, idempInterlacedBlockMinus, h1, idempBlockDiag2, h2]
    ext r c
    rcases r with ⟨i, a⟩ | (⟨i, a⟩ | (i | i)) <;> rcases c with ⟨j, b⟩ | (⟨j, b⟩ | (j | j)) <;>
      simp only [of_apply, diagonal_apply, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, ↓reduceIte, one_mul, mul_one]
    · by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, idempOrtho2Minus_transpose_mul_block_mul (hs i), true_and]
        fin_cases a <;> fin_cases b <;> simp [idempDiagMinusSignedVec]
      · simp [hij]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, idempOrtho2Minus_transpose_mul_block_mul zero_lt_one,
          true_and]; fin_cases a <;> fin_cases b <;> simp [idempDiagMinusSignedVec]; norm_num
      · simp [hij]
    · by_cases hij : i = j <;> simp [hij, idempDiagMinusSignedVec]
    · by_cases hij : i = j <;> simp [hij, idempDiagMinusSignedVec]
  rw [hblk]; ext i j; by_cases hij : i = j <;> simp [hij, e.symm.injective.ne]

/-- Real SVD of `T + Σ` (line 562):
`T + Σ = (P₁ * P₂ * X₊) * diag(Ŝ, Î, D_δ + I_δ, E_η + I_η) * (P₁ * P₂ * X₊)ᵀ`. -/
theorem involTReal_add_sigma_eq_svd (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let e := idempInterlacedEquiv ν μ δ η h
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempOrthoXPlus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ)
    involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s =
      Q * (diagonal fun i ↦ idempDiagPlusVec s ε₁ ε₂ (e.symm i)) * Qᵀ := by
  intro e Q
  let Qorth : orthogonalGroup (Fin n) ℝ :=
    idempPermP1 ν μ δ η h * idempPermP2 ν μ δ η h * idempOrthoXPlus ν μ δ η h hs
  have hQQt : Q * Qᵀ = 1 := orthogonal_mul_transpose Qorth
  have hdiag := idempOrthoXPlus_diag_involTReal_add_sigma ν μ δ η h hs ε₁ ε₂
  have hQtQ_diag : Qᵀ * (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) * Q =
      diagonal fun i ↦ idempDiagPlusVec s ε₁ ε₂ (e.symm i) := by
    have hQt : Qᵀ = (idempOrthoXPlus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
          (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ))ᵀ := by
      dsimp only [Q]; rw [transpose_mul]
    rw [hQt]; simpa only [Matrix.mul_assoc, Q] using hdiag
  rw [← hQtQ_diag]
  calc involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s
      = (Q * Qᵀ) * (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) * (Q * Qᵀ) := by
          rw [hQQt, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * (involTReal ν μ δ η h ε₁ ε₂ + involSigmaReal ν μ δ η h s) * Q) * Qᵀ := by
          simp only [Matrix.mul_assoc]

/-- Repaired real SVD of `T - Σ` (lines 570–574): with `Y₋ = -X₋` and nonnegative diagonal blocks
`I_δ - D_δ`, `I_η - E_η`,
`T - Σ = (P₁ * P₂ * X₋) * diag(Ŝ, Î, I_δ - D_δ, I_η - E_η) * (P₁ * P₂ * (-X₋))ᵀ`. -/
theorem involTReal_sub_sigma_eq_svd (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let e := idempInterlacedEquiv ν μ δ η h
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempOrthoXMinus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ)
    let Qneg : Matrix (Fin n) (Fin n) ℝ :=
      (idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
        (-(idempOrthoXMinus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ))
    involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s =
      Q * (diagonal fun i ↦ idempDiagMinusPosVec s ε₁ ε₂ (e.symm i)) * Qnegᵀ := by
  intro e Q Qneg
  let Qorth : orthogonalGroup (Fin n) ℝ :=
    idempPermP1 ν μ δ η h * idempPermP2 ν μ δ η h * idempOrthoXMinus ν μ δ η h hs
  have hQQt : Q * Qᵀ = 1 := orthogonal_mul_transpose Qorth
  have hdiag := idempOrthoXMinus_diag_involTReal_sub_sigma ν μ δ η h hs ε₁ ε₂
  have hQtQ_diag : Qᵀ * (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) * Q =
      diagonal fun i ↦ idempDiagMinusSignedVec s ε₁ ε₂ (e.symm i) := by
    have hQt : Qᵀ = (idempOrthoXMinus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
          (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ))ᵀ := by
      dsimp only [Q]; rw [transpose_mul]
    rw [hQt]; simpa only [Matrix.mul_assoc, Q] using hdiag
  have hsigned : involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s =
      Q * (diagonal fun i ↦ idempDiagMinusSignedVec s ε₁ ε₂ (e.symm i)) * Qᵀ := by
    rw [← hQtQ_diag]
    calc involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s
        = (Q * Qᵀ) * (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) * (Q * Qᵀ) := by
            rw [hQQt, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * (involTReal ν μ δ η h ε₁ ε₂ - involSigmaReal ν μ δ η h s) * Q) * Qᵀ := by
            simp only [Matrix.mul_assoc]
  have hDneg : diagonal (fun i ↦ idempDiagMinusPosVec s ε₁ ε₂ (e.symm i)) =
      -(diagonal fun i ↦ idempDiagMinusSignedVec s ε₁ ε₂ (e.symm i)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [neg_idempDiagMinusSignedVec]
    · simp [hij]
  have hQneg : Qneg = -Q := by dsimp only [Qneg, Q]; rw [Matrix.mul_neg]
  rw [hsigned, hDneg, hQneg, transpose_neg, Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg]

end OrthogonalDiagonalization

/-! ### 4. Explicit SVDs of `idempotentPlus A` and `idempotentMinus A` (lines 560–578) -/

section IdempotentSVDs

/-- Left unitary SVD factor `U₊ = V * T * P₁ * P₂ * X₊` for `idempotentPlus A` (line 566). -/
noncomputable def idempSVDPlusU {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    unitaryGroup (Fin n) ℂ :=
  V * ⟨involT ν μ δ η h ε₁ ε₂, involT_mem_unitaryGroup ν μ δ η h hε₁ hε₂⟩ *
    unitaryOfOrthogonal
      (idempPermP1 ν μ δ η h * idempPermP2 ν μ δ η h * idempOrthoXPlus ν μ δ η h hs)

/-- Right unitary SVD factor `V₊ = V * P₁ * P₂ * X₊` for `idempotentPlus A` (line 567). -/
noncomputable def idempSVDPlusV {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) :
    unitaryGroup (Fin n) ℂ :=
  V * unitaryOfOrthogonal
    (idempPermP1 ν μ δ η h * idempPermP2 ν μ δ η h * idempOrthoXPlus ν μ δ η h hs)

/-- Nonnegative singular-value vector for `idempotentPlus A` on `Fin n`:
`(σ_j + σ_j⁻¹) / 2, 0` (`j : Fin ν`), `1, 0` (`j : Fin μ`), `(ε₁ i + 1) / 2`, `(ε₂ i + 1) / 2`. -/
noncomputable def idempSVDPlusSigmaVec {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i : Fin n) : ℝ :=
  (2 : ℝ)⁻¹ * idempDiagPlusVec s ε₁ ε₂ ((idempInterlacedEquiv ν μ δ η h).symm i)

/-- Every entry of `idempSVDPlusSigmaVec` is nonnegative when `s > 0` and `ε₁, ε₂ ∈ {1, -1}`. -/
theorem idempSVDPlusSigmaVec_nonneg {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) (i : Fin n) :
    0 ≤ idempSVDPlusSigmaVec h s ε₁ ε₂ i := by
  dsimp only [idempSVDPlusSigmaVec]
  rcases (idempInterlacedEquiv ν μ δ η h).symm i with ⟨j, b⟩ | (⟨j, b⟩ | (k | k))
  · fin_cases b
    · simp only [idempDiagPlusVec, Fin.mk_zero, ↓reduceIte]
      have hpos : 0 < s j + (s j)⁻¹ := add_pos (hs j) (inv_pos.mpr (hs j))
      linarith
    · simp [idempDiagPlusVec]
  · fin_cases b <;> simp [idempDiagPlusVec]
  · simp only [idempDiagPlusVec]
    rcases hε₁ k with hk | hk <;> rw [hk] <;> norm_num
  · simp only [idempDiagPlusVec]
    rcases hε₂ k with hk | hk <;> rw [hk] <;> norm_num

/-- Explicit block-entry formulas for `idempSVDPlusSigmaVec` (lines 576–578). -/
theorem idempSVDPlusSigmaVec_blocks {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let e := idempInterlacedEquiv ν μ δ η h
    (∀ j : Fin ν,
      idempSVDPlusSigmaVec h s ε₁ ε₂ (e (Sum.inl (j, 0))) = (s j + (s j)⁻¹) / 2 ∧
      idempSVDPlusSigmaVec h s ε₁ ε₂ (e (Sum.inl (j, 1))) = 0) ∧
    (∀ j : Fin μ,
      idempSVDPlusSigmaVec h s ε₁ ε₂ (e (Sum.inr (Sum.inl (j, 0)))) = 1 ∧
      idempSVDPlusSigmaVec h s ε₁ ε₂ (e (Sum.inr (Sum.inl (j, 1)))) = 0) ∧
    (∀ i : Fin δ,
      idempSVDPlusSigmaVec h s ε₁ ε₂ (e (Sum.inr (Sum.inr (Sum.inl i)))) = (ε₁ i + 1) / 2) ∧
    (∀ i : Fin η,
      idempSVDPlusSigmaVec h s ε₁ ε₂ (e (Sum.inr (Sum.inr (Sum.inr i)))) = (ε₂ i + 1) / 2) := by
  intro e
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [idempSVDPlusSigmaVec, e, Equiv.symm_apply_apply, idempDiagPlusVec,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;> ring

/-- **Explicit SVD of `idempotentPlus A`** (lines 560–568):
given `A = V * involTSigma ... * Vᴴ`, `idempotentPlus A = U₊ * Σ₊ * V₊ᴴ` with explicit unitary
factors `U₊ = V * T * P₁ * P₂ * X₊`, `V₊ = V * P₁ * P₂ * X₊`, and nonnegative diagonal `Σ₊`. -/
theorem idempSVDPlus_eq {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (V : unitaryGroup (Fin n) ℂ)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hA : A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    idempotentPlus A =
      (idempSVDPlusU h V hs hε₁ hε₂ : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (idempSVDPlusSigmaVec h s ε₁ ε₂ i : ℂ)) *
        (idempSVDPlusV h V hs : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  rw [idempotentPlus_eq_half_V_T_add_sigma h V s hε₁ hε₂ hA]
  have hTS := congrArg (Matrix.map · Complex.ofReal)
    (involTReal_add_sigma_eq_svd ν μ δ η h hs ε₁ ε₂)
  rw [map_ofReal_add, ← involT_def, ← involSigma_eq_map_ofReal, map_ofReal_mul, map_ofReal_mul,
    ← map_ofReal_conjTranspose, map_ofReal_diagonal] at hTS
  rw [hTS]
  let Qℂ : Matrix (Fin n) (Fin n) ℂ :=
    ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
      (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
      (idempOrthoXPlus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal
  have hUcoe : (idempSVDPlusU h V hs hε₁ hε₂ : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ * Qℂ := rfl
  have hVcoe : (idempSVDPlusV h V hs : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * Qℂ := rfl
  rw [hUcoe, hVcoe, conjTranspose_mul]
  have hD : ((2 : ℂ)⁻¹) •
      diagonal (fun i : Fin n ↦
        (idempDiagPlusVec s ε₁ ε₂ ((idempInterlacedEquiv ν μ δ η h).symm i) : ℂ)) =
      diagonal (fun i : Fin n ↦ (idempSVDPlusSigmaVec h s ε₁ ε₂ i : ℂ)) := by
    rw [← diagonal_smul]; congr 1; funext i
    simp [idempSVDPlusSigmaVec, smul_eq_mul]
  rw [← hD]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Qℂ]

/-- Left unitary SVD factor `U₋ = V * T * P₁ * P₂ * X₋` for `idempotentMinus A`
(lines 570–574). -/
noncomputable def idempSVDMinusU {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    unitaryGroup (Fin n) ℂ :=
  V * ⟨involT ν μ δ η h ε₁ ε₂, involT_mem_unitaryGroup ν μ δ η h hε₁ hε₂⟩ *
    unitaryOfOrthogonal
      (idempPermP1 ν μ δ η h * idempPermP2 ν μ δ η h * idempOrthoXMinus ν μ δ η h hs)

/-- Right unitary SVD factor `V₋ = V * P₁ * P₂ * (-X₋)` for `idempotentMinus A`
(lines 570–574, `Y = -X`). -/
noncomputable def idempSVDMinusV {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) :
    unitaryGroup (Fin n) ℂ :=
  let negX : orthogonalGroup (Fin n) ℝ :=
    ⟨-(idempOrthoXMinus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ), by
      rw [mem_orthogonalGroup_iff, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact orthogonal_mul_transpose (idempOrthoXMinus ν μ δ η h hs)⟩
  V * unitaryOfOrthogonal (idempPermP1 ν μ δ η h * idempPermP2 ν μ δ η h * negX)

/-- Nonnegative singular-value vector for `idempotentMinus A` on `Fin n` (repaired lines 570–574):
`(σ_j + σ_j⁻¹) / 2, 0` (`j : Fin ν`), `1, 0` (`j : Fin μ`), `(1 - ε₁ i) / 2`, `(1 - ε₂ i) / 2`. -/
noncomputable def idempSVDMinusSigmaVec {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (i : Fin n) : ℝ :=
  (2 : ℝ)⁻¹ * idempDiagMinusPosVec s ε₁ ε₂ ((idempInterlacedEquiv ν μ δ η h).symm i)

/-- Every entry of `idempSVDMinusSigmaVec` is nonnegative when `s > 0` and `ε₁, ε₂ ∈ {1, -1}`. -/
theorem idempSVDMinusSigmaVec_nonneg {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) (i : Fin n) :
    0 ≤ idempSVDMinusSigmaVec h s ε₁ ε₂ i := by
  dsimp only [idempSVDMinusSigmaVec]
  rcases (idempInterlacedEquiv ν μ δ η h).symm i with ⟨j, b⟩ | (⟨j, b⟩ | (k | k))
  · fin_cases b
    · simp only [idempDiagMinusPosVec, Fin.mk_zero, ↓reduceIte]
      have hpos : 0 < s j + (s j)⁻¹ := add_pos (hs j) (inv_pos.mpr (hs j))
      linarith
    · simp [idempDiagMinusPosVec]
  · fin_cases b <;> simp [idempDiagMinusPosVec]
  · simp only [idempDiagMinusPosVec]
    rcases hε₁ k with hk | hk <;> rw [hk] <;> norm_num
  · simp only [idempDiagMinusPosVec]
    rcases hε₂ k with hk | hk <;> rw [hk] <;> norm_num

/-- Explicit block-entry formulas for `idempSVDMinusSigmaVec` (lines 576–578). -/
theorem idempSVDMinusSigmaVec_blocks {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let e := idempInterlacedEquiv ν μ δ η h
    (∀ j : Fin ν,
      idempSVDMinusSigmaVec h s ε₁ ε₂ (e (Sum.inl (j, 0))) = (s j + (s j)⁻¹) / 2 ∧
      idempSVDMinusSigmaVec h s ε₁ ε₂ (e (Sum.inl (j, 1))) = 0) ∧
    (∀ j : Fin μ,
      idempSVDMinusSigmaVec h s ε₁ ε₂ (e (Sum.inr (Sum.inl (j, 0)))) = 1 ∧
      idempSVDMinusSigmaVec h s ε₁ ε₂ (e (Sum.inr (Sum.inl (j, 1)))) = 0) ∧
    (∀ i : Fin δ,
      idempSVDMinusSigmaVec h s ε₁ ε₂ (e (Sum.inr (Sum.inr (Sum.inl i)))) = (1 - ε₁ i) / 2) ∧
    (∀ i : Fin η,
      idempSVDMinusSigmaVec h s ε₁ ε₂ (e (Sum.inr (Sum.inr (Sum.inr i)))) = (1 - ε₂ i) / 2) := by
  intro e
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [idempSVDMinusSigmaVec, e, Equiv.symm_apply_apply, idempDiagMinusPosVec,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;> ring

/-- **Repaired explicit SVD of `idempotentMinus A`** (lines 569–574):
given `A = V * involTSigma ... * Vᴴ`, `idempotentMinus A = U₋ * Σ₋ * V₋ᴴ` with explicit unitary
factors `U₋ = V * T * P₁ * P₂ * X₋`, `V₋ = V * P₁ * P₂ * (-X₋)`, and nonnegative diagonal `Σ₋`
carrying `(1 - ε₁ i) / 2` and `(1 - ε₂ i) / 2` on the `δ` and `η` blocks. -/
theorem idempSVDMinus_eq {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (V : unitaryGroup (Fin n) ℂ)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hA : A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    idempotentMinus A =
      (idempSVDMinusU h V hs hε₁ hε₂ : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (idempSVDMinusSigmaVec h s ε₁ ε₂ i : ℂ)) *
        (idempSVDMinusV h V hs : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  rw [idempotentMinus_eq_half_V_T_sub_sigma h V s hε₁ hε₂ hA]
  have hTS := congrArg (Matrix.map · Complex.ofReal)
    (involTReal_sub_sigma_eq_svd ν μ δ η h hs ε₁ ε₂)
  rw [map_ofReal_sub, ← involT_def, ← involSigma_eq_map_ofReal, map_ofReal_mul, map_ofReal_mul,
    ← map_ofReal_conjTranspose, map_ofReal_diagonal] at hTS
  rw [hTS]
  let Qℂ : Matrix (Fin n) (Fin n) ℂ :=
    ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
      (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
      (idempOrthoXMinus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal
  let Qnegℂ : Matrix (Fin n) (Fin n) ℂ :=
    ((idempPermP1 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
      (idempPermP2 ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) *
      (-(idempOrthoXMinus ν μ δ η h hs : Matrix (Fin n) (Fin n) ℝ))).map Complex.ofReal
  have hUcoe : (idempSVDMinusU h V hs hε₁ hε₂ : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * involT ν μ δ η h ε₁ ε₂ * Qℂ := rfl
  have hVcoe : (idempSVDMinusV h V hs : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * Qnegℂ := rfl
  rw [hUcoe, hVcoe, conjTranspose_mul]
  have hD : ((2 : ℂ)⁻¹) •
      diagonal (fun i : Fin n ↦
        (idempDiagMinusPosVec s ε₁ ε₂ ((idempInterlacedEquiv ν μ δ η h).symm i) : ℂ)) =
      diagonal (fun i : Fin n ↦ (idempSVDMinusSigmaVec h s ε₁ ε₂ i : ℂ)) := by
    rw [← diagonal_smul]; congr 1; funext i
    simp [idempSVDMinusSigmaVec, smul_eq_mul]
  rw [← hD]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Qℂ, Qnegℂ]

/-- Multiset characterization of the singular values of `idempotentPlus A` from a canonical SVD
(lines 576–578). -/
theorem multiset_singularValues_idempotentPlus {n ν μ δ η : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) {A : Matrix (Fin n) (Fin n) ℂ}
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hA : A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    Finset.univ.val.map (fun i : Fin n ↦ (toEuclideanLin (idempotentPlus A)).singularValues i) =
      Finset.univ.val.map (idempSVDPlusSigmaVec h s ε₁ ε₂) :=
  multiset_singularValues_eq_of_unitary_svd
    (idempSVDPlusSigmaVec_nonneg h hs hε₁ hε₂)
    (idempSVDPlus_eq h V hs hε₁ hε₂ hA)

/-- Multiset characterization of the singular values of `idempotentMinus A` from a canonical SVD
(lines 576–578). -/
theorem multiset_singularValues_idempotentMinus {n ν μ δ η : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) {A : Matrix (Fin n) (Fin n) ℂ}
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1)
    (hA : A = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    Finset.univ.val.map (fun i : Fin n ↦ (toEuclideanLin (idempotentMinus A)).singularValues i) =
      Finset.univ.val.map (idempSVDMinusSigmaVec h s ε₁ ε₂) :=
  multiset_singularValues_eq_of_unitary_svd
    (idempSVDMinusSigmaVec_nonneg h hs hε₁ hε₂)
    (idempSVDMinus_eq h V hs hε₁ hε₂ hA)

/-- **Unconditional Section 2 Remark SVD Theorem for `idempotentPlus A` and `idempotentMinus A`**
(lines 477–578): every involutory `n × n` matrix `A` yields simultaneous explicit SVDs of both
associated idempotent projectors `idempotentPlus A` and `idempotentMinus A` with nonnegative
singular values `(σ_j + σ_j⁻¹) / 2, 0` (`j : Fin ν`), `1, 0` (`j : Fin μ`), and `{0, 1}` on the
single-`1` blocks. -/
theorem IsInvolutory.exists_idempotentPlus_and_idempotentMinus_svd {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (μ δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ)
      (Up Vp Um Vm : unitaryGroup (Fin n) ℂ),
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) ∧ (∀ i, ε₂ i = 1 ∨ ε₂ i = -1) ∧
      (∀ i, 0 ≤ idempSVDPlusSigmaVec h s ε₁ ε₂ i) ∧
      (∀ i, 0 ≤ idempSVDMinusSigmaVec h s ε₁ ε₂ i) ∧
      idempotentPlus A = (Up : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (idempSVDPlusSigmaVec h s ε₁ ε₂ i : ℂ)) *
        (Vp : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      idempotentMinus A = (Um : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (idempSVDMinusSigmaVec h s ε₁ ε₂ i : ℂ)) *
        (Vm : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      Finset.univ.val.map
        (fun i : Fin n ↦ (toEuclideanLin (idempotentPlus A)).singularValues i) =
        Finset.univ.val.map (idempSVDPlusSigmaVec h s ε₁ ε₂) ∧
      Finset.univ.val.map
        (fun i : Fin n ↦ (toEuclideanLin (idempotentMinus A)).singularValues i) =
        Finset.univ.val.map (idempSVDMinusSigmaVec h s ε₁ ε₂) := by
  intro ν
  obtain ⟨μ, δ, η, h, s, ε₁, ε₂, _, V, _, hs_anti, hs_gt, hε₁, hε₂, _, _, hA_TS, _⟩ :=
    exists_involutory_canonical_svd hA
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_trans zero_lt_one (hs_gt j)
  exact ⟨μ, δ, η, h, s, ε₁, ε₂,
    idempSVDPlusU h V hs_pos hε₁ hε₂, idempSVDPlusV h V hs_pos,
    idempSVDMinusU h V hs_pos hε₁ hε₂, idempSVDMinusV h V hs_pos,
    hs_anti, hs_gt, hε₁, hε₂,
    idempSVDPlusSigmaVec_nonneg h hs_pos hε₁ hε₂,
    idempSVDMinusSigmaVec_nonneg h hs_pos hε₁ hε₂,
    idempSVDPlus_eq h V hs_pos hε₁ hε₂ hA_TS,
    idempSVDMinus_eq h V hs_pos hε₁ hε₂ hA_TS,
    multiset_singularValues_idempotentPlus h V hs_pos hε₁ hε₂ hA_TS,
    multiset_singularValues_idempotentMinus h V hs_pos hε₁ hε₂ hA_TS⟩

end IdempotentSVDs

/-! ### 5. Non-Vacuity Verification on the `6 × 6` Non-Normal Witness -/

section Witness6x6

/-- Non-vacuity witness on the `6 × 6` non-normal involutory matrix `witnessA6`
(`ν = 1, μ = 1, δ = 1, η = 1`, `s = ![2]`, `ε₁ = ![1]`, `ε₂ = ![-1]`):
verifies both repaired SVDs `idempotentPlus witnessA6` and `idempotentMinus witnessA6` and
confirms that both idempotents have singular values `{5/4, 1, 1, 0, 0, 0}` in exact multiset
agreement with the block formulas. -/
theorem witnessA6_idempotentPlus_and_idempotentMinus_svd :
    let s : Fin 1 → ℝ := ![(2 : ℝ)]
    let ε₁ : Fin 1 → ℝ := ![(1 : ℝ)]
    let ε₂ : Fin 1 → ℝ := ![(-1 : ℝ)]
    let hs : ∀ j : Fin 1, 0 < s j := fun j ↦ by fin_cases j; norm_num [s]
    let hε₁ : ∀ i : Fin 1, ε₁ i = 1 ∨ ε₁ i = -1 := fun i ↦ by fin_cases i; exact Or.inl rfl
    let hε₂ : ∀ i : Fin 1, ε₂ i = 1 ∨ ε₂ i = -1 := fun i ↦ by fin_cases i; exact Or.inr rfl
    let V : unitaryGroup (Fin 6) ℂ := 1
    let h6 : 1 + 1 + 1 + (1 + 1 + 1) = 6 := rfl
    let e := idempInterlacedEquiv 1 1 1 1 h6
    let sp := idempSVDPlusSigmaVec h6 s ε₁ ε₂
    let sm := idempSVDMinusSigmaVec h6 s ε₁ ε₂
    idempotentPlus witnessA6 =
        (idempSVDPlusU h6 V hs hε₁ hε₂ : Matrix (Fin 6) (Fin 6) ℂ) *
          diagonal (fun i ↦ (sp i : ℂ)) *
          (idempSVDPlusV (μ := 1) (δ := 1) (η := 1) h6 V hs : Matrix (Fin 6) (Fin 6) ℂ)ᴴ ∧
      idempotentMinus witnessA6 =
        (idempSVDMinusU h6 V hs hε₁ hε₂ : Matrix (Fin 6) (Fin 6) ℂ) *
          diagonal (fun i ↦ (sm i : ℂ)) *
          (idempSVDMinusV (μ := 1) (δ := 1) (η := 1) h6 V hs : Matrix (Fin 6) (Fin 6) ℂ)ᴴ ∧
      sp (e (.inl (0, 0))) = 5 / 4 ∧ sp (e (.inl (0, 1))) = 0 ∧
      sp (e (.inr (.inl (0, 0)))) = 1 ∧ sp (e (.inr (.inl (0, 1)))) = 0 ∧
      sp (e (.inr (.inr (.inl 0)))) = 1 ∧ sp (e (.inr (.inr (.inr 0)))) = 0 ∧
      sm (e (.inl (0, 0))) = 5 / 4 ∧ sm (e (.inl (0, 1))) = 0 ∧
      sm (e (.inr (.inl (0, 0)))) = 1 ∧ sm (e (.inr (.inl (0, 1)))) = 0 ∧
      sm (e (.inr (.inr (.inl 0)))) = 0 ∧ sm (e (.inr (.inr (.inr 0)))) = 1 := by
  dsimp only
  let s : Fin 1 → ℝ := ![(2 : ℝ)]
  let ε₁ : Fin 1 → ℝ := ![(1 : ℝ)]
  let ε₂ : Fin 1 → ℝ := ![(-1 : ℝ)]
  have hs : ∀ j : Fin 1, 0 < s j := fun j ↦ by fin_cases j; norm_num [s]
  have hε₁ : ∀ i : Fin 1, ε₁ i = 1 ∨ ε₁ i = -1 := fun i ↦ by fin_cases i; exact Or.inl rfl
  have hε₂ : ∀ i : Fin 1, ε₂ i = 1 ∨ ε₂ i = -1 := fun i ↦ by fin_cases i; exact Or.inr rfl
  let V : unitaryGroup (Fin 6) ℂ := 1
  let h6 : 1 + 1 + 1 + (1 + 1 + 1) = 6 := rfl
  have hA : witnessA6 = (V : Matrix (Fin 6) (Fin 6) ℂ) * involTSigma 1 1 1 1 h6 s ε₁ ε₂ *
      (V : Matrix (Fin 6) (Fin 6) ℂ)ᴴ := by rw [witnessA6_def]; simp [V, s, ε₁, ε₂]
  obtain ⟨hp1, hp2, hp3, hp4⟩ := idempSVDPlusSigmaVec_blocks h6 s ε₁ ε₂
  obtain ⟨hm1, hm2, hm3, hm4⟩ := idempSVDMinusSigmaVec_blocks h6 s ε₁ ε₂
  refine ⟨idempSVDPlus_eq h6 V hs hε₁ hε₂ hA, idempSVDMinus_eq h6 V hs hε₁ hε₂ hA,
    by rw [(hp1 0).1]; norm_num [s], (hp1 0).2, (hp2 0).1, (hp2 0).2,
    by rw [hp3 0]; norm_num [ε₁], by rw [hp4 0]; norm_num [ε₂],
    by rw [(hm1 0).1]; norm_num [s], (hm1 0).2, (hm2 0).1, (hm2 0).2,
    by rw [hm3 0]; norm_num [ε₁], by rw [hm4 0]; norm_num [ε₂]⟩

end Witness6x6

end Papers.arxiv_1905_11106
