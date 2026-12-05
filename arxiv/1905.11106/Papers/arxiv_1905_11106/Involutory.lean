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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_1905_11106.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Involutory Matrices: Single-Triplet Collapse and Canonical Block Forms

Single-triplet collapse (Section 1–2) and canonical block matrices (Section 2) of Heike Faßbender
and Martin Halwaß, *"On the singular value decomposition of (skew-)involutory and
(skew-)coninvolutory matrices"* (`arXiv:1905.11106`).

## Main declarations

- **Single triplet collapse**: `IsInvolutory.singularValue_eq_one_of_isSingularTriplet_self`,
  `IsInvolutory.singularValue_eq_one_of_isSingularTriplet_neg_self`,
  `IsInvolutory.singularValue_eq_one_of_isSingularTriplet_neg_left`,
  `IsInvolutory.eq_one_of_isFullSingularTriplet_self`,
  `IsInvolutory.eq_one_of_isFullSingularTriplet_neg_self`,
  and `IsInvolutory.isSingularTriplet_one_symm`.
- **Canonical block index equivalences and matrices**: `involBlockEquiv`, `involFourBlockEquiv`,
  `involDiagBlockEquiv`, `involSixToFourEquiv`, `involSigma`, `involTReal`, `involT`,
  `involTSigma`, `involZDiag`, `involZ`, `involP`, `involPosSignCount`, `involNegSignCount`.
- **Algebraic, spectral, and similarity properties**: `involT_isInvolutory`,
  `involTSigma_isInvolutory`, `involZ_mul_involT_mul_inv`,
  `involP_mul_involT_mul_conjTranspose`, `involTReal_charpoly`, `involT_charpoly`,
  and `involT_isConj_diag`.

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106`):
  single-triplet collapse (lines 251–263) and canonical block matrices Eq. (2.1),
  Eq. (2.2), `Z T Z⁻¹`, Eq. (2.3), characteristic polynomial, and
  diagonalization of `T` (Section 2, lines 378–466).
-/

@[expose] public section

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

private lemma orthogonal_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (P : orthogonalGroup n ℝ) : (P : Matrix n n ℝ) * (P : Matrix n n ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp P.property

private lemma orthogonal_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (P : orthogonalGroup n ℝ) : (P : Matrix n n ℝ)ᵀ * (P : Matrix n n ℝ) = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp P.property

private lemma map_ofReal_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j; simp [conjTranspose_apply]

private lemma map_ofReal_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (P : orthogonalGroup n ℝ) :
    (P : Matrix n n ℝ).map Complex.ofReal ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, map_ofReal_conjTranspose, ← map_ofReal_mul,
    orthogonal_mul_transpose P, map_ofReal_one]

private lemma isInvolutory_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B * B = 1) : IsInvolutory (B.map Complex.ofReal) := by
  rw [isInvolutory_iff, sq, ← map_ofReal_mul, hB, map_ofReal_one]

private lemma toLp_col_ofReal_eq {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    WithLp.toLp 2 v.ofLp = v := rfl

private lemma inner_toLp_col_eq {n : ℕ} (u v : Fin n → ℂ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ = ∑ i : Fin n, star (u i) * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]

private lemma unitaryOfOrthonormal_mem {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) :
    Matrix.of (fun i j : Fin n ↦ (v j).ofLp i) ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext j k
  have hjk := orthonormal_iff_ite.mp hv j k
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  simpa [conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def,
    mul_comm] using hjk

private def unitaryOfOrthonormal {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j ↦ (v j).ofLp i, unitaryOfOrthonormal_mem v hv⟩

private lemma unitaryOfOrthonormal_col {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) (j : Fin n) :
    (unitaryOfOrthonormal v hv : Matrix (Fin n) (Fin n) ℂ).col j = (v j).ofLp := rfl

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
    · calc A = A * ((V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
            rw [unitary_mul_conj V, Matrix.mul_one]
        _ = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            rw [← Matrix.mul_assoc, h]
  rw [hVmul]
  constructor
  · intro h j; ext i
    have hij := congr_fun₂ h i j
    rw [Matrix.mul_apply, mul_diagonal] at hij
    simpa [mulVec, dotProduct, col_apply, mul_comm] using hij
  · intro h; ext i j
    have hij := congr_fun (h j) i
    rw [Matrix.mul_apply, mul_diagonal]
    simpa [mulVec, dotProduct, col_apply, mul_comm] using hij

private lemma inner_hermitian_eigenvector_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) {x y : EuclideanSpace ℂ (Fin n)}
    (hx : H *ᵥ x.ofLp = μ₁ • x.ofLp) (hy : H *ᵥ y.ofLp = μ₂ • y.ofLp) :
    ⟪x, y⟫_ℂ = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hL : ⟪toEuclideanLin H x, y⟫_ℂ = star μ₁ * ⟪x, y⟫_ℂ := by
      have hx' : toEuclideanLin H x = μ₁ • x := congrArg (WithLp.toLp 2) hx
      rw [hx', inner_smul_left, starRingEnd_apply]
    have hR : ⟪toEuclideanLin H x, y⟫_ℂ = μ₂ * ⟪x, y⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
      have hy' : toEuclideanLin H y = μ₂ • y := congrArg (WithLp.toLp 2) hy
      rw [hy', inner_smul_right]
    have hμ₁_real : star μ₁ = μ₁ := by
      have hself : ⟪toEuclideanLin H x, x⟫_ℂ = ⟪x, toEuclideanLin H x⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
      have hx' : toEuclideanLin H x = μ₁ • x := congrArg (WithLp.toLp 2) hx
      rw [hx', inner_smul_left, inner_smul_right, starRingEnd_apply] at hself
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hx0) hself
    rw [hμ₁_real] at hL
    have hdiff : (μ₁ - μ₂) * ⟪x, y⟫_ℂ = 0 := by rw [sub_mul, ← hL, ← hR, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private lemma filter_antitone_mem_iff {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ (i : ℕ) < S.card := by
  constructor
  · intro hi; by_contra hge; rw [not_lt] at hge
    have hsub : Finset.Iic i ⊆ S := fun j hj ↦ hdown j i (Finset.mem_Iic.mp hj) hi
    have hcard := Finset.card_le_card hsub
    have hic : (Finset.Iic i).card = (i : ℕ) + 1 := by
      have h := Fin.card_Iic i; omega
    omega
  · intro hlt; by_contra hni
    have hsub : S ⊆ Finset.Iio i := fun j hj ↦ Finset.mem_Iio.mpr <| by
      by_contra hge; exact hni (hdown i j (not_lt.mp hge) hj)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard; omega

end Helpers

/-! ### 1. Single Singular-Triplet Collapse Cases -/

section SingleTripletCollapse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `(u, u, σ)` is a singular triplet of an involutory matrix `A`, then `σ = 1` and `u` is a
`+1`-eigenvector of `A`. -/
theorem IsInvolutory.singularValue_eq_one_of_isSingularTriplet_self {A : Matrix n n ℂ}
    (hA : IsInvolutory A) {u : n → ℂ} {σ : ℝ} (h : IsSingularTriplet A u u σ) :
    σ = 1 ∧ A *ᵥ u = u := by
  rcases Papers.arxiv_1905_11106.isSingularTriplet_iff.mp h with ⟨hu, _, hσ, hAu⟩
  have hne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hsq : u = (σ ^ 2 : ℂ) • u := by
    calc u = (A * A) *ᵥ u := by rw [hA.mul_self, Matrix.one_mulVec]
      _ = A *ᵥ ((σ : ℂ) • u) := by rw [← Matrix.mulVec_mulVec, hAu]
      _ = (σ ^ 2 : ℂ) • u := by rw [Matrix.mulVec_smul, hAu, smul_smul, ← sq]
  have hσsq : (σ ^ 2 : ℂ) = 1 := sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hsq, sub_self])).resolve_right hne)
  have hσ1 : σ = 1 := (sq_eq_one_iff.mp (by exact_mod_cast hσsq)).resolve_right (by linarith)
  exact ⟨hσ1, by simpa [hσ1] using hAu⟩

/-- If `(u, -u, σ)` is a singular triplet of an involutory matrix `A`, then `σ = 1` and `u` is a
`-1`-eigenvector of `A`. -/
theorem IsInvolutory.singularValue_eq_one_of_isSingularTriplet_neg_self {A : Matrix n n ℂ}
    (hA : IsInvolutory A) {u : n → ℂ} {σ : ℝ} (h : IsSingularTriplet A u (-u) σ) :
    σ = 1 ∧ A *ᵥ u = -u := by
  rcases Papers.arxiv_1905_11106.isSingularTriplet_iff.mp h with ⟨hu, _, hσ, hAu⟩
  have hne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hAu' : A *ᵥ u = -(σ : ℂ) • u := by
    have := congrArg Neg.neg hAu
    simpa [Matrix.mulVec_neg, neg_smul] using this
  have hsq : u = (σ ^ 2 : ℂ) • u := by
    calc u = (A * A) *ᵥ u := by rw [hA.mul_self, Matrix.one_mulVec]
      _ = A *ᵥ (-(σ : ℂ) • u) := by rw [← Matrix.mulVec_mulVec, hAu']
      _ = (σ ^ 2 : ℂ) • u := by
        rw [Matrix.mulVec_smul, hAu', smul_smul, neg_mul_neg, ← sq]
  have hσsq : (σ ^ 2 : ℂ) = 1 := sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hsq, sub_self])).resolve_right hne)
  have hσ1 : σ = 1 := (sq_eq_one_iff.mp (by exact_mod_cast hσsq)).resolve_right (by linarith)
  exact ⟨hσ1, by simpa [hσ1] using hAu'⟩

/-- If `(-u, u, σ)` is a singular triplet of an involutory matrix `A`, then `σ = 1` and `u` is a
`-1`-eigenvector of `A`. -/
theorem IsInvolutory.singularValue_eq_one_of_isSingularTriplet_neg_left {A : Matrix n n ℂ}
    (hA : IsInvolutory A) {u : n → ℂ} {σ : ℝ} (h : IsSingularTriplet A (-u) u σ) :
    σ = 1 ∧ A *ᵥ u = -u := by
  have h' : IsSingularTriplet A u (-u) σ := by simpa using h.neg
  exact hA.singularValue_eq_one_of_isSingularTriplet_neg_self h'

/-- Full-triplet `+1` collapse: if `(u, u, σ)` is a full singular triplet of an involutory
matrix `A`, then `σ = 1`, `A *ᵥ u = u`, and `Aᴴ *ᵥ u = u`. -/
theorem IsInvolutory.eq_one_of_isFullSingularTriplet_self {A : Matrix n n ℂ}
    (hA : IsInvolutory A) {u : n → ℂ} {σ : ℝ} (h : IsFullSingularTriplet A u u σ) :
    σ = 1 ∧ A *ᵥ u = u ∧ Aᴴ *ᵥ u = u := by
  obtain ⟨hσ, hAu⟩ := hA.singularValue_eq_one_of_isSingularTriplet_self h.isSingularTriplet
  exact ⟨hσ, hAu, by simpa [hσ] using h.2⟩

/-- Full-triplet `-1` collapse: if `(u, -u, σ)` is a full singular triplet of an involutory
matrix `A`, then `σ = 1`, `A *ᵥ u = -u`, and `Aᴴ *ᵥ u = -u`. -/
theorem IsInvolutory.eq_one_of_isFullSingularTriplet_neg_self {A : Matrix n n ℂ}
    (hA : IsInvolutory A) {u : n → ℂ} {σ : ℝ} (h : IsFullSingularTriplet A u (-u) σ) :
    σ = 1 ∧ A *ᵥ u = -u ∧ Aᴴ *ᵥ u = -u := by
  obtain ⟨hσ, hAu⟩ := hA.singularValue_eq_one_of_isSingularTriplet_neg_self h.isSingularTriplet
  exact ⟨hσ, hAu, by simpa [hσ] using h.2⟩

/-- On singular value `1`, `(u, v, 1)` is a singular triplet of an involutory matrix `A` iff
`(v, u, 1)` is. -/
theorem IsInvolutory.isSingularTriplet_one_symm {A : Matrix n n ℂ} (hA : IsInvolutory A)
    {u v : n → ℂ} : IsSingularTriplet A u v 1 ↔ IsSingularTriplet A v u 1 := by
  simpa using hA.isSingularTriplet_iff (u := u) (v := v) (σ := 1)

end SingleTripletCollapse

/-! ### 2. Canonical Block Index Equivalences and Matrices -/

section CanonicalBlockForms

/-- Six-block index equivalence splitting `Fin n` into blocks of sizes `ν, μ, δ, ν, μ, η` when
`ν + μ + δ + (ν + μ + η) = n`. -/
def involBlockEquiv (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η ≃ Fin n :=
  let e1 : Fin μ ⊕ Fin η ≃ Fin (μ + η) := finSumFinEquiv
  let e2 : Fin ν ⊕ Fin (μ + η) ≃ Fin (ν + (μ + η)) := finSumFinEquiv
  let e3 : Fin δ ⊕ Fin (ν + (μ + η)) ≃ Fin (δ + (ν + (μ + η))) := finSumFinEquiv
  let e4 : Fin μ ⊕ Fin (δ + (ν + (μ + η))) ≃ Fin (μ + (δ + (ν + (μ + η)))) := finSumFinEquiv
  let e5 : Fin ν ⊕ Fin (μ + (δ + (ν + (μ + η)))) ≃ Fin (ν + (μ + (δ + (ν + (μ + η))))) :=
    finSumFinEquiv
  (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (Equiv.refl _) e1)))).trans
    ((Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (Equiv.refl _) e2))).trans
      ((Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (Equiv.refl _) e3)).trans
        ((Equiv.sumCongr (Equiv.refl _) e4).trans
          (e5.trans (finCongr (by omega))))))

@[simp] theorem involBlockEquiv_b1_val (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (i : Fin ν) :
    (involBlockEquiv ν μ δ η h (Sum.inl i) : ℕ) = i := by
  simp [involBlockEquiv]

@[simp] theorem involBlockEquiv_b2_val (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (i : Fin μ) :
    (involBlockEquiv ν μ δ η h (Sum.inr (Sum.inl i)) : ℕ) = ν + i := by
  simp [involBlockEquiv]

@[simp] theorem involBlockEquiv_b3_val (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (i : Fin δ) :
    (involBlockEquiv ν μ δ η h (Sum.inr (Sum.inr (Sum.inl i))) : ℕ) = ν + μ + i := by
  simp [involBlockEquiv]; omega

@[simp] theorem involBlockEquiv_b4_val (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (i : Fin ν) :
    (involBlockEquiv ν μ δ η h (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) : ℕ) =
      ν + μ + δ + i := by
  simp [involBlockEquiv]; omega

@[simp] theorem involBlockEquiv_b5_val (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (i : Fin μ) :
    (involBlockEquiv ν μ δ η h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) : ℕ) =
      ν + μ + δ + ν + i := by
  simp [involBlockEquiv]; omega

@[simp] theorem involBlockEquiv_b6_val (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (i : Fin η) :
    (involBlockEquiv ν μ δ η h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) : ℕ) =
      ν + μ + δ + ν + μ + i := by
  simp [involBlockEquiv]; omega

/-- Four-block index equivalence splitting `Fin n` into blocks of sizes `k, δ, k, η` when
`k + δ + (k + η) = n`. -/
def involFourBlockEquiv (k δ η : ℕ) {n : ℕ} (h : k + δ + (k + η) = n) :
    Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η ≃ Fin n :=
  let e1 : Fin k ⊕ Fin η ≃ Fin (k + η) := finSumFinEquiv
  let e2 : Fin δ ⊕ Fin (k + η) ≃ Fin (δ + (k + η)) := finSumFinEquiv
  let e3 : Fin k ⊕ Fin (δ + (k + η)) ≃ Fin (k + (δ + (k + η))) := finSumFinEquiv
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) e1)).trans
    ((Equiv.sumCongr (Equiv.refl _) e2).trans (e3.trans (finCongr (by omega))))

/-- Diagonalized-form index equivalence splitting `Fin n` into blocks of sizes `k, k, δ, η`
when `k + k + δ + η = n`. -/
def involDiagBlockEquiv (k δ η : ℕ) {n : ℕ} (h : k + k + δ + η = n) :
    Fin k ⊕ Fin k ⊕ Fin δ ⊕ Fin η ≃ Fin n :=
  let e1 : Fin δ ⊕ Fin η ≃ Fin (δ + η) := finSumFinEquiv
  let e2 : Fin k ⊕ Fin (δ + η) ≃ Fin (k + (δ + η)) := finSumFinEquiv
  let e3 : Fin k ⊕ Fin (k + (δ + η)) ≃ Fin (k + (k + (δ + η))) := finSumFinEquiv
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) e1)).trans
    ((Equiv.sumCongr (Equiv.refl _) e2).trans (e3.trans (finCongr (by omega))))

/-- Grouping the `(ν, μ)` blocks in the six-block index type into `Fin (ν + μ)` blocks of the
four-block index type. -/
def involSixToFourEquiv (ν μ δ η : ℕ) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η ≃
      Fin (ν + μ) ⊕ Fin δ ⊕ Fin (ν + μ) ⊕ Fin η where
  toFun
    | Sum.inl i => Sum.inl (finSumFinEquiv (Sum.inl i))
    | Sum.inr (Sum.inl i) => Sum.inl (finSumFinEquiv (Sum.inr i))
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) =>
        Sum.inr (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl i))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =>
        Sum.inr (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr i))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl x => match finSumFinEquiv.symm x with
      | Sum.inl i => Sum.inl i
      | Sum.inr i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inl x)) => match finSumFinEquiv.symm x with
      | Sum.inl i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
      | Sum.inr i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | Sum.inr (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  left_inv x := by
    rcases x with i | (i | (i | (i | (i | i)))) <;> simp
  right_inv y := by
    rcases y with x | (i | (x | i))
    · cases h : finSumFinEquiv.symm x <;>
        simpa [h] using finSumFinEquiv.apply_symm_apply x
    · rfl
    · cases h : finSumFinEquiv.symm x <;>
        simpa [h] using finSumFinEquiv.apply_symm_apply x
    · rfl

theorem involFourBlockEquiv_comp_sixToFour (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) :
    (involSixToFourEquiv ν μ δ η).trans (involFourBlockEquiv (ν + μ) δ η h) =
      involBlockEquiv ν μ δ η h := by
  ext x; rcases x with i | (i | (i | (i | (i | i)))) <;>
    simp [involSixToFourEquiv, involFourBlockEquiv, involBlockEquiv] <;> omega

/-- Block-diagonal singular value vector `diag(S, I_μ, I_δ, S⁻¹, I_μ, I_η)` on the six-block
index type. -/
noncomputable def involSigmaVec {ν μ δ η : ℕ} (s : Fin ν → ℝ) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℝ
  | Sum.inl j => s j
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => (s j)⁻¹
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 1

/-- Real canonical singular-value diagonal matrix `Σ = diag(S, I_μ, I_δ, S⁻¹, I_μ, I_η)`. -/
noncomputable def involSigmaReal (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i ↦ involSigmaVec s ((involBlockEquiv ν μ δ η h).symm i)

/-- Complex canonical singular-value diagonal matrix `Σ = diag(S, I_μ, I_δ, S⁻¹, I_μ, I_η)`. -/
noncomputable def involSigma (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i ↦ (involSigmaVec s ((involBlockEquiv ν μ δ η h).symm i) : ℂ)

/-- Diagonal `±1` block `D_δ` of single-`1` singular vector signs on `Fin δ`. -/
def involSignsD {δ : ℕ} (ε₁ : Fin δ → ℝ) : Matrix (Fin δ) (Fin δ) ℝ := diagonal ε₁

/-- Diagonal `±1` block `E_η` of single-`1` singular vector signs on `Fin η`. -/
def involSignsE {η : ℕ} (ε₂ : Fin η → ℝ) : Matrix (Fin η) (Fin η) ℝ := diagonal ε₂

/-- Block involution permutation on the six-block index type swapping blocks `(1 ↔ 4)` and
`(2 ↔ 5)` and fixing blocks `3` (`δ`) and `6` (`η`). -/
def involSwapPerm (ν μ δ η : ℕ) :
    Equiv.Perm (Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) where
  toFun
    | Sum.inl i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  invFun
    | Sum.inl i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  left_inv x := by rcases x with i | (i | (i | (i | (i | i)))) <;> rfl
  right_inv x := by rcases x with i | (i | (i | (i | (i | i)))) <;> rfl

/-- Sign function on the six-block index type (`1` on `ν, μ` blocks, `ε₁` on `δ`, `ε₂` on `η`). -/
def involSignVec {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl i)) => ε₁ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => ε₂ i

/-- Six-block matrix `T` prior to reindexing to `Fin n`. -/
def involTBlock (ν μ δ η : ℕ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Matrix (Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η)
      (Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) ℝ :=
  Matrix.of fun i j ↦ if involSwapPerm ν μ δ η i = j then involSignVec ε₁ ε₂ i else 0

/-- Real canonical matrix `T` from the involutory SVD `U = V * T`. -/
def involTReal (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
    (involTBlock ν μ δ η ε₁ ε₂)

/-- Complex canonical matrix `T` from the involutory SVD `U = V * T`. -/
def involT (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (involTReal ν μ δ η h ε₁ ε₂).map Complex.ofReal

/-- Definitional expansion of `involSigmaReal`. -/
theorem involSigmaReal_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) :
    involSigmaReal ν μ δ η h s =
      diagonal fun i ↦ involSigmaVec s ((involBlockEquiv ν μ δ η h).symm i) := by rfl

/-- Definitional expansion of `involSigma`. -/
theorem involSigma_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) :
    involSigma ν μ δ η h s =
      diagonal fun i ↦ (involSigmaVec s ((involBlockEquiv ν μ δ η h).symm i) : ℂ) := by rfl

/-- `involSigma` is the complex lift of `involSigmaReal`. -/
theorem involSigma_eq_map_ofReal (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) :
    involSigma ν μ δ η h s = (involSigmaReal ν μ δ η h s).map Complex.ofReal := by
  ext i j; by_cases hij : i = j <;> simp [involSigma, involSigmaReal, hij]

/-- Definitional expansion of `involTReal`. -/
theorem involTReal_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involTReal ν μ δ η h ε₁ ε₂ =
      Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
        (involTBlock ν μ δ η ε₁ ε₂) := by rfl

/-- Definitional expansion of `involT`. -/
theorem involT_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involT ν μ δ η h ε₁ ε₂ = (involTReal ν μ δ η h ε₁ ε₂).map Complex.ofReal := by rfl

private lemma involSwapPerm_involutive (ν μ δ η : ℕ) (x : _) :
    involSwapPerm ν μ δ η (involSwapPerm ν μ δ η x) = x := by
  rcases x with i | (i | (i | (i | (i | i)))) <;> rfl

private lemma involSignVec_swap {ν μ δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) (x : _) :
    involSignVec ε₁ ε₂ (involSwapPerm ν μ δ η x) = involSignVec ε₁ ε₂ x := by
  rcases x with i | (i | (i | (i | (i | i)))) <;> rfl

@[simp, grind =] theorem involTBlock_transpose (ν μ δ η : ℕ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (involTBlock ν μ δ η ε₁ ε₂)ᵀ = involTBlock ν μ δ η ε₁ ε₂ := by
  ext i j
  simp only [transpose_apply, involTBlock, of_apply]
  have hiff : involSwapPerm ν μ δ η j = i ↔ involSwapPerm ν μ δ η i = j := by
    constructor <;> intro h <;> subst h <;> exact involSwapPerm_involutive ν μ δ η _
  by_cases h : involSwapPerm ν μ δ η j = i
  · subst h
    simp only [↓reduceIte, involSwapPerm_involutive, involSignVec_swap]
  · have h' : involSwapPerm ν μ δ η i ≠ j := mt hiff.mpr h
    simp only [h, h', ↓reduceIte]

@[simp, grind =] theorem involTReal_transpose (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (involTReal ν μ δ η h ε₁ ε₂)ᵀ = involTReal ν μ δ η h ε₁ ε₂ := by
  rw [involTReal, reindex_apply, transpose_submatrix, involTBlock_transpose]

@[simp, grind =] theorem involT_conjTranspose (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    (involT ν μ δ η h ε₁ ε₂)ᴴ = involT ν μ δ η h ε₁ ε₂ := by
  rw [involT, map_ofReal_conjTranspose, involTReal_transpose]

theorem involTBlock_mul_self (ν μ δ η : ℕ) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    involTBlock ν μ δ η ε₁ ε₂ * involTBlock ν μ δ η ε₁ ε₂ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (involSwapPerm ν μ δ η i)
    (fun k _ hk ↦ by simp [involTBlock, hk.symm]) (by simp)]
  simp only [involTBlock, of_apply, ↓reduceIte, involSwapPerm_involutive, Matrix.one_apply]
  rw [involSignVec_swap]
  have hsq : involSignVec (ν := ν) (μ := μ) ε₁ ε₂ i *
      involSignVec (ν := ν) (μ := μ) ε₁ ε₂ i = 1 := by
    rcases i with a | (a | (a | (a | (a | a)))) <;> simp only [involSignVec] <;>
      try norm_num
    · rcases hε₁ a with ha | ha <;> simp [ha]
    · rcases hε₂ a with ha | ha <;> simp [ha]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, hsq]
  · simp only [hij, ↓reduceIte, mul_zero]

theorem involTReal_mul_self (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    involTReal ν μ δ η h ε₁ ε₂ * involTReal ν μ δ η h ε₁ ε₂ = 1 := by
  rw [involTReal, reindex_apply, submatrix_mul_equiv, involTBlock_mul_self ν μ δ η hε₁ hε₂,
    submatrix_one_equiv]

theorem involTReal_mem_orthogonalGroup (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    involTReal ν μ δ η h ε₁ ε₂ ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff _ _, involTReal_transpose, involTReal_mul_self ν μ δ η h hε₁ hε₂]

theorem involT_isInvolutory (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    IsInvolutory (involT ν μ δ η h ε₁ ε₂) :=
  isInvolutory_map_ofReal (involTReal_mul_self ν μ δ η h hε₁ hε₂)

theorem involT_mem_unitaryGroup (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    involT ν μ δ η h ε₁ ε₂ ∈ unitaryGroup (Fin n) ℂ :=
  map_ofReal_mem_unitaryGroup ⟨_, involTReal_mem_orthogonalGroup ν μ δ η h hε₁ hε₂⟩

/-- Real matrix product `T * Σ`. -/
noncomputable def involTSigmaReal (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  involTReal ν μ δ η h ε₁ ε₂ * involSigmaReal ν μ δ η h s

/-- Definitional expansion of `involTSigmaReal`. -/
theorem involTSigmaReal_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involTSigmaReal ν μ δ η h s ε₁ ε₂ =
      involTReal ν μ δ η h ε₁ ε₂ * involSigmaReal ν μ δ η h s := by rfl

/-- Complex matrix product `T * Σ`. -/
noncomputable def involTSigma (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  involT ν μ δ η h ε₁ ε₂ * involSigma ν μ δ η h s

/-- Definitional expansion of `involTSigma`. -/
theorem involTSigma_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involTSigma ν μ δ η h s ε₁ ε₂ =
      involT ν μ δ η h ε₁ ε₂ * involSigma ν μ δ η h s := by rfl

theorem involTSigma_eq_map_ofReal (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involTSigma ν μ δ η h s ε₁ ε₂ = (involTSigmaReal ν μ δ η h s ε₁ ε₂).map Complex.ofReal := by
  rw [involTSigma, involTSigmaReal, map_ofReal_mul, involT_def, involSigma_eq_map_ofReal]

theorem involTSigmaReal_mul_self (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, s j ≠ 0) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    involTSigmaReal ν μ δ η h s ε₁ ε₂ * involTSigmaReal ν μ δ η h s ε₁ ε₂ = 1 := by
  let e := involBlockEquiv ν μ δ η h
  have hswap_sig : ∀ x, involSigmaVec (μ := μ) (δ := δ) (η := η) s (involSwapPerm ν μ δ η x) *
      involSigmaVec s x = 1 := by
    intro x; rcases x with j | (j | (j | (j | (j | j)))) <;>
      simp only [involSigmaVec, involSwapPerm, Equiv.coe_fn_mk, mul_one]
    · exact inv_mul_cancel₀ (hs j)
    · exact mul_inv_cancel₀ (hs j)
  have hcomm_prod : involSigmaReal ν μ δ η h s * involTReal ν μ δ η h ε₁ ε₂ *
      involSigmaReal ν μ δ η h s = involTReal ν μ δ η h ε₁ ε₂ := by
    ext i j
    rw [involSigmaReal, involTReal, reindex_apply]
    rw [show involBlockEquiv ν μ δ η h = e from rfl]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, involTBlock, of_apply]
    by_cases hsw : involSwapPerm ν μ δ η (e.symm i) = e.symm j
    · simp only [hsw, ↓reduceIte]
      have h1 : involSigmaVec s (e.symm i) * involSignVec ε₁ ε₂ (e.symm i) *
          involSigmaVec s (e.symm j) = involSignVec ε₁ ε₂ (e.symm i) *
          (involSigmaVec s (e.symm i) * involSigmaVec s (e.symm j)) := by ring
      rw [h1, ← hsw, mul_comm (involSigmaVec s (e.symm i)), hswap_sig, mul_one]
    · simp only [hsw, ↓reduceIte, mul_zero, zero_mul]
  calc involTSigmaReal ν μ δ η h s ε₁ ε₂ * involTSigmaReal ν μ δ η h s ε₁ ε₂
      = involTReal ν μ δ η h ε₁ ε₂ *
          (involSigmaReal ν μ δ η h s * involTReal ν μ δ η h ε₁ ε₂ *
            involSigmaReal ν μ δ η h s) := by
        simp only [involTSigmaReal, Matrix.mul_assoc]
    _ = 1 := by rw [hcomm_prod, involTReal_mul_self ν μ δ η h hε₁ hε₂]

theorem involTSigma_isInvolutory (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, s j ≠ 0) {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    IsInvolutory (involTSigma ν μ δ η h s ε₁ ε₂) := by
  rw [involTSigma_eq_map_ofReal]
  exact isInvolutory_map_ofReal (involTSigmaReal_mul_self ν μ δ η h hs hε₁ hε₂)

/-- Diagonal entries `S^{-1/2}, I_μ, I_δ, S^{1/2}, I_μ, I_η` of the similarity factor `Z₀`. -/
noncomputable def involZVec {ν μ δ η : ℕ} (s : Fin ν → ℝ) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℝ
  | Sum.inl j => (Real.sqrt (s j))⁻¹
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => Real.sqrt (s j)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 1

/-- Diagonal similarity factor `Z₀ = diag(S^{-1/2}, I_μ, I_δ, S^{1/2}, I_μ, I_η)`. -/
noncomputable def involZDiag (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i ↦ (involZVec s ((involBlockEquiv ν μ δ η h).symm i) : ℂ)

/-- Definitional expansion of `involZDiag`. -/
theorem involZDiag_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) :
    involZDiag ν μ δ η h s =
      diagonal fun i ↦ (involZVec s ((involBlockEquiv ν μ δ η h).symm i) : ℂ) := by rfl

/-- Full similarity factor `Z = V * Z₀` satisfying `A = Z * T * Z⁻¹`. -/
noncomputable def involZ (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (V : Matrix (Fin n) (Fin n) ℂ) * involZDiag ν μ δ η h s

/-- Definitional expansion of `involZ`. -/
theorem involZ_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) :
    involZ ν μ δ η h V s = (V : Matrix (Fin n) (Fin n) ℂ) * involZDiag ν μ δ η h s := by rfl

theorem isUnit_involZDiag (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) : IsUnit (involZDiag ν μ δ η h s) := by
  rw [involZDiag, TauCeti.isUnit_diagonal_iff, Pi.isUnit_iff]
  intro i
  rw [isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
  rcases (involBlockEquiv ν μ δ η h).symm i with j | (_ | (_ | (j | (_ | _)))) <;>
    simp only [involZVec, ne_eq, inv_eq_zero, one_ne_zero, not_false_eq_true]
  · exact (Real.sqrt_pos.mpr (hs j)).ne'
  · exact (Real.sqrt_pos.mpr (hs j)).ne'

theorem isUnit_involZ (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) :
    IsUnit (involZ ν μ δ η h V s) :=
  (Unitary.isUnit_coe (U := V)).mul (isUnit_involZDiag ν μ δ η h hs)

theorem involZDiag_mul_involT_mul_inv (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involZDiag ν μ δ η h s * involT ν μ δ η h ε₁ ε₂ * (involZDiag ν μ δ η h s)⁻¹ =
      involTSigma ν μ δ η h s ε₁ ε₂ := by
  let e := involBlockEquiv ν μ δ η h
  have hne : ∀ i : Fin n,
      (involZVec s (e.symm i) : ℂ) ≠ 0 := fun i ↦ by
    rw [Complex.ofReal_ne_zero]
    rcases e.symm i with j | (_ | (_ | (j | (_ | _)))) <;>
      simp only [involZVec, ne_eq, inv_eq_zero, one_ne_zero, not_false_eq_true]
    · exact (Real.sqrt_pos.mpr (hs j)).ne'
    · exact (Real.sqrt_pos.mpr (hs j)).ne'
  have hinv : (involZDiag ν μ δ η h s)⁻¹ =
      diagonal fun i ↦ ((involZVec s (e.symm i) : ℂ))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [involZDiag, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hne i)
  rw [hinv, involZDiag, involTSigma, involT, involTReal, involSigma, reindex_apply]
  rw [show involBlockEquiv ν μ δ η h = e from rfl]
  ext i j
  simp only [map_apply, submatrix_apply, involTBlock, of_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hsw : involSwapPerm ν μ δ η (e.symm i) = e.symm j
  · simp only [hsw, ↓reduceIte]
    have hZ : involZVec (μ := μ) (δ := δ) (η := η) s (e.symm i) *
        (involZVec s (e.symm j))⁻¹ = involSigmaVec s (e.symm j) := by
      rw [← hsw]
      rcases e.symm i with a | (_ | (_ | (a | (_ | _)))) <;>
        simp only [involZVec, involSwapPerm, Equiv.coe_fn_mk, involSigmaVec, inv_one,
          mul_one, inv_inv]
      · rw [← mul_inv, Real.mul_self_sqrt (hs a).le]
      · rw [Real.mul_self_sqrt (hs a).le]
    have hZ_c : (involZVec s (e.symm i) : ℂ) * ((involZVec s (e.symm j) : ℂ))⁻¹ =
        (involSigmaVec s (e.symm j) : ℂ) := by
      exact_mod_cast hZ
    calc (involZVec s (e.symm i) : ℂ) * (involSignVec ε₁ ε₂ (e.symm i) : ℂ) *
          ((involZVec s (e.symm j) : ℂ))⁻¹
        = (involSignVec ε₁ ε₂ (e.symm i) : ℂ) *
            ((involZVec s (e.symm i) : ℂ) * ((involZVec s (e.symm j) : ℂ))⁻¹) := by ring
      _ = (involSignVec ε₁ ε₂ (e.symm i) : ℂ) * (involSigmaVec s (e.symm j) : ℂ) := by rw [hZ_c]
  · simp only [Complex.ofReal_zero, hsw, ↓reduceIte, mul_zero, zero_mul]

theorem involZ_mul_involT_mul_inv (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    involZ ν μ δ η h V s * involT ν μ δ η h ε₁ ε₂ * (involZ ν μ δ η h V s)⁻¹ =
      (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have hinv : (involZ ν μ δ η h V s)⁻¹ =
      (involZDiag ν μ δ η h s)⁻¹ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [involZ, Matrix.mul_inv_rev, coe_unitary_inv]
  rw [hinv, involZ]
  calc (V : Matrix (Fin n) (Fin n) ℂ) * involZDiag ν μ δ η h s *
        involT ν μ δ η h ε₁ ε₂ *
        ((involZDiag ν μ δ η h s)⁻¹ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
      = (V : Matrix (Fin n) (Fin n) ℂ) *
          (involZDiag ν μ δ η h s * involT ν μ δ η h ε₁ ε₂ *
            (involZDiag ν μ δ η h s)⁻¹) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (V : Matrix (Fin n) (Fin n) ℂ) * involTSigma ν μ δ η h s ε₁ ε₂ *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [involZDiag_mul_involT_mul_inv ν μ δ η h hs ε₁ ε₂]

/-- Four-block matrix `P` prior to reindexing to `Fin n`. -/
noncomputable def involPBlock (k δ η : ℕ) :
    Matrix (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) (Fin k ⊕ Fin k ⊕ Fin δ ⊕ Fin η) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => if i = j then 1 / Real.sqrt 2 else 0
    | Sum.inl i, Sum.inr (Sum.inl j) => if i = j then 1 / Real.sqrt 2 else 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => if i = j then -(1 / Real.sqrt 2) else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => if i = j then 1 / Real.sqrt 2 else 0
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) => if i = j then 1 else 0
    | _, _ => 0

private lemma involPBlock_transpose_mul (k δ η : ℕ) :
    (involPBlock k δ η)ᵀ * involPBlock k δ η = 1 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases r with i | (i | (i | i)) <;> rcases c with j | (j | (j | j)) <;>
    simp only [involPBlock, one_div, transpose_apply, of_apply, Matrix.one_apply,
      ite_mul, mul_ite, zero_mul, mul_zero, neg_mul, mul_neg, neg_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] <;>
    (by_cases hij : i = j <;>
      [{ subst hij; simp only [↓reduceIte, h2]; try norm_num };
        simp only [hij, Ne.symm hij, ↓reduceIte, neg_zero, add_zero]])

private lemma involPBlock_mul_transpose (k δ η : ℕ) :
    involPBlock k δ η * (involPBlock k δ η)ᵀ = 1 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases r with i | (i | (i | i)) <;> rcases c with j | (j | (j | j)) <;>
    simp only [involPBlock, one_div, transpose_apply, of_apply, Matrix.one_apply,
      ite_mul, mul_ite, zero_mul, mul_zero, neg_mul, mul_neg, neg_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] <;>
    (by_cases hij : i = j <;>
      [{ subst hij; simp only [↓reduceIte, h2]; try norm_num };
        simp only [hij, ↓reduceIte, neg_zero, add_zero]])

/-- Orthogonal matrix `P` satisfying `P * T * Pᵀ = diag(-I_{ν+μ}, I_{ν+μ}, D_δ, E_η)`. -/
noncomputable def involP (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n) :
    orthogonalGroup (Fin n) ℝ :=
  let eRow := involDiagBlockEquiv (ν + μ) δ η (by omega)
  let eCol := involFourBlockEquiv (ν + μ) δ η h
  ⟨Matrix.reindex eRow eCol (involPBlock (ν + μ) δ η)ᵀ,
    (mem_orthogonalGroup_iff _ _).mpr <| by
      rw [reindex_apply, transpose_submatrix, submatrix_mul_equiv, transpose_transpose,
        involPBlock_transpose_mul, submatrix_one_equiv]⟩

/-- Diagonal vector `(-I_{ν+μ}, I_{ν+μ}, D_δ, E_η)` on `Fin (ν+μ) ⊕ Fin (ν+μ) ⊕ Fin δ ⊕ Fin η`. -/
def involDiagVec {k δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Fin k ⊕ Fin k ⊕ Fin δ ⊕ Fin η → ℝ
  | Sum.inl _ => -1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl i)) => ε₁ i
  | Sum.inr (Sum.inr (Sum.inr i)) => ε₂ i

private noncomputable def involTFourBlock (k δ η : ℕ) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    Matrix (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i = j then ε₁ i else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) => if i = j then ε₂ i else 0
    | _, _ => 0

private lemma involTReal_eq_reindex_four (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let e4 := involFourBlockEquiv (ν + μ) δ η h
    involTReal ν μ δ η h ε₁ ε₂ = Matrix.reindex e4 e4 (involTFourBlock (ν + μ) δ η ε₁ ε₂) := by
  intro e4
  rw [involTReal, ← involFourBlockEquiv_comp_sixToFour ν μ δ η h]
  let g := involSixToFourEquiv ν μ δ η
  change Matrix.reindex (g.trans e4) (g.trans e4) _ = Matrix.reindex e4 e4 _
  ext a b
  simp only [reindex_apply, submatrix_apply, Equiv.symm_trans_apply, involTFourBlock]
  rcases hr : g.symm (e4.symm a) with r1 | (r2 | (r3 | (r4 | (r5 | r6)))) <;>
    rcases hc : g.symm (e4.symm b) with c1 | (c2 | (c3 | (c4 | (c5 | c6)))) <;>
    have ha : e4.symm a = g (g.symm (e4.symm a)) := (g.apply_symm_apply _).symm <;>
    have hb : e4.symm b = g (g.symm (e4.symm b)) := (g.apply_symm_apply _).symm <;>
    rw [hr] at ha <;> rw [hc] at hb <;> rw [ha, hb] <;>
    simp only [involTBlock, involSwapPerm, Equiv.coe_fn_mk, involSignVec, of_apply,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
      involSixToFourEquiv, finSumFinEquiv, Sum.elim_inl, Sum.elim_inr, Equiv.symm_mk, g,
      Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Nat.add_left_cancel_iff]
  all_goals
    split_ifs with hEq <;> [omega; rfl]

theorem involP_mul_involTReal_mul_transpose (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let eRow := involDiagBlockEquiv (ν + μ) δ η (by omega)
    (involP ν μ δ η h : Matrix (Fin n) (Fin n) ℝ) * involTReal ν μ δ η h ε₁ ε₂ *
      (involP ν μ δ η h : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      diagonal fun i ↦ involDiagVec ε₁ ε₂ (eRow.symm i) := by
  intro eRow
  rw [involTReal_eq_reindex_four ν μ δ η h ε₁ ε₂]
  let eCol := involFourBlockEquiv (ν + μ) δ η h
  change (Matrix.reindex eRow eCol (involPBlock (ν + μ) δ η)ᵀ) *
      (Matrix.reindex eCol eCol _) *
      (Matrix.reindex eRow eCol (involPBlock (ν + μ) δ η)ᵀ)ᵀ = _
  rw [reindex_apply, reindex_apply, transpose_submatrix, transpose_transpose,
    submatrix_mul_equiv, submatrix_mul_equiv]
  have hdiag : (involPBlock (ν + μ) δ η)ᵀ * involTFourBlock (ν + μ) δ η ε₁ ε₂ *
      involPBlock (ν + μ) δ η = diagonal (involDiagVec (k := ν + μ) ε₁ ε₂) := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases r with i | (i | (i | i)) <;> rcases c with j | (j | (j | j)) <;>
      simp only [involPBlock, involTFourBlock, involDiagVec, diagonal, one_div, transpose_apply,
        of_apply, ite_mul, mul_ite, zero_mul, mul_zero, neg_mul, mul_neg, neg_zero,
        mul_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] <;>
      (by_cases hij : i = j <;>
        [{ subst hij; simp only [↓reduceIte, h2]; try norm_num };
          simp only [hij, Ne.symm hij, ↓reduceIte, neg_zero, add_zero]])
  rw [hdiag]
  ext i j
  by_cases hij : i = j <;> simp [hij, eRow.symm.injective.ne]

theorem involP_mul_involT_mul_conjTranspose (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) :
    let eRow := involDiagBlockEquiv (ν + μ) δ η (by omega)
    let Pℂ := (involP ν μ δ η h : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    Pℂ * involT ν μ δ η h ε₁ ε₂ * Pℂᴴ =
      diagonal fun i ↦ (involDiagVec ε₁ ε₂ (eRow.symm i) : ℂ) := by
  intro eRow Pℂ
  have hreal := involP_mul_involTReal_mul_transpose ν μ δ η h ε₁ ε₂
  have hmap := congrArg (Matrix.map · Complex.ofReal) hreal
  rw [map_ofReal_mul, map_ofReal_mul, ← map_ofReal_conjTranspose] at hmap
  rw [← involT_def] at hmap
  rw [hmap]
  ext i j; by_cases hij : i = j <;> simp [hij, eRow]

/-- Number of `+1` signs among the single-singular-value sign vectors `ε₁` and `ε₂`. -/
noncomputable def involPosSignCount {δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ ε₁ i = 1).card + (Finset.univ.filter fun i ↦ ε₂ i = 1).card

/-- Number of `-1` signs among the single-singular-value sign vectors `ε₁` and `ε₂`. -/
noncomputable def involNegSignCount {δ η : ℕ} (ε₁ : Fin δ → ℝ) (ε₂ : Fin η → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ ε₁ i = -1).card + (Finset.univ.filter fun i ↦ ε₂ i = -1).card

theorem involPosSignCount_add_involNegSignCount {δ η : ℕ} {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    involPosSignCount ε₁ ε₂ + involNegSignCount ε₁ ε₂ = δ + η := by
  have hsplit {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
      (Finset.univ.filter fun i ↦ ε i = 1).card +
        (Finset.univ.filter fun i ↦ ε i = -1).card = m := by
    have hdisj : Disjoint (Finset.univ.filter fun i ↦ ε i = 1)
        (Finset.univ.filter fun i ↦ ε i = -1) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
    have hunion : (Finset.univ.filter fun i ↦ ε i = 1) ∪
        (Finset.univ.filter fun i ↦ ε i = -1) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hε i
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have h1 := hsplit ε₁ hε₁
  have h2 := hsplit ε₂ hε₂
  rw [involPosSignCount, involNegSignCount]
  omega

private lemma prod_X_sub_sign_eq {K : Type*} [Field K] [CharZero K] {m : ℕ} (ε : Fin m → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (f : ℝ →+* K) :
    ∏ i : Fin m, (X - C (f (ε i))) =
      (X + 1) ^ (Finset.univ.filter fun i ↦ ε i = -1).card *
        (X - 1) ^ (Finset.univ.filter fun i ↦ ε i = 1).card := by
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ ε i = -1)
      (Finset.univ.filter fun i ↦ ε i = 1) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
  have hunion : (Finset.univ.filter fun i ↦ ε i = -1) ∪
      (Finset.univ.filter fun i ↦ ε i = 1) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hε i).symm
  nth_rw 1 [← hunion]
  rw [Finset.prod_union hdisj]
  have hneg : ∏ i ∈ Finset.univ.filter (fun i ↦ ε i = -1), (X - C (f (ε i))) =
      (X + 1) ^ (Finset.univ.filter fun i ↦ ε i = -1).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, map_neg, map_one, map_neg, C_1, sub_neg_eq_add]
  have hpos : ∏ i ∈ Finset.univ.filter (fun i ↦ ε i = 1), (X - C (f (ε i))) =
      (X - 1) ^ (Finset.univ.filter fun i ↦ ε i = 1).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, map_one, C_1]
  rw [hneg, hpos]

theorem involTReal_charpoly (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    (involTReal ν μ δ η h ε₁ ε₂).charpoly =
      (X + 1) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - 1) ^ (ν + μ + involPosSignCount ε₁ ε₂) := by
  let P := involP ν μ δ η h
  have hn : (ν + μ) + (ν + μ) + δ + η = n := by omega
  let eRow := involDiagBlockEquiv (ν + μ) δ η hn
  have hdiag := involP_mul_involTReal_mul_transpose ν μ δ η h ε₁ ε₂
  have hchar : (involTReal ν μ δ η h ε₁ ε₂).charpoly =
      (diagonal fun i ↦ involDiagVec ε₁ ε₂ (eRow.symm i)).charpoly := by
    rw [← hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      orthogonal_transpose_mul P, Matrix.one_mul]
  rw [hchar, charpoly_diagonal, ← eRow.prod_comp]
  simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, involDiagVec, map_neg, map_one,
    sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := prod_X_sub_sign_eq ε₁ hε₁ (RingHom.id ℝ)
  have h2 := prod_X_sub_sign_eq ε₂ hε₂ (RingHom.id ℝ)
  simp only [RingHom.id_apply] at h1 h2
  rw [h1, h2]
  simp only [involNegSignCount, involPosSignCount]
  ring

theorem involT_charpoly (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    (involT ν μ δ η h ε₁ ε₂).charpoly =
      (X + 1) ^ (ν + μ + involNegSignCount ε₁ ε₂) *
        (X - 1) ^ (ν + μ + involPosSignCount ε₁ ε₂) := by
  rw [involT_def, show (involTReal ν μ δ η h ε₁ ε₂).map Complex.ofReal =
      (involTReal ν μ δ η h ε₁ ε₂).map Complex.ofRealHom from rfl,
    Matrix.charpoly_map, involTReal_charpoly ν μ δ η h hε₁ hε₂]
  simp [Polynomial.map_pow]

private noncomputable def permTwoPart {n k₁ k₂ : ℕ} (S₁ S₂ : Finset (Fin n))
    (hdisj : Disjoint S₁ S₂) (hk₁ : S₁.card = k₁) (hk₂ : S₂.card = k₂)
    (hsum : k₁ + k₂ = n) : Equiv.Perm (Fin n) :=
  let iso₁ := S₁.orderIsoOfFin hk₁
  let iso₂ := S₂.orderIsoOfFin hk₂
  let eSum : Fin n ≃ Fin k₁ ⊕ Fin k₂ := (finCongr hsum.symm).trans finSumFinEquiv.symm
  let f : Fin n → Fin n := fun i ↦ match eSum i with
    | Sum.inl a => (iso₁ a).1
    | Sum.inr b => (iso₂ b).1
  have hinj : Function.Injective f := by
    intro i j hij
    apply eSum.injective
    rcases hi : eSum i with a | b <;> rcases hj : eSum j with a' | b' <;>
      simp only [f, hi, hj] at hij
    · congr 1; exact iso₁.injective (Subtype.ext hij)
    · exfalso
      have ha1 : (iso₁ a).1 ∈ S₁ := (iso₁ a).2
      have hb2 : (iso₂ b').1 ∈ S₂ := (iso₂ b').2
      rw [hij] at ha1; exact Finset.disjoint_left.mp hdisj ha1 hb2
    · exfalso
      have hb1 : (iso₂ b).1 ∈ S₂ := (iso₂ b).2
      have ha2 : (iso₁ a').1 ∈ S₁ := (iso₁ a').2
      rw [hij] at hb1; exact Finset.disjoint_right.mp hdisj hb1 ha2
    · congr 1; exact iso₂.injective (Subtype.ext hij)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

private lemma permTwoPart_mem_left {n k₁ k₂ : ℕ} (S₁ S₂ : Finset (Fin n))
    (hdisj : Disjoint S₁ S₂) (hk₁ : S₁.card = k₁) (hk₂ : S₂.card = k₂) (hsum : k₁ + k₂ = n)
    {i : Fin n} (hi : (i : ℕ) < k₁) :
    permTwoPart S₁ S₂ hdisj hk₁ hk₂ hsum i ∈ S₁ := by
  have he : ((finCongr hsum.symm).trans finSumFinEquiv.symm) i = Sum.inl ⟨i, hi⟩ := by
    apply finSumFinEquiv.injective; ext; simp
  change (match ((finCongr hsum.symm).trans finSumFinEquiv.symm) i with
    | Sum.inl a => (S₁.orderIsoOfFin hk₁ a).1
    | Sum.inr b => (S₂.orderIsoOfFin hk₂ b).1) ∈ S₁
  rw [he]; exact (S₁.orderIsoOfFin hk₁ ⟨i, hi⟩).2

private lemma permTwoPart_mem_right {n k₁ k₂ : ℕ} (S₁ S₂ : Finset (Fin n))
    (hdisj : Disjoint S₁ S₂) (hk₁ : S₁.card = k₁) (hk₂ : S₂.card = k₂) (hsum : k₁ + k₂ = n)
    {i : Fin n} (hi : k₁ ≤ (i : ℕ)) :
    permTwoPart S₁ S₂ hdisj hk₁ hk₂ hsum i ∈ S₂ := by
  have hlt : (i : ℕ) - k₁ < k₂ := by omega
  have he : ((finCongr hsum.symm).trans finSumFinEquiv.symm) i = Sum.inr ⟨i - k₁, hlt⟩ := by
    apply finSumFinEquiv.injective; ext; simp; omega
  change (match ((finCongr hsum.symm).trans finSumFinEquiv.symm) i with
    | Sum.inl a => (S₁.orderIsoOfFin hk₁ a).1
    | Sum.inr b => (S₂.orderIsoOfFin hk₂ b).1) ∈ S₂
  rw [he]; exact (S₂.orderIsoOfFin hk₂ ⟨i - k₁, hlt⟩).2

private lemma isConj_diagonal_perm {n : ℕ} (d : Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    IsConj (diagonal d) (diagonal (d ∘ π)) := by
  let P : unitaryGroup (Fin n) ℂ := ⟨π.permMatrix ℂ, permMatrix_mem_unitary π⟩
  refine ⟨Unitary.toUnits P, ?_⟩
  rw [SemiconjBy]
  change (π.permMatrix ℂ) * diagonal d = diagonal (d ∘ π) * (π.permMatrix ℂ)
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases hij : π i = j
  · subst hij; simp
  · simp [hij]

theorem involT_isConj_diag (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {ε₁ : Fin δ → ℝ} {ε₂ : Fin η → ℝ}
    (hε₁ : ∀ i, ε₁ i = 1 ∨ ε₁ i = -1) (hε₂ : ∀ i, ε₂ i = 1 ∨ ε₂ i = -1) :
    IsConj (involT ν μ δ η h ε₁ ε₂)
      (diagonal fun i : Fin n ↦
        if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then (-1 : ℂ) else 1) := by
  classical
  have hn : (ν + μ) + (ν + μ) + δ + η = n := by omega
  let eRow := involDiagBlockEquiv (ν + μ) δ η hn
  let Pℂ := (involP ν μ δ η h : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
  have hPunit : Pℂ ∈ unitaryGroup (Fin n) ℂ := map_ofReal_mem_unitaryGroup _
  let d : Fin n → ℂ := fun i ↦ (involDiagVec ε₁ ε₂ (eRow.symm i) : ℂ)
  have hconj1 : IsConj (involT ν μ δ η h ε₁ ε₂) (diagonal d) := by
    have hD1 := involP_mul_involT_mul_conjTranspose ν μ δ η h ε₁ ε₂
    have hPu : Pℂᴴ * Pℂ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hPunit
    refine ⟨Unitary.toUnits ⟨Pℂ, hPunit⟩, ?_⟩
    rw [SemiconjBy]
    change Pℂ * involT ν μ δ η h ε₁ ε₂ = diagonal d * Pℂ
    rw [← hD1]
    change Pℂ * involT ν μ δ η h ε₁ ε₂ = Pℂ * involT ν μ δ η h ε₁ ε₂ * Pℂᴴ * Pℂ
    rw [Matrix.mul_assoc (Pℂ * involT ν μ δ η h ε₁ ε₂), hPu, Matrix.mul_one]
  let Sneg : Finset (Fin n) := Finset.univ.filter fun i ↦ d i = -1
  let Spos : Finset (Fin n) := Finset.univ.filter fun i ↦ d i = 1
  have hdisj : Disjoint Sneg Spos := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; norm_num at h2
  have hunion : Sneg ∪ Spos = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Sneg, Spos, d]
    rcases eRow.symm i with _ | (_ | (a | a))
    · exact Or.inl (by simp [involDiagVec])
    · exact Or.inr (by simp [involDiagVec])
    · rcases hε₁ a with ha | ha <;> simp [involDiagVec, ha]
    · rcases hε₂ a with ha | ha <;> simp [involDiagVec, ha]
  have hSneg_card : Sneg.card = ν + μ + involNegSignCount ε₁ ε₂ := by
    have hcard : Sneg.card =
        (Finset.univ.filter fun x : Fin (ν + μ) ⊕ Fin (ν + μ) ⊕ Fin δ ⊕ Fin η ↦
          (involDiagVec ε₁ ε₂ x : ℂ) = -1).card := by
      refine Finset.card_bij (fun i _ ↦ eRow.symm i) (fun i hi ↦ by simpa [Sneg, d] using hi)
        (fun _ _ _ _ hij ↦ eRow.symm.injective hij)
        (fun x hx ↦ ⟨eRow x, by simpa [Sneg, d] using hx, eRow.symm_apply_apply x⟩)
    rw [hcard, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have hs1 : ∑ i : Fin (ν + μ),
        (if (involDiagVec (k := ν + μ) ε₁ ε₂ (Sum.inl i) : ℂ) = -1 then 1 else 0) =
        ν + μ := by
      calc ∑ i : Fin (ν + μ),
            (if (involDiagVec (k := ν + μ) ε₁ ε₂ (Sum.inl i) : ℂ) = -1 then 1 else 0)
          = ∑ _ : Fin (ν + μ), 1 := Finset.sum_congr rfl fun i _ ↦ by
            split_ifs with h1
            · rfl
            · exfalso; apply h1; simp [involDiagVec]
        _ = ν + μ := by simp
    have hs2 : ∑ i : Fin (ν + μ),
        (if (involDiagVec (k := ν + μ) ε₁ ε₂ (Sum.inr (Sum.inl i)) : ℂ) = -1
          then 1 else 0) = 0 := by
      calc ∑ i : Fin (ν + μ),
            (if (involDiagVec (k := ν + μ) ε₁ ε₂ (Sum.inr (Sum.inl i)) : ℂ) = -1
              then 1 else 0)
          = ∑ _ : Fin (ν + μ), 0 := Finset.sum_congr rfl fun i _ ↦ by
            split_ifs with h1
            · exfalso; simp [involDiagVec] at h1; norm_num at h1
            · rfl
        _ = 0 := by simp
    have hs3 : ∑ i : Fin δ,
        (if (involDiagVec (k := ν + μ) ε₁ ε₂ (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) = -1
          then 1 else 0) = (Finset.univ.filter fun i : Fin δ ↦ ε₁ i = -1).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; simp only [involDiagVec] at h1; exact h2 (by exact_mod_cast h1)
      · exfalso; apply h1; simp [involDiagVec, h2]
      · rfl
    have hs4 : ∑ i : Fin η,
        (if (involDiagVec (k := ν + μ) ε₁ ε₂ (Sum.inr (Sum.inr (Sum.inr i))) : ℂ) = -1
          then 1 else 0) = (Finset.univ.filter fun i : Fin η ↦ ε₂ i = -1).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; simp only [involDiagVec] at h1; exact h2 (by exact_mod_cast h1)
      · exfalso; apply h1; simp [involDiagVec, h2]
      · rfl
    rw [hs1, hs2, hs3, hs4, involNegSignCount]; omega
  have hSpos_card : Spos.card = ν + μ + involPosSignCount ε₁ ε₂ := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin, hSneg_card] at htot
    have hsign := involPosSignCount_add_involNegSignCount hε₁ hε₂
    omega
  have hsum : (ν + μ + involNegSignCount ε₁ ε₂) + (ν + μ + involPosSignCount ε₁ ε₂) = n := by
    have hsign := involPosSignCount_add_involNegSignCount hε₁ hε₂; omega
  let π := permTwoPart Sneg Spos hdisj hSneg_card hSpos_card hsum
  refine hconj1.trans ?_
  have hd_eq : d ∘ π = fun i : Fin n ↦
      if (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂ then (-1 : ℂ) else 1 := by
    funext i
    by_cases hi : (i : ℕ) < ν + μ + involNegSignCount ε₁ ε₂
    · simp only [Function.comp_apply, hi, ↓reduceIte]
      exact (Finset.mem_filter.mp
        (permTwoPart_mem_left Sneg Spos hdisj hSneg_card hSpos_card hsum hi)).2
    · simp only [Function.comp_apply, hi, ↓reduceIte]
      exact (Finset.mem_filter.mp
        (permTwoPart_mem_right Sneg Spos hdisj hSneg_card hSpos_card hsum (not_lt.mp hi))).2
  rw [← hd_eq]
  exact isConj_diagonal_perm d π

end CanonicalBlockForms

end Papers.arxiv_1905_11106
