module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.BiorthogonalBasics
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Quasi-Determinants, Spectral Hessenberg Matrices, and Christoffel–Darboux Kernels

Formalization of Sections 3.1, 3.3, and 3.4 (Propositions 6–7 and 9–14,
`paper.tex:562-720, 767-938`) of Manuel Mañas's lecture notes *"Revisiting Biorthogonal
Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`):

1. **Quasi-determinants, heredity, and bordered representations** (`paper.tex:562-720`):
   heredity principle, leading-principal Gram unit, and bordered quasi-determinants for
   $P_{1, k}$, $H_k$, and $P_{2, k}$.
2. **Shift operators and spectral Hessenberg matrices** (`paper.tex:767-856`):
   shift matrix calculus, lower uni-Hessenberg spectral matrices $J_1, J_2$, spectrality, and
   root–eigenvalue coincidence.
3. **Christoffel–Darboux kernels and reproducing property** (`paper.tex:875-938`):
   projections, the Aitken–Berg–Collar theorem, and the reproducing identity.

## Main declarations

* `Papers.arxiv_1907_04280.quasiDet_heredity_threeBlock`,
  `Papers.arxiv_1907_04280.quasiDetSubset`,
  `Papers.arxiv_1907_04280.quasiDet_heredity_subset`
* `Papers.arxiv_1907_04280.borderedPoly₁Mat`,
  `Papers.arxiv_1907_04280.borderedPoly₂Mat`,
  `Papers.arxiv_1907_04280.leadingPrincipal_gram_isUnit`,
  `Papers.arxiv_1907_04280.poly₁_eq_quasiDetLast`,
  `Papers.arxiv_1907_04280.normSq_eq_quasiDetLast`,
  `Papers.arxiv_1907_04280.poly₂_eq_quasiDetLast`
* `Papers.arxiv_1907_04280.spectralMatrix₁_isLowerUniHessenberg`,
  `Papers.arxiv_1907_04280.spectralMatrix₂_isLowerUniHessenberg`,
  `Papers.arxiv_1907_04280.spectrality_poly₁`, `Papers.arxiv_1907_04280.spectrality_poly₂`,
  `Papers.arxiv_1907_04280.eigenvalue_leadingPrincipal_spectralMatrix₁_iff_root`,
  `Papers.arxiv_1907_04280.eigenvalue_leadingPrincipal_spectralMatrix₂_iff_root`
* `Papers.arxiv_1907_04280.cdKernel_proj_right`,
  `Papers.arxiv_1907_04280.cdKernel_proj_left`,
  `Papers.arxiv_1907_04280.cdKernel_eq_aitkenBergCollar`,
  `Papers.arxiv_1907_04280.cdKernel_reproducing`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Sections 3.1, 3.3, and 3.4 (Propositions 6–7 and 9–14,
  `paper.tex:562-720, 767-938`).

## Formalization notes

* `paper.tex:595, 640, 648` (Section 3.1, Proposition 6) index iterated Schur complements
  $\Theta_I(A)$ by original block labels (so $\Theta_2$ eliminates original block label $2$ in
  $\Theta_1(A)$); under positional indexing (`quasiDet₁`), this is `quasiDet₁ (quasiDet₁ A)` in
  `quasiDet_heredity_threeBlock`.
* `paper.tex:615` (Section 3.1) writes $(A_{1,3}, A_{2,3}, \boxed{A_{3,3}})$ in the bottom row of
  the display for $\Theta_{\{1,2\}}(A)$ instead of $(A_{3,1}, A_{3,2}, \boxed{A_{3,3}})$
  (`609`, `616–626`).
* `paper.tex:636` (Section 3.1) omits the Schur-complement inverse exponent in the $(1,2)$ block
  of the block matrix inverse; the inverse with $(A_{2,2} - A_{2,1} A_{1,1}^{-1} A_{1,2})^{-1}$ is
  proved inside `quasiDet_heredity_threeBlock`.
* `paper.tex:666` (Section 3.1, Proposition 7) prints $G_{k, k-1}$ instead of $G_{k-1, k}$ in the
  last entry of the top-right column of the bordered matrix for $P_{2, k}(x)$; repaired in
  `borderedPoly₂Mat`.
* `paper.tex:880–883` (Section 3.4, Proposition 12) prints upper summation limit $n$ instead of
  $\min(n, m)$ for arbitrary $m \in \mathbb{N}$ and writes $C_j$ for $\lambda_j$ in the second
  RHS; repaired in `cdKernel_proj_right` and `cdKernel_proj_left`.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Quasi-Determinants, Heredity Principle, and Bordered Formulas -/

section QuasiDeterminants

variable {K : Type*} [Field K]

/-- Three-block heredity principle `Θ₁(Θ₁(A)) = Θ_{1,2}(A)` for a `3 × 3` block matrix `A`
indexed by `p₁ ⊕ (p₂ ⊕ p₃)` (repaired label from `paper.tex:562-640`). -/
theorem quasiDet_heredity_threeBlock {p₁ p₂ p₃ : Type*}
    [Fintype p₁] [Fintype p₂] [DecidableEq p₁] [DecidableEq p₂]
    (A : Matrix (p₁ ⊕ (p₂ ⊕ p₃)) (p₁ ⊕ (p₂ ⊕ p₃)) K)
    (hA₁₁ : IsUnit (A.submatrix Sum.inl Sum.inl))
    (hS₂₂ : IsUnit ((quasiDet₁ A).submatrix Sum.inl Sum.inl)) :
    quasiDet₁ (quasiDet₁ A) =
      quasiDet₁ (A.submatrix (Equiv.sumAssoc p₁ p₂ p₃) (Equiv.sumAssoc p₁ p₂ p₃)) := by
  let A₁₁ : Matrix p₁ p₁ K := A.submatrix Sum.inl Sum.inl
  let A₁₂ : Matrix p₁ p₂ K := A.submatrix Sum.inl (Sum.inr ∘ Sum.inl)
  let A₁₃ : Matrix p₁ p₃ K := A.submatrix Sum.inl (Sum.inr ∘ Sum.inr)
  let A₂₁ : Matrix p₂ p₁ K := A.submatrix (Sum.inr ∘ Sum.inl) Sum.inl
  let A₂₂ : Matrix p₂ p₂ K := A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
  let A₂₃ : Matrix p₂ p₃ K := A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
  let A₃₁ : Matrix p₃ p₁ K := A.submatrix (Sum.inr ∘ Sum.inr) Sum.inl
  let A₃₂ : Matrix p₃ p₂ K := A.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
  let A₃₃ : Matrix p₃ p₃ K := A.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
  let S₂₂ := A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂
  let S₂₃ := A₂₃ - A₂₁ * A₁₁⁻¹ * A₁₃
  let S₃₂ := A₃₂ - A₃₁ * A₁₁⁻¹ * A₁₂
  let S₃₃ := A₃₃ - A₃₁ * A₁₁⁻¹ * A₁₃
  have hQ₁ : quasiDet₁ A = Matrix.fromBlocks S₂₂ S₂₃ S₃₂ S₃₃ := by
    rw [quasiDet₁_def]; ext a b; cases a <;> cases b <;>
      simp [S₂₂, S₂₃, S₃₂, S₃₃, A₁₁, A₁₂, A₁₃, A₂₁, A₂₂, A₂₃, A₃₁, A₃₂, A₃₃, Matrix.mul_apply]
  have hS₂₂_eq : (quasiDet₁ A).submatrix Sum.inl Sum.inl = S₂₂ := by rw [hQ₁]; ext a b; rfl
  rw [hS₂₂_eq] at hS₂₂
  let A' := A.submatrix (Equiv.sumAssoc p₁ p₂ p₃) (Equiv.sumAssoc p₁ p₂ p₃)
  let B₁₁ : Matrix (p₁ ⊕ p₂) (p₁ ⊕ p₂) K := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
  let B₁₂ : Matrix (p₁ ⊕ p₂) p₃ K := A'.submatrix Sum.inl Sum.inr
  let B₂₁ : Matrix p₃ (p₁ ⊕ p₂) K := A'.submatrix Sum.inr Sum.inl
  have hB₁₁_eq : A'.submatrix Sum.inl Sum.inl = B₁₁ := by ext a b; cases a <;> cases b <;> rfl
  have hB₂₂_eq : A'.submatrix Sum.inr Sum.inr = A₃₃ := rfl
  let L₁ := Matrix.blockLowerShear (A₂₁ * A₁₁⁻¹)
  let U₁ := Matrix.blockUpperShear (A₁₁⁻¹ * A₁₂)
  let D₁ := Matrix.fromBlocks A₁₁ 0 0 S₂₂
  let L₁inv := Matrix.blockLowerShear (-(A₂₁ * A₁₁⁻¹))
  let U₁inv := Matrix.blockUpperShear (-(A₁₁⁻¹ * A₁₂))
  let D₁inv := Matrix.fromBlocks A₁₁⁻¹ 0 0 S₂₂⁻¹
  have hB₁₁_inv : B₁₁⁻¹ = U₁inv * D₁inv * L₁inv := by
    refine Matrix.inv_eq_right_inv ?_
    have hB₁₁_fac : B₁₁ = L₁ * D₁ * U₁ := by
      have h := schurComplement_ldu_factorization A₁₂ A₂₁ A₂₂ hA₁₁
      rwa [schurComplement₁₁_def] at h
    calc B₁₁ * (U₁inv * D₁inv * L₁inv)
        = L₁ * (D₁ * (U₁ * U₁inv) * D₁inv) * L₁inv := by rw [hB₁₁_fac]; simp only [Matrix.mul_assoc]
      _ = L₁ * (D₁ * D₁inv) * L₁inv := by
            simp [U₁, U₁inv, Matrix.blockUpperShear_def, Matrix.fromBlocks_multiply]
      _ = L₁ * L₁inv := by
            simp [D₁, D₁inv, Matrix.fromBlocks_multiply,
              Matrix.mul_nonsing_inv A₁₁ ((Matrix.isUnit_iff_isUnit_det A₁₁).mp hA₁₁),
              Matrix.mul_nonsing_inv S₂₂ ((Matrix.isUnit_iff_isUnit_det S₂₂).mp hS₂₂),
              Matrix.fromBlocks_one]
      _ = 1 := by simp [L₁, L₁inv, Matrix.blockLowerShear_def, Matrix.fromBlocks_multiply]
  rw [quasiDet₁_def, hQ₁, quasiDet₁_def, hB₁₁_eq, hB₂₂_eq]
  change S₃₃ - S₃₂ * S₂₂⁻¹ * S₂₃ = A₃₃ - B₂₁ * B₁₁⁻¹ * B₁₂
  let Mleft : Matrix p₃ (p₁ ⊕ p₂) K := fun i a ↦ Sum.elim (A₃₁ i) (S₃₂ i) a
  let Mright : Matrix (p₁ ⊕ p₂) p₃ K :=
    fun a j ↦ Sum.elim (fun i₁ ↦ A₁₃ i₁ j) (fun i₂ ↦ S₂₃ i₂ j) a
  have hB₂₁_inl : ∀ i j₁, B₂₁ i (Sum.inl j₁) = A₃₁ i j₁ := fun _ _ ↦ rfl
  have hB₂₁_inr : ∀ i j₂, B₂₁ i (Sum.inr j₂) = A₃₂ i j₂ := fun _ _ ↦ rfl
  have hB₁₂_inl : ∀ i₁ j, B₁₂ (Sum.inl i₁) j = A₁₃ i₁ j := fun _ _ ↦ rfl
  have hB₁₂_inr : ∀ i₂ j, B₁₂ (Sum.inr i₂) j = A₂₃ i₂ j := fun _ _ ↦ rfl
  have hleft : B₂₁ * U₁inv = Mleft := by
    ext i b; rw [Matrix.mul_apply, Fintype.sum_sum_type]; cases b with
    | inl j₁ =>
      simp [U₁inv, Matrix.blockUpperShear_def, hB₂₁_inl, hB₂₁_inr, Matrix.one_apply, Mleft]
    | inr j₂ =>
      simp only [U₁inv, Matrix.blockUpperShear_def, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hB₂₁_inl, hB₂₁_inr, Mleft, Sum.elim_inr]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
        Matrix.neg_apply, mul_neg, sum_neg_distrib]
      rw [← Matrix.mul_apply, ← Matrix.mul_assoc]; simp [S₃₂, sub_eq_neg_add]
  have hright : L₁inv * B₁₂ = Mright := by
    ext a j; rw [Matrix.mul_apply, Fintype.sum_sum_type]; cases a with
    | inl i₁ =>
      simp [L₁inv, Matrix.blockLowerShear_def, hB₁₂_inl, hB₁₂_inr, Matrix.one_apply, Mright]
    | inr i₂ =>
      simp only [L₁inv, Matrix.blockLowerShear_def, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hB₁₂_inl, hB₁₂_inr, Mright, Sum.elim_inr]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
        Matrix.neg_apply, neg_mul, sum_neg_distrib]
      rw [← Matrix.mul_apply]; simp [S₂₃, sub_eq_neg_add]
  have hmid : B₂₁ * B₁₁⁻¹ * B₁₂ = A₃₁ * A₁₁⁻¹ * A₁₃ + S₃₂ * S₂₂⁻¹ * S₂₃ := by
    have hassoc : B₂₁ * B₁₁⁻¹ * B₁₂ = Mleft * D₁inv * Mright := by
      rw [← hleft, ← hright, hB₁₁_inv]; simp only [Matrix.mul_assoc]
    have hD : ∀ (i : p₃) (a : p₁ ⊕ p₂), (Mleft * D₁inv) i a =
        Sum.elim (fun k ↦ (A₃₁ * A₁₁⁻¹) i k) (fun k ↦ (S₃₂ * S₂₂⁻¹) i k) a := fun i a ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]; cases a <;> simp [Mleft, D₁inv, Matrix.mul_apply]
    rw [hassoc]; ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    conv_rhs => rw [Matrix.mul_apply, Matrix.mul_apply]
    congr 1 <;> refine sum_congr rfl fun k _ ↦ ?_ <;> (rw [hD]; rfl)
  rw [hmid]; simp only [S₃₃]; abel

/-- Principal submatrix quasi-determinant `Θ_S(A)` with respect to an index subset `S ⊆ α`
(`paper.tex:646-649`). -/
def quasiDetSubset {α : Type*} [DecidableEq α]
    (A : Matrix α α K) (S : Finset α) :
    Matrix {x : α // x ∉ S} {x : α // x ∉ S} K :=
  quasiDet₁ (A.submatrix (Equiv.sumCompl (· ∈ S)) (Equiv.sumCompl (· ∈ S)))

theorem quasiDetSubset_def {α : Type*} [DecidableEq α]
    (A : Matrix α α K) (S : Finset α) :
    quasiDetSubset A S =
      quasiDet₁ (A.submatrix (Equiv.sumCompl (· ∈ S)) (Equiv.sumCompl (· ∈ S))) := by
  rfl

private def subsetComplEquiv {α : Type*} [DecidableEq α] {I J : Finset α} (hIJ : I ⊆ J) :
    {y : {x : α // x ∉ I} // y ∉ J.subtype (· ∉ I)} ≃ {x : α // x ∉ J} where
  toFun y := ⟨y.1.1, fun hxJ ↦ y.2 ((Finset.mem_subtype (p := (· ∉ I))).mpr hxJ)⟩
  invFun x := ⟨⟨x.1, fun hxI ↦ x.2 (hIJ hxI)⟩,
    fun hxJ' ↦ x.2 ((Finset.mem_subtype (p := (· ∉ I))).mp hxJ')⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Subset heredity principle: eliminating `I` and then `J \ I` agrees with eliminating `J` for
nested subsets `I ⊆ J` (`paper.tex:642-649`). -/
theorem quasiDet_heredity_subset {α : Type*} [DecidableEq α]
    (A : Matrix α α K) {I J : Finset α} (hIJ : I ⊆ J)
    (hI : IsUnit (A.submatrix (fun x : {x : α // x ∈ I} ↦ x.1)
      (fun x : {x : α // x ∈ I} ↦ x.1)))
    (hJI : IsUnit ((quasiDetSubset A I).submatrix
      (fun y : {y : {x : α // x ∉ I} // y ∈ J.subtype (· ∉ I)} ↦ y.1)
      (fun y : {y : {x : α // x ∉ I} // y ∈ J.subtype (· ∉ I)} ↦ y.1))) :
    (quasiDetSubset (quasiDetSubset A I) (J.subtype (· ∉ I))).submatrix
      (fun x : {x : α // x ∉ J} ↦
        (⟨⟨x.1, fun hxI ↦ x.2 (hIJ hxI)⟩,
          fun hxJ' ↦ x.2 ((Finset.mem_subtype (p := (· ∉ I))).mp hxJ')⟩ :
          {y : {x : α // x ∉ I} // y ∉ J.subtype (· ∉ I)}))
      (fun x : {x : α // x ∉ J} ↦
        (⟨⟨x.1, fun hxI ↦ x.2 (hIJ hxI)⟩,
          fun hxJ' ↦ x.2 ((Finset.mem_subtype (p := (· ∉ I))).mp hxJ')⟩ :
          {y : {x : α // x ∉ I} // y ∉ J.subtype (· ∉ I)})) =
      quasiDetSubset A J := by
  let eOut := subsetComplEquiv hIJ
  change (quasiDetSubset (quasiDetSubset A I) (J.subtype (· ∉ I))).submatrix
    eOut.symm eOut.symm = quasiDetSubset A J
  let J' : Finset {x : α // x ∉ I} := J.subtype (· ∉ I)
  let eMid : {x : α // x ∈ J} ≃
      {x : α // x ∈ I} ⊕ {y : {x : α // x ∉ I} // y ∈ J'} :=
    { toFun := fun x ↦
        if hxI : x.1 ∈ I then Sum.inl ⟨x.1, hxI⟩
        else Sum.inr ⟨⟨x.1, hxI⟩, (Finset.mem_subtype (p := (· ∉ I))).mpr x.2⟩
      invFun := fun s ↦ match s with
        | Sum.inl x => ⟨x.1, hIJ x.2⟩
        | Sum.inr y => ⟨y.1.1, (Finset.mem_subtype (p := (· ∉ I))).mp y.2⟩
      left_inv := fun x ↦ by by_cases hxI : x.1 ∈ I <;> simp [hxI]
      right_inv := fun s ↦ by cases s with
        | inl x => simp [x.2]
        | inr y => simp [y.1.2] }
  let eTot := ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr eMid.symm eOut)).trans (Equiv.sumCompl (· ∈ J))
  let M := A.submatrix eTot eTot
  let eI := Equiv.sumCompl (· ∈ I)
  let eJ := Equiv.sumCompl (· ∈ J)
  let eJ' := Equiv.sumCompl (· ∈ J')
  have hM₁₁ : M.submatrix Sum.inl Sum.inl = (A.submatrix eI eI).submatrix Sum.inl Sum.inl := rfl
  have hM₂₂ : M.submatrix Sum.inr Sum.inr =
      ((A.submatrix eI eI).submatrix Sum.inr Sum.inr).submatrix eJ' eJ' := by
    ext a b; cases a <;> cases b <;> rfl
  have hM₂₁ : M.submatrix Sum.inr Sum.inl =
      ((A.submatrix eI eI).submatrix Sum.inr Sum.inl).submatrix eJ' id := by
    ext a b; cases a <;> rfl
  have hM₁₂ : M.submatrix Sum.inl Sum.inr =
      ((A.submatrix eI eI).submatrix Sum.inl Sum.inr).submatrix id eJ' := by
    ext a b; cases b <;> rfl
  have hQ₁_M : quasiDet₁ M = (quasiDetSubset A I).submatrix eJ' eJ' := by
    rw [quasiDetSubset_def, quasiDet₁_def, quasiDet₁_def, hM₁₁, hM₂₂, hM₂₁, hM₁₂]
    dsimp only [eI]; ext a b; simp [Matrix.submatrix_apply, Matrix.mul_apply]
  have hHered := quasiDet_heredity_threeBlock M hI (by
    have h1 : (quasiDet₁ M).submatrix Sum.inl Sum.inl =
        (quasiDetSubset A I).submatrix
          (fun y : {y : {x : α // x ∉ I} // y ∈ J'} ↦ y.1)
          (fun y : {y : {x : α // x ∉ I} // y ∈ J'} ↦ y.1) := by rw [hQ₁_M]; ext a b; rfl
    rwa [h1])
  dsimp only [J', eJ'] at hQ₁_M hHered
  rw [quasiDetSubset_def, ← hQ₁_M, hHered, quasiDetSubset_def]
  ext a b; rw [quasiDet₁_def, quasiDet₁_def]; simp only [Matrix.submatrix_apply, Matrix.sub_apply]
  congr 1; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hmat : (M.submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)).submatrix
      Sum.inl Sum.inl = ((A.submatrix eJ eJ).submatrix Sum.inl Sum.inl).submatrix
      eMid.symm eMid.symm := by ext u v; cases u <;> cases v <;> rfl
  have hinv_eq : ((M.submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)).submatrix
      Sum.inl Sum.inl)⁻¹ = ((A.submatrix eJ eJ).submatrix Sum.inl Sum.inl)⁻¹.submatrix
      eMid.symm eMid.symm := by rw [hmat, Matrix.inv_submatrix_equiv]
  rw [hinv_eq, ← eMid.symm.sum_comp]; refine sum_congr rfl fun j _ ↦ ?_
  have hR : (M.submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)).submatrix
      Sum.inl Sum.inr j (eOut.symm b) =
      (A.submatrix eJ eJ).submatrix Sum.inl Sum.inr (eMid.symm j) b := by cases j <;> rfl
  rw [hR]; congr 1; rw [Matrix.mul_apply, Matrix.mul_apply, ← eMid.symm.sum_comp]
  refine sum_congr rfl fun k _ ↦ ?_
  have hL : (M.submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)).submatrix
      Sum.inr Sum.inl (eOut.symm a) k =
      (A.submatrix eJ eJ).submatrix Sum.inr Sum.inl a (eMid.symm k) := by cases k <;> rfl
  rw [hL]; rfl

/-- Bordered `(k + 1) × (k + 1)` matrix whose last quasi-determinant evaluates `P_{1,k}(x)`
(`paper.tex:656-659`). -/
def borderedPoly₁Mat {K : Type*} [CommSemiring K]
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (k : ℕ) (x : K) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Fin.lastCases
    (Fin.lastCases (x ^ k) (fun j : Fin k ↦ gramMatrix B k j.val))
    (fun i : Fin k ↦ Fin.lastCases (x ^ i.val) (fun j : Fin k ↦ gramMatrix B i.val j.val))

theorem borderedPoly₁Mat_def {K : Type*} [CommSemiring K]
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (k : ℕ) (x : K) :
    borderedPoly₁Mat B k x = Fin.lastCases
      (Fin.lastCases (x ^ k) (fun j : Fin k ↦ gramMatrix B k j.val))
      (fun i : Fin k ↦ Fin.lastCases (x ^ i.val) (fun j : Fin k ↦ gramMatrix B i.val j.val)) := by
  rfl

/-- Bordered `(k + 1) × (k + 1)` matrix whose last quasi-determinant evaluates `P_{2,k}(x)`
(`paper.tex:665-668`). -/
def borderedPoly₂Mat {K : Type*} [CommSemiring K]
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (k : ℕ) (x : K) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Fin.lastCases
    (Fin.lastCases (x ^ k) (fun j : Fin k ↦ x ^ j.val))
    (fun i : Fin k ↦ Fin.lastCases (gramMatrix B i.val k)
      (fun j : Fin k ↦ gramMatrix B i.val j.val))

theorem borderedPoly₂Mat_def {K : Type*} [CommSemiring K]
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (k : ℕ) (x : K) :
    borderedPoly₂Mat B k x = Fin.lastCases
      (Fin.lastCases (x ^ k) (fun j : Fin k ↦ x ^ j.val))
      (fun i : Fin k ↦ Fin.lastCases (gramMatrix B i.val k)
        (fun j : Fin k ↦ gramMatrix B i.val j.val)) := by
  rfl

/-- Every leading principal submatrix of the Gram matrix of a quasi-definite bilinear form is
invertible (`paper.tex:484-493`). -/
theorem leadingPrincipal_gram_isUnit {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) :
    IsUnit (Matrix.leadingPrincipal (gramMatrix B) k) := by
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  have hd_U : Matrix.IsInfUnitUpperTriangular S₂T :=
    ⟨fun i j hij ↦ d.hS₂.1 j i hij, fun i ↦ d.hS₂.2 i⟩
  have hlp : Matrix.leadingPrincipal (gramMatrix B) k =
      Matrix.leadingPrincipal (Matrix.infLowerInv d.S₁) k *
        Matrix.leadingPrincipal (Matrix.infDiag d.H) k *
        Matrix.leadingPrincipal (Matrix.infUpperInv S₂T) k := by
    rw [d.hfac]; change Matrix.leadingPrincipal (Matrix.infMul (Matrix.infMul
        (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H)) (Matrix.infUpperInv S₂T)) k = _
    rw [Matrix.leadingPrincipal_infMul_of_upper _ (Matrix.infUpperInv_isInfUpperTriangular S₂T) k,
      Matrix.leadingPrincipal_infMul_of_lower (Matrix.infLowerInv_isInfLowerTriangular d.S₁) _ k]
  have hL_det : (Matrix.leadingPrincipal (Matrix.infLowerInv d.S₁) k).det = 1 :=
    det_of_finUnitLower ((isFinUnitLower_iff _).mpr
      ⟨fun i j hij ↦ d.hS₁.infLowerInv.1 i.val j.val hij, fun i ↦ d.hS₁.infLowerInv.2 i.val⟩)
  have hU_det : (Matrix.leadingPrincipal (Matrix.infUpperInv S₂T) k).det = 1 :=
    det_of_finUnitUpper ((isFinUnitUpper_iff _).mpr
      ⟨fun i j hij ↦ hd_U.infUpperInv.1 i.val j.val hij, fun i ↦ hd_U.infUpperInv.2 i.val⟩)
  have hD_eq : Matrix.leadingPrincipal (Matrix.infDiag d.H) k =
      Matrix.diagonal (fun i : Fin k ↦ d.H i.val) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Fin.val_ne_of_ne]
  rw [Matrix.isUnit_iff_isUnit_det, hlp, Matrix.det_mul, Matrix.det_mul, hL_det, hU_det,
    hD_eq, Matrix.det_diagonal, one_mul, mul_one]
  exact IsUnit.mk0 _ (prod_ne_zero_iff.mpr fun i _ ↦ d.hH i.val)

private lemma gaussBorel_row₁_eq_neg_mul_inv {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) (j : Fin k) :
    d.S₁ k j.val = - ∑ i : Fin k,
      gramMatrix B k i.val * ((Matrix.leadingPrincipal (gramMatrix B) k)⁻¹ i j) := by
  let G := Matrix.leadingPrincipal (gramMatrix B) k
  have hG_det : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (leadingPrincipal_gram_isUnit d k)
  have horth : ∀ m : Fin k, ∑ i : Fin k, d.S₁ k i.val * G i m = - gramMatrix B k m.val := by
    intro m; have h0 := orthogonality_poly₁_monomial d (Nat.le_of_lt m.isLt)
    rw [ite_eq_right_iff.mpr (fun heq ↦ by omega), poly₁_def, map_sum, LinearMap.sum_apply,
      sum_range_succ, ← Fin.sum_univ_eq_sum_range] at h0
    simp_rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← gramMatrix_apply] at h0
    rw [d.hS₁.2 k, one_mul] at h0; exact eq_neg_of_add_eq_zero_left h0
  calc d.S₁ k j.val
      = ∑ i : Fin k, d.S₁ k i.val * (1 : Matrix (Fin k) (Fin k) K) i j := by simp [Matrix.one_apply]
    _ = ∑ i : Fin k, d.S₁ k i.val * (G * G⁻¹) i j := by rw [Matrix.mul_nonsing_inv G hG_det]
    _ = ∑ m : Fin k, (∑ i : Fin k, d.S₁ k i.val * G i m) * G⁻¹ m j := by
          simp only [Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]; rw [sum_comm]
    _ = - ∑ i : Fin k, gramMatrix B k i.val * G⁻¹ i j := by simp [horth, sum_neg_distrib]

private lemma gaussBorel_row₂_eq_neg_inv_mul {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k : ℕ) (i : Fin k) :
    d.S₂ k i.val = - ∑ j : Fin k,
      ((Matrix.leadingPrincipal (gramMatrix B) k)⁻¹ i j) * gramMatrix B j.val k := by
  let G := Matrix.leadingPrincipal (gramMatrix B) k
  have hG_det : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (leadingPrincipal_gram_isUnit d k)
  have horth : ∀ m : Fin k, ∑ j : Fin k, G m j * d.S₂ k j.val = - gramMatrix B m.val k := by
    intro m; have h0 := orthogonality_monomial_poly₂ d (Nat.le_of_lt m.isLt)
    rw [ite_eq_right_iff.mpr (fun heq ↦ by omega), poly₂_def, map_sum,
      sum_range_succ, ← Fin.sum_univ_eq_sum_range] at h0
    simp_rw [← smul_eq_C_mul, map_smul, smul_eq_mul, ← gramMatrix_apply] at h0
    rw [d.hS₂.2 k, one_mul] at h0; simp only [mul_comm] at h0
    exact eq_neg_of_add_eq_zero_left h0
  calc d.S₂ k i.val
      = ∑ j : Fin k, (1 : Matrix (Fin k) (Fin k) K) i j * d.S₂ k j.val := by simp [Matrix.one_apply]
    _ = ∑ j : Fin k, (G⁻¹ * G) i j * d.S₂ k j.val := by rw [Matrix.nonsing_inv_mul G hG_det]
    _ = ∑ m : Fin k, G⁻¹ i m * (∑ j : Fin k, G m j * d.S₂ k j.val) := by
          simp only [Matrix.mul_apply, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
    _ = - ∑ j : Fin k, G⁻¹ i j * gramMatrix B j.val k := by simp [horth, sum_neg_distrib]

/-- Quasi-determinantal representation of `P_{1,k}(x)` (`paper.tex:656-659`). -/
theorem poly₁_eq_quasiDetLast {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (k : ℕ) (x : K) :
    (poly₁ d k).eval x = quasiDetLast (borderedPoly₁Mat B k x) := by
  rw [poly₁_def, ← coe_evalRingHom, map_sum, sum_range_succ, ← Fin.sum_univ_eq_sum_range,
    quasiDetLast_def]
  have hsub : (borderedPoly₁Mat B k x).submatrix Fin.castSucc Fin.castSucc =
      Matrix.leadingPrincipal (gramMatrix B) k := by
    ext a b; rw [Matrix.submatrix_apply, borderedPoly₁Mat_def]
    simp only [Fin.lastCases_castSucc, Matrix.leadingPrincipal_apply]
  rw [hsub]; simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, borderedPoly₁Mat_def,
    Fin.lastCases_last, Fin.lastCases_castSucc, d.hS₁.2 k, one_mul]
  have hrow : ∀ j : Fin k, d.S₁ k j.val * x ^ j.val = - ∑ i : Fin k, gramMatrix B k i.val *
      ((Matrix.leadingPrincipal (gramMatrix B) k)⁻¹ i j) * x ^ j.val := fun j ↦ by
    rw [gaussBorel_row₁_eq_neg_mul_inv d k j, neg_mul, sum_mul]
  simp_rw [hrow, sum_neg_distrib]; rw [sum_comm, neg_add_eq_sub]

/-- Quasi-determinantal representation `H_k = Θ_*(G^{[k+1]})` of the squared norms
(`paper.tex:660`). -/
theorem normSq_eq_quasiDetLast {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (k : ℕ) :
    d.H k = quasiDetLast (Matrix.leadingPrincipal (gramMatrix B) (k + 1)) := by
  have h0 := orthogonality_poly₁_monomial d (le_refl k)
  rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), poly₁_def, map_sum, LinearMap.sum_apply,
    sum_range_succ, ← Fin.sum_univ_eq_sum_range] at h0
  have hsub : (Matrix.leadingPrincipal (gramMatrix B) (k + 1)).submatrix
      Fin.castSucc Fin.castSucc = Matrix.leadingPrincipal (gramMatrix B) k := rfl
  rw [quasiDetLast_def, hsub]
  simp only [Matrix.leadingPrincipal_apply, Fin.val_last, Fin.val_castSucc]
  have hlast : (B (C (d.S₁ k k) * X ^ k)) (X ^ k) = gramMatrix B k k := by
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, d.hS₁.2 k, one_mul,
      ← gramMatrix_apply]
  have h1 : ∀ j : Fin k, (B (C (d.S₁ k j.val) * X ^ j.val)) (X ^ k) =
      - ∑ i : Fin k, gramMatrix B k i.val *
        ((Matrix.leadingPrincipal (gramMatrix B) k)⁻¹ i j) * gramMatrix B j.val k := fun j ↦ by
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, ← gramMatrix_apply,
      gaussBorel_row₁_eq_neg_mul_inv d k j, neg_mul, sum_mul]
  simp_rw [h1, sum_neg_distrib] at h0; rw [sum_comm] at h0; rw [← h0, hlast]; abel

/-- Quasi-determinantal representation of `P_{2,k}(x)` (`paper.tex:665-668`). -/
theorem poly₂_eq_quasiDetLast {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (k : ℕ) (x : K) :
    (poly₂ d k).eval x = quasiDetLast (borderedPoly₂Mat B k x) := by
  rw [poly₂_def, ← coe_evalRingHom, map_sum, sum_range_succ, ← Fin.sum_univ_eq_sum_range,
    quasiDetLast_def]
  have hsub : (borderedPoly₂Mat B k x).submatrix Fin.castSucc Fin.castSucc =
      Matrix.leadingPrincipal (gramMatrix B) k := by
    ext a b; rw [Matrix.submatrix_apply, borderedPoly₂Mat_def]
    simp only [Fin.lastCases_castSucc, Matrix.leadingPrincipal_apply]
  rw [hsub]; simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, borderedPoly₂Mat_def,
    Fin.lastCases_last, Fin.lastCases_castSucc, d.hS₂.2 k, one_mul]
  have hrow : ∀ i : Fin k, d.S₂ k i.val * x ^ i.val = - ∑ j : Fin k, x ^ i.val *
      ((Matrix.leadingPrincipal (gramMatrix B) k)⁻¹ i j) * gramMatrix B j.val k := fun i ↦ by
    rw [gaussBorel_row₂_eq_neg_inv_mul d k i, neg_mul, sum_mul]
    exact congrArg (- ·) (sum_congr rfl fun j _ ↦ by ring)
  simp_rw [hrow, sum_neg_distrib, neg_add_eq_sub]

end QuasiDeterminants

/-! ### 2. Shift Operators and Spectral Hessenberg Matrices -/

section SpectralMatrices

variable {K : Type*}

/-- Shift eigenvalue identity `Λ χ(x) = x χ(x)` (`paper.tex:769`). -/
theorem infShift_mul_monomialVec [Semiring K] (x : K) (n : ℕ) :
    Matrix.infMul (Matrix.infShift : ℕ → ℕ → K) (fun i _ ↦ monomialVec x i) n 0 =
      x * monomialVec x n := by
  rw [Matrix.infShift_infMul, monomialVec_apply, monomialVec_apply, pow_succ']

/-- Shift eigenvalue identity `Λ χ*(z) = z⁻¹ χ*(z)` (`paper.tex:770`). -/
theorem infShift_mul_invMonomialVec [DivisionSemiring K] (z : K) (n : ℕ) :
    Matrix.infMul (Matrix.infShift : ℕ → ℕ → K) (fun i _ ↦ invMonomialVec z i) n 0 =
      z⁻¹ * invMonomialVec z n := by
  rw [Matrix.infShift_infMul, invMonomialVec_apply, invMonomialVec_apply, pow_succ']

/-- Semi-infinite coisometry identity `Λ Λᵀ = I` (`paper.tex:777`). -/
theorem infShift_infMul_transpose [Semiring K] :
    Matrix.infMul (Matrix.infShift : ℕ → ℕ → K) Matrix.infShiftTranspose = Matrix.infOne := by
  ext i j
  rw [Matrix.infShift_infMul, Matrix.infShiftTranspose_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [Matrix.infOne_apply_ne h, ite_eq_right_iff.mpr (fun heq ↦ by omega)]

/-- Semi-infinite projection identity `Λᵀ Λ = I - E_{0,0}` (`paper.tex:777`). -/
theorem transpose_infMul_infShift [Ring K] (i j : ℕ) :
    Matrix.infMul (Matrix.infShiftTranspose : ℕ → ℕ → K) Matrix.infShift i j =
      (Matrix.infOne : ℕ → ℕ → K) i j - if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i + 1)
    (fun k hk ↦ by simp [Matrix.infShiftTranspose_apply, show i ≠ k + 1 by omega])]
  cases i with
  | zero => cases j <;> simp
  | succ i' =>
    rw [sum_eq_single_of_mem i' (mem_range.mpr (by omega))
      (fun k _ hki ↦ by simp [Matrix.infShiftTranspose_apply, hki.symm])]
    simp only [Matrix.infShiftTranspose_apply, ↓reduceIte, one_mul, Matrix.infShift_apply,
      Nat.succ_ne_zero, false_and, sub_zero]
    by_cases hij : i' + 1 = j
    · subst hij; simp
    · rw [Matrix.infOne_apply_ne hij, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij)]

/-- Lower shift action on monomial vectors `Λᵀ χ(x) = x⁻¹ (I - E_{0,0}) χ(x)` for `x ≠ 0`
(`paper.tex:778`). -/
theorem infShiftTranspose_mul_monomialVec [DivisionSemiring K] {x : K} (hx : x ≠ 0) (n : ℕ) :
    Matrix.infMul (Matrix.infShiftTranspose : ℕ → ℕ → K) (fun i _ ↦ monomialVec x i) n 0 =
      x⁻¹ * (if n = 0 then 0 else monomialVec x n) := by
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := n + 1)
    (fun k hk ↦ by simp [Matrix.infShiftTranspose_apply, show n ≠ k + 1 by omega])]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega))
      (fun k _ hkm ↦ by simp [Matrix.infShiftTranspose_apply, hkm.symm])]
    simp only [Matrix.infShiftTranspose_apply, ↓reduceIte, one_mul, Nat.succ_ne_zero,
      monomialVec_apply, pow_succ', inv_mul_cancel_left₀ hx]

private lemma unitLower_conj_infShift_isLowerUniHessenberg [Field K] {S : ℕ → ℕ → K}
    (hS : Matrix.IsInfUnitLowerTriangular S) :
    (∀ m n : ℕ, m + 1 < n →
      Matrix.infMul (Matrix.infMul S Matrix.infShift) (Matrix.infLowerInv S) m n = 0) ∧
    (∀ m : ℕ,
      Matrix.infMul (Matrix.infMul S Matrix.infShift) (Matrix.infLowerInv S) m (m + 1) = 1) := by
  have hS_shift_bound : ∀ m k : ℕ, m + 2 ≤ k → Matrix.infMul S Matrix.infShift m k = 0 := by
    intro m k hk; rw [Matrix.infMul_eq_sum_of_lower hS.1]
    exact sum_eq_zero fun r hr ↦ by
      rw [mem_range] at hr; simp [Matrix.infShift_apply, show r + 1 ≠ k by omega]
  have hS_shift_super : ∀ m : ℕ, Matrix.infMul S Matrix.infShift m (m + 1) = 1 := by
    intro m; rw [Matrix.infMul_eq_sum_of_lower hS.1, sum_eq_single m]
    · simp [hS.2 m, Matrix.infShift_apply]
    · intro r _ hrm; simp [Matrix.infShift_apply, hrm]
    · intro hm; exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hm
  refine ⟨fun m n hmn ↦ ?_, fun m ↦ ?_⟩
  · rw [Matrix.infMul_eq_sum_range_of_row_bound (hS_shift_bound m)]
    exact sum_eq_zero fun k hk ↦ by
      rw [mem_range] at hk; rw [Matrix.infLowerInv_of_lt S (by omega), mul_zero]
  · rw [Matrix.infMul_eq_sum_range_of_row_bound (hS_shift_bound m), sum_eq_single (m + 1)]
    · rw [hS_shift_super m, Matrix.infLowerInv_diag, hS.2 (m + 1), inv_one, mul_one]
    · intro k hk _; rw [mem_range] at hk; rw [Matrix.infLowerInv_of_lt S (by omega), mul_zero]
    · intro hm; exact absurd (mem_range.mpr (Nat.lt_succ_self (m + 1))) hm

/-- The first spectral matrix `J₁ = S₁ Λ S₁⁻¹` is lower uni-Hessenberg (`paper.tex:789-798`). -/
theorem spectralMatrix₁_isLowerUniHessenberg [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    (∀ m n : ℕ, m + 1 < n → spectralMatrix₁ d m n = 0) ∧
    (∀ m : ℕ, spectralMatrix₁ d m (m + 1) = 1) := by
  rw [spectralMatrix₁_def]; exact unitLower_conj_infShift_isLowerUniHessenberg d.hS₁

/-- The second spectral matrix `J₂ = S₂ Λ S₂⁻¹` is lower uni-Hessenberg (`paper.tex:789-798`). -/
theorem spectralMatrix₂_isLowerUniHessenberg [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    (∀ m n : ℕ, m + 1 < n → spectralMatrix₂ d m n = 0) ∧
    (∀ m : ℕ, spectralMatrix₂ d m (m + 1) = 1) := by
  rw [spectralMatrix₂_def]; exact unitLower_conj_infShift_isLowerUniHessenberg d.hS₂

private lemma poly_spectrality_aux [Field K] {S : ℕ → ℕ → K}
    (hS : Matrix.IsInfUnitLowerTriangular S)
    (P : ℕ → K[X]) (hP : ∀ k : ℕ, P k = ∑ j ∈ range (k + 1), C (S k j) * X ^ j) (m : ℕ) :
    ∑ j ∈ range (m + 2),
      C (Matrix.infMul (Matrix.infMul S Matrix.infShift) (Matrix.infLowerInv S) m j) * P j =
      X * P m := by
  let J := Matrix.infMul (Matrix.infMul S Matrix.infShift) (Matrix.infLowerInv S)
  have hJ_bound : ∀ j : ℕ, m + 2 ≤ j → J m j = 0 :=
    fun j hj ↦ (unitLower_conj_infShift_isLowerUniHessenberg hS).1 m j (by omega)
  have hS_shift_row : Matrix.IsInfRowBounded (Matrix.infMul S Matrix.infShift) :=
    hS.1.isInfRowBounded.infMul (Matrix.infShiftPow_isInfRowBounded 1)
  have hmul : Matrix.infMul J S = Matrix.infMul S Matrix.infShift := by
    rw [Matrix.infMul_assoc_of_row_bounded hS_shift_row hS.infLowerInv.1.isInfRowBounded S,
      Matrix.infLowerInv_infMul hS.1 (fun i ↦ by rw [hS.2]; exact one_ne_zero),
      Matrix.infMul_infOne]
  calc ∑ j ∈ range (m + 2), C (J m j) * P j
      = ∑ j ∈ range (m + 2), C (J m j) * ∑ r ∈ range (j + 1), C (S j r) * X ^ r :=
          sum_congr rfl fun j _ ↦ by rw [hP j]
    _ = ∑ j ∈ range (m + 2), ∑ r ∈ range (m + 2), C (J m j * S j r) * X ^ r := by
          refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
          rw [mul_sum, ← sum_subset (range_mono (by omega : j + 1 ≤ m + 2))]
          · exact sum_congr rfl fun r _ ↦ by rw [map_mul, mul_assoc]
          · intro r hr hknot; rw [mem_range] at hr hknot
            rw [hS.1 j r (by omega), mul_zero, map_zero, zero_mul]
    _ = ∑ r ∈ range (m + 2), C (Matrix.infMul J S m r) * X ^ r := by
          rw [sum_comm]; exact sum_congr rfl fun r _ ↦ by
            rw [Matrix.infMul_eq_sum_range_of_row_bound hJ_bound, map_sum, sum_mul]
    _ = ∑ r ∈ range (m + 2), C (Matrix.infMul S Matrix.infShift m r) * X ^ r := by rw [hmul]
    _ = X * P m := by
          rw [hP m, mul_sum, sum_range_succ']
          have h0 : C (Matrix.infMul S Matrix.infShift m 0) * X ^ 0 = 0 := by
            rw [Matrix.infMul_eq_sum_of_lower hS.1,
              sum_eq_zero fun k _ ↦ by simp [Matrix.infShift_apply], map_zero, zero_mul]
          rw [h0, add_zero]; refine sum_congr rfl fun r hr ↦ ?_
          rw [Matrix.infMul_eq_sum_of_lower hS.1, sum_eq_single r]
          · simp [Matrix.infShift_apply, pow_succ']; ring
          · intro k _ _; simp [Matrix.infShift_apply]; omega
          · intro hmem; exact absurd hr hmem

private lemma spectrality_aux [Field K] {S : ℕ → ℕ → K}
    (hS : Matrix.IsInfUnitLowerTriangular S)
    (P : ℕ → K[X]) (hP : ∀ k : ℕ, P k = ∑ j ∈ range (k + 1), C (S k j) * X ^ j)
    (k : ℕ) (z : K) :
    ∑ j ∈ range (k + 2),
      Matrix.infMul (Matrix.infMul S Matrix.infShift) (Matrix.infLowerInv S) k j *
        (P j).eval z = z * (P k).eval z := by
  have h := congrArg (eval z) (poly_spectrality_aux hS P hP k)
  rw [← coe_evalRingHom, map_sum, map_mul, coe_evalRingHom, eval_X] at h; simpa using h

/-- Spectrality `J₁ P₁(z) = z P₁(z)` (`paper.tex:800-804`). -/
theorem spectrality_poly₁ [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (k : ℕ) (z : K) :
    ∑ j ∈ range (k + 2), spectralMatrix₁ d k j * (poly₁ d j).eval z =
      z * (poly₁ d k).eval z := by
  rw [spectralMatrix₁_def]; exact spectrality_aux d.hS₁ (poly₁ d) (poly₁_def d) k z

/-- Spectrality `J₂ P₂(z) = z P₂(z)` (`paper.tex:800-804`). -/
theorem spectrality_poly₂ [Field K] {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (k : ℕ) (z : K) :
    ∑ j ∈ range (k + 2), spectralMatrix₂ d k j * (poly₂ d j).eval z =
      z * (poly₂ d k).eval z := by
  rw [spectralMatrix₂_def]; exact spectrality_aux d.hS₂ (poly₂ d) (poly₂_def d) k z

private lemma charpoly_of_lowerUniHessenberg_recur [Field K]
    (J : ℕ → ℕ → K) (hJ_zero : ∀ m n : ℕ, m + 1 < n → J m n = 0)
    (hJ_super : ∀ m : ℕ, J m (m + 1) = 1) (P : ℕ → K[X]) (hP₀ : P 0 = 1)
    (hP_rec : ∀ m : ℕ, ∑ j ∈ range (m + 2), C (J m j) * P j = X * P m) (k : ℕ) :
    (Matrix.leadingPrincipal J k).charpoly = P k := by
  cases k with
  | zero => simp [hP₀, Matrix.charpoly]
  | succ m =>
    let Jk : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.leadingPrincipal J (m + 1)
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] := Matrix.charmatrix Jk
    let v : Fin (m + 1) → K[X] := fun j ↦ P j.val
    have hMv : M *ᵥ v = Pi.single (Fin.last m) (P (m + 1)) := by
      ext i
      simp only [M, v, Matrix.mulVec, dotProduct, Matrix.charmatrix_apply, Matrix.diagonal_apply]
      have hdiag : ∑ j : Fin (m + 1), (if i = j then X else 0) * P j.val = X * P i.val := by
        simp [ite_mul]
      simp_rw [sub_mul]; rw [sum_sub_distrib, hdiag]
      have hsum_eq : ∑ j : Fin (m + 1), C (Jk i j) * P j.val =
          if i = Fin.last m then X * P m - P (m + 1) else X * P i.val := by
        by_cases hil : i = Fin.last m
        · subst hil; rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
          have hrec := hP_rec m; rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hrec
          simp only [Jk, Matrix.leadingPrincipal_apply, Fin.val_last, hJ_super m, map_one,
            one_mul] at hrec ⊢
          exact eq_sub_of_add_eq hrec
        · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hil)]
          have hi_lt : i.val < m := by
            have := i.isLt; have : i.val ≠ m := fun h ↦ hil (Fin.ext h); omega
          have hJk : ∀ j : Fin (m + 1), Jk i j = J i.val j.val := fun _ ↦ rfl
          simp_rw [hJk]
          rw [← hP_rec i.val, Fin.sum_univ_eq_sum_range (fun j ↦ C (J i.val j) * P j) (m + 1),
            ← sum_subset (range_mono (by omega : i.val + 2 ≤ m + 1))]
          intro j hj hknot; rw [mem_range] at hj hknot; simp [hJ_zero i.val j (by omega)]
      rw [hsum_eq]; split_ifs with hil <;> simp [hil]
    have hadj := congrArg (fun u ↦ Matrix.adjugate M *ᵥ u) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec] at hadj
    have h0 := congrFun hadj 0
    simp only [Pi.smul_apply, smul_eq_mul, v, Matrix.mulVec_single, Matrix.one_mulVec] at h0
    rw [Fin.val_zero, hP₀, mul_one] at h0
    have hM_det : M.det = Jk.charpoly := rfl
    rw [hM_det] at h0
    have hadj0 : Matrix.adjugate M 0 (Fin.last m) = 1 := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      let S := M.submatrix (Fin.succAbove (Fin.last m)) (Fin.succAbove 0)
      have hne : ∀ a b : Fin m, a.val ≤ b.val → a.castSucc ≠ b.succ := fun a b hab h ↦ by
        have hv := congrArg Fin.val h; rw [Fin.val_castSucc, Fin.val_succ] at hv; omega
      have hS_lower : S.IsLowerTriangular := fun a b hab ↦ by
        have hab' : a.val < b.val := OrderDual.toDual_lt_toDual.mp hab
        simp only [S, M, Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
          Fin.succAbove_last, Fin.succAbove_zero, Jk, Matrix.leadingPrincipal_apply,
          Fin.val_castSucc, Fin.val_succ,
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq (hne a b hab'.le)), zero_sub, neg_eq_zero]
        rw [hJ_zero a.val (b.val + 1) (by omega), map_zero]
      have hS_diag : ∀ a : Fin m, S a a = -1 := fun a ↦ by
        simp only [S, M, Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
          Fin.succAbove_last, Fin.succAbove_zero, Jk, Matrix.leadingPrincipal_apply,
          Fin.val_castSucc, Fin.val_succ,
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq (hne a a le_rfl)), zero_sub]
        rw [hJ_super a.val, map_one]
      have hS_det : S.det = (-1 : K[X]) ^ m := by
        rw [Matrix.det_of_isLowerTriangular S hS_lower]; simp [hS_diag]
      change (-1 : K[X]) ^ (m + 0) * S.det = 1
      rw [add_zero, hS_det, ← pow_add, ← two_mul, pow_mul]; simp
    rw [Matrix.col_apply, op_smul_eq_smul, smul_eq_mul, hadj0, mul_one] at h0; exact h0

/-- Characteristic polynomial of the `k × k` truncation of `J₁` equals `P_{1,k}`
(`paper.tex:810-833`). -/
theorem charpoly_leadingPrincipal_spectralMatrix₁ [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (Matrix.leadingPrincipal (spectralMatrix₁ d) k).charpoly = poly₁ d k := by
  refine charpoly_of_lowerUniHessenberg_recur (spectralMatrix₁ d)
    (spectralMatrix₁_isLowerUniHessenberg d).1 (spectralMatrix₁_isLowerUniHessenberg d).2
    (poly₁ d) ?_ (fun m ↦ ?_) k
  · rw [poly₁_def, range_one, sum_singleton, d.hS₁.2 0, map_one, pow_zero, mul_one]
  · rw [spectralMatrix₁_def]; exact poly_spectrality_aux d.hS₁ (poly₁ d) (poly₁_def d) m

/-- Characteristic polynomial of the `k × k` truncation of `J₂` equals `P_{2,k}`
(`paper.tex:810-833`). -/
theorem charpoly_leadingPrincipal_spectralMatrix₂ [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (Matrix.leadingPrincipal (spectralMatrix₂ d) k).charpoly = poly₂ d k := by
  refine charpoly_of_lowerUniHessenberg_recur (spectralMatrix₂ d)
    (spectralMatrix₂_isLowerUniHessenberg d).1 (spectralMatrix₂_isLowerUniHessenberg d).2
    (poly₂ d) ?_ (fun m ↦ ?_) k
  · rw [poly₂_def, range_one, sum_singleton, d.hS₂.2 0, map_one, pow_zero, mul_one]
  · rw [spectralMatrix₂_def]; exact poly_spectrality_aux d.hS₂ (poly₂ d) (poly₂_def d) m

private lemma eigenvalue_iff_eval_charpoly_eq_zero [Field K] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) K) (α : K) :
    Module.End.HasEigenvalue (Matrix.toLin' M) α ↔ M.charpoly.eval α = 0 := by
  rw [Module.End.hasEigenvalue_iff, ne_eq, Submodule.eq_bot_iff, not_forall]
  have hdet : ((Matrix.scalar (Fin k) α - M).det = 0) ↔ M.charpoly.eval α = 0 := by
    have hmap : (Matrix.charmatrix M).map (evalRingHom α) = Matrix.scalar (Fin k) α - M := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [Matrix.charpoly, ← coe_evalRingHom, RingHom.map_det]
    exact Iff.of_eq (congrArg (· = 0) (congrArg Matrix.det hmap).symm)
  rw [← hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  have hrow : ∀ (v : Fin k → K) (i : Fin k),
      ((Matrix.scalar (Fin k) α - M) *ᵥ v) i = α * v i - (M *ᵥ v) i := fun v i ↦ by
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct, sub_mul,
      sum_sub_distrib, ite_mul, zero_mul, mem_univ, ↓reduceIte]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨v, hv_ne, hv_mul⟩ ↦ ?_⟩
  · push Not at hv; refine ⟨v, hv.2, ?_⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    ext i; change ((Matrix.scalar (Fin k) α - M) *ᵥ v) i = 0
    rw [hrow]; exact sub_eq_zero.mpr (congrFun hv.1 i).symm
  · refine ⟨v, ?_⟩; push Not; refine ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext i; have hi := congrFun hv_mul i
    change ((Matrix.scalar (Fin k) α - M) *ᵥ v) i = 0 at hi
    rw [hrow, sub_eq_zero] at hi; exact hi.symm

/-- Eigenvalues of `J₁^{[k]}` coincide with the roots of `P_{1,k}` (`paper.tex:810-856`). -/
theorem eigenvalue_leadingPrincipal_spectralMatrix₁_iff_root [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) (α : K) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (Matrix.leadingPrincipal (spectralMatrix₁ d) k)) α ↔
      (poly₁ d k).eval α = 0 := by
  rw [eigenvalue_iff_eval_charpoly_eq_zero, charpoly_leadingPrincipal_spectralMatrix₁]

/-- Eigenvalues of `J₂^{[k]}` coincide with the roots of `P_{2,k}` (`paper.tex:810-856`). -/
theorem eigenvalue_leadingPrincipal_spectralMatrix₂_iff_root [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) (α : K) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (Matrix.leadingPrincipal (spectralMatrix₂ d) k)) α ↔
      (poly₂ d k).eval α = 0 := by
  rw [eigenvalue_iff_eval_charpoly_eq_zero, charpoly_leadingPrincipal_spectralMatrix₂]

end SpectralMatrices

/-! ### 3. Christoffel–Darboux Kernels and Reproducing Property -/

section ChristoffelDarboux

variable {K : Type*} [Field K]

/-- Expansion of `cdKernelX d n y` in terms of `poly₁ d k`. -/
theorem cdKernelX_eq_sum {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) (y : K) :
    cdKernelX d n y =
      ∑ k ∈ range (n + 1), C ((poly₂ d k).eval y * (d.H k)⁻¹) * poly₁ d k :=
  cdKernelX_def d n y

/-- Expansion of `cdKernelY d n x` in terms of `poly₂ d k`. -/
theorem cdKernelY_eq_sum {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) (x : K) :
    cdKernelY d n x =
      ∑ k ∈ range (n + 1), C ((d.H k)⁻¹ * (poly₁ d k).eval x) * poly₂ d k :=
  cdKernelY_def d n x

private lemma biorthogonal_sum_pair {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n m : ℕ) (a b : ℕ → K) :
    B (∑ k ∈ range (n + 1), C (a k) * poly₁ d k)
      (∑ j ∈ range (m + 1), C (b j) * poly₂ d j) =
      ∑ j ∈ range (min n m + 1), a j * b j * d.H j := by
  rw [map_sum B, LinearMap.sum_apply]
  have hinner : ∀ k ∈ range (n + 1),
      (B (C (a k) * poly₁ d k)) (∑ j ∈ range (m + 1), C (b j) * poly₂ d j) =
        if k ≤ m then a k * b k * d.H k else 0 := by
    intro k _
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum]
    by_cases hkm : k ≤ m
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hkm hne), sum_eq_single k]
      · rw [← smul_eq_C_mul, map_smul, smul_eq_mul, biorthogonality_poly d k k,
          ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]; ring
      · intro j _ hjk
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul, biorthogonality_poly d k j,
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq hjk), mul_zero]
      · intro hk; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hkm)) hk
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hkm), sum_eq_zero, mul_zero]
      intro j hj; rw [mem_range] at hj
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul, biorthogonality_poly d k j,
        ite_eq_right_iff.mpr (fun heq ↦ by omega), mul_zero]
  rw [sum_congr rfl hinner, ← sum_filter]
  have hfilt : (range (n + 1)).filter (fun k ↦ k ≤ m) = range (min n m + 1) := by
    ext k; simp only [mem_filter, mem_range, Nat.lt_succ_iff, le_min_iff]
  rw [hfilt]

/-- Right projection property of the Christoffel–Darboux kernel (`paper.tex:877-884`). -/
theorem cdKernel_proj_right {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n m : ℕ) (c : ℕ → K) (z : K) :
    B (cdKernelX d n z) (∑ j ∈ range (m + 1), C (c j) * poly₂ d j) =
      ∑ j ∈ range (min n m + 1), c j * (poly₂ d j).eval z := by
  rw [cdKernelX_def, biorthogonal_sum_pair]
  exact sum_congr rfl fun j _ ↦ by have hHj := d.hH j; field_simp [hHj]

/-- Left projection property of the Christoffel–Darboux kernel (`paper.tex:877-884`). -/
theorem cdKernel_proj_left {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n m : ℕ) (c : ℕ → K) (z : K) :
    B (∑ j ∈ range (m + 1), C (c j) * poly₁ d j) (cdKernelY d n z) =
      ∑ j ∈ range (min n m + 1), c j * (poly₁ d j).eval z := by
  rw [cdKernelY_def, biorthogonal_sum_pair, Nat.min_comm]
  exact sum_congr rfl fun j _ ↦ by have hHj := d.hH j; field_simp [hHj]

private lemma monomial_eq_sum_unitLower {S : ℕ → ℕ → K}
    (hS : Matrix.IsInfUnitLowerTriangular S)
    (P : ℕ → K[X]) (hP : ∀ j : ℕ, P j = ∑ r ∈ range (j + 1), C (S j r) * X ^ r) (l : ℕ) :
    X ^ l = ∑ j ∈ range (l + 1), C (Matrix.infLowerInv S l j) * P j := by
  have h1 : X ^ l = ∑ r ∈ range (l + 1),
      C (Matrix.infMul (Matrix.infLowerInv S) S l r) * X ^ r := by
    rw [Matrix.infLowerInv_infMul hS.1 (fun i ↦ by rw [hS.2]; exact one_ne_zero), sum_eq_single l]
    · simp
    · intro r _ hrl; simp [Matrix.infOne_apply_ne hrl.symm]
    · intro hl; exact absurd (mem_range.mpr (Nat.lt_succ_self l)) hl
  rw [h1]
  simp_rw [Matrix.infMul_eq_sum_of_lower hS.infLowerInv.1, map_sum, map_mul, sum_mul, mul_assoc]
  rw [sum_comm]; refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
  rw [← mul_sum, hP j, ← sum_subset (range_mono (by omega : j + 1 ≤ l + 1))]
  intro r hr hknot; rw [mem_range] at hr hknot; rw [hS.1 j r (by omega), map_zero, zero_mul]

/-- Monomial reproduction on the right `B (K_n(·, z)) (X^l) = z^l` for `l ≤ n`
(`paper.tex:886-889`). -/
theorem cdKernel_proj_monomial_right {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n l : ℕ) (hln : l ≤ n) (z : K) :
    B (cdKernelX d n z) (X ^ l) = z ^ l := by
  have hX := monomial_eq_sum_unitLower d.hS₂ (poly₂ d) (poly₂_def d) l
  rw [hX, cdKernel_proj_right d n l (Matrix.infLowerInv d.S₂ l) z, min_eq_right hln]
  have heval := congrArg (eval z) hX
  rw [eval_pow, eval_X, ← coe_evalRingHom, map_sum] at heval; simpa using heval.symm

/-- Monomial reproduction on the left `B (X^l) (K_n(z, ·)) = z^l` for `l ≤ n`
(`paper.tex:886-889`). -/
theorem cdKernel_proj_monomial_left {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n l : ℕ) (hln : l ≤ n) (z : K) :
    B (X ^ l) (cdKernelY d n z) = z ^ l := by
  have hX := monomial_eq_sum_unitLower d.hS₁ (poly₁ d) (poly₁_def d) l
  rw [hX, cdKernel_proj_left d n l (Matrix.infLowerInv d.S₁ l) z, min_eq_right hln]
  have heval := congrArg (eval z) hX
  rw [eval_pow, eval_X, ← coe_evalRingHom, map_sum] at heval; simpa using heval.symm

/-- Aitken–Berg–Collar (ABC) theorem: `K_l(x, y) = χ^{[l+1]}(y)ᵀ (G^{[l+1]})⁻¹ χ^{[l+1]}(x)`
(`paper.tex:895-910`). -/
theorem cdKernel_eq_aitkenBergCollar {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (l : ℕ) (x y : K) :
    cdKernel d l x y =
      ∑ i : Fin (l + 1), ∑ j : Fin (l + 1),
        y ^ i.val * ((Matrix.leadingPrincipal (gramMatrix B) (l + 1))⁻¹ i j) * x ^ j.val := by
  let N := l + 1
  let G := Matrix.leadingPrincipal (gramMatrix B) N
  let L := Matrix.leadingPrincipal d.S₁ N
  let Linv := Matrix.leadingPrincipal (Matrix.infLowerInv d.S₁) N
  let D := Matrix.diagonal (fun k : Fin N ↦ d.H k.val)
  let Dinv := Matrix.diagonal (fun k : Fin N ↦ (d.H k.val)⁻¹)
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  let U := Matrix.leadingPrincipal S₂T N
  let Uinv := Matrix.leadingPrincipal (Matrix.infUpperInv S₂T) N
  have hd_U : Matrix.IsInfUnitUpperTriangular S₂T :=
    ⟨fun i j hij ↦ d.hS₂.1 j i hij, fun i ↦ d.hS₂.2 i⟩
  have hLLinv : L * Linv = 1 := by
    have h := congrArg (fun M ↦ Matrix.leadingPrincipal M N)
      (Matrix.infMul_infLowerInv d.hS₁.1 (fun k ↦ by rw [d.hS₁.2]; exact one_ne_zero))
    rw [Matrix.leadingPrincipal_infMul_of_lower d.hS₁.1 _ N] at h
    rw [h]; ext a b; by_cases hab : a = b <;> simp [hab, Fin.val_ne_of_ne, Matrix.one_apply]
  have hUinvU : Uinv * U = 1 := by
    have h := congrArg (fun M ↦ Matrix.leadingPrincipal M N)
      (Matrix.infUpperInv_infMul hd_U.1 (fun k ↦ by rw [hd_U.2]; exact one_ne_zero))
    rw [Matrix.leadingPrincipal_infMul_of_upper _ hd_U.1 N] at h
    rw [h]; ext a b; by_cases hab : a = b <;> simp [hab, Fin.val_ne_of_ne, Matrix.one_apply]
  have hDDinv : D * Dinv = 1 := by
    ext a b; by_cases hab : a = b; · subst hab; simp [D, Dinv, mul_inv_cancel₀ (d.hH a.val)]
    · simp [D, Dinv, hab]
  have hG_fac : G = Linv * D * Uinv := by
    dsimp only [G]; rw [d.hfac]; change Matrix.leadingPrincipal (Matrix.infMul (Matrix.infMul
        (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H)) (Matrix.infUpperInv S₂T)) N = _
    rw [Matrix.leadingPrincipal_infMul_of_upper _ (Matrix.infUpperInv_isInfUpperTriangular S₂T) N,
      Matrix.leadingPrincipal_infMul_of_lower (Matrix.infLowerInv_isInfLowerTriangular d.S₁) _ N]
    congr 1; congr 1; ext a b; by_cases hab : a = b <;> simp [D, hab, Fin.val_ne_of_ne]
  have hG_inv : G⁻¹ = U * Dinv * L := by
    refine Matrix.inv_eq_right_inv ?_; rw [hG_fac]
    have hL_det : IsUnit L.det := by
      rw [det_of_finUnitLower ((isFinUnitLower_iff L).mpr
        ⟨fun i j hij ↦ d.hS₁.1 i.val j.val hij, fun i ↦ d.hS₁.2 i.val⟩)]; exact isUnit_one
    have hLinv_eq : Linv = L⁻¹ := by
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hL_det] using
        congrArg (L⁻¹ * ·) hLLinv
    calc Linv * D * Uinv * (U * Dinv * L)
        = Linv * (D * (Uinv * U) * Dinv) * L := by simp only [Matrix.mul_assoc]
      _ = Linv * L := by rw [hUinvU, Matrix.mul_one, hDDinv, Matrix.mul_one]
      _ = 1 := by rw [hLinv_eq, Matrix.nonsing_inv_mul L hL_det]
  have hG_inv_ij : ∀ i j : Fin N, G⁻¹ i j =
      ∑ k : Fin N, d.S₂ k.val i.val * (d.H k.val)⁻¹ * d.S₁ k.val j.val := fun i j ↦ by
    rw [hG_inv]
    simp [U, Dinv, L, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.leadingPrincipal_apply]; rfl
  rw [cdKernel_def, ← Fin.sum_univ_eq_sum_range]
  have heval_sum : ∀ (S : ℕ → ℕ → K) (_hS : Matrix.IsInfUnitLowerTriangular S)
      (P : ℕ → K[X]) (hP : ∀ k : ℕ, P k = ∑ r ∈ range (k + 1), C (S k r) * X ^ r)
      (z : K) (k : Fin N),
      (P k.val).eval z = ∑ r : Fin N, S k.val r.val * z ^ r.val := fun S hS P hP z k ↦ by
    rw [hP k.val, ← coe_evalRingHom, map_sum,
      Fin.sum_univ_eq_sum_range (fun r ↦ S k.val r * z ^ r) N,
      ← sum_subset (range_mono (Nat.succ_le_of_lt k.isLt))]
    · exact sum_congr rfl fun r _ ↦ by simp
    · intro r hr hknot; rw [mem_range] at hr hknot; simp [hS.1 k.val r (by omega)]
  have hpoly₁ := heval_sum d.S₁ d.hS₁ (poly₁ d) (poly₁_def d) x
  have hpoly₂ := heval_sum d.S₂ d.hS₂ (poly₂ d) (poly₂_def d) y
  change ∑ k : Fin N, _ = ∑ i : Fin N, ∑ j : Fin N, y ^ i.val * G⁻¹ i j * x ^ j.val
  simp_rw [hpoly₂, hpoly₁, sum_mul, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_; rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
  rw [hG_inv_ij, mul_sum, sum_mul]; exact sum_congr rfl fun k _ ↦ by ring

/-- Reproducing property `B (K_n(·, z₂)) (K_n(z₁, ·)) = K_n(z₁, z₂)` (`paper.tex:913-938`). -/
theorem cdKernel_reproducing {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (n : ℕ) (z₁ z₂ : K) :
    B (cdKernelX d n z₂) (cdKernelY d n z₁) = cdKernel d n z₁ z₂ := by
  rw [cdKernelY_def, cdKernel_proj_right d n n (fun k ↦ (d.H k)⁻¹ * (poly₁ d k).eval z₁) z₂,
    min_self, cdKernel_def]
  exact sum_congr rfl fun k _ ↦ by ring

end ChristoffelDarboux

end Papers.arxiv_1907_04280
