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

public import Papers.arxiv_1905_11106.Involutory

import Mathlib.Data.Fin.Rev
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Involutory Matrices: Ordered-SVD Column Modification

Section 2 (lines 308–343) of Heike Faßbender and Martin Halwaß, *"On the singular value
decomposition of (skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106`), under
standard Lean axioms.

## Main declarations

- `involutory_ordered_svd_simple_block_step`: multiplicity-`1` ordered-SVD column modification
  (Section 2, lines 310–322).
- `involutory_ordered_svd_multiplicity_block_step`: general multiplicity-`ℓ` ordered-SVD column
  modification (Section 2, lines 323–340).
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix
open scoped ComplexOrder

section Helpers

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  mem_unitaryGroup_iff.mp U.property

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  mem_unitaryGroup_iff'.mp U.property

private def revMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s ↦ if Fin.rev r = s then 1 else 0

private lemma revMatrix_conjTranspose (n : ℕ) : (revMatrix n)ᴴ = revMatrix n := by
  ext r s
  simp only [revMatrix, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero]
  by_cases h : s.rev = r
  · simp [h, (by rw [← h, Fin.rev_rev] : r.rev = s)]
  · have h' : r.rev ≠ s := fun h0 ↦ h (by rw [← h0, Fin.rev_rev]); simp [h, h']

private lemma revMatrix_mul_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r s : Fin n) :
    (revMatrix n * M) r s = M r.rev s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r.rev
    (fun t _ ht ↦ by simp [revMatrix, ht.symm]) (by simp)]
  simp [revMatrix]

private lemma revMatrix_mul_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r s : Fin n) :
    (M * revMatrix n) r s = M r s.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single s.rev
    (fun t _ ht ↦ by simp [revMatrix, show t.rev ≠ s from fun h ↦ ht (by rw [← h, Fin.rev_rev])])
    (by simp)]
  simp [revMatrix]

private lemma revMatrix_mul_self (n : ℕ) : revMatrix n * revMatrix n = 1 := by
  ext r s; rw [revMatrix_mul_left]
  by_cases h : r = s
  · subst h; simp [revMatrix]
  · simp [revMatrix, h]

private def revUnitary (n : ℕ) : unitaryGroup (Fin n) ℂ :=
  ⟨revMatrix n, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, revMatrix_conjTranspose, revMatrix_mul_self]⟩

private lemma mul_revUnitary_col {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (U * (revUnitary n : Matrix (Fin n) (Fin n) ℂ)).col j = U.col (Fin.rev j) := by
  ext i; simp only [col_apply]; exact revMatrix_mul_right U i j

private lemma svd_rev_of_isInvolutory {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) {U V : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hsvd : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    (∀ i, 0 < σ i) ∧ (∀ i, σ (Fin.rev i) = (σ i)⁻¹) ∧
      A = ((V * revUnitary n : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (σ i : ℂ)) *
        ((U * revUnitary n : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have hσ_eq : ∀ i, σ i = (toEuclideanLin A).singularValues i := fun i ↦
    (singularValues_eq_of_ordered_svd hσ hanti hsvd i).symm
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ hσ_eq i ▸ hA.singularValue_pos i
  have hσ_rev : ∀ i, σ (Fin.rev i) = (σ i)⁻¹ := fun i ↦ by
    rw [hσ_eq (Fin.rev i), hσ_eq i, hA.singularValue_rev_eq_inv i]
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (σ i : ℂ)
  let Dinv : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ ((σ i)⁻¹ : ℂ)
  have hDD : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ_pos i).ne')
  have hAinv : A = (V : Matrix (Fin n) (Fin n) ℂ) * Dinv * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [← hA.inv_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [hsvd]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix (Fin n) (Fin n) ℂ)ᴴ, unitary_conj_mul V,
      Matrix.one_mul, ← Matrix.mul_assoc D, hDD, Matrix.one_mul, unitary_mul_conj U]
  have hPrev : revMatrix n * Dinv * revMatrix n = D := by
    ext r s; rw [revMatrix_mul_right, revMatrix_mul_left]
    by_cases h : r = s
    · subst h; simp [D, Dinv, hσ_rev r]
    · simp [D, Dinv, h, Fin.rev_injective.ne h]
  have hPrev' : revMatrix n * D * revMatrix n = Dinv := by
    rw [← hPrev]; simp only [← Matrix.mul_assoc, revMatrix_mul_self, Matrix.one_mul]
    rw [Matrix.mul_assoc _ (revMatrix n), revMatrix_mul_self, Matrix.mul_one]
  refine ⟨hσ_pos, hσ_rev, ?_⟩
  simp only [UnitaryGroup.mul_val, conjTranspose_mul]
  change A = (V : Matrix (Fin n) (Fin n) ℂ) * revMatrix n * D *
    ((revMatrix n)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)
  rw [revMatrix_conjTranspose, show (V : Matrix (Fin n) (Fin n) ℂ) * revMatrix n * D *
      (revMatrix n * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
    (V : Matrix (Fin n) (Fin n) ℂ) * (revMatrix n * D * revMatrix n) *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ from by simp only [Matrix.mul_assoc],
    hPrev', hAinv]

private lemma blockRestrictUnitary_mem {n : ℕ} (W : unitaryGroup (Fin n) ℂ)
    (p : Fin n → Prop) [DecidablePred p]
    (hW : ∀ i j, p i ≠ p j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0) :
    Matrix.of (fun i j : Fin n ↦
      if p i then (if p j then (W : Matrix (Fin n) (Fin n) ℂ) i j else 0)
      else (if i = j then 1 else 0)) ∈ unitaryGroup (Fin n) ℂ := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j : Fin n ↦
    if p i then (if p j then (W : Matrix (Fin n) (Fin n) ℂ) i j else 0)
    else (if i = j then 1 else 0)
  have hM_col_p : ∀ j, p j → ∀ i, M i j = (W : Matrix (Fin n) (Fin n) ℂ) i j := fun j hj i ↦ by
    by_cases hi : p i
    · simp [M, hi, hj]
    · simp [M, hi, show i ≠ j from fun h ↦ hi (h ▸ hj), hW i j (fun h ↦ hi (h ▸ hj))]
  have hM_col_np : ∀ j, ¬ p j → ∀ i, M i j = if i = j then 1 else 0 := fun j hj i ↦ by
    by_cases hi : p i
    · simp [M, hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
    · simp [M, hi]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : p j <;> by_cases hk : p k
  · have hsum : ∑ i : Fin n, Mᴴ j i * M i k =
        ∑ i : Fin n, (W : Matrix (Fin n) (Fin n) ℂ)ᴴ j i *
          (W : Matrix (Fin n) (Fin n) ℂ) i k :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [conjTranspose_apply]; rw [hM_col_p j hj i, hM_col_p k hk i]
    rw [hsum, ← Matrix.mul_apply, unitary_conj_mul W, Matrix.one_apply]
  · have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change star (M i j) * M i k = 0
    rw [hM_col_p j hj i, hM_col_np k hk i]
    split_ifs with hik
    · subst hik; rw [hW i j (fun h ↦ hk (h ▸ hj)), star_zero, zero_mul]
    · rw [mul_zero]
  · have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change star (M i j) * M i k = 0
    rw [hM_col_np j hj i, hM_col_p k hk i]
    split_ifs with hij
    · subst hij; rw [hW i k (fun h ↦ hj (h ▸ hk)), mul_zero]
    · simp
  · have hsum : ∑ i : Fin n, Mᴴ j i * M i k =
        ∑ i : Fin n, (if i = j then 1 else 0 : ℂ) * (if i = k then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change star (M i j) * M i k = _
        rw [hM_col_np j hj i, hM_col_np k hk i]; split_ifs <;> simp
    rw [hsum, Finset.sum_eq_single j]
    · by_cases hjk : j = k <;> simp [hjk]
    · intro i _ hij; simp [hij]
    · simp

private noncomputable def blockRestrictUnitary {n : ℕ} (W : unitaryGroup (Fin n) ℂ)
    (p : Fin n → Prop) [DecidablePred p]
    (hW : ∀ i j, p i ≠ p j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0) :
    unitaryGroup (Fin n) ℂ :=
  ⟨_, blockRestrictUnitary_mem W p hW⟩

private lemma blockRestrictUnitary_apply_of_mem {n : ℕ} (W : unitaryGroup (Fin n) ℂ)
    (p : Fin n → Prop) [DecidablePred p]
    (hW : ∀ i j, p i ≠ p j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0)
    {i j : Fin n} (hj : p j) :
    (blockRestrictUnitary W p hW : Matrix (Fin n) (Fin n) ℂ) i j =
      (W : Matrix (Fin n) (Fin n) ℂ) i j := by
  change (if p i then if p j then (W : Matrix (Fin n) (Fin n) ℂ) i j else 0
    else if i = j then 1 else 0) = _
  by_cases hi : p i
  · simp [hi, hj]
  · simp [hi, show i ≠ j from fun h ↦ hi (h ▸ hj), hW i j (fun h ↦ hi (h ▸ hj))]

private lemma blockRestrictUnitary_apply_of_not_mem {n : ℕ} (W : unitaryGroup (Fin n) ℂ)
    (p : Fin n → Prop) [DecidablePred p]
    (hW : ∀ i j, p i ≠ p j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0)
    {i j : Fin n} (hj : ¬ p j) :
    (blockRestrictUnitary W p hW : Matrix (Fin n) (Fin n) ℂ) i j = if i = j then 1 else 0 := by
  change (if p i then if p j then (W : Matrix (Fin n) (Fin n) ℂ) i j else 0
    else if i = j then 1 else 0) = _
  by_cases hi : p i
  · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · simp [hi]

private lemma mul_blockRestrictUnitary_col_of_mem {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (W : unitaryGroup (Fin n) ℂ) (p : Fin n → Prop) [DecidablePred p]
    (hW : ∀ i j, p i ≠ p j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0)
    {j : Fin n} (hj : p j) :
    (X * (blockRestrictUnitary W p hW : Matrix (Fin n) (Fin n) ℂ)).col j =
      (X * (W : Matrix (Fin n) (Fin n) ℂ)).col j := by
  ext i; simp only [col_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [blockRestrictUnitary_apply_of_mem W p hW hj]

private lemma mul_blockRestrictUnitary_col_of_not_mem {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (W : unitaryGroup (Fin n) ℂ) (p : Fin n → Prop) [DecidablePred p]
    (hW : ∀ i j, p i ≠ p j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0)
    {j : Fin n} (hj : ¬ p j) :
    (X * (blockRestrictUnitary W p hW : Matrix (Fin n) (Fin n) ℂ)).col j = X.col j := by
  ext i; simp only [col_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [blockRestrictUnitary_apply_of_not_mem W p hW hj]; simp
  · intro r _ hr
    rw [blockRestrictUnitary_apply_of_not_mem W p hW hj,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr), mul_zero]
  · simp

end Helpers

/-! ### Ordered-SVD Column Modification (Section 2, lines 308–343) -/

section OrderedSVDModification

/-- **Ordered-SVD column modification (multiplicity-`1` block step, lines 310–322)**:
given an involutory `(n + 2) × (n + 2)` matrix `A` and an ordered SVD
`A = U * diagonal σ * Vᴴ` with `σ 0 ≠ σ 1`, the last singular vector pair
differs from `(v₀, u₀)` by a common phase `exp(α * I)`, and replacing the last column of `U` by
`V.col 0` and the last column of `V` by `U.col 0` yields unitary matrices `U', V'` satisfying
`A = U' * diagonal σ * V'ᴴ`. -/
theorem involutory_ordered_svd_simple_block_step {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hA : IsInvolutory A) {U V : unitaryGroup (Fin (n + 2)) ℂ} {σ : Fin (n + 2) → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hsvd : A = (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)ᴴ)
    (hsep : σ 0 ≠ σ 1) :
    (∃ α : ℝ,
      (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col (Fin.last (n + 1)) =
        Complex.exp ((α : ℂ) * Complex.I) • (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col 0 ∧
      (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col (Fin.last (n + 1)) =
        Complex.exp ((α : ℂ) * Complex.I) • (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col 0) ∧
    (∃ U' V' : unitaryGroup (Fin (n + 2)) ℂ,
      A = (U' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (V' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)ᴴ ∧
      (U' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col (Fin.last (n + 1)) =
        (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col 0 ∧
      (V' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col (Fin.last (n + 1)) =
        (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col 0 ∧
      ∀ j ≠ Fin.last (n + 1),
        (U' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col j =
          (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col j ∧
        (V' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col j =
          (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).col j) := by
  obtain ⟨hσ_pos, hσ_rev, hsvd_rev⟩ := svd_rev_of_isInvolutory hA hσ hanti hsvd
  have hrev0 : Fin.rev (0 : Fin (n + 2)) = Fin.last (n + 1) := by ext; simp
  have hrev_last : Fin.rev (Fin.last (n + 1) : Fin (n + 2)) = 0 := by ext; simp
  have hmult : ∀ j : Fin (n + 2), σ j = σ (Fin.last (n + 1)) → j = Fin.last (n + 1) := by
    intro j hj
    have h1 : σ (Fin.rev j) = σ 0 := by
      rw [hσ_rev j, hj, ← hrev0, hσ_rev 0, inv_inv]
    have hrev_eq0 : Fin.rev j = 0 := by
      by_contra hne
      have h1le : (1 : Fin (n + 2)) ≤ Fin.rev j := by
        change 1 ≤ (Fin.rev j : ℕ)
        have hpos : (Fin.rev j : ℕ) ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        omega
      have hle : σ (Fin.rev j) ≤ σ 1 := hanti h1le
      have hlt : σ 1 < σ 0 := lt_of_le_of_ne (hanti (Fin.zero_le 1)) hsep.symm
      linarith
    simpa [hrev0] using congrArg Fin.rev hrev_eq0
  obtain ⟨α, hU_phase, hV_phase⟩ := svd_unique_phase_of_simple hσ (hσ_pos (Fin.last (n + 1)))
    hmult hsvd_rev hsvd
  rw [UnitaryGroup.mul_val, mul_revUnitary_col, hrev_last] at hU_phase hV_phase
  refine ⟨⟨α, hU_phase, hV_phase⟩, ?_⟩
  let w : Fin (n + 2) → ℂ :=
    Function.update 1 (Fin.last (n + 1)) (Complex.exp (-(α : ℂ) * Complex.I))
  have hw_mem : diagonal w ∈ unitaryGroup (Fin (n + 2)) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext j
    by_cases hj : j = Fin.last (n + 1)
    · subst hj
      simp only [w, Function.update_self, Pi.star_apply, RCLike.star_def]
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add]
      simp
    · simp [w, Function.update_of_ne hj]
  let W : unitaryGroup (Fin (n + 2)) ℂ := ⟨diagonal w, hw_mem⟩
  have hW_comm : ∀ i j, σ i ≠ σ j → (W : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) i j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ hij (congrArg σ h)
    simp [W, diagonal_apply_ne _ hne]
  refine ⟨U * W, V * W, svd_nonunique_of_commute_diagonal hsvd hW_comm, ?_, ?_, ?_⟩
  · ext i
    simp only [UnitaryGroup.mul_val, col_apply, Matrix.mul_apply, W, diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, w, Function.update_self]
    have hU := congr_fun hU_phase i
    simp only [col_apply, Pi.smul_apply, smul_eq_mul] at hU
    rw [hU]
    calc Complex.exp ((α : ℂ) * Complex.I) * (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) i 0 *
          Complex.exp (-(α : ℂ) * Complex.I)
        = (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I)) *
            (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) i 0 := by ring
      _ = (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) i 0 := by
          rw [← Complex.exp_add]; simp
  · ext i
    simp only [UnitaryGroup.mul_val, col_apply, Matrix.mul_apply, W, diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, w, Function.update_self]
    have hV := congr_fun hV_phase i
    simp only [col_apply, Pi.smul_apply, smul_eq_mul] at hV
    rw [hV]
    calc Complex.exp ((α : ℂ) * Complex.I) * (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) i 0 *
          Complex.exp (-(α : ℂ) * Complex.I)
        = (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I)) *
            (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) i 0 := by ring
      _ = (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) i 0 := by
          rw [← Complex.exp_add]; simp
  · intro j hj
    constructor <;> ext i <;>
      simp [col_apply, Matrix.mul_apply, W, diagonal_apply, w, Function.update_of_ne hj]

/-- **Ordered-SVD column modification (general multiplicity-`ℓ` block step, lines 323–340)**:
for any contiguous equal-singular-value block `[a, b)` (`a < b`, `b ≤ n`) on which `σ > 1` is
constant and distinct from values outside `[a, b)`, the reciprocal block `[n - b, n - a)` of
columns of `U` and `V` equals the reversed `[a, b)` columns of `V` and `U` right-multiplied by a
common `(b - a) × (b - a)` unitary matrix `W₁`, and modifying those reciprocal columns to pair
`(u_j, v_j, σ_j)` with `(v_j, u_j, σ_j⁻¹)` yields unitary `U', V'` preserving `A = U' * D * V'ᴴ`. -/
theorem involutory_ordered_svd_multiplicity_block_step {n a b : ℕ} (hab : a < b) (hbn : b ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    {U V : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hsvd : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    (hgt1 : 1 < σ ⟨a, by omega⟩)
    (hblock : ∀ k : Fin n, σ k = σ ⟨a, by omega⟩ ↔ a ≤ (k : ℕ) ∧ (k : ℕ) < b) :
    let s := σ ⟨a, by omega⟩
    (∃ W₁ : unitaryGroup (Fin (b - a)) ℂ,
      (Matrix.of fun r (t : Fin (b - a)) ↦
        (U : Matrix (Fin n) (Fin n) ℂ) r ⟨n - b + t, by omega⟩) =
      (Matrix.of fun r (t : Fin (b - a)) ↦
        (V : Matrix (Fin n) (Fin n) ℂ) r ⟨a + (Fin.rev t : ℕ), by omega⟩) *
        (W₁ : Matrix (Fin (b - a)) (Fin (b - a)) ℂ) ∧
      (Matrix.of fun r (t : Fin (b - a)) ↦
        (V : Matrix (Fin n) (Fin n) ℂ) r ⟨n - b + t, by omega⟩) =
      (Matrix.of fun r (t : Fin (b - a)) ↦
        (U : Matrix (Fin n) (Fin n) ℂ) r ⟨a + (Fin.rev t : ℕ), by omega⟩) *
        (W₁ : Matrix (Fin (b - a)) (Fin (b - a)) ℂ)) ∧
    (∃ U' V' : unitaryGroup (Fin n) ℂ,
      A = (U' : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      (∀ k : Fin n, σ k = s⁻¹ →
        (U' : Matrix (Fin n) (Fin n) ℂ).col k =
          (V : Matrix (Fin n) (Fin n) ℂ).col (Fin.rev k) ∧
        (V' : Matrix (Fin n) (Fin n) ℂ).col k =
          (U : Matrix (Fin n) (Fin n) ℂ).col (Fin.rev k)) ∧
      (∀ k : Fin n, σ k ≠ s⁻¹ →
        (U' : Matrix (Fin n) (Fin n) ℂ).col k = (U : Matrix (Fin n) (Fin n) ℂ).col k ∧
        (V' : Matrix (Fin n) (Fin n) ℂ).col k = (V : Matrix (Fin n) (Fin n) ℂ).col k)) := by
  intro s
  obtain ⟨hσ_pos, hσ_rev, hsvd_rev⟩ := svd_rev_of_isInvolutory hA hσ hanti hsvd
  obtain ⟨W, hW_zero, hVP_eq, hUP_eq⟩ :=
    (svd_nonunique_iff_exists_unitary_block hσ_pos hsvd).mp hsvd_rev
  let W₀ : unitaryGroup (Fin n) ℂ := W⁻¹
  have hW₀_zero : ∀ i j, σ i ≠ σ j → (W₀ : Matrix (Fin n) (Fin n) ℂ) i j = 0 := by
    intro i j hij
    change (W : Matrix (Fin n) (Fin n) ℂ)ᴴ i j = 0
    rw [conjTranspose_apply, hW_zero j i hij.symm, star_zero]
  have hU_eq : U = (V * revUnitary n) * W₀ := by
    rw [hVP_eq, mul_assoc, mul_inv_cancel, mul_one]
  have hV_eq : V = (U * revUnitary n) * W₀ := by
    rw [hUP_eq, mul_assoc, mul_inv_cancel, mul_one]
  have h2b : 2 * b ≤ n := by
    let jb : Fin n := ⟨b - 1, by omega⟩
    have hjb_s : σ jb = s := (hblock jb).mpr ⟨by simp [jb]; omega, by simp [jb]; omega⟩
    have hrev_lt : σ (Fin.rev jb) < σ jb := by
      rw [hσ_rev jb, hjb_s]
      exact (inv_lt_one_of_one_lt₀ hgt1).trans hgt1
    have hlt : (jb : ℕ) < (Fin.rev jb : ℕ) := by
      by_contra hge
      exact (not_le_of_gt hrev_lt) (hanti (not_lt.mp hge))
    rw [Fin.val_rev] at hlt
    dsimp only [jb] at hlt
    omega
  have hrec_iff : ∀ k : Fin n, σ k = s⁻¹ ↔ n - b ≤ (k : ℕ) ∧ (k : ℕ) < n - a := by
    intro k
    have h1 : σ k = s⁻¹ ↔ σ (Fin.rev k) = s := by
      rw [← inv_inv s, hσ_rev k, _root_.inv_inj, inv_inv]
    rw [h1, hblock (Fin.rev k), Fin.val_rev]
    omega
  let ιRec : Fin (b - a) → Fin n := fun t ↦ ⟨n - b + t, by omega⟩
  let ιFwdRev : Fin (b - a) → Fin n := fun t ↦ ⟨a + (Fin.rev t : ℕ), by omega⟩
  have hrev_rec (t : Fin (b - a)) : Fin.rev (ιRec t) = ιFwdRev t := by
    ext; simp [ιRec, ιFwdRev]; omega
  have hιRec_mem (t : Fin (b - a)) : σ (ιRec t) = s⁻¹ :=
    (hrec_iff (ιRec t)).mpr ⟨by simp [ιRec], by simp [ιRec]; omega⟩
  have hιRec_inj : Function.Injective ιRec := fun t₁ t₂ h ↦ by
    ext; have := congrArg Fin.val h; simp only [ιRec] at this; omega
  have hιRec_surj : ∀ i : Fin n, σ i = s⁻¹ → ∃ t : Fin (b - a), ιRec t = i := by
    intro i hi
    obtain ⟨hla, hlb⟩ := (hrec_iff i).mp hi
    exact ⟨⟨(i : ℕ) - (n - b), by omega⟩, by ext; simp [ιRec]; omega⟩
  let W₁mat : Matrix (Fin (b - a)) (Fin (b - a)) ℂ :=
    (W₀ : Matrix (Fin n) (Fin n) ℂ).submatrix ιRec ιRec
  have hW₁_unit : W₁mat ∈ unitaryGroup (Fin (b - a)) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext s₁ s₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hW₀_mul : ((W₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (W₀ : Matrix (Fin n) (Fin n) ℂ))
        (ιRec s₁) (ιRec s₂) = if ιRec s₁ = ιRec s₂ then 1 else 0 := by
      rw [unitary_conj_mul W₀, Matrix.one_apply]
    have hite : (if ιRec s₁ = ιRec s₂ then (1 : ℂ) else 0) = if s₁ = s₂ then 1 else 0 := by
      by_cases h : s₁ = s₂
      · subst h; simp
      · simp [h, hιRec_inj.ne h]
    rw [← hite, ← hW₀_mul, Matrix.mul_apply]
    have hsum : ∑ r : Fin n, (W₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ (ιRec s₁) r *
          (W₀ : Matrix (Fin n) (Fin n) ℂ) r (ιRec s₂) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ σ r = s⁻¹),
          (W₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ (ιRec s₁) r *
          (W₀ : Matrix (Fin n) (Fin n) ℂ) r (ιRec s₂) := by
      refine (Finset.sum_filter_of_ne fun r _ hr ↦ ?_).symm
      by_contra hne
      apply hr
      change star ((W₀ : Matrix (Fin n) (Fin n) ℂ) r (ιRec s₁)) *
        (W₀ : Matrix (Fin n) (Fin n) ℂ) r (ιRec s₂) = 0
      rw [hW₀_zero r (ιRec s₁) (by rw [hιRec_mem s₁]; exact hne), star_zero, zero_mul]
    rw [hsum]
    exact Finset.sum_bij (fun t _ ↦ ιRec t)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hιRec_mem t⟩)
      (fun _ _ _ _ h ↦ hιRec_inj h)
      (fun r hr ↦ by
        obtain ⟨t, rfl⟩ := hιRec_surj r (Finset.mem_filter.mp hr).2
        exact ⟨t, Finset.mem_univ _, rfl⟩)
      (fun t _ ↦ rfl)
  let W₁ : unitaryGroup (Fin (b - a)) ℂ := ⟨W₁mat, hW₁_unit⟩
  have hfactor (X Y : unitaryGroup (Fin n) ℂ) (hXY : X = (Y * revUnitary n) * W₀) :
      (Matrix.of fun r (t : Fin (b - a)) ↦ (X : Matrix (Fin n) (Fin n) ℂ) r (ιRec t)) =
      (Matrix.of fun r (t : Fin (b - a)) ↦ (Y : Matrix (Fin n) (Fin n) ℂ) r (ιFwdRev t)) *
        (W₁ : Matrix (Fin (b - a)) (Fin (b - a)) ℂ) := by
    ext r t
    have hX : (X : Matrix (Fin n) (Fin n) ℂ) r (ιRec t) =
        ∑ k : Fin n, ((Y : Matrix (Fin n) (Fin n) ℂ) *
          (revUnitary n : Matrix (Fin n) (Fin n) ℂ)) r k *
          (W₀ : Matrix (Fin n) (Fin n) ℂ) k (ιRec t) := by
      have h1 := congr_fun₂ (congrArg (Subtype.val : unitaryGroup (Fin n) ℂ → Matrix _ _ ℂ) hXY) r
        (ιRec t)
      simpa only [UnitaryGroup.mul_val, Matrix.mul_apply] using h1
    dsimp only [of_apply]
    rw [hX, Matrix.mul_apply]
    have hsum : ∑ k : Fin n, ((Y : Matrix (Fin n) (Fin n) ℂ) *
          (revUnitary n : Matrix (Fin n) (Fin n) ℂ)) r k *
          (W₀ : Matrix (Fin n) (Fin n) ℂ) k (ιRec t) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ k = s⁻¹),
          ((Y : Matrix (Fin n) (Fin n) ℂ) *
            (revUnitary n : Matrix (Fin n) (Fin n) ℂ)) r k *
            (W₀ : Matrix (Fin n) (Fin n) ℂ) k (ιRec t) := by
      refine (Finset.sum_filter_of_ne fun k _ hk ↦ ?_).symm
      by_contra hne
      exact hk (by rw [hW₀_zero k (ιRec t) (by rw [hιRec_mem t]; exact hne), mul_zero])
    rw [hsum]
    refine Eq.symm (Finset.sum_bij (fun q _ ↦ ιRec q)
      (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hιRec_mem q⟩)
      (fun _ _ _ _ h ↦ hιRec_inj h)
      (fun k hk ↦ by
        obtain ⟨q, rfl⟩ := hιRec_surj k (Finset.mem_filter.mp hk).2
        exact ⟨q, Finset.mem_univ _, rfl⟩)
      (fun q _ ↦ ?_))
    have hcol := congr_fun (mul_revUnitary_col (Y : Matrix (Fin n) (Fin n) ℂ) (ιRec q)) r
    simp only [col_apply] at hcol
    dsimp only [of_apply]
    rw [hcol, hrev_rec q]
    rfl
  refine ⟨⟨W₁, hfactor U V hU_eq, hfactor V U hV_eq⟩, ?_⟩
  classical
  let p : Fin n → Prop := fun i ↦ σ i = s⁻¹
  have hpW : ∀ i j, p i ≠ p j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0 := fun i j hij ↦
    hW_zero i j (fun hσij ↦ hij (by simp [p, hσij]))
  let W_res := blockRestrictUnitary W p hpW
  have hW_res_comm : ∀ i j, σ i ≠ σ j → (W_res : Matrix (Fin n) (Fin n) ℂ) i j = 0 := by
    intro i j hij
    by_cases hj : p j
    · rw [blockRestrictUnitary_apply_of_mem W p hpW hj]; exact hW_zero i j hij
    · rw [blockRestrictUnitary_apply_of_not_mem W p hpW hj,
        ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg σ h) hij)]
  refine ⟨U * W_res, V * W_res, svd_nonunique_of_commute_diagonal hsvd hW_res_comm, ?_, ?_⟩
  · intro k hk
    rw [UnitaryGroup.mul_val, UnitaryGroup.mul_val,
      mul_blockRestrictUnitary_col_of_mem _ W p hpW hk,
      mul_blockRestrictUnitary_col_of_mem _ W p hpW hk,
      ← UnitaryGroup.mul_val, ← UnitaryGroup.mul_val, ← hVP_eq, ← hUP_eq,
      UnitaryGroup.mul_val, UnitaryGroup.mul_val, mul_revUnitary_col, mul_revUnitary_col]
    exact ⟨rfl, rfl⟩
  · intro k hk
    rw [UnitaryGroup.mul_val, UnitaryGroup.mul_val,
      mul_blockRestrictUnitary_col_of_not_mem _ W p hpW hk,
      mul_blockRestrictUnitary_col_of_not_mem _ W p hpW hk]
    exact ⟨rfl, rfl⟩

end OrderedSVDModification

end Papers.arxiv_1905_11106
