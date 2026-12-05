/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_09354.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Centrosymmetric Rado Perturbation Theorems and Palindromic Diagonals

Paper-specific Section 3 perturbation results and palindromic diagonal helpers for
*Centrosymmetric nonnegative realization of spectra* (Ana I. Julio, Oscar Rojo, Ricardo L. Soto,
`arXiv:1902.09354v1`):

1. **Palindromic diagonal helpers**: `Papers.arxiv_1902_09354.centrosymEvenDiag` and
   `Papers.arxiv_1902_09354.centrosymOddDiag`.
2. **Centrosymmetric Rado perturbation theorems**: blockwise realization via nonnegative
   constant-row-sum subblocks and symmetric Perron eigenvectors for even and odd core order `p₀`
   (`Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_even_partition` and
   `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_odd_partition`).

## Main declarations

* `Papers.arxiv_1902_09354.centrosymEvenDiag`,
  `Papers.arxiv_1902_09354.centrosymOddDiag`.
* `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_even_partition`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_odd_partition`.

## Source correspondence

Corresponds to Section 3 (Rado perturbation theorems and palindromic diagonal forms) of
`main.tex` (`arXiv:1902.09354v1`):
*  (`main.tex:1101–1171`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_even_partition`.
*  (`main.tex:1173–1227`):
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_odd_partition`.
* Palindromic diagonal forms (`main.tex:1232–1237`):
  `Papers.arxiv_1902_09354.centrosymEvenDiag`,
  `Papers.arxiv_1902_09354.centrosymOddDiag`.
-/

public section

open Matrix Polynomial Papers.arxiv_1902_09354

open scoped NNReal ENNReal

/-! ### 1. Palindromic diagonal helpers -/

section PalindromicDiagonals

/-- Palindromic diagonal vector `(ω₁, ..., ω_m, ω_m, ..., ω₁)` on `Fin (2 * m)`. -/
def Papers.arxiv_1902_09354.centrosymEvenDiag {m : ℕ} (ω : Fin m → ℝ) : Fin (2 * m) → ℝ :=
  fun i ↦ Sum.elim ω (fun k ↦ ω k.rev) ((centrosymEvenEquiv m).symm i)

/-- Definitional expansion of `Papers.arxiv_1902_09354.centrosymEvenDiag`. -/
theorem Papers.arxiv_1902_09354.centrosymEvenDiag_def {m : ℕ} (ω : Fin m → ℝ) :
    Papers.arxiv_1902_09354.centrosymEvenDiag ω =
      fun i ↦ Sum.elim ω (fun k ↦ ω k.rev) ((centrosymEvenEquiv m).symm i) := by
  rfl

/-- Evaluation of `centrosymEvenDiag` on the left half `centrosymEvenEquiv m (Sum.inl k)`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.centrosymEvenDiag_apply_inl {m : ℕ} (ω : Fin m → ℝ)
    (k : Fin m) :
    Papers.arxiv_1902_09354.centrosymEvenDiag ω (centrosymEvenEquiv m (Sum.inl k)) = ω k := by
  simp [centrosymEvenDiag_def]

/-- Evaluation of `centrosymEvenDiag` on the right half `centrosymEvenEquiv m (Sum.inr k)`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.centrosymEvenDiag_apply_inr {m : ℕ} (ω : Fin m → ℝ)
    (k : Fin m) :
    Papers.arxiv_1902_09354.centrosymEvenDiag ω
        (centrosymEvenEquiv m (Sum.inr k)) = ω k.rev := by
  simp [centrosymEvenDiag_def]

/-- `centrosymEvenDiag` is invariant under index reversal `Fin.rev`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.centrosymEvenDiag_rev {m : ℕ} (ω : Fin m → ℝ)
    (i : Fin (2 * m)) :
    Papers.arxiv_1902_09354.centrosymEvenDiag ω i.rev =
      Papers.arxiv_1902_09354.centrosymEvenDiag ω i := by
  obtain ⟨u, rfl⟩ := (centrosymEvenEquiv m).surjective i; rcases u with k | k <;> simp

/-- Palindromic diagonal vector `(ω₁, ..., ω_m, ω_mid, ω_m, ..., ω₁)` on `Fin (2 * m + 1)`. -/
def Papers.arxiv_1902_09354.centrosymOddDiag {m : ℕ} (ω : Fin m → ℝ) (ω_mid : ℝ) :
    Fin (2 * m + 1) → ℝ :=
  fun i ↦
    Sum.elim ω (Sum.elim (fun _ : Fin 1 ↦ ω_mid) (fun k ↦ ω k.rev))
      ((centrosymOddEquiv m).symm i)

/-- Definitional expansion of `Papers.arxiv_1902_09354.centrosymOddDiag`. -/
theorem Papers.arxiv_1902_09354.centrosymOddDiag_def {m : ℕ} (ω : Fin m → ℝ) (ω_mid : ℝ) :
    Papers.arxiv_1902_09354.centrosymOddDiag ω ω_mid =
      fun i ↦
        Sum.elim ω (Sum.elim (fun _ : Fin 1 ↦ ω_mid) (fun k ↦ ω k.rev))
          ((centrosymOddEquiv m).symm i) := by
  rfl

/-- Evaluation of `centrosymOddDiag` on the upper block `centrosymOddEquiv m (Sum.inl k)`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.centrosymOddDiag_apply_inl {m : ℕ} (ω : Fin m → ℝ)
    (ω_mid : ℝ) (k : Fin m) :
    Papers.arxiv_1902_09354.centrosymOddDiag ω ω_mid
        (centrosymOddEquiv m (Sum.inl k)) = ω k := by
  simp [centrosymOddDiag_def]

/-- Evaluation of `centrosymOddDiag` on the middle index
`centrosymOddEquiv m (Sum.inr (Sum.inl l))`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.centrosymOddDiag_apply_inr_inl {m : ℕ} (ω : Fin m → ℝ)
    (ω_mid : ℝ) (l : Fin 1) :
    Papers.arxiv_1902_09354.centrosymOddDiag ω ω_mid
        (centrosymOddEquiv m (Sum.inr (Sum.inl l))) = ω_mid := by
  simp [centrosymOddDiag_def]

/-- Evaluation of `centrosymOddDiag` on the lower block
`centrosymOddEquiv m (Sum.inr (Sum.inr k))`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.centrosymOddDiag_apply_inr_inr {m : ℕ} (ω : Fin m → ℝ)
    (ω_mid : ℝ) (k : Fin m) :
    Papers.arxiv_1902_09354.centrosymOddDiag ω ω_mid
        (centrosymOddEquiv m (Sum.inr (Sum.inr k))) = ω k.rev := by
  simp [centrosymOddDiag_def]

/-- `centrosymOddDiag` is invariant under index reversal `Fin.rev`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.centrosymOddDiag_rev {m : ℕ} (ω : Fin m → ℝ) (ω_mid : ℝ)
    (i : Fin (2 * m + 1)) :
    Papers.arxiv_1902_09354.centrosymOddDiag ω ω_mid i.rev =
      Papers.arxiv_1902_09354.centrosymOddDiag ω ω_mid i := by
  obtain ⟨u, rfl⟩ := (centrosymOddEquiv m).surjective i; rcases u with k | (l | k) <;> simp

end PalindromicDiagonals

/-! ### 2. Private algebraic and spectral helpers -/

section PrivateHelpers

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

private lemma perronRoot_eq_of_roots_cons {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ω : ℝ}
    {S : Multiset ℂ} (hω : 0 ≤ ω) (hdom : ∀ z ∈ S, ‖z‖ ≤ ω)
    (hroots : (A.map Complex.ofReal).charpoly.roots = (ω : ℂ) ::ₘ S) :
    perronRoot A = ω := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal ω := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
    · have hz_roots : z ∈ (A.map Complex.ofReal).charpoly.roots := by
        rw [Polynomial.mem_roots (charpoly_monic _).ne_zero]
        exact (Matrix.mem_spectrum_iff_isRoot_charpoly).mp hz
      rw [hroots, Multiset.mem_cons] at hz_roots
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      rcases hz_roots with rfl | hzS
      · simp [Complex.norm_real, Real.norm_of_nonneg hω]
      · exact ENNReal.ofReal_le_ofReal (hdom z hzS)
    · have hω_spec : (ω : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
        (Matrix.mem_spectrum_iff_isRoot_charpoly).mpr (Polynomial.isRoot_of_mem_roots
          (by rw [hroots]; exact Multiset.mem_cons_self _ _))
      refine le_iSup₂_of_le (ω : ℂ) hω_spec ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hω]
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hω]

private lemma exists_constRowSum_of_roots_cons {n : ℕ} {ω : ℝ} {S : Multiset ℂ}
    (hω : 0 ≤ ω) (hdom : ∀ z ∈ S, ‖z‖ ≤ ω)
    (hspec : IsNonnegSpectrum (n := n) ((ω : ℂ) ::ₘ S)) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ IsConstRowSum A ω ∧
        (A.map Complex.ofReal).charpoly.roots = (ω : ℂ) ::ₘ S := by
  obtain ⟨A₀, hA₀nn, hA₀roots⟩ := (isNonnegSpectrum_iff _).mp hspec
  have hρ : perronRoot A₀ = ω := perronRoot_eq_of_roots_cons hω hdom hA₀roots
  obtain ⟨A, hAnn, hArow, hAchar⟩ := exists_isConstRowSum_charpoly_eq_of_nonneg A₀ hA₀nn
  rw [hρ] at hArow
  have hAroots : (A.map Complex.ofReal).charpoly.roots = (ω : ℂ) ::ₘ S := by
    rw [charpoly_map_ofReal, hAchar, ← charpoly_map_ofReal, hA₀roots]
  exact ⟨A, hAnn, hArow, hAroots⟩

private lemma charpoly_blockDiagonal' {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] {R : Type*} [CommRing R] (A : ∀ k : Fin m, Matrix (α k) (α k) R) :
    (blockDiagonal' A).charpoly = ∏ k : Fin m, (A k).charpoly := by
  have hcm : (blockDiagonal' A).charmatrix = blockDiagonal' (fun k ↦ (A k).charmatrix) := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ n
    by_cases hk : k₁ = k₂
    · subst hk; by_cases hi : i₁ = i₂ <;> simp [charmatrix, hi]
    · have hne : (⟨k₁, i₁⟩ : Σ k, α k) ≠ ⟨k₂, i₂⟩ := fun h ↦ hk (congrArg Sigma.fst h)
      dsimp only [charmatrix, scalar]
      rw [Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        blockDiagonal'_apply_ne _ _ _ hk, blockDiagonal'_apply_ne _ _ _ hk]
      simp [hne]
  rw [charpoly, hcm, (blockTriangular_blockDiagonal' (fun k ↦ (A k).charmatrix)).det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let ek : {x : Σ j : Fin m, α j // x.1 = k} ≃ α k :=
    { toFun := fun ⟨⟨_, x⟩, hx⟩ ↦ hx ▸ x
      invFun := fun x ↦ ⟨⟨k, x⟩, rfl⟩
      left_inv := fun ⟨⟨j, x⟩, hj⟩ ↦ by subst hj; rfl
      right_inv := fun _ ↦ rfl }
  have hblk : (blockDiagonal' fun k ↦ (A k).charmatrix).toSquareBlock Sigma.fst k =
      ((A k).charmatrix).reindex ek.symm ek.symm := by
    ext ⟨⟨j₁, x₁⟩, hj₁⟩ ⟨⟨j₂, x₂⟩, hj₂⟩ n
    dsimp only at hj₁ hj₂; subst hj₁ hj₂; simp [toSquareBlock_def, ek]
  rw [hblk, det_reindex_self]; rfl

private lemma charpoly_roots_map_ofReal_blockDiagonal' {m : ℕ} {α : Fin m → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (A : ∀ k : Fin m, Matrix (α k) (α k) ℝ) :
    ((blockDiagonal' A).map Complex.ofReal).charpoly.roots =
      ∑ k : Fin m, ((A k).map Complex.ofReal).charpoly.roots := by
  rw [blockDiagonal'_map _ _ (Complex.ofReal_zero), charpoly_blockDiagonal']
  have hprod : (∏ k : Fin m, ((A k).map Complex.ofReal).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (charpoly_monic _).ne_zero
  rw [Polynomial.roots_prod _ _ hprod]
  clear hprod
  induction Finset.univ (α := Fin m) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.cons_bind,
      Finset.sum_insert ha, ih]

private lemma finset_univ_sum_val {α β : Type*} [Fintype α] [Fintype β] :
    (Finset.univ : Finset (α ⊕ β)).val =
      Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := by
  classical
  have h : (Finset.univ : Finset (α ⊕ β)) =
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
        (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
          rcases Finset.mem_map.mp hz2 with ⟨b, _, hb⟩
          cases hb) := by
    ext (a | b) <;> simp
  rw [h, Finset.disjUnion_val]; rfl

private lemma multiset_bind_roots_X_sub_C {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ((Finset.univ : Finset ι).val.bind fun k ↦ (Polynomial.X - Polynomial.C (f k)).roots) =
      Finset.univ.val.map f := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.cons_bind,
      Multiset.map_cons, ih, Polynomial.roots_X_sub_C, Multiset.singleton_add]

private lemma sum_cons_finset_univ {m : ℕ} (ω : Fin m → ℝ) (Λ_sub : Fin m → Multiset ℂ) :
    ∑ k : Fin m, ((ω k : ℂ) ::ₘ Λ_sub k) =
      Finset.univ.val.map (fun k ↦ (ω k : ℂ)) + ∑ k : Fin m, Λ_sub k := by
  classical
  induction Finset.univ (α := Fin m) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons,
      Finset.sum_insert ha, Finset.sum_insert ha, ih]
    simp only [← Multiset.singleton_add]
    abel

private lemma diagonal_charpoly_roots_map_ofReal {m : ℕ} (d : Fin m → ℝ) :
    ((diagonal d).map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map (fun k ↦ (d k : ℂ)) := by
  have hm : (diagonal d).map Complex.ofReal = diagonal (fun k ↦ (d k : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hm, charpoly_diagonal,
    Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _),
    multiset_bind_roots_X_sub_C]

private lemma isCentrosym_of_reindex_swap {n : ℕ} {α : Type*} (e : α ≃ Fin n)
    (swap : α → α) (hrev : ∀ x, (e x).rev = e (swap x)) {M : Matrix α α ℝ}
    (hswap : ∀ u v, M (swap u) (swap v) = M u v) :
    (M.reindex e e).IsCentrosym := by
  rw [isCentrosym_iff]
  intro i j
  obtain ⟨u, rfl⟩ := e.surjective i; obtain ⟨v, rfl⟩ := e.surjective j
  simpa only [reindex_apply, submatrix_apply, hrev, Equiv.symm_apply_apply] using hswap u v

private lemma charpoly_roots_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    ((M.reindex e e).map Complex.ofReal).charpoly.roots =
      (M.map Complex.ofReal).charpoly.roots := by
  rw [show (M.reindex e e).map Complex.ofReal = (M.map Complex.ofReal).reindex e e from by
    ext i j; simp, charpoly_reindex]

private lemma submatrix_rev_charpoly_roots {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ((A.submatrix Fin.rev Fin.rev).map Complex.ofReal).charpoly.roots =
      (A.map Complex.ofReal).charpoly.roots := by
  rw [show A.submatrix Fin.rev Fin.rev = A.reindex Fin.revPerm Fin.revPerm from by
    ext i j; simp, charpoly_roots_reindex]

private lemma injective_mulVecLin_of_transpose_mul_self_eq_one {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : Xᵀ * X = 1) :
    Function.Injective X.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : (Xᵀ * X) *ᵥ v = 0 := by
    rw [← mulVec_mulVec]; change Xᵀ *ᵥ (X.mulVecLin v) = 0; rw [hv, mulVec_zero]
  rwa [hX, one_mulVec] at h1

private lemma multiset_map_univ_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → ℂ) :
    Finset.univ.val.map (fun i ↦ f (σ i)) = Finset.univ.val.map f := by
  have hperm : Finset.univ.val.map (σ : Fin n → Fin n) = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv σ)
  calc Finset.univ.val.map (fun i ↦ f (σ i))
      = (Finset.univ.val.map (σ : Fin n → Fin n)).map f :=
        (Multiset.map_map f σ Finset.univ.val).symm
    _ = Finset.univ.val.map f := by rw [hperm]

private lemma core_D₀_swap_and_nonneg {γ : Type*} [DecidableEq γ]
    (B₀ : Matrix γ γ ℝ) (d₀ : γ → ℝ) (swapCore : Equiv.Perm γ)
    (hB₀_swap : ∀ r s, B₀ (swapCore r) (swapCore s) = B₀ r s)
    (hd₀_swap : ∀ r, d₀ (swapCore r) = d₀ r)
    (hB₀_diag : ∀ r, B₀ r r = d₀ r) (hB₀_nn : ∀ r s, 0 ≤ B₀ r s) :
    let D₀ := B₀ - diagonal d₀
    (∀ r s, D₀ (swapCore r) (swapCore s) = D₀ r s) ∧ (∀ r s, 0 ≤ D₀ r s) := by
  intro D₀
  refine ⟨fun r s ↦ ?_, fun r s ↦ ?_⟩
  · by_cases hrs : r = s
    · subst hrs; simp [D₀, hB₀_swap r r, hd₀_swap r]
    · simp [D₀, hB₀_swap r s, hrs, swapCore.injective.ne hrs]
  · by_cases hrs : r = s
    · subst hrs; simp [D₀, hB₀_diag r]
    · dsimp only [D₀]; rw [Matrix.sub_apply, diagonal_apply_ne _ hrs, sub_zero]; exact hB₀_nn r s

private lemma rado_centrosym_nonneg_of_swap {n : ℕ} {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] (e : α ≃ Fin n) (swap : α → α)
    (hrev : ∀ x, (e x).rev = e (swap x)) (eCore : Equiv.Perm γ)
    (M₀ : Matrix α α ℝ) (X₀ : Matrix α γ ℝ) (d₀ : γ → ℝ) (C₀ : Matrix γ α ℝ)
    (B₀ : Matrix γ γ ℝ) {Λ₀ Λ_extra Λ : Multiset ℂ}
    (hM₀_nn : ∀ u v, 0 ≤ M₀ u v) (hX₀_nn : ∀ u r, 0 ≤ X₀ u r) (hC₀_nn : ∀ r u, 0 ≤ C₀ r u)
    (hM₀_swap : ∀ u v, M₀ (swap u) (swap v) = M₀ u v)
    (hX₀_swap : ∀ u r, X₀ (swap u) (eCore r) = X₀ u r)
    (hC₀_swap : ∀ r u, C₀ (eCore r) (swap u) = C₀ r u)
    (hXinj : Function.Injective X₀.mulVecLin)
    (hcol : ∀ s : γ, M₀ *ᵥ (fun u ↦ X₀ u s) = d₀ s • (fun u ↦ X₀ u s))
    (hM₀_roots : (M₀.map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map (fun s ↦ (d₀ s : ℂ)) + Λ_extra)
    (hdiag_eq : diagonal d₀ + C₀ * X₀ = B₀)
    (hBroots : (B₀.map Complex.ofReal).charpoly.roots = Λ₀)
    (hpart : Λ = Λ₀ + Λ_extra) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ := by
  have hXC_swap : ∀ u v, (X₀ * C₀) (swap u) (swap v) = (X₀ * C₀) u v := fun u v ↦ by
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp eCore]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hX₀_swap, hC₀_swap]
  have hpert := rado_charpoly_roots_map_ofReal_diagonal M₀ X₀ d₀ C₀ hXinj hcol hM₀_roots
  rw [hdiag_eq, hBroots, ← hpart] at hpert
  refine (isCentrosymNonnegSpectrum_iff Λ).mpr ⟨(M₀ + X₀ * C₀).reindex e e, ?_, ?_, ?_⟩
  · exact isCentrosym_of_reindex_swap e swap hrev fun u v ↦ by
      simp only [Matrix.add_apply, hM₀_swap, hXC_swap]
  · intro i j
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
    exact add_nonneg (hM₀_nn _ _)
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hX₀_nn _ r) (hC₀_nn r _))
  · rw [charpoly_roots_reindex, hpert]

private lemma card_sigma_succ {m : ℕ} (p : Fin m → ℕ) :
    Fintype.card (Σ k : Fin m, Fin (p k + 1)) = m + ∑ k : Fin m, p k := by
  simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  omega

end PrivateHelpers

/-! ### 3. Centrosymmetric Rado perturbation theorems (even and odd core order) -/

section CentrosymmetricRadoPerturbation

/-- **Even-order centrosymmetric Rado perturbation**: if `Λ = Λ₀ + 2 • ∑ k, Λ_sub k` where each
`(ω k : ℂ) ::ₘ Λ_sub k` is a nonnegative spectrum of order `p k + 1` with Perron eigenvalue `ω k`
and `Λ₀` is realized by a `(2 * m) × (2 * m)` nonnegative centrosymmetric matrix `B` with diagonal
`centrosymEvenDiag ω`, then `Λ` is a centrosymmetric nonnegative spectrum of order
`n = 2 * m + 2 * ∑ k, p k`. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_even_partition
    {m n : ℕ} {p : Fin m → ℕ} {ω : Fin m → ℝ} {Λ₀ : Multiset ℂ}
    {Λ_sub : Fin m → Multiset ℂ} {Λ : Multiset ℂ}
    (hn : n = 2 * m + 2 * ∑ k : Fin m, p k)
    (hpart : Λ = Λ₀ + 2 • ∑ k : Fin m, Λ_sub k)
    (hω_nonneg : ∀ k : Fin m, 0 ≤ ω k)
    (hΓ : ∀ k : Fin m, IsNonnegSpectrum (n := p k + 1) ((ω k : ℂ) ::ₘ Λ_sub k))
    (hω_perron : ∀ k : Fin m, ∀ z ∈ Λ_sub k, ‖z‖ ≤ ω k)
    (hB : ∃ B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
      B.IsCentrosym ∧ (∀ i j, 0 ≤ B i j) ∧ (B.map Complex.ofReal).charpoly.roots = Λ₀ ∧
        ∀ i, B i i = Papers.arxiv_1902_09354.centrosymEvenDiag ω i) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ := by
  classical
  have hA_ex : ∀ k : Fin m, ∃ A_k : Matrix (Fin (p k + 1)) (Fin (p k + 1)) ℝ,
      (∀ i j, 0 ≤ A_k i j) ∧ IsConstRowSum A_k (ω k) ∧
        (A_k.map Complex.ofReal).charpoly.roots = (ω k : ℂ) ::ₘ Λ_sub k := fun k ↦
    exists_constRowSum_of_roots_cons (hω_nonneg k) (hω_perron k) (hΓ k)
  choose A hAnn hArow hAroots using hA_ex
  obtain ⟨B, hBcs, hBnn, hBroots, hBdiag⟩ := hB
  let Half := Σ k : Fin m, Fin (p k + 1)
  let H := Fintype.card Half
  have hH : H = m + ∑ k : Fin m, p k := card_sigma_succ p
  have h2Hn : 2 * H = n := by omega
  let eHalf : Half ≃ Fin H := Fintype.equivFin Half
  let revHalf : Half ≃ Half :=
    { toFun := fun ⟨k, j⟩ ↦ ⟨k, j.rev⟩
      invFun := fun ⟨k, j⟩ ↦ ⟨k, j.rev⟩
      left_inv := fun ⟨k, j⟩ ↦ by simp
      right_inv := fun ⟨k, j⟩ ↦ by simp }
  let eIdx : Half ⊕ Half ≃ Fin n :=
    ((Equiv.sumCongr eHalf (revHalf.trans (eHalf.trans Fin.revPerm))).trans
      (centrosymEvenEquiv H)).trans (finCongr h2Hn)
  let swapHalf : Half ⊕ Half → Half ⊕ Half
    | Sum.inl x => Sum.inr (revHalf x)
    | Sum.inr x => Sum.inl (revHalf x)
  have heIdx_rev : ∀ z, (eIdx z).rev = eIdx (swapHalf z) := by
    rintro (x | x)
    · ext
      have hrr : revHalf (revHalf x) = x := revHalf.left_inv x
      have hlt : (eHalf x).1 < H := (eHalf x).isLt
      simp only [eIdx, swapHalf, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, Fin.val_rev, finCongr_apply, Fin.val_cast, centrosymEvenEquiv_inl,
        centrosymEvenEquiv_inr, Equiv.coe_trans, Function.comp_apply, Fin.revPerm_apply,
        Fin.val_castAdd, Fin.val_natAdd]
      rw [hrr]; omega
    · ext
      have hlt : (eHalf (revHalf x)).1 < H := (eHalf (revHalf x)).isLt
      simp only [eIdx, swapHalf, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Sum.map_inl, Fin.val_rev, finCongr_apply, Fin.val_cast, centrosymEvenEquiv_inr,
        centrosymEvenEquiv_inl, Equiv.coe_trans, Function.comp_apply, Fin.revPerm_apply,
        Fin.val_natAdd, Fin.val_castAdd]
      omega
  let swapCore : Fin m ⊕ Fin m → Fin m ⊕ Fin m
    | Sum.inl k => Sum.inr k.rev
    | Sum.inr l => Sum.inl l.rev
  let eCore : Equiv.Perm (Fin m ⊕ Fin m) :=
    { toFun := swapCore, invFun := swapCore,
      left_inv := by rintro (k | l) <;> simp [swapCore],
      right_inv := by rintro (k | l) <;> simp [swapCore] }
  have hcore_rev : ∀ r, (centrosymEvenEquiv m r).rev = centrosymEvenEquiv m (eCore r) := by
    rintro (k | l) <;> simp [eCore, swapCore]
  let Arev : ∀ k : Fin m, Matrix (Fin (p k + 1)) (Fin (p k + 1)) ℝ :=
    fun k ↦ (A k).submatrix Fin.rev Fin.rev
  let M₀ : Matrix (Half ⊕ Half) (Half ⊕ Half) ℝ :=
    fromBlocks (blockDiagonal' A) 0 0 (blockDiagonal' Arev)
  let X₀ : Matrix (Half ⊕ Half) (Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun u r ↦
      match u, r with
      | Sum.inl ⟨k, _⟩, Sum.inl k' => if k = k' then 1 else 0
      | Sum.inr ⟨k, _⟩, Sum.inr l => if k = l.rev then 1 else 0
      | _, _ => 0
  let B₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    B.reindex (centrosymEvenEquiv m).symm (centrosymEvenEquiv m).symm
  let d₀ : Fin m ⊕ Fin m → ℝ := Sum.elim ω (fun l ↦ ω l.rev)
  let D₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := B₀ - diagonal d₀
  let C₀ : Matrix (Fin m ⊕ Fin m) (Half ⊕ Half) ℝ :=
    Matrix.of fun r u ↦
      match u with
      | Sum.inl ⟨k, j⟩ => if j = 0 then D₀ r (Sum.inl k) else 0
      | Sum.inr ⟨k, j⟩ => if j = (0 : Fin (p k + 1)).rev then D₀ r (Sum.inr k.rev) else 0
  have ⟨hD₀_swap, hD₀_nn⟩ := core_D₀_swap_and_nonneg B₀ d₀ eCore
    (fun r s ↦ by
      simp only [B₀, reindex_apply, submatrix_apply, Equiv.symm_symm, ← hcore_rev]
      exact hBcs.apply _ _)
    (by rintro (k | l) <;> simp [eCore, d₀, swapCore])
    (fun r ↦ by
      simp only [B₀, reindex_apply, submatrix_apply, Equiv.symm_symm, hBdiag]
      rcases r with k | l <;> simp [d₀])
    (fun r s ↦ by simp [B₀, hBnn])
  have hM₀_nn : ∀ u v, 0 ≤ M₀ u v := by
    rintro (⟨k₁, i₁⟩ | ⟨k₁, i₁⟩) (⟨k₂, i₂⟩ | ⟨k₂, i₂⟩) <;> dsimp [M₀] <;>
      first | exact le_rfl |
        (by_cases hk : k₁ = k₂; subst hk; simp [Arev, hAnn]; simp [blockDiagonal'_apply, hk])
  have hX₀_nn : ∀ u r, 0 ≤ X₀ u r := by
    rintro (⟨k, i⟩ | ⟨k, i⟩) (k' | l) <;> simp [X₀] <;> split_ifs <;> norm_num
  have hC₀_nn : ∀ r u, 0 ≤ C₀ r u := by
    rintro r (⟨k, j⟩ | ⟨k, j⟩) <;> simp only [C₀, of_apply] <;> split_ifs <;>
      first | exact hD₀_nn _ _ | exact le_rfl
  have hM₀_swap : ∀ u v, M₀ (swapHalf u) (swapHalf v) = M₀ u v := by
    rintro (⟨k₁, i₁⟩ | ⟨k₁, i₁⟩) (⟨k₂, i₂⟩ | ⟨k₂, i₂⟩)
    · dsimp [M₀, swapHalf, revHalf]
      by_cases hk : k₁ = k₂ <;> [(subst hk; simp [Arev]); simp [blockDiagonal'_apply, hk]]
    · rfl
    · rfl
    · dsimp [M₀, swapHalf, revHalf]
      by_cases hk : k₁ = k₂ <;> [(subst hk; simp [Arev]); simp [blockDiagonal'_apply, hk]]
  have hX₀_swap : ∀ u r, X₀ (swapHalf u) (eCore r) = X₀ u r := by
    rintro (⟨k, i⟩ | ⟨k, i⟩) (k' | l) <;> simp [X₀, swapHalf, revHalf, eCore, swapCore]
  have hC₀_swap : ∀ r u, C₀ (eCore r) (swapHalf u) = C₀ r u := by
    rintro r (⟨k, j⟩ | ⟨k, j⟩) <;> dsimp only [C₀, swapHalf, revHalf, Equiv.coe_fn_mk, of_apply]
    · by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte]
        simpa [D₀, eCore, swapCore] using hD₀_swap r (Sum.inl k)
      · have hj' : j.rev ≠ (0 : Fin (p k + 1)).rev := fun h ↦ hj (Fin.rev_inj.mp h)
        simp only [hj, hj', ↓reduceIte]
    · by_cases hj : j = (0 : Fin (p k + 1)).rev
      · subst hj; simp only [Fin.rev_rev, ↓reduceIte]
        simpa [D₀, eCore, swapCore, Fin.rev_rev] using hD₀_swap r (Sum.inr k.rev)
      · have hj' : j.rev ≠ 0 := fun h ↦ hj (Fin.rev_eq_iff.mp h)
        simp only [hj, hj', ↓reduceIte]
  have hCX : C₀ * X₀ = D₀ := by
    ext r s
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases s with k' | l
    · rw [show ∑ x : Half, C₀ r (Sum.inr x) * X₀ (Sum.inr x) (Sum.inl k') = 0 from by simp [X₀],
        add_zero, Fintype.sum_sigma, Finset.sum_eq_single_of_mem k' (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem (0 : Fin (p k' + 1)) (Finset.mem_univ _)]
        · simp [C₀, X₀]
        · intro j _ hj; simp [C₀, hj]
      · intro k _ hkk'; exact Finset.sum_eq_zero fun j _ ↦ by simp [X₀, hkk']
    · rw [show ∑ x : Half, C₀ r (Sum.inl x) * X₀ (Sum.inl x) (Sum.inr l) = 0 from by simp [X₀],
        zero_add, Fintype.sum_sigma, Finset.sum_eq_single_of_mem l.rev (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem (0 : Fin (p l.rev + 1)).rev (Finset.mem_univ _)]
        · simp [C₀, X₀]
        · intro j _ hj; dsimp only [C₀, of_apply]; split_ifs with h0
          · exact absurd h0 hj
          · simp
      · intro k _ hkl; exact Finset.sum_eq_zero fun j _ ↦ by simp [X₀, hkl]
  have hXinj : Function.Injective X₀.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv; ext s
    rcases s with k | l
    · have h0 := congrFun hv (Sum.inl ⟨k, 0⟩)
      change ∑ r : Fin m ⊕ Fin m, X₀ (Sum.inl ⟨k, 0⟩) r * v r = 0 at h0
      rw [Fintype.sum_sum_type,
        show ∑ l : Fin m, X₀ (Sum.inl ⟨k, 0⟩) (Sum.inr l) * v (Sum.inr l) = 0 from by
          simp [X₀],
        add_zero, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)] at h0
      · simpa [X₀] using h0
      · intro k' _ hk'; simp [X₀, hk'.symm]
    · have h0 := congrFun hv (Sum.inr ⟨l.rev, 0⟩)
      change ∑ r : Fin m ⊕ Fin m, X₀ (Sum.inr ⟨l.rev, 0⟩) r * v r = 0 at h0
      rw [Fintype.sum_sum_type,
        show ∑ k' : Fin m, X₀ (Sum.inr ⟨l.rev, 0⟩) (Sum.inl k') * v (Sum.inl k') = 0 from by
          simp [X₀],
        zero_add, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)] at h0
      · simpa [X₀] using h0
      · intro l' _ hl'
        have hne : l.rev ≠ l'.rev := fun h ↦ hl' (Fin.rev_inj.mp h).symm
        simp [X₀, hne]
  have hcol : ∀ s : Fin m ⊕ Fin m,
      M₀ *ᵥ (fun u ↦ X₀ u s) = d₀ s • (fun u ↦ X₀ u s) := by
    intro s; ext u
    rw [mulVec, dotProduct, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul]
    rcases s with k' | l <;> rcases u with ⟨k, i⟩ | ⟨k, i⟩ <;> try (simp [M₀, X₀]; done)
    · rw [show ∑ x : Half, M₀ (Sum.inl ⟨k, i⟩) (Sum.inr x) * X₀ (Sum.inr x) (Sum.inl k') = 0
          from by simp [M₀, X₀],
        add_zero, Fintype.sum_sigma, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · simp only [M₀, fromBlocks_apply₁₁, blockDiagonal'_apply_eq, X₀, d₀, Sum.elim_inl]
        by_cases hk : k = k'
        · subst hk; simpa using (hArow k).rowSum_eq i
        · simp [hk]
      · intro k₁ _ hk₁
        exact Finset.sum_eq_zero fun j _ ↦ by simp [M₀, blockDiagonal'_apply, Ne.symm hk₁]
    · rw [show ∑ x : Half, M₀ (Sum.inr ⟨k, i⟩) (Sum.inl x) * X₀ (Sum.inl x) (Sum.inr l) = 0
          from by simp [M₀, X₀],
        zero_add, Fintype.sum_sigma, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · dsimp only [M₀, fromBlocks_apply₂₂, X₀, of_apply, d₀, Sum.elim_inr]
        simp_rw [blockDiagonal'_apply_eq]; dsimp only [Arev, submatrix_apply]
        by_cases hk : k = l.rev
        · subst hk; simp only [↓reduceIte, mul_one]
          rw [show (∑ x : Fin (p l.rev + 1), A l.rev i.rev x.rev) =
              ∑ x, A l.rev i.rev (Fin.revPerm x) from rfl, Equiv.sum_comp Fin.revPerm]
          exact (hArow l.rev).rowSum_eq i.rev
        · simp [hk]
      · intro k₁ _ hk₁
        exact Finset.sum_eq_zero fun j _ ↦ by simp [M₀, blockDiagonal'_apply, Ne.symm hk₁]
  have hM₀_roots : (M₀.map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map (fun s ↦ (d₀ s : ℂ)) + 2 • ∑ k : Fin m, Λ_sub k := by
    rw [show M₀.map Complex.ofReal = fromBlocks ((blockDiagonal' A).map Complex.ofReal) 0 0
          ((blockDiagonal' Arev).map Complex.ofReal) from by ext (x | x) (y | y) <;> simp [M₀],
      charpoly_fromBlocks_zero₁₂,
      Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
      charpoly_roots_map_ofReal_blockDiagonal', charpoly_roots_map_ofReal_blockDiagonal']
    have hrev_roots : ∀ k : Fin m,
        ((Arev k).map Complex.ofReal).charpoly.roots = (ω k : ℂ) ::ₘ Λ_sub k := fun k ↦ by
      rw [submatrix_rev_charpoly_roots, hAroots k]
    simp_rw [hAroots, hrev_roots, sum_cons_finset_univ]
    have hd_map : Finset.univ.val.map (fun s : Fin m ⊕ Fin m ↦ (d₀ s : ℂ)) =
        Finset.univ.val.map (fun k ↦ (ω k : ℂ)) + Finset.univ.val.map (fun k ↦ (ω k : ℂ)) := by
      rw [finset_univ_sum_val, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      congr 1; exact multiset_map_univ_perm Fin.revPerm (fun k ↦ (ω k : ℂ))
    rw [hd_map]; simp only [two_nsmul]; abel
  exact rado_centrosym_nonneg_of_swap eIdx swapHalf heIdx_rev eCore M₀ X₀ d₀ C₀ B₀
    hM₀_nn hX₀_nn hC₀_nn hM₀_swap hX₀_swap hC₀_swap hXinj hcol hM₀_roots
    (by rw [hCX]; ext r s; simp [D₀]) (by rw [charpoly_roots_reindex, hBroots]) hpart

/-- **Odd-order centrosymmetric Rado perturbation**: if `Λ = Λ₀ + 2 • ∑ k, Λ_sub k + Λ_mid`
where each `(ω k : ℂ) ::ₘ Λ_sub k` is a nonnegative spectrum of order `p k + 1` with Perron
eigenvalue `ω k`, `(ω_mid : ℂ) ::ₘ Λ_mid` is a centrosymmetric nonnegative spectrum of order
`p_mid + 1` with Perron eigenvalue `ω_mid`, and `Λ₀` is realized by a `(2 * m + 1) × (2 * m + 1)`
nonnegative centrosymmetric matrix `B` with diagonal `centrosymOddDiag ω ω_mid`, then `Λ` is a
centrosymmetric nonnegative spectrum of order `n = (2 * m + 1) + 2 * ∑ k, p k + p_mid`. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_of_odd_partition
    {m n p_mid : ℕ} {p : Fin m → ℕ} {ω : Fin m → ℝ} {ω_mid : ℝ}
    {Λ₀ Λ_mid : Multiset ℂ} {Λ_sub : Fin m → Multiset ℂ} {Λ : Multiset ℂ}
    (hn : n = (2 * m + 1) + 2 * (∑ k : Fin m, p k) + p_mid)
    (hpart : Λ = Λ₀ + (2 • ∑ k : Fin m, Λ_sub k) + Λ_mid)
    (hω_nonneg : ∀ k : Fin m, 0 ≤ ω k)
    (hω_mid_nonneg : 0 ≤ ω_mid)
    (hΓ : ∀ k : Fin m, IsNonnegSpectrum (n := p k + 1) ((ω k : ℂ) ::ₘ Λ_sub k))
    (hΓ_mid : Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := p_mid + 1)
      ((ω_mid : ℂ) ::ₘ Λ_mid))
    (hω_perron : ∀ k : Fin m, ∀ z ∈ Λ_sub k, ‖z‖ ≤ ω k)
    (hω_mid_perron : ∀ z ∈ Λ_mid, ‖z‖ ≤ ω_mid)
    (hB : ∃ B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ,
      B.IsCentrosym ∧ (∀ i j, 0 ≤ B i j) ∧ (B.map Complex.ofReal).charpoly.roots = Λ₀ ∧
        ∀ i, B i i = Papers.arxiv_1902_09354.centrosymOddDiag ω ω_mid i) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ := by
  classical
  have hA_ex : ∀ k : Fin m, ∃ A_k : Matrix (Fin (p k + 1)) (Fin (p k + 1)) ℝ,
      (∀ i j, 0 ≤ A_k i j) ∧ IsConstRowSum A_k (ω k) ∧
        (A_k.map Complex.ofReal).charpoly.roots = (ω k : ℂ) ::ₘ Λ_sub k := fun k ↦
    exists_constRowSum_of_roots_cons (hω_nonneg k) (hω_perron k) (hΓ k)
  choose A hAnn hArow hAroots using hA_ex
  obtain ⟨A_mid, hAmid_cs, hAmid_nn, hAmid_roots⟩ := (isCentrosymNonnegSpectrum_iff _).mp hΓ_mid
  have hρ_mid : perronRoot A_mid = ω_mid :=
    perronRoot_eq_of_roots_cons hω_mid_nonneg hω_mid_perron hAmid_roots
  obtain ⟨y₀, hy₀_nn, hy₀_ne, hy₀_sym, hy₀_eig⟩ :=
    centrosym_exists_symmetric_perronEigenvector (Nat.succ_pos p_mid) hAmid_cs hAmid_nn
  rw [hρ_mid] at hy₀_eig
  obtain ⟨B, hBcs, hBnn, hBroots, hBdiag⟩ := hB
  let Half := Σ k : Fin m, Fin (p k + 1)
  let Full := Half ⊕ Fin (p_mid + 1) ⊕ Half
  let H := Fintype.card Half
  have hH : H = m + ∑ k : Fin m, p k := card_sigma_succ p
  have hSumN : H + ((p_mid + 1) + H) = n := by omega
  let eHalf : Half ≃ Fin H := Fintype.equivFin Half
  let revHalf : Half ≃ Half :=
    { toFun := fun ⟨k, j⟩ ↦ ⟨k, j.rev⟩
      invFun := fun ⟨k, j⟩ ↦ ⟨k, j.rev⟩
      left_inv := fun ⟨k, j⟩ ↦ by simp
      right_inv := fun ⟨k, j⟩ ↦ by simp }
  let eRight : Fin (p_mid + 1) ⊕ Half ≃ Fin ((p_mid + 1) + H) :=
    (Equiv.sumCongr (Equiv.refl (Fin (p_mid + 1)))
      (revHalf.trans (eHalf.trans Fin.revPerm))).trans finSumFinEquiv
  let eIdx : Full ≃ Fin n :=
    ((Equiv.sumCongr eHalf eRight).trans finSumFinEquiv).trans (finCongr hSumN)
  let swapFull : Full → Full
    | Sum.inl x => Sum.inr (Sum.inr (revHalf x))
    | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j.rev)
    | Sum.inr (Sum.inr x) => Sum.inl (revHalf x)
  have hinl_val : ∀ x : Half, (eIdx (Sum.inl x)).1 = (eHalf x).1 := fun x ↦ by
    change (Fin.cast hSumN (finSumFinEquiv (Sum.inl (eHalf x)))).1 = (eHalf x).1
    simp [finSumFinEquiv_apply_left]
  have hmid_val : ∀ j : Fin (p_mid + 1), (eIdx (Sum.inr (Sum.inl j))).1 = H + j.1 := fun j ↦ by
    change (Fin.cast hSumN (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl j))))).1 = H + j.1
    simp [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
  have hinr_val : ∀ x : Half,
      (eIdx (Sum.inr (Sum.inr x))).1 = H + (p_mid + 1 + (H - ((eHalf (revHalf x)).1 + 1))) :=
    fun x ↦ by
      change (Fin.cast hSumN (finSumFinEquiv (Sum.inr (finSumFinEquiv
        (Sum.inr (eHalf (revHalf x)).rev))))).1 = _
      simp [finSumFinEquiv_apply_right]
  have heIdx_rev : ∀ z, (eIdx z).rev = eIdx (swapFull z) := by
    rintro (x | (j | x))
    · ext
      have hrr : revHalf (revHalf x) = x := revHalf.left_inv x
      have hlt : (eHalf x).1 < H := (eHalf x).isLt
      rw [Fin.val_rev, hinl_val, hinr_val, hrr]; omega
    · ext
      rw [Fin.val_rev, hmid_val, hmid_val, Fin.val_rev]
      have hlt : j.1 < p_mid + 1 := j.isLt; omega
    · ext
      rw [Fin.val_rev, hinr_val, hinl_val]
      have hlt : (eHalf (revHalf x)).1 < H := (eHalf (revHalf x)).isLt; omega
  let swapCore : Fin m ⊕ Fin 1 ⊕ Fin m → Fin m ⊕ Fin 1 ⊕ Fin m
    | Sum.inl k => Sum.inr (Sum.inr k.rev)
    | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
    | Sum.inr (Sum.inr k) => Sum.inl k.rev
  let eCore : Equiv.Perm (Fin m ⊕ Fin 1 ⊕ Fin m) :=
    { toFun := swapCore, invFun := swapCore,
      left_inv := by rintro (k | (l | l)) <;> simp [swapCore],
      right_inv := by rintro (k | (l | l)) <;> simp [swapCore] }
  have hcore_rev : ∀ r, (centrosymOddEquiv m r).rev = centrosymOddEquiv m (eCore r) := by
    rintro (k | (l | k)) <;> simp [eCore, swapCore]
  let xvec : ∀ k : Fin m, Fin (p k + 1) → ℝ := fun k _ ↦ (Real.sqrt (p k + 1 : ℝ))⁻¹
  have hxvec_nn : ∀ k i, 0 ≤ xvec k i := fun k i ↦ by dsimp [xvec]; positivity
  have hxvec_dot : ∀ k, xvec k ⬝ᵥ xvec k = 1 := fun k ↦ by
    simp only [xvec, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (p k + 1 : ℝ))]
    have hne : (p k + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have hy₀_dot_pos : 0 < y₀ ⬝ᵥ y₀ := by
    have hne0 : ∃ j : Fin (p_mid + 1), y₀ j ≠ 0 := by
      by_contra h0; push Not at h0; exact hy₀_ne (funext h0)
    obtain ⟨j₀, hj₀⟩ := hne0
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (y₀ j))
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  let c_mid : ℝ := (Real.sqrt (y₀ ⬝ᵥ y₀))⁻¹
  let y_mid : Fin (p_mid + 1) → ℝ := c_mid • y₀
  have hy_mid_nn : ∀ j, 0 ≤ y_mid j := fun j ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hy₀_nn j)
  have hy_mid_rev : ∀ j, y_mid j.rev = y_mid j := fun j ↦ by
    have hsym := congrFun hy₀_sym j; rw [exchangeMatrix_mulVec] at hsym; simp [y_mid, hsym]
  have hy_mid_dot : y_mid ⬝ᵥ y_mid = 1 := by
    simp only [y_mid, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc]
    rw [← mul_inv, Real.mul_self_sqrt hy₀_dot_pos.le, inv_mul_cancel₀ hy₀_dot_pos.ne']
  have hy_mid_eig : A_mid *ᵥ y_mid = ω_mid • y_mid := by
    simp only [y_mid, mulVec_smul, hy₀_eig, smul_comm c_mid ω_mid]
  let Arev : ∀ k : Fin m, Matrix (Fin (p k + 1)) (Fin (p k + 1)) ℝ :=
    fun k ↦ (A k).submatrix Fin.rev Fin.rev
  let M₀ : Matrix Full Full ℝ :=
    fromBlocks (blockDiagonal' A) 0 0 (fromBlocks A_mid 0 0 (blockDiagonal' Arev))
  let X₀ : Matrix Full (Fin m ⊕ Fin 1 ⊕ Fin m) ℝ :=
    Matrix.of fun u r ↦
      match u, r with
      | Sum.inl ⟨k, i⟩, Sum.inl k' => if k = k' then xvec k i else 0
      | Sum.inr (Sum.inl j), Sum.inr (Sum.inl _) => y_mid j
      | Sum.inr (Sum.inr ⟨k, i⟩), Sum.inr (Sum.inr l) => if k = l.rev then xvec k i else 0
      | _, _ => 0
  let B₀ : Matrix (Fin m ⊕ Fin 1 ⊕ Fin m) (Fin m ⊕ Fin 1 ⊕ Fin m) ℝ :=
    B.reindex (centrosymOddEquiv m).symm (centrosymOddEquiv m).symm
  let d₀ : Fin m ⊕ Fin 1 ⊕ Fin m → ℝ :=
    Sum.elim ω (Sum.elim (fun _ ↦ ω_mid) (fun l ↦ ω l.rev))
  let D₀ : Matrix (Fin m ⊕ Fin 1 ⊕ Fin m) (Fin m ⊕ Fin 1 ⊕ Fin m) ℝ := B₀ - diagonal d₀
  let C₀ : Matrix (Fin m ⊕ Fin 1 ⊕ Fin m) Full ℝ := D₀ * X₀ᵀ
  have ⟨hD₀_swap, hD₀_nn⟩ := core_D₀_swap_and_nonneg B₀ d₀ eCore
    (fun r s ↦ by
      simp only [B₀, reindex_apply, submatrix_apply, Equiv.symm_symm, ← hcore_rev]
      exact hBcs.apply _ _)
    (by rintro (k | (l | l)) <;> simp [eCore, d₀, swapCore])
    (fun r ↦ by
      simp only [B₀, reindex_apply, submatrix_apply, Equiv.symm_symm, hBdiag]
      rcases r with k | (l | l) <;> simp [d₀])
    (fun r s ↦ by simp [B₀, hBnn])
  have hM₀_nn : ∀ u v, 0 ≤ M₀ u v := by
    rintro (⟨k₁, i₁⟩ | (j₁ | ⟨k₁, i₁⟩)) (⟨k₂, i₂⟩ | (j₂ | ⟨k₂, i₂⟩)) <;> dsimp [M₀] <;>
      first | exact le_rfl | exact hAmid_nn j₁ j₂ |
        (by_cases hk : k₁ = k₂; subst hk; simp [Arev, hAnn]; simp [blockDiagonal'_apply, hk])
  have hX₀_nn : ∀ u r, 0 ≤ X₀ u r := by
    rintro (⟨k, i⟩ | (j | ⟨k, i⟩)) (k' | (l | l)) <;> dsimp [X₀] <;>
      first | (split_ifs <;> first | exact hxvec_nn k i | exact le_rfl) |
        exact hy_mid_nn j | exact le_rfl
  have hC₀_nn : ∀ r u, 0 ≤ C₀ r u := fun r u ↦ by
    simp only [C₀, Matrix.mul_apply, transpose_apply]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hD₀_nn r s) (hX₀_nn u s)
  have hM₀_swap : ∀ u v, M₀ (swapFull u) (swapFull v) = M₀ u v := by
    rintro (⟨k₁, i₁⟩ | (j₁ | ⟨k₁, i₁⟩)) (⟨k₂, i₂⟩ | (j₂ | ⟨k₂, i₂⟩)) <;>
      dsimp [M₀, swapFull, revHalf]
    · by_cases hk : k₁ = k₂ <;> [(subst hk; simp [Arev]); simp [blockDiagonal'_apply, hk]]
    · exact hAmid_cs.apply j₁ j₂
    · by_cases hk : k₁ = k₂ <;> [(subst hk; simp [Arev]); simp [blockDiagonal'_apply, hk]]
  have hX₀_swap : ∀ u r, X₀ (swapFull u) (eCore r) = X₀ u r := by
    rintro (⟨k, i⟩ | (j | ⟨k, i⟩)) (k' | (l | l)) <;>
      simp [X₀, swapFull, revHalf, eCore, swapCore, xvec, hy_mid_rev]
  have hC₀_swap : ∀ r u, C₀ (eCore r) (swapFull u) = C₀ r u := fun r u ↦ by
    simp only [C₀, Matrix.mul_apply, transpose_apply]
    rw [← Equiv.sum_comp eCore]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [show D₀ (eCore r) (eCore s) = D₀ r s from hD₀_swap r s, hX₀_swap]
  have hXtX : X₀ᵀ * X₀ = 1 := by
    ext r s
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases r with k₁ | (l₁ | l₁) <;> rcases s with k₂ | (l₂ | l₂) <;> try (simp [X₀]; done)
    · rw [show ∑ j : Fin (p_mid + 1), X₀ᵀ (Sum.inl k₁) (Sum.inr (Sum.inl j)) *
          X₀ (Sum.inr (Sum.inl j)) (Sum.inl k₂) = 0 from by simp [X₀],
        show ∑ x : Half, X₀ᵀ (Sum.inl k₁) (Sum.inr (Sum.inr x)) *
          X₀ (Sum.inr (Sum.inr x)) (Sum.inl k₂) = 0 from by simp [X₀],
        add_zero, add_zero, Fintype.sum_sigma]
      by_cases hk : k₁ = k₂
      · subst hk; rw [Finset.sum_eq_single_of_mem k₁ (Finset.mem_univ _)]
        · simpa [X₀, dotProduct] using hxvec_dot k₁
        · intro k _ hkk₁; exact Finset.sum_eq_zero fun i _ ↦ by simp [X₀, hkk₁]
      · rw [Matrix.one_apply_ne (by simp [hk])]
        exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          dsimp only [transpose_apply, X₀, of_apply]
          split_ifs with hk1 hk2 <;> [exact absurd (hk1.symm.trans hk2) hk; simp; simp; simp]
    · rcases Subsingleton.elim l₁ 0 with rfl; rcases Subsingleton.elim l₂ 0 with rfl
      rw [show ∑ x : Half, X₀ᵀ (Sum.inr (Sum.inl 0)) (Sum.inl x) *
          X₀ (Sum.inl x) (Sum.inr (Sum.inl 0)) = 0 from by simp [X₀],
        show ∑ x : Half, X₀ᵀ (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr x)) *
          X₀ (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inl 0)) = 0 from by simp [X₀],
        zero_add, add_zero, Matrix.one_apply_eq]
      simpa [X₀, dotProduct] using hy_mid_dot
    · rw [show ∑ x : Half, X₀ᵀ (Sum.inr (Sum.inr l₁)) (Sum.inl x) *
          X₀ (Sum.inl x) (Sum.inr (Sum.inr l₂)) = 0 from by simp [X₀],
        show ∑ j : Fin (p_mid + 1), X₀ᵀ (Sum.inr (Sum.inr l₁)) (Sum.inr (Sum.inl j)) *
          X₀ (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr l₂)) = 0 from by simp [X₀],
        zero_add, zero_add, Fintype.sum_sigma]
      by_cases hl : l₁ = l₂
      · subst hl; rw [Finset.sum_eq_single_of_mem l₁.rev (Finset.mem_univ _)]
        · simpa [X₀, dotProduct] using hxvec_dot l₁.rev
        · intro k _ hkl; exact Finset.sum_eq_zero fun i _ ↦ by simp [X₀, hkl]
      · rw [Matrix.one_apply_ne (by simp [hl])]
        exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          dsimp only [transpose_apply, X₀, of_apply]
          split_ifs with hk1 hk2 <;>
            [exact absurd (Fin.rev_inj.mp (hk1.symm.trans hk2)) hl; simp; simp; simp]
  have hXinj : Function.Injective X₀.mulVecLin :=
    injective_mulVecLin_of_transpose_mul_self_eq_one hXtX
  have hCX : C₀ * X₀ = D₀ := by rw [Matrix.mul_assoc, hXtX, Matrix.mul_one]
  have hcol : ∀ s : Fin m ⊕ Fin 1 ⊕ Fin m,
      M₀ *ᵥ (fun u ↦ X₀ u s) = d₀ s • (fun u ↦ X₀ u s) := by
    intro s; ext u
    rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Pi.smul_apply,
      smul_eq_mul]
    rcases s with k' | (l' | l') <;> rcases u with ⟨k, i⟩ | (j | ⟨k, i⟩) <;>
      try (simp [M₀, X₀]; done)
    · rw [show ∑ j : Fin (p_mid + 1), M₀ (Sum.inl ⟨k, i⟩) (Sum.inr (Sum.inl j)) *
          X₀ (Sum.inr (Sum.inl j)) (Sum.inl k') = 0 from by simp [M₀, X₀],
        show ∑ x : Half, M₀ (Sum.inl ⟨k, i⟩) (Sum.inr (Sum.inr x)) *
          X₀ (Sum.inr (Sum.inr x)) (Sum.inl k') = 0 from by simp [M₀, X₀],
        add_zero, add_zero, Fintype.sum_sigma, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · dsimp only [M₀, fromBlocks_apply₁₁, X₀, of_apply, d₀, Sum.elim_inl]
        simp_rw [blockDiagonal'_apply_eq]
        by_cases hk : k = k'
        · subst hk; simp only [↓reduceIte, xvec]
          rw [← Finset.sum_mul, (hArow k).rowSum_eq i, mul_comm]
        · simp [hk]
      · intro k₁ _ hk₁
        exact Finset.sum_eq_zero fun j _ ↦ by simp [M₀, blockDiagonal'_apply, Ne.symm hk₁]
    · rcases Subsingleton.elim l' 0 with rfl
      rw [show ∑ x : Half, M₀ (Sum.inr (Sum.inl j)) (Sum.inl x) *
          X₀ (Sum.inl x) (Sum.inr (Sum.inl 0)) = 0 from by simp [M₀, X₀],
        show ∑ x : Half, M₀ (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr x)) *
          X₀ (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inl 0)) = 0 from by simp [M₀, X₀],
        zero_add, add_zero]
      simpa [M₀, X₀, d₀, mulVec, dotProduct] using congrFun hy_mid_eig j
    · rw [show ∑ x : Half, M₀ (Sum.inr (Sum.inr ⟨k, i⟩)) (Sum.inl x) *
          X₀ (Sum.inl x) (Sum.inr (Sum.inr l')) = 0 from by simp [M₀, X₀],
        show ∑ j : Fin (p_mid + 1), M₀ (Sum.inr (Sum.inr ⟨k, i⟩)) (Sum.inr (Sum.inl j)) *
          X₀ (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr l')) = 0 from by simp [M₀, X₀],
        zero_add, zero_add, Fintype.sum_sigma, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · dsimp only [M₀, fromBlocks_apply₂₂, X₀, of_apply, d₀, Sum.elim_inr]
        simp_rw [blockDiagonal'_apply_eq]; dsimp only [Arev, submatrix_apply]
        by_cases hk : k = l'.rev
        · subst hk; simp only [↓reduceIte, xvec]
          rw [← Finset.sum_mul,
            show (∑ x : Fin (p l'.rev + 1), A l'.rev i.rev x.rev) =
              ∑ x, A l'.rev i.rev (Fin.revPerm x) from rfl,
            Equiv.sum_comp Fin.revPerm, (hArow l'.rev).rowSum_eq i.rev, mul_comm]
        · simp [hk]
      · intro k₁ _ hk₁
        exact Finset.sum_eq_zero fun j _ ↦ by simp [M₀, blockDiagonal'_apply, Ne.symm hk₁]
  have hM₀_roots : (M₀.map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map (fun s ↦ (d₀ s : ℂ)) + (2 • ∑ k : Fin m, Λ_sub k + Λ_mid) := by
    rw [show M₀.map Complex.ofReal = fromBlocks ((blockDiagonal' A).map Complex.ofReal) 0 0
          (fromBlocks (A_mid.map Complex.ofReal) 0 0 ((blockDiagonal' Arev).map Complex.ofReal))
          from by ext (x | (j | x)) (y | (l | y)) <;> simp [M₀],
      charpoly_fromBlocks_zero₁₂, charpoly_fromBlocks_zero₁₂,
      Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero
        (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)),
      Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
      charpoly_roots_map_ofReal_blockDiagonal', charpoly_roots_map_ofReal_blockDiagonal',
      hAmid_roots]
    have hrev_roots : ∀ k : Fin m,
        ((Arev k).map Complex.ofReal).charpoly.roots = (ω k : ℂ) ::ₘ Λ_sub k := fun k ↦ by
      rw [submatrix_rev_charpoly_roots, hAroots k]
    simp_rw [hAroots, hrev_roots, sum_cons_finset_univ]
    have hd_map : Finset.univ.val.map (fun s : Fin m ⊕ Fin 1 ⊕ Fin m ↦ (d₀ s : ℂ)) =
        (Finset.univ.val.map (fun k ↦ (ω k : ℂ)) + {(ω_mid : ℂ)}) +
          Finset.univ.val.map (fun k ↦ (ω k : ℂ)) := by
      rw [finset_univ_sum_val, Multiset.map_add, finset_univ_sum_val, Multiset.map_add,
        Multiset.map_add]
      have h2 : Finset.univ.val.map (fun l : Fin 1 ↦ (d₀ (Sum.inr (Sum.inl l)) : ℂ)) =
          {(ω_mid : ℂ)} := by
        rw [show (Finset.univ : Finset (Fin 1)).val = {(0 : Fin 1)} from by decide,
          Multiset.map_singleton]
        rfl
      have h3 : Finset.univ.val.map (fun l : Fin m ↦ (d₀ (Sum.inr (Sum.inr l)) : ℂ)) =
          Finset.univ.val.map (fun k ↦ (ω k : ℂ)) :=
        multiset_map_univ_perm Fin.revPerm (fun k ↦ (ω k : ℂ))
      simp only [Multiset.map_map, Function.comp_def]
      rw [h2, h3, ← add_assoc]; rfl
    rw [hd_map]; simp only [two_nsmul, ← Multiset.singleton_add (ω_mid : ℂ) Λ_mid]; abel
  exact rado_centrosym_nonneg_of_swap eIdx swapFull heIdx_rev eCore M₀ X₀ d₀ C₀ B₀
    hM₀_nn hX₀_nn hC₀_nn hM₀_swap hX₀_swap hC₀_swap hXinj hcol hM₀_roots
    (by rw [hCX]; ext r s; simp [D₀]) (by rw [charpoly_roots_reindex, hBroots])
    (by rw [hpart, add_assoc])

end CentrosymmetricRadoPerturbation
