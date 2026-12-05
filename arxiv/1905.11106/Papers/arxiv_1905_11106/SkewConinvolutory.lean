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
public import Papers.arxiv_1905_11106.Basic

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Skew-Coninvolutory Matrices: Canonical SVD, Quaternionic Structure, and Consimilarity

Section 5 of Heike Faßbender and Martin Halwaß, *"On the singular
value decomposition of (skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106`),
proved in full under standard Lean axioms.

## Main declarations

- **Canonical block forms**: `skewConinvolEquiv`, `skewConinvolJ`, `skewConinvolSigma`,
  `skewConinvolTSigma`, `skewConinvolZFactor`, and `skewConinvolZ`, together with `_def` /
  `@[simp]` API lemmas, unitarity and skew-(con)involutivity of `J_n` and `-J_n * Σ`, and
  equation `J_n * Σ = Z_0 * J_n * Z_0⁻¹`.
- **Antiunitary quaternionic structure on `ker (A * Aᴴ - 1)`**: `skewConinvolV1`,
  `skewConinvolW1`, `skewConinvolK`, `IsSkewConinvolutory.skewConinvolK_skewConinvolK`,
  `IsSkewConinvolutory.inner_self_skewConinvolK`,
  `IsSkewConinvolutory.exists_orthonormalBasis_skewConinvolV1`, and
  `IsSkewConinvolutory.exists_orthonormalBasis_paired_one`.
- **Canonical SVD (Theorem 10)**: `exists_skewConinvolutory_canonical_svd` and
  `exists_even_and_canonical_svd_of_isSkewConinvolutory` (combining the odd-dimension obstruction
  with the canonical paired SVD `A = U * Σ * Vᴴ`, `U = -V̄ * J_n`, and `A = -V̄ * J_n * Σ * Vᴴ`).
- **Consimilarity canonical form (Corollary 11) & witness**:
  `skewConinvol_consimilar_neg_J`,
  `IsSkewConinvolutory.exists_unitarilyConsimilar_and_isConsimilar_neg_J`, and
  `exists_nonnormal_skewConinvolutory_witness_fin4`.

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106`), Section 5
  (lines 833–894):
  - Canonical block matrices and Eq. (5.1) (lines 852–886):
    `skewConinvolJ`, `skewConinvolSigma`, `skewConinvolTSigma`, `skewConinvolZFactor`,
    `skewConinvolZ`, `skewConinvolJ_mul_skewConinvolSigma`,
    `neg_skewConinvolJ_mul_sigma_isSkewConinvolutory`.
  - Theorem 10 (lines 846–865): `exists_skewConinvolutory_canonical_svd`.
  - Corollary 11 (lines 883–891): `skewConinvol_consimilar_neg_J`,
    `IsSkewConinvolutory.exists_unitarilyConsimilar_and_isConsimilar_neg_J`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_1905_11106
open Matrix
open scoped ComplexOrder InnerProductSpace
section PrivateHelpers
private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  mem_unitaryGroup_iff.mp U.property

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  mem_unitaryGroup_iff'.mp U.property

private lemma coe_unitary_inv {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)⁻¹ = (U : Matrix n n ℂ)ᴴ :=
  (Matrix.inv_eq_right_inv (unitary_mul_conj U)).trans (star_eq_conjTranspose _)

private lemma map_conj_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_conj_neg {m n : Type*} (A : Matrix m n ℂ) :
    (-A).map (starRingEnd ℂ) = -(A.map (starRingEnd ℂ)) := by
  ext i j; simp

private lemma map_conj_map_conj {m n : Type*} (A : Matrix m n ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
  ext i j; simp

private lemma conjTranspose_eq_map_conj_transpose {m n : Type*} (A : Matrix m n ℂ) :
    Aᴴ = (A.map (starRingEnd ℂ))ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma neg_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : -U ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_neg, neg_mul_neg]
  exact mem_unitaryGroup_iff.mp hU

private lemma map_conj_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    U.map (starRingEnd ℂ) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU ⊢
  have hT := congrArg Matrix.transpose hU
  rw [transpose_mul, transpose_one] at hT
  convert hT using 1
  ext i j; simp [Matrix.mul_apply, conjTranspose_apply, mul_comm]

private lemma mem_unitaryGroup_of_orthonormal_cols {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : Orthonormal ℂ fun j : Fin n ↦ WithLp.toLp 2 (U.col j)) :
    U ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  have hij : ⟪WithLp.toLp 2 (U.col i), WithLp.toLp 2 (U.col j)⟫_ℂ =
      if i = j then (1 : ℂ) else 0 := orthonormal_iff_ite.mp hU i j
  rw [PiLp.inner_apply] at hij
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, RCLike.inner_apply,
    RCLike.star_def, eq_comm, mul_comm] using hij

private lemma inner_toLp_star_star {m : ℕ} (x y : Fin m → ℂ) :
    ⟪WithLp.toLp 2 (star x), WithLp.toLp 2 (star y)⟫_ℂ =
      ⟪WithLp.toLp 2 y, WithLp.toLp 2 x⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [starRingEnd_self_apply, mul_comm]

private lemma inner_toLp_neg_star {m : ℕ} (x y : Fin m → ℂ) :
    ⟪WithLp.toLp 2 (-star x), WithLp.toLp 2 (-star y)⟫_ℂ =
      ⟪WithLp.toLp 2 y, WithLp.toLp 2 x⟫_ℂ := by
  have h1 : WithLp.toLp 2 (-star x) = -WithLp.toLp 2 (star x) := rfl
  have h2 : WithLp.toLp 2 (-star y) = -WithLp.toLp 2 (star y) := rfl
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, inner_toLp_star_star]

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

private lemma mul_conjTranspose_mulVec_of_triplet {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {u v : Fin m → ℂ} {σ : ℝ} (h : IsFullSingularTriplet A u v σ) :
    (A * Aᴴ) *ᵥ u = ((σ ^ 2 : ℝ) : ℂ) • u := by
  rw [← Matrix.mulVec_mulVec, h.2, Matrix.mulVec_smul, h.1.2.2.2, smul_smul,
    ← Complex.ofReal_mul, ← sq]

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

end PrivateHelpers

/-! ### 1. Canonical Skew-Coninvolutory Block Forms -/

section CanonicalBlockForms

/-- Index equivalence splitting `Fin (2 * n)` into two blocks of size `n`. -/
def skewConinvolEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Definitional expansion of `skewConinvolEquiv`. -/
theorem skewConinvolEquiv_def (n : ℕ) :
    skewConinvolEquiv n = finSumFinEquiv.trans (finCongr (two_mul n).symm) := by rfl

/-- Left-block index value under `skewConinvolEquiv`. -/
@[simp] theorem skewConinvolEquiv_inl_val (n : ℕ) (i : Fin n) :
    (skewConinvolEquiv n (Sum.inl i) : ℕ) = i := by
  simp [skewConinvolEquiv]

/-- Right-block index value under `skewConinvolEquiv`. -/
@[simp] theorem skewConinvolEquiv_inr_val (n : ℕ) (i : Fin n) :
    (skewConinvolEquiv n (Sum.inr i) : ℕ) = n + i := by
  simp [skewConinvolEquiv, Nat.add_comm]

/-- Left-block index formula for `skewConinvolEquiv`. -/
theorem skewConinvolEquiv_inl (n : ℕ) (i : Fin n) :
    skewConinvolEquiv n (Sum.inl i) = ⟨i, by omega⟩ :=
  Fin.ext (skewConinvolEquiv_inl_val n i)

/-- Right-block index formula for `skewConinvolEquiv`. -/
theorem skewConinvolEquiv_inr (n : ℕ) (i : Fin n) :
    skewConinvolEquiv n (Sum.inr i) = ⟨n + i, by omega⟩ :=
  Fin.ext (skewConinvolEquiv_inr_val n i)

/-- Inverse of `skewConinvolEquiv` on the left block. -/
@[simp] theorem skewConinvolEquiv_symm_inl (n : ℕ) (i : Fin n) :
    (skewConinvolEquiv n).symm ⟨i, by omega⟩ = Sum.inl i := by
  rw [← skewConinvolEquiv_inl n i, Equiv.symm_apply_apply]

/-- Inverse of `skewConinvolEquiv` on the right block. -/
@[simp] theorem skewConinvolEquiv_symm_inr (n : ℕ) (i : Fin n) :
    (skewConinvolEquiv n).symm ⟨n + i, by omega⟩ = Sum.inr i := by
  rw [← skewConinvolEquiv_inr n i, Equiv.symm_apply_apply]

/-- Standard `2n × 2n` skew-symmetric orthogonal matrix `J_n = [[0, I_n], [-I_n, 0]]`. -/
def skewConinvolJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.reindex (skewConinvolEquiv n) (skewConinvolEquiv n)
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 1 (-1) 0)

/-- Definitional expansion of `skewConinvolJ`. -/
theorem skewConinvolJ_def (n : ℕ) :
    skewConinvolJ n = Matrix.reindex (skewConinvolEquiv n) (skewConinvolEquiv n)
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 1 (-1) 0) := by rfl

/-- Transposition negates `skewConinvolJ`. -/
@[simp] theorem skewConinvolJ_transpose (n : ℕ) : (skewConinvolJ n)ᵀ = -skewConinvolJ n := by
  rw [skewConinvolJ_def, reindex_apply, transpose_submatrix, fromBlocks_transpose,
    transpose_zero, transpose_neg, transpose_one]
  ext i j
  simp only [submatrix_apply, Matrix.neg_apply]
  rcases (skewConinvolEquiv n).symm i with a | a <;>
    rcases (skewConinvolEquiv n).symm j with b | b <;>
    simp

/-- Entrywise complex conjugation preserves `skewConinvolJ`. -/
@[simp] theorem skewConinvolJ_map_conj (n : ℕ) :
    (skewConinvolJ n).map (starRingEnd ℂ) = skewConinvolJ n := by
  rw [skewConinvolJ_def]
  ext i j
  simp only [reindex_apply, map_apply, submatrix_apply]
  rcases (skewConinvolEquiv n).symm i with a | a <;>
    rcases (skewConinvolEquiv n).symm j with b | b <;>
    simp [fromBlocks]
  · by_cases h : a = b <;> simp [Matrix.one_apply, h]
  · by_cases h : a = b <;> simp [Matrix.one_apply, h]

/-- Conjugate transposition negates `skewConinvolJ`. -/
@[simp] theorem skewConinvolJ_conjTranspose (n : ℕ) : (skewConinvolJ n)ᴴ = -skewConinvolJ n := by
  rw [conjTranspose_eq_map_conj_transpose, skewConinvolJ_map_conj, skewConinvolJ_transpose]

/-- Squaring `skewConinvolJ` yields `-1`. -/
@[simp] theorem skewConinvolJ_mul_self (n : ℕ) : skewConinvolJ n * skewConinvolJ n = -1 := by
  rw [skewConinvolJ_def]
  ext i j
  have hij_iff : i = j ↔ (skewConinvolEquiv n).symm i = (skewConinvolEquiv n).symm j :=
    (skewConinvolEquiv n).symm.injective.eq_iff.symm
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply,
    hij_iff]
  rw [← (skewConinvolEquiv n).sum_comp, Fintype.sum_sum_type]
  rcases (skewConinvolEquiv n).symm i with a | a <;>
    rcases (skewConinvolEquiv n).symm j with b | b <;>
    simp [fromBlocks, Matrix.one_apply]

/-- `skewConinvolJ n` is unitary. -/
theorem skewConinvolJ_mem_unitaryGroup (n : ℕ) :
    skewConinvolJ n ∈ unitaryGroup (Fin (2 * n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, skewConinvolJ_conjTranspose, Matrix.mul_neg,
    skewConinvolJ_mul_self, neg_neg]

/-- `skewConinvolJ n` is skew-involutory. -/
theorem skewConinvolJ_isSkewInvolutory (n : ℕ) : IsSkewInvolutory (skewConinvolJ n) := by
  rw [isSkewInvolutory_iff, sq, skewConinvolJ_mul_self]

/-- `skewConinvolJ n` is skew-coninvolutory. -/
theorem skewConinvolJ_isSkewConinvolutory (n : ℕ) : IsSkewConinvolutory (skewConinvolJ n) := by
  rw [isSkewConinvolutory_iff, skewConinvolJ_map_conj, skewConinvolJ_mul_self]

/-- `-skewConinvolJ n` is skew-coninvolutory. -/
theorem neg_skewConinvolJ_isSkewConinvolutory (n : ℕ) :
    IsSkewConinvolutory (-skewConinvolJ n) :=
  (skewConinvolJ_isSkewConinvolutory n).neg

/-- Right-multiplication of any matrix `M` by `skewConinvolJ n` permutes and signs its columns. -/
theorem mul_skewConinvolJ_col {n : ℕ} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (j : Fin n) :
    (M * skewConinvolJ n).col (skewConinvolEquiv n (Sum.inl j)) =
      -(M.col (skewConinvolEquiv n (Sum.inr j))) ∧
    (M * skewConinvolJ n).col (skewConinvolEquiv n (Sum.inr j)) =
      M.col (skewConinvolEquiv n (Sum.inl j)) := by
  let e := skewConinvolEquiv n
  have hcol : ∀ r (p : Fin n ⊕ Fin n),
      (M * skewConinvolJ n) r (e p) =
        ∑ q : Fin n ⊕ Fin n, M r (e q) *
          (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 1 (-1) 0) q p := by
    intro r p
    rw [Matrix.mul_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [skewConinvolJ_def, reindex_apply, submatrix_apply, e]
  constructor
  · ext r
    rw [col_apply, hcol r (Sum.inl j), Fintype.sum_sum_type]
    simp [e, fromBlocks, Matrix.one_apply, Pi.neg_apply, col_apply]
  · ext r
    rw [col_apply, hcol r (Sum.inr j), Fintype.sum_sum_type]
    simp [e, fromBlocks, Matrix.one_apply, col_apply]

/-- Canonical diagonal singular-value matrix `Σ = diag(S, S⁻¹)`. -/
noncomputable def skewConinvolSigma {n : ℕ} (s : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  diagonal fun i ↦ Sum.elim (fun j ↦ (s j : ℂ)) (fun j ↦ ((s j)⁻¹ : ℂ))
    ((skewConinvolEquiv n).symm i)

/-- Definitional expansion of `skewConinvolSigma`. -/
theorem skewConinvolSigma_def {n : ℕ} (s : Fin n → ℝ) :
    skewConinvolSigma s = diagonal fun i ↦
      Sum.elim (fun j ↦ (s j : ℂ)) (fun j ↦ ((s j)⁻¹ : ℂ)) ((skewConinvolEquiv n).symm i) := by
  rfl

/-- Block-matrix form of `skewConinvolSigma`. -/
theorem skewConinvolSigma_eq_reindex_fromBlocks {n : ℕ} (s : Fin n → ℝ) :
    skewConinvolSigma s =
      Matrix.reindex (skewConinvolEquiv n) (skewConinvolEquiv n)
        (Matrix.fromBlocks (diagonal fun j ↦ (s j : ℂ)) 0 0
          (diagonal fun j ↦ ((s j)⁻¹ : ℂ))) := by
  rw [skewConinvolSigma_def]
  ext i j
  rw [reindex_apply, submatrix_apply, fromBlocks_diagonal]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, (skewConinvolEquiv n).symm.injective.ne hij]

/-- Elementary skew-coninvolutory canonical form `-J_n * Σ`. -/
noncomputable def skewConinvolTSigma {n : ℕ} (s : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  -(skewConinvolJ n * skewConinvolSigma s)

/-- Definitional expansion of `skewConinvolTSigma`. -/
theorem skewConinvolTSigma_def {n : ℕ} (s : Fin n → ℝ) :
    skewConinvolTSigma s = -(skewConinvolJ n * skewConinvolSigma s) := by rfl

/-- Block-matrix form of `skewConinvolTSigma`. -/
theorem skewConinvolTSigma_eq_reindex_fromBlocks {n : ℕ} (s : Fin n → ℝ) :
    skewConinvolTSigma s =
      Matrix.reindex (skewConinvolEquiv n) (skewConinvolEquiv n)
        (Matrix.fromBlocks 0 (-diagonal fun j ↦ ((s j)⁻¹ : ℂ))
          (diagonal fun j ↦ (s j : ℂ)) 0) := by
  rw [skewConinvolTSigma_def, skewConinvolJ_def, skewConinvolSigma_eq_reindex_fromBlocks]
  ext i j
  simp only [Matrix.neg_apply, reindex_apply, submatrix_apply, Matrix.mul_apply]
  rw [← (skewConinvolEquiv n).sum_comp, Fintype.sum_sum_type]
  rcases (skewConinvolEquiv n).symm i with a | a <;>
    rcases (skewConinvolEquiv n).symm j with b | b <;>
    simp [fromBlocks, diagonal_apply, Matrix.one_apply]
  · by_cases hab : a = b <;> simp [hab]
  · by_cases hab : a = b <;> simp [hab]

/-- Diagonal square-root consimilarity factor `diag(S⁻¹/², S¹/²)`. -/
noncomputable def skewConinvolZFactor {n : ℕ} (s : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  diagonal fun i ↦ Sum.elim (fun j ↦ ((Real.sqrt (s j))⁻¹ : ℂ)) (fun j ↦ (Real.sqrt (s j) : ℂ))
    ((skewConinvolEquiv n).symm i)

/-- Definitional expansion of `skewConinvolZFactor`. -/
theorem skewConinvolZFactor_def {n : ℕ} (s : Fin n → ℝ) :
    skewConinvolZFactor s = diagonal fun i ↦
      Sum.elim (fun j ↦ ((Real.sqrt (s j))⁻¹ : ℂ)) (fun j ↦ (Real.sqrt (s j) : ℂ))
        ((skewConinvolEquiv n).symm i) := by rfl

/-- Block-matrix form of `skewConinvolZFactor`. -/
theorem skewConinvolZFactor_eq_reindex_fromBlocks {n : ℕ} (s : Fin n → ℝ) :
    skewConinvolZFactor s =
      Matrix.reindex (skewConinvolEquiv n) (skewConinvolEquiv n)
        (Matrix.fromBlocks (diagonal fun j ↦ ((Real.sqrt (s j))⁻¹ : ℂ)) 0 0
          (diagonal fun j ↦ (Real.sqrt (s j) : ℂ))) := by
  rw [skewConinvolZFactor_def]
  ext i j
  rw [reindex_apply, submatrix_apply, fromBlocks_diagonal]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, (skewConinvolEquiv n).symm.injective.ne hij]

/-- `skewConinvolZFactor` has real entries and is fixed by entrywise conjugation. -/
@[simp] theorem skewConinvolZFactor_map_conj {n : ℕ} (s : Fin n → ℝ) :
    (skewConinvolZFactor s).map (starRingEnd ℂ) = skewConinvolZFactor s := by
  rw [skewConinvolZFactor_def]
  ext i j
  simp only [map_apply, diagonal_apply]
  split_ifs with hij
  · subst hij
    rcases (skewConinvolEquiv n).symm i with a | a <;> simp
  · simp

/-- Full consimilarity transformation `Z = V * diag(S⁻¹/², S¹/²)`. -/
noncomputable def skewConinvolZ {n : ℕ} (V : unitaryGroup (Fin (2 * n)) ℂ) (s : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) * skewConinvolZFactor s

/-- Definitional expansion of `skewConinvolZ`. -/
theorem skewConinvolZ_def {n : ℕ} (V : unitaryGroup (Fin (2 * n)) ℂ) (s : Fin n → ℝ) :
    skewConinvolZ V s =
      (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) * skewConinvolZFactor s := by rfl

/-- `skewConinvolZFactor s` is invertible whenever all `s j > 0`. -/
theorem isUnit_skewConinvolZFactor {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, 0 < s j) :
    IsUnit (skewConinvolZFactor s) := by
  rw [skewConinvolZFactor_def, TauCeti.isUnit_diagonal_iff, Pi.isUnit_iff]
  intro i
  rw [isUnit_iff_ne_zero]
  rcases (skewConinvolEquiv n).symm i with j | j <;>
    simp [(Real.sqrt_pos.mpr (hs j)).ne']

/-- `skewConinvolZ V s` is invertible whenever all `s j > 0`. -/
theorem isUnit_skewConinvolZ {n : ℕ} (V : unitaryGroup (Fin (2 * n)) ℂ) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) : IsUnit (skewConinvolZ V s) :=
  (Unitary.isUnit_coe (U := V)).mul (isUnit_skewConinvolZFactor hs)

/-- Factorization `J_n * Σ = diag(S⁻¹/², S¹/²) * J_n * diag(S⁻¹/², S¹/²)⁻¹`. -/
theorem skewConinvolJ_mul_skewConinvolSigma {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, 0 < s j) :
    skewConinvolJ n * skewConinvolSigma s =
      skewConinvolZFactor s * skewConinvolJ n * (skewConinvolZFactor s)⁻¹ := by
  let Zinv : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    diagonal fun i ↦ Sum.elim (fun j ↦ (Real.sqrt (s j) : ℂ)) (fun j ↦ ((Real.sqrt (s j))⁻¹ : ℂ))
      ((skewConinvolEquiv n).symm i)
  have hZinv : (skewConinvolZFactor s)⁻¹ = Zinv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [skewConinvolZFactor_def]
    dsimp only [Zinv]
    rw [diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rcases (skewConinvolEquiv n).symm i with a | a <;>
        simp only [↓reduceIte, Sum.elim_inl, Sum.elim_inr]
      · norm_cast; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hs a)).ne'
      · norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hs a)).ne'
    · simp [hij]
  rw [hZinv, skewConinvolJ_def, skewConinvolSigma_def, skewConinvolZFactor_def]
  dsimp only [Zinv]
  ext i j
  simp only [diagonal_mul, mul_diagonal, reindex_apply, submatrix_apply]
  rcases (skewConinvolEquiv n).symm i with a | a <;>
    rcases (skewConinvolEquiv n).symm j with b | b <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul,
      neg_mul, mul_neg, neg_inj]
  · by_cases hab : a = b
    · subst hab; simp only [one_apply_eq, one_mul, mul_one]; norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (hs a).le]
    · simp [hab]
  · by_cases hab : a = b
    · subst hab; simp only [one_apply_eq, one_mul, mul_one]; norm_cast
      exact (Real.mul_self_sqrt (hs a).le).symm
    · simp [hab]

/-- For nonzero `s`, `-J_n * Σ` is skew-coninvolutory. -/
theorem neg_skewConinvolJ_mul_sigma_isSkewConinvolutory {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ j, s j ≠ 0) :
    IsSkewConinvolutory (-(skewConinvolJ n * skewConinvolSigma s)) := by
  have hreal : (skewConinvolSigma s).map (starRingEnd ℂ) = skewConinvolSigma s := by
    rw [skewConinvolSigma_def]; ext i j
    simp only [map_apply, diagonal_apply]
    split_ifs with hij
    · subst hij; rcases (skewConinvolEquiv n).symm i with a | a <;> simp
    · simp
  have hJS : skewConinvolJ n * skewConinvolSigma s = -skewConinvolTSigma s :=
    (neg_neg _).symm
  rw [isSkewConinvolutory_iff, map_conj_neg, neg_mul_neg, map_conj_mul, skewConinvolJ_map_conj,
    hreal, hJS, neg_mul_neg, skewConinvolTSigma_eq_reindex_fromBlocks]
  ext i j
  have hij_iff : i = j ↔ (skewConinvolEquiv n).symm i = (skewConinvolEquiv n).symm j :=
    (skewConinvolEquiv n).symm.injective.eq_iff.symm
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply, Matrix.neg_apply, Matrix.one_apply,
    hij_iff]
  rw [← (skewConinvolEquiv n).sum_comp, Fintype.sum_sum_type]
  rcases (skewConinvolEquiv n).symm i with a | a <;>
    rcases (skewConinvolEquiv n).symm j with b | b <;>
    simp [fromBlocks, diagonal_apply]
  · by_cases hab : a = b
    · subst hab; simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hs a))]
    · simp [hab]
  · by_cases hab : a = b
    · subst hab; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hs a))]
    · simp [hab]

/-- For nonzero `s`, `skewConinvolTSigma s` is skew-coninvolutory. -/
theorem skewConinvolTSigma_isSkewConinvolutory {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, s j ≠ 0) :
    IsSkewConinvolutory (skewConinvolTSigma s) :=
  neg_skewConinvolJ_mul_sigma_isSkewConinvolutory hs

end CanonicalBlockForms

/-! ### 2. Antiunitary Quaternionic Structure on `ker (A * Aᴴ - 1)` -/

section QuaternionicEigenspace

/-- The `1`-eigenspace `ker (A * Aᴴ - 1)` of `A * Aᴴ`. -/
noncomputable def skewConinvolV1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
  LinearMap.ker (toEuclideanLin (A * Aᴴ - 1))

/-- Definitional expansion of `skewConinvolV1`. -/
theorem skewConinvolV1_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    skewConinvolV1 A = LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) := by rfl

/-- Membership characterization of `skewConinvolV1`. -/
@[simp] theorem mem_skewConinvolV1_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {u : EuclideanSpace ℂ (Fin m)} :
    u ∈ skewConinvolV1 A ↔ (A * Aᴴ) *ᵥ u.ofLp = u.ofLp := by
  rw [skewConinvolV1_def, LinearMap.mem_ker, WithLp.ext_iff]
  change (WithLp.toLp 2 ((A * Aᴴ - 1) *ᵥ u.ofLp)).ofLp = (0 : EuclideanSpace ℂ (Fin m)).ofLp ↔ _
  simp [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- `skewConinvolV1 A` equals the `1`-eigenspace of `toEuclideanLin (A * Aᴴ)`. -/
theorem skewConinvolV1_eq_eigenspace {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    skewConinvolV1 A = Module.End.eigenspace (toEuclideanLin (A * Aᴴ)) 1 := by
  ext u
  rw [mem_skewConinvolV1_iff, Module.End.mem_eigenspace_iff, one_smul]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- The `1`-eigenspace `ker (Aᴴ * A - 1)` of `Aᴴ * A`. -/
noncomputable def skewConinvolW1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
  LinearMap.ker (toEuclideanLin (Aᴴ * A - 1))

/-- Definitional expansion of `skewConinvolW1`. -/
theorem skewConinvolW1_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    skewConinvolW1 A = LinearMap.ker (toEuclideanLin (Aᴴ * A - 1)) := by rfl

/-- Membership characterization of `skewConinvolW1`. -/
@[simp] theorem mem_skewConinvolW1_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {v : EuclideanSpace ℂ (Fin m)} :
    v ∈ skewConinvolW1 A ↔ (Aᴴ * A) *ᵥ v.ofLp = v.ofLp := by
  rw [skewConinvolW1_def, LinearMap.mem_ker, WithLp.ext_iff]
  change (WithLp.toLp 2 ((Aᴴ * A - 1) *ᵥ v.ofLp)).ofLp = (0 : EuclideanSpace ℂ (Fin m)).ofLp ↔ _
  simp [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Conjugate-linear operator `K u := -(star (Aᴴ *ᵥ u))` inducing the quaternionic structure on
`skewConinvolV1 A`. -/
def skewConinvolK {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    EuclideanSpace ℂ (Fin m) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun u := WithLp.toLp 2 (-(star (Aᴴ *ᵥ u.ofLp)))
  map_add' _ _ := WithLp.ofLp_injective 2 <| by
    simp [Matrix.mulVec_add, star_add, add_comm]
  map_smul' _ _ := WithLp.ofLp_injective 2 <| by
    ext i; simp [Matrix.mulVec_smul, star_smul]

/-- Definitional expansion of `skewConinvolK`. -/
theorem skewConinvolK_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    skewConinvolK A =
      { toFun := fun u ↦ WithLp.toLp 2 (-(star (Aᴴ *ᵥ u.ofLp)))
        map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
          simp [Matrix.mulVec_add, star_add, add_comm]
        map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by
          ext i; simp [Matrix.mulVec_smul, star_smul] } := by rfl

/-- Evaluation of `skewConinvolK`. -/
@[simp] theorem skewConinvolK_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (u : EuclideanSpace ℂ (Fin m)) :
    skewConinvolK A u = WithLp.toLp 2 (-(star (Aᴴ *ᵥ u.ofLp))) := by rfl

private lemma IsSkewConinvolutory.conjTranspose_mul_transpose {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsSkewConinvolutory A) :
    Aᴴ * Aᵀ = -1 := by
  have hT : (A * A.map (starRingEnd ℂ))ᵀ = (-1 : Matrix (Fin m) (Fin m) ℂ)ᵀ :=
    congrArg Matrix.transpose (isSkewConinvolutory_iff.mp hA)
  rwa [transpose_mul, ← conjTranspose_eq_map_conj_transpose, transpose_neg, transpose_one] at hT

/-- For skew-coninvolutory `A`, `Aᴴ *ᵥ (K u) = star u`. -/
theorem IsSkewConinvolutory.conjTranspose_mulVec_skewConinvolK {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsSkewConinvolutory A)
    (u : EuclideanSpace ℂ (Fin m)) :
    Aᴴ *ᵥ (skewConinvolK A u).ofLp = star u.ofLp := by
  have hstar : star (Aᴴ *ᵥ u.ofLp) = Aᵀ *ᵥ star u.ofLp := by
    ext i; simp [mulVec, dotProduct, conjTranspose_apply, star_sum]
  rw [skewConinvolK_apply, WithLp.ofLp_toLp, Matrix.mulVec_neg, hstar, Matrix.mulVec_mulVec,
    hA.conjTranspose_mul_transpose, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]

/-- For skew-coninvolutory `A` and `u ∈ ker(A * Aᴴ - 1)`, `A *ᵥ (star u) = K u`. -/
theorem IsSkewConinvolutory.mulVec_star_of_mem_skewConinvolV1 {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsSkewConinvolutory A)
    {u : EuclideanSpace ℂ (Fin m)} (hu : u ∈ skewConinvolV1 A) :
    A *ᵥ star u.ofLp = (skewConinvolK A u).ofLp := by
  have hconj : (A.map (starRingEnd ℂ)) *ᵥ star (Aᴴ *ᵥ u.ofLp) = star u.ofLp := by
    have h1 : star ((A * Aᴴ) *ᵥ u.ofLp) = star u.ofLp :=
      congrArg star (mem_skewConinvolV1_iff.mp hu)
    rw [← Matrix.mulVec_mulVec (M := A) (N := Aᴴ)] at h1
    have h2 : star (A *ᵥ (Aᴴ *ᵥ u.ofLp)) =
        (A.map (starRingEnd ℂ)) *ᵥ star (Aᴴ *ᵥ u.ofLp) := by
      ext i; simp only [Pi.star_apply, mulVec, dotProduct, map_apply, star_sum, star_mul']; rfl
    rwa [h2] at h1
  calc A *ᵥ star u.ofLp = A *ᵥ ((A.map (starRingEnd ℂ)) *ᵥ star (Aᴴ *ᵥ u.ofLp)) := by
        rw [hconj]
    _ = (-1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ star (Aᴴ *ᵥ u.ofLp) := by
        rw [Matrix.mulVec_mulVec, isSkewConinvolutory_iff.mp hA]
    _ = (skewConinvolK A u).ofLp := by
        rw [Matrix.neg_mulVec, Matrix.one_mulVec, skewConinvolK_apply, WithLp.ofLp_toLp]

/-- `skewConinvolK A` preserves `skewConinvolV1 A`. -/
theorem IsSkewConinvolutory.skewConinvolK_mem_skewConinvolV1 {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsSkewConinvolutory A)
    {u : EuclideanSpace ℂ (Fin m)} (hu : u ∈ skewConinvolV1 A) :
    skewConinvolK A u ∈ skewConinvolV1 A := by
  rw [mem_skewConinvolV1_iff, ← Matrix.mulVec_mulVec, hA.conjTranspose_mulVec_skewConinvolK u,
    hA.mulVec_star_of_mem_skewConinvolV1 hu]

/-- Applying `skewConinvolK A` twice negates every vector: `K (K u) = -u`. -/
theorem IsSkewConinvolutory.skewConinvolK_skewConinvolK {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsSkewConinvolutory A)
    (u : EuclideanSpace ℂ (Fin m)) :
    skewConinvolK A (skewConinvolK A u) = -u := by
  apply WithLp.ofLp_injective 2
  rw [skewConinvolK_apply, WithLp.ofLp_toLp, hA.conjTranspose_mulVec_skewConinvolK u, star_star]
  rfl

/-- `skewConinvolK A` reverses inner products whenever the right argument lies in
`skewConinvolV1 A`. -/
theorem inner_skewConinvolK_skewConinvolK {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (u : EuclideanSpace ℂ (Fin m)) {w : EuclideanSpace ℂ (Fin m)} (hw : w ∈ skewConinvolV1 A) :
    ⟪skewConinvolK A u, skewConinvolK A w⟫_ℂ = ⟪w, u⟫_ℂ := by
  rw [skewConinvolK_apply, skewConinvolK_apply, inner_toLp_neg_star]
  have hw1 : toEuclideanLin (A * Aᴴ) w = w :=
    WithLp.ofLp_injective 2 (mem_skewConinvolV1_iff.mp hw)
  have hL : WithLp.toLp 2 (Aᴴ *ᵥ w.ofLp) = toEuclideanLin Aᴴ w := rfl
  have hR : WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp) = toEuclideanLin Aᴴ u := rfl
  have hadj : toEuclideanLin Aᴴ u = LinearMap.adjoint (toEuclideanLin A) u := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hL, hR, hadj, LinearMap.adjoint_inner_right]
  have hcomp : (toEuclideanLin A) (toEuclideanLin Aᴴ w) = toEuclideanLin (A * Aᴴ) w := by
    simp [toEuclideanLin, toLpLin_mul_same]
  rw [hcomp, hw1]

/-- `skewConinvolK A` is isometric on `skewConinvolV1 A`. -/
theorem norm_skewConinvolK {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {u : EuclideanSpace ℂ (Fin m)} (hu : u ∈ skewConinvolV1 A) :
    ‖skewConinvolK A u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hre := congrArg Complex.re (inner_skewConinvolK_skewConinvolK u hu)
  simpa [inner_self_eq_norm_sq, ← Complex.ofReal_pow] using hre

/-- Every vector in `skewConinvolV1 A` is orthogonal to its `skewConinvolK A`-image. -/
theorem IsSkewConinvolutory.inner_self_skewConinvolK {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsSkewConinvolutory A) {u : EuclideanSpace ℂ (Fin m)} (hu : u ∈ skewConinvolV1 A) :
    ⟪u, skewConinvolK A u⟫_ℂ = 0 := by
  have h := inner_skewConinvolK_skewConinvolK u (hA.skewConinvolK_mem_skewConinvolV1 hu)
  rw [hA.skewConinvolK_skewConinvolK u, inner_neg_right] at h
  have hzero : ⟪skewConinvolK A u, u⟫_ℂ = 0 := by
    have h2 : (2 : ℂ) * ⟪skewConinvolK A u, u⟫_ℂ = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact inner_eq_zero_symm.mp hzero

private lemma exists_quaternionic_orthonormal_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : E →ₗ⋆[ℂ] E) :
    ∀ (d : ℕ) (W : Submodule ℂ E) [FiniteDimensional ℂ W],
      (∀ x ∈ W, K x ∈ W) → (∀ x ∈ W, K (K x) = -x) →
      (∀ x ∈ W, ∀ y ∈ W, ⟪K x, K y⟫_ℂ = ⟪y, x⟫_ℂ) →
      Module.finrank ℂ W = d →
      ∃ (r : ℕ) (u : Fin r → E), d = 2 * r ∧ (∀ i, u i ∈ W) ∧
        Orthonormal ℂ (Sum.elim u (fun i ↦ K (u i))) ∧
        Submodule.span ℂ (Set.range (Sum.elim u (fun i ↦ K (u i)))) = W := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W _ hinv hKK hinner hdim
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨0, Fin.elim0, rfl, fun i ↦ Fin.elim0 i,
        orthonormal_iff_ite.mpr fun a ↦ a.elim Fin.elim0 Fin.elim0, ?_⟩
      rw [Set.range_eq_empty _, Submodule.span_empty, (Submodule.finrank_eq_zero.mp hdim).symm]
    · have hne_bot : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
      obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      let u₀ : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hu₀W : u₀ ∈ W := W.smul_mem _ hxW
      have hu₀_norm : ‖u₀‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      let k₀ : E := K u₀
      have hk₀W : k₀ ∈ W := hinv u₀ hu₀W
      have hk₀_norm : ‖k₀‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        have hre := congrArg Complex.re (hinner u₀ hu₀W u₀ hu₀W)
        simpa [k₀, inner_self_eq_norm_sq, ← Complex.ofReal_pow, hu₀_norm] using hre
      have hu₀k₀ : ⟪u₀, k₀⟫_ℂ = 0 := by
        have h := hinner u₀ hu₀W k₀ hk₀W
        rw [hKK u₀ hu₀W, inner_neg_right] at h
        have hz : ⟪k₀, u₀⟫_ℂ = 0 := by
          have h2 : (2 : ℂ) * ⟪k₀, u₀⟫_ℂ = 0 := by linear_combination -h
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        exact inner_eq_zero_symm.mp hz
      let f₂ : Fin 2 → E := ![u₀, k₀]
      have hf₂_ortho : Orthonormal ℂ f₂ := by
        rw [orthonormal_iff_ite]; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [f₂, inner_self_eq_norm_sq_to_K, hu₀_norm, hk₀_norm, hu₀k₀,
            inner_eq_zero_symm.mp hu₀k₀]
      let P : Submodule ℂ E := Submodule.span ℂ (Set.range f₂)
      have hPW : P ≤ W := Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
      have : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le hPW
      have hu₀P : u₀ ∈ P := Submodule.subset_span ⟨0, rfl⟩
      have hk₀P : k₀ ∈ P := Submodule.subset_span ⟨1, rfl⟩
      have hP_finrank : Module.finrank ℂ P = 2 := by
        rw [finrank_span_eq_card hf₂_ortho.linearIndependent, Fintype.card_fin]
      let W' : Submodule ℂ E :=
        { carrier := {w ∈ W | ∀ z ∈ P, ⟪z, w⟫_ℂ = 0}
          add_mem' := fun {a b} ha hb ↦ ⟨W.add_mem ha.1 hb.1, fun z hz ↦ by
            rw [inner_add_right, ha.2 z hz, hb.2 z hz, add_zero]⟩
          zero_mem' := ⟨W.zero_mem, fun _ _ ↦ inner_zero_right _⟩
          smul_mem' := fun c {a} ha ↦ ⟨W.smul_mem c ha.1, fun z hz ↦ by
            rw [inner_smul_right, ha.2 z hz, mul_zero]⟩ }
      have hW'_le : W' ≤ W := fun _ hw ↦ hw.1
      have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_of_le hW'_le
      have hW'_inv : ∀ w ∈ W', K w ∈ W' := by
        intro w ⟨hwW, hwP⟩
        refine ⟨hinv w hwW, fun z hzP ↦ ?_⟩
        have hKu₀ : ⟪u₀, K w⟫_ℂ = 0 := by
          have h1 := hinner k₀ hk₀W w hwW
          rw [show K k₀ = -u₀ from hKK u₀ hu₀W, inner_neg_left,
            inner_eq_zero_symm.mp (hwP k₀ hk₀P), neg_eq_zero] at h1
          exact h1
        have hKk₀ : ⟪k₀, K w⟫_ℂ = 0 := by
          rw [hinner u₀ hu₀W w hwW, inner_eq_zero_symm.mp (hwP u₀ hu₀P)]
        have hz_mem : z ∈ Submodule.span ℂ ({u₀, k₀} : Set E) := by
          have hrange : Set.range f₂ = {u₀, k₀} := by ext y; simp [f₂, or_comm]
          rwa [← hrange]
        refine Submodule.span_induction (p := fun z _ ↦ ⟪z, K w⟫_ℂ = 0) ?_
          (inner_zero_left _) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz_mem
        rintro z (rfl | rfl); exacts [hKu₀, hKk₀]
      have hsup : W' ⊔ P = W := by
        apply le_antisymm (sup_le hW'_le hPW)
        intro w hwW
        let p : E := ⟪u₀, w⟫_ℂ • u₀ + ⟪k₀, w⟫_ℂ • k₀
        have hpP : p ∈ P := P.add_mem (P.smul_mem _ hu₀P) (P.smul_mem _ hk₀P)
        have hqu₀ : ⟪u₀, w - p⟫_ℂ = 0 := by
          simp [p, inner_sub_right, inner_add_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hu₀_norm, hu₀k₀]
        have hqk₀ : ⟪k₀, w - p⟫_ℂ = 0 := by
          simp [p, inner_sub_right, inner_add_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hk₀_norm, inner_eq_zero_symm.mp hu₀k₀]
        have hqP : ∀ z ∈ P, ⟪z, w - p⟫_ℂ = 0 := fun z hzP ↦ by
          have hz_mem : z ∈ Submodule.span ℂ ({u₀, k₀} : Set E) := by
            have hrange : Set.range f₂ = {u₀, k₀} := by ext y; simp [f₂, or_comm]
            rwa [← hrange]
          refine Submodule.span_induction (p := fun z _ ↦ ⟪z, w - p⟫_ℂ = 0)
            ?_ (inner_zero_left _) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
            (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz_mem
          rintro z (rfl | rfl); exacts [hqu₀, hqk₀]
        have hqW' : w - p ∈ W' := ⟨W.sub_mem hwW (hPW hpP), hqP⟩
        rw [show w = (w - p) + p from by abel]
        exact Submodule.add_mem_sup hqW' hpP
      have hinf : W' ⊓ P = ⊥ := by
        rw [eq_bot_iff]; intro z ⟨⟨_, hzP_orth⟩, hzP⟩
        exact inner_self_eq_zero.mp (hzP_orth z hzP)
      have hdimW' : Module.finrank ℂ W' = d - 2 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq W' P
        rw [hsup, hinf, finrank_bot, add_zero, hdim, hP_finrank] at hadd; omega
      have h2le : 2 ≤ d := by
        have := Submodule.finrank_mono hPW; rw [hP_finrank, hdim] at this; exact this
      obtain ⟨r', u', hr', hu'W', hu'_ortho, hu'_span⟩ :=
        ih (d - 2) (by omega) W' hW'_inv
          (fun x hx ↦ hKK x (hW'_le hx))
          (fun x hx y hy ↦ hinner x (hW'_le hx) y (hW'_le hy))
          hdimW'
      refine ⟨r' + 1, Fin.cons u₀ u', by omega, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hu₀W (fun j ↦ hW'_le (hu'W' j)) i
      · rw [orthonormal_iff_ite]
        have hu'_orth_P : ∀ x ∈ W', ∀ z ∈ P, ⟪z, x⟫_ℂ = 0 := fun x hx z hz ↦ hx.2 z hz
        intro a b
        rcases a with i | i <;> rcases b with j | j
        · refine Fin.cases (Fin.cases ?_ ?_ j) (fun i' ↦ Fin.cases ?_ ?_ j) i
          · simp [inner_self_eq_norm_sq_to_K, hu₀_norm]
          · intro j'; simp [hu'_orth_P _ (hu'W' j') u₀ hu₀P, Ne.symm (Fin.succ_ne_zero j')]
          · simp [inner_eq_zero_symm.mp (hu'_orth_P _ (hu'W' i') u₀ hu₀P), Fin.succ_ne_zero]
          · intro j'
            simpa [Fin.succ_inj] using orthonormal_iff_ite.mp hu'_ortho (Sum.inl i') (Sum.inl j')
        · refine Fin.cases (Fin.cases ?_ ?_ j) (fun i' ↦ Fin.cases ?_ ?_ j) i
          · simp [k₀, hu₀k₀]
          · intro j'; simp [hu'_orth_P _ (hW'_inv _ (hu'W' j')) u₀ hu₀P]
          · simp [k₀, inner_eq_zero_symm.mp (hu'_orth_P _ (hu'W' i') k₀ hk₀P)]
          · intro j'
            simpa using orthonormal_iff_ite.mp hu'_ortho (Sum.inl i') (Sum.inr j')
        · refine Fin.cases (Fin.cases ?_ ?_ j) (fun i' ↦ Fin.cases ?_ ?_ j) i
          · simp [k₀, inner_eq_zero_symm.mp hu₀k₀]
          · intro j'; simp [k₀, hu'_orth_P _ (hu'W' j') k₀ hk₀P]
          · simp [inner_eq_zero_symm.mp (hu'_orth_P _ (hW'_inv _ (hu'W' i')) u₀ hu₀P)]
          · intro j'
            simpa using orthonormal_iff_ite.mp hu'_ortho (Sum.inr i') (Sum.inl j')
        · refine Fin.cases (Fin.cases ?_ ?_ j) (fun i' ↦ Fin.cases ?_ ?_ j) i
          · simp [k₀, inner_self_eq_norm_sq_to_K, hk₀_norm]
          · intro j'
            simp [k₀, hu'_orth_P _ (hW'_inv _ (hu'W' j')) k₀ hk₀P, Ne.symm (Fin.succ_ne_zero j')]
          · simp [k₀, inner_eq_zero_symm.mp (hu'_orth_P _ (hW'_inv _ (hu'W' i')) k₀ hk₀P),
              Fin.succ_ne_zero]
          · intro j'
            simpa [Fin.succ_inj] using orthonormal_iff_ite.mp hu'_ortho (Sum.inr i') (Sum.inr j')
      · let uCons : Fin (r' + 1) → E := Fin.cons u₀ u'
        have hrange :
            Set.range (Sum.elim uCons fun i ↦ K (uCons i)) =
              Set.range f₂ ∪ Set.range (Sum.elim u' fun i ↦ K (u' i)) := by
          ext y; simp only [Set.mem_range, Set.mem_union]
          constructor
          · rintro ⟨(i | i), rfl⟩
            · refine Fin.cases (Or.inl ⟨0, rfl⟩) (fun j ↦ Or.inr ⟨Sum.inl j, rfl⟩) i
            · refine Fin.cases (Or.inl ⟨1, rfl⟩) (fun j ↦ Or.inr ⟨Sum.inr j, rfl⟩) i
          · rintro (⟨i, rfl⟩ | ⟨(j | j), rfl⟩)
            · fin_cases i
              · exact ⟨Sum.inl 0, rfl⟩
              · exact ⟨Sum.inr 0, rfl⟩
            · exact ⟨Sum.inl j.succ, rfl⟩
            · exact ⟨Sum.inr j.succ, rfl⟩
        rw [hrange, Submodule.span_union, hu'_span, sup_comm, hsup]

private noncomputable def orthonormalBasisOfSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Submodule ℂ E}
    (v : ι → E) (hvW : ∀ i, v i ∈ W) (hv_ortho : Orthonormal ℂ v)
    (hv_span : Submodule.span ℂ (Set.range v) = W) : OrthonormalBasis ι ℂ W :=
  let vW : ι → W := fun i ↦ ⟨v i, hvW i⟩
  have hvW_ortho : Orthonormal ℂ vW := by
    rw [orthonormal_iff_ite] at hv_ortho ⊢; intro i j; simpa [vW] using hv_ortho i j
  have hvW_span : ⊤ ≤ Submodule.span ℂ (Set.range vW) := by
    intro ⟨x, hxW⟩ _; rw [← hv_span] at hxW
    refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hv_span ▸ hy⟩ : W) ∈
      Submodule.span ℂ (Set.range vW)) ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ iha ihb ↦ by simpa using Submodule.add_mem _ iha ihb)
      (fun c _ _ iha ↦ by simpa using Submodule.smul_mem _ c iha) hxW
    rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
  OrthonormalBasis.mk hvW_ortho hvW_span

private lemma orthonormalBasisOfSpan_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Submodule ℂ E}
    (v : ι → E) (hvW : ∀ i, v i ∈ W) (hv_ortho : Orthonormal ℂ v)
    (hv_span : Submodule.span ℂ (Set.range v) = W) (i : ι) :
    (orthonormalBasisOfSpan v hvW hv_ortho hv_span i : E) = v i := by
  dsimp only [orthonormalBasisOfSpan]
  rw [OrthonormalBasis.coe_mk]

/-- Every `1`-eigenspace `skewConinvolV1 A` of a skew-coninvolutory matrix `A` has even dimension
`2 * r` and admits an orthonormal basis `(u₀, …, u_{r-1}, K u₀, …, K u_{r-1})`. -/
theorem IsSkewConinvolutory.exists_orthonormalBasis_skewConinvolV1 {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsSkewConinvolutory A) :
    ∃ (r : ℕ) (b : OrthonormalBasis (Fin r ⊕ Fin r) ℂ (skewConinvolV1 A)),
      Module.finrank ℂ (skewConinvolV1 A) = 2 * r ∧
      ∀ j : Fin r,
        (b (Sum.inr j) : EuclideanSpace ℂ (Fin m)) =
          skewConinvolK A (b (Sum.inl j) : EuclideanSpace ℂ (Fin m)) := by
  obtain ⟨r, u, hdim, huW, hu_ortho, hu_span⟩ :=
    exists_quaternionic_orthonormal_span (skewConinvolK A) (Module.finrank ℂ (skewConinvolV1 A))
      (skewConinvolV1 A) (fun _ hx ↦ hA.skewConinvolK_mem_skewConinvolV1 hx)
      (fun x _ ↦ hA.skewConinvolK_skewConinvolK x)
      (fun x _ _ hy ↦ inner_skewConinvolK_skewConinvolK x hy) rfl
  let v := Sum.elim u (fun j ↦ skewConinvolK A (u j))
  have hvW : ∀ p, v p ∈ skewConinvolV1 A := fun p ↦ p.rec huW fun j ↦
    hA.skewConinvolK_mem_skewConinvolV1 (huW j)
  refine ⟨r, orthonormalBasisOfSpan v hvW hu_ortho hu_span, hdim, fun j ↦ ?_⟩
  rw [orthonormalBasisOfSpan_apply, orthonormalBasisOfSpan_apply]; rfl

/-- Mapping `skewConinvolV1 A` via `Aᴴ *ᵥ ·` yields paired orthonormal bases
`(u_j, K u_j)` of `skewConinvolV1 A` and `(v_j, star u_j)` of `skewConinvolW1 A` with full
singular triplets `(u_j, v_j, 1)` and `(K u_j, star u_j, 1) = (-star v_j, star u_j, 1)`. -/
theorem IsSkewConinvolutory.exists_orthonormalBasis_paired_one {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsSkewConinvolutory A) :
    ∃ (r : ℕ) (b₁ : OrthonormalBasis (Fin r ⊕ Fin r) ℂ (skewConinvolV1 A))
      (b₂ : OrthonormalBasis (Fin r ⊕ Fin r) ℂ (skewConinvolW1 A)),
      Module.finrank ℂ (skewConinvolV1 A) = 2 * r ∧
      (∀ j : Fin r,
        (b₂ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp =
          Aᴴ *ᵥ (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp ∧
        (b₁ (Sum.inr j) : EuclideanSpace ℂ (Fin m)) =
          skewConinvolK A (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)) ∧
        (b₂ (Sum.inr j) : EuclideanSpace ℂ (Fin m)) =
          WithLp.toLp 2 (star (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp) ∧
        (skewConinvolK A (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m))).ofLp =
          -star (b₂ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp ∧
        IsFullSingularTriplet A
          (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp
          (b₂ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp 1 ∧
        IsFullSingularTriplet A
          (-star (b₂ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp)
          (star (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp) 1) := by
  obtain ⟨r, b₁, hdim, hb₁⟩ := hA.exists_orthonormalBasis_skewConinvolV1
  have hW_mem : ∀ x ∈ skewConinvolV1 A, toEuclideanLin Aᴴ x ∈ skewConinvolW1 A := by
    intro x hx; rw [mem_skewConinvolW1_iff]
    calc (Aᴴ * A) *ᵥ (toEuclideanLin Aᴴ x).ofLp
        = Aᴴ *ᵥ ((A * Aᴴ) *ᵥ x.ofLp) := by
          change (Aᴴ * A) *ᵥ (Aᴴ *ᵥ x.ofLp) = _
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (toEuclideanLin Aᴴ x).ofLp := by rw [mem_skewConinvolV1_iff.mp hx]; rfl
  let w : Fin r ⊕ Fin r → EuclideanSpace ℂ (Fin m) := fun p ↦ toEuclideanLin Aᴴ (b₁ p)
  have hwW : ∀ p, w p ∈ skewConinvolW1 A := fun p ↦ hW_mem _ (b₁ p).2
  have hw_ortho : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro p q
    have hcomp :
        toEuclideanLin A (toEuclideanLin Aᴴ (b₁ p)) = toEuclideanLin (A * Aᴴ) (b₁ p) := by
      simp [toEuclideanLin, toLpLin_mul_same]
    have hx1 : toEuclideanLin (A * Aᴴ) (b₁ p) = (b₁ p : EuclideanSpace ℂ (Fin m)) :=
      WithLp.ofLp_injective 2 (mem_skewConinvolV1_iff.mp (b₁ p).2)
    have hadj : toEuclideanLin Aᴴ (b₁ q) = LinearMap.adjoint (toEuclideanLin A) (b₁ q) := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint]
    have hinner :
        ⟪w p, w q⟫_ℂ =
          ⟪(b₁ p : EuclideanSpace ℂ (Fin m)), (b₁ q : EuclideanSpace ℂ (Fin m))⟫_ℂ := by
      dsimp only [w]
      rw [hadj, LinearMap.adjoint_inner_right, hcomp, hx1]
    simpa [hinner] using orthonormal_iff_ite.mp b₁.orthonormal p q
  have hw_span : Submodule.span ℂ (Set.range w) = skewConinvolW1 A := by
    apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact hwW p))
    intro y hy
    have hxV : toEuclideanLin A y ∈ skewConinvolV1 A := by
      rw [mem_skewConinvolV1_iff]
      calc (A * Aᴴ) *ᵥ (toEuclideanLin A y).ofLp
          = A *ᵥ ((Aᴴ * A) *ᵥ y.ofLp) := by
            change (A * Aᴴ) *ᵥ (A *ᵥ y.ofLp) = _
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (toEuclideanLin A y).ofLp := by rw [mem_skewConinvolW1_iff.mp hy]; rfl
    have hy_eq : y = toEuclideanLin Aᴴ (toEuclideanLin A y) := by
      apply WithLp.ofLp_injective 2; change y.ofLp = Aᴴ *ᵥ (A *ᵥ y.ofLp)
      rw [Matrix.mulVec_mulVec, mem_skewConinvolW1_iff.mp hy]
    have hx_repr : (toEuclideanLin A y) =
        ∑ p : Fin r ⊕ Fin r, b₁.repr ⟨toEuclideanLin A y, hxV⟩ p •
          (b₁ p : EuclideanSpace ℂ (Fin m)) := by
      simpa using congrArg Subtype.val (b₁.sum_repr ⟨toEuclideanLin A y, hxV⟩).symm
    rw [hy_eq, hx_repr, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let b₂ := orthonormalBasisOfSpan w hwW hw_ortho hw_span
  have hb₂_apply : ∀ p, (b₂ p : EuclideanSpace ℂ (Fin m)) = w p :=
    fun p ↦ orthonormalBasisOfSpan_apply w hwW hw_ortho hw_span p
  refine ⟨r, b₁, b₂, hdim, fun j ↦ ?_⟩
  have hv_eq : (b₂ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp =
      Aᴴ *ᵥ (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp := by rw [hb₂_apply]; rfl
  have hKu_norm : ‖(b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m))‖ = 1 :=
    b₁.orthonormal.1 (Sum.inl j)
  have hKv_norm : ‖(b₂ (Sum.inl j) : EuclideanSpace ℂ (Fin m))‖ = 1 :=
    b₂.orthonormal.1 (Sum.inl j)
  have hKu_eq : (b₁ (Sum.inr j) : EuclideanSpace ℂ (Fin m)) =
      skewConinvolK A (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)) := hb₁ j
  have hstar_u : (b₂ (Sum.inr j) : EuclideanSpace ℂ (Fin m)) =
      WithLp.toLp 2 (star (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp) := by
    rw [hb₂_apply]; apply WithLp.ofLp_injective 2
    change Aᴴ *ᵥ (b₁ (Sum.inr j) : EuclideanSpace ℂ (Fin m)).ofLp = _
    rw [hKu_eq, hA.conjTranspose_mulVec_skewConinvolK]
  have hK_v : (skewConinvolK A (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m))).ofLp =
      -star (b₂ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp := by
    rw [hv_eq, skewConinvolK_apply, WithLp.ofLp_toLp]
  have htrip : IsFullSingularTriplet A
      (b₁ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp
      (b₂ (Sum.inl j) : EuclideanSpace ℂ (Fin m)).ofLp 1 := by
    refine ⟨⟨?_, ?_, zero_le_one, ?_⟩, ?_⟩
    · simpa using hKu_norm
    · simpa using hKv_norm
    · rw [hv_eq, Matrix.mulVec_mulVec, mem_skewConinvolV1_iff.mp (b₁ (Sum.inl j)).2,
        Complex.ofReal_one, one_smul]
    · rw [hv_eq, Complex.ofReal_one, one_smul]
  refine ⟨hv_eq, hKu_eq, hstar_u, hK_v, htrip, ?_⟩
  simpa using hA.isFullSingularTriplet_iff.mp htrip

end QuaternionicEigenspace

/-! ### 3. Theorem 10: Canonical SVD of Skew-Coninvolutory Matrices -/

section CanonicalSVD

/-- **Theorem 10 (SVD of a skew-coninvolutory matrix)**: every skew-coninvolutory
matrix `A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ` admits a canonical SVD
`A = U * skewConinvolSigma s * Vᴴ` with `Antitone s`, `∀ j, 1 ≤ s j`, `U = -V̄ * J_n`,
`A = -V̄ * (J_n * Σ) * Vᴴ`, and paired full singular triplets `(u_j, v_j, s_j)` and
`(-star v_j, star u_j, (s_j)⁻¹)`. -/
theorem exists_skewConinvolutory_canonical_svd {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ} (hA : IsSkewConinvolutory A) :
    ∃ (U V : unitaryGroup (Fin (2 * n)) ℂ) (s : Fin n → ℝ),
      Antitone s ∧ (∀ j, 1 ≤ s j) ∧
      (∀ j : Fin n, (toEuclideanLin A).singularValues (j : ℕ) = s j ∧
        (toEuclideanLin A).singularValues (2 * n - 1 - (j : ℕ)) = (s j)⁻¹) ∧
      A = (U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) * skewConinvolSigma s *
        (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ ∧
      (U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) =
        -((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ)) * skewConinvolJ n ∧
      A = -((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ)) *
        (skewConinvolJ n * skewConinvolSigma s) *
        (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ ∧
      (∀ j : Fin n,
        IsFullSingularTriplet A
          ((U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col (skewConinvolEquiv n (Sum.inl j)))
          ((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col (skewConinvolEquiv n (Sum.inl j)))
          (s j) ∧
        IsFullSingularTriplet A
          (-star ((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col
            (skewConinvolEquiv n (Sum.inl j))))
          (star ((U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col
            (skewConinvolEquiv n (Sum.inl j))))
          (s j)⁻¹ ∧
        (U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col (skewConinvolEquiv n (Sum.inr j)) =
          -star ((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col
            (skewConinvolEquiv n (Sum.inl j))) ∧
        (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col (skewConinvolEquiv n (Sum.inr j)) =
          star ((U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col
            (skewConinvolEquiv n (Sum.inl j)))) := by
  classical
  obtain ⟨U₀, V₀, σ, hσ_nonneg, hσ_anti, hA₀⟩ := exists_ordered_svd A
  have hσ_eq : ∀ i : Fin (2 * n), (toEuclideanLin A).singularValues i = σ i :=
    singularValues_eq_of_ordered_svd hσ_nonneg hσ_anti hA₀
  have hσ_pos : ∀ i : Fin (2 * n), 0 < σ i := fun i ↦ hσ_eq i ▸ hA.singularValue_pos i
  have hσ_rev : ∀ i : Fin (2 * n), σ (Fin.rev i) = (σ i)⁻¹ := fun i ↦ by
    rw [← hσ_eq, ← hσ_eq]; exact hA.singularValue_rev_eq_inv i
  let s : Fin n → ℝ := fun j ↦ σ ⟨j, by omega⟩
  have hs_anti : Antitone s := fun i j hij ↦ hσ_anti (Fin.mk_le_mk.mpr hij)
  have hs_ge_one : ∀ j : Fin n, 1 ≤ s j := by
    intro j
    let jL : Fin (2 * n) := ⟨j, by omega⟩
    have hle : jL ≤ Fin.rev jL := by simp [jL, Fin.le_iff_val_le_val]; omega
    have hinv_le : (s j)⁻¹ ≤ s j := by simpa [s, jL, hσ_rev jL] using hσ_anti hle
    have hsq : (1 : ℝ) ≤ s j ^ 2 := by
      have := mul_le_mul_of_nonneg_right hinv_le (hσ_pos jL).le
      rwa [inv_mul_cancel₀ (hσ_pos jL).ne', ← sq] at this
    nlinarith [hσ_pos jL]
  let Sgt : Finset (Fin n) := Finset.univ.filter fun j ↦ 1 < s j
  let k : ℕ := Sgt.card
  have hk_le : k ≤ n := by
    simpa [k] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ 1 < s j))
  have hs_gt_iff : ∀ j : Fin n, 1 < s j ↔ (j : ℕ) < k := by
    intro j
    have hdown : ∀ a b : Fin n, a ≤ b → b ∈ Sgt → a ∈ Sgt := fun a b hab hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (hs_anti hab)⟩
    simpa [Sgt] using filter_antitone_mem_iff hdown j
  have hs_eq_one : ∀ j : Fin n, k ≤ (j : ℕ) → s j = 1 := fun j hj ↦
    le_antisymm (not_lt.mp ((hs_gt_iff j).not.mpr (not_lt.mpr hj))) (hs_ge_one j)
  let u₀ : Fin (2 * n) → EuclideanSpace ℂ (Fin (2 * n)) :=
    fun i ↦ WithLp.toLp 2 ((U₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col i)
  let v₀ : Fin (2 * n) → EuclideanSpace ℂ (Fin (2 * n)) :=
    fun i ↦ WithLp.toLp 2 ((V₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col i)
  have hu₀_ortho : Orthonormal ℂ u₀ := by
    rw [orthonormal_iff_ite]; intro i j
    have h1 : ((U₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ *
        (U₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)) i j = if i = j then 1 else 0 := by
      rw [unitary_conj_mul U₀, Matrix.one_apply]
    rw [Matrix.mul_apply] at h1
    simpa [u₀, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, conjTranspose_apply,
      col_apply, mul_comm] using h1
  have hv₀_ortho : Orthonormal ℂ v₀ := by
    rw [orthonormal_iff_ite]; intro i j
    have h1 : ((V₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ *
        (V₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)) i j = if i = j then 1 else 0 := by
      rw [unitary_conj_mul V₀, Matrix.one_apply]
    rw [Matrix.mul_apply] at h1
    simpa [v₀, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, conjTranspose_apply,
      col_apply, mul_comm] using h1
  have hu₀_span : Submodule.span ℂ (Set.range u₀) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hu₀_ortho.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
  let b₀ : OrthonormalBasis (Fin (2 * n)) ℂ (EuclideanSpace ℂ (Fin (2 * n))) :=
    OrthonormalBasis.mk hu₀_ortho (le_of_eq hu₀_span.symm)
  have hb₀_apply : ∀ i, b₀ i = u₀ i := fun i ↦ congr_fun (OrthonormalBasis.coe_mk hu₀_ortho _) i
  have htrip₀ : ∀ i : Fin (2 * n), IsFullSingularTriplet A (u₀ i).ofLp (v₀ i).ofLp (σ i) :=
    fun i ↦ IsFullSingularTriplet.of_svd hσ_nonneg hA₀ i
  have hAAh_u₀ : ∀ i : Fin (2 * n),
      (A * Aᴴ) *ᵥ (u₀ i).ofLp = ((σ i ^ 2 : ℝ) : ℂ) • (u₀ i).ofLp :=
    fun i ↦ mul_conjTranspose_mulVec_of_triplet (htrip₀ i)
  let S₁ : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ σ i = 1
  have hS₁_eq :
      S₁ = Finset.univ.filter fun i : Fin (2 * n) ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < 2 * n - k := by
    ext i; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : (i : ℕ) < n
    · let j : Fin n := ⟨i, hi⟩
      have hsi : σ i = s j := rfl
      refine ⟨fun h1 ↦ ⟨not_lt.mp ((hs_gt_iff j).not.mp (by rw [← hsi, h1]; exact lt_irrefl 1)),
        by omega⟩, fun ⟨hk_i, _⟩ ↦ hsi.trans (hs_eq_one j hk_i)⟩
    · have hrev_lt : (Fin.rev i : ℕ) < n := by simp; omega
      let j : Fin n := ⟨(Fin.rev i : ℕ), hrev_lt⟩
      have hsi : σ i = (s j)⁻¹ := by
        have h1 := hσ_rev (Fin.rev i); rwa [Fin.rev_rev] at h1
      constructor
      · intro h1
        have hsj1 : s j = 1 := by
          have : (s j)⁻¹ = 1 := hsi ▸ h1; simpa using congrArg Inv.inv this
        have hjge : k ≤ (j : ℕ) :=
          not_lt.mp ((hs_gt_iff j).not.mp (by rw [hsj1]; exact lt_irrefl 1))
        have hjval : (j : ℕ) = 2 * n - 1 - (i : ℕ) := by simp [j]; omega
        omega
      · rintro ⟨_, hik⟩
        have hjge : k ≤ (j : ℕ) := by simp [j]; omega
        rw [hsi, hs_eq_one j hjge, inv_one]
  have hS₁_card : S₁.card = 2 * (n - k) := by
    rw [hS₁_eq]
    have hbij :
        (Finset.univ.filter fun i : Fin (2 * n) ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < 2 * n - k).card =
          (Finset.Ico k (2 * n - k)).card := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, by have := (Finset.mem_Ico.mp ha).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp ha⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hV1_span : skewConinvolV1 A = Submodule.span ℂ (u₀ '' (S₁ : Set (Fin (2 * n)))) := by
    apply le_antisymm
    · intro x hx
      have hrepr : x = ∑ i : Fin (2 * n), b₀.repr x i • u₀ i := by
        simpa [hb₀_apply] using (b₀.sum_repr x).symm
      have hsum0 : ∑ i : Fin (2 * n), (b₀.repr x i * (((σ i ^ 2 - 1 : ℝ) : ℂ))) • u₀ i = 0 := by
        calc ∑ i : Fin (2 * n), (b₀.repr x i * (((σ i ^ 2 - 1 : ℝ) : ℂ))) • u₀ i
            = ∑ i : Fin (2 * n), b₀.repr x i • toEuclideanLin (A * Aᴴ - 1) (u₀ i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_smul]; congr 1
              apply WithLp.ofLp_injective 2
              change (((σ i ^ 2 - 1 : ℝ) : ℂ) • (u₀ i).ofLp) = (A * Aᴴ - 1) *ᵥ (u₀ i).ofLp
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, hAAh_u₀ i, Complex.ofReal_sub,
                Complex.ofReal_one, sub_smul, one_smul]
          _ = toEuclideanLin (A * Aᴴ - 1) x := by
              conv_rhs => rw [hrepr]
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
          _ = 0 := LinearMap.mem_ker.mp hx
      have hcoeff : ∀ i : Fin (2 * n), i ∉ S₁ → b₀.repr x i = 0 := by
        intro i hi
        have hcomb := (Fintype.linearIndependent_iff.mp hu₀_ortho.linearIndependent) _ hsum0 i
        have hsq_ne : ((σ i ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero, sub_ne_zero]; intro hsq
          exact (by simpa [S₁] using hi : σ i ≠ 1)
            ((sq_eq_one_iff.mp hsq).resolve_right (by linarith [hσ_pos i]))
        exact (mul_eq_zero.mp hcomb).resolve_right hsq_ne
      have hx_sub : x = ∑ i ∈ S₁, b₀.repr x i • u₀ i := by
        conv_lhs => rw [hrepr]
        rw [← Finset.sum_subset (Finset.subset_univ S₁)]
        intro i _ hi; rw [hcoeff i hi, zero_smul]
      rw [hx_sub]
      refine Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, mem_skewConinvolV1_iff, hAAh_u₀ i,
        (Finset.mem_filter.mp hi).2, one_pow, Complex.ofReal_one, one_smul]
  have hV1_finrank : Module.finrank ℂ (skewConinvolV1 A) = 2 * (n - k) := by
    rw [hV1_span]
    have hli : LinearIndependent ℂ (fun i : S₁ ↦ u₀ i.1) :=
      hu₀_ortho.linearIndependent.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun i : S₁ ↦ u₀ i.1) = u₀ '' (S₁ : Set (Fin (2 * n))) := by
      ext y; simp
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe, hS₁_card]
  obtain ⟨r, b₁, b₂, hr_dim, hb12⟩ := hA.exists_orthonormalBasis_paired_one
  have hr_eq : n - k = r := by omega
  let uVec : Fin n → EuclideanSpace ℂ (Fin (2 * n)) := fun j ↦
    if hj : (j : ℕ) < k then u₀ ⟨j, by omega⟩ else b₁ (Sum.inl ⟨(j : ℕ) - k, by omega⟩)
  let vVec : Fin n → EuclideanSpace ℂ (Fin (2 * n)) := fun j ↦
    if hj : (j : ℕ) < k then v₀ ⟨j, by omega⟩ else b₂ (Sum.inl ⟨(j : ℕ) - k, by omega⟩)
  have htrip_uv : ∀ j : Fin n, IsFullSingularTriplet A (uVec j).ofLp (vVec j).ofLp (s j) := by
    intro j; by_cases hj : (j : ℕ) < k
    · simpa [uVec, vVec, hj, s] using htrip₀ ⟨j, by omega⟩
    · simpa [uVec, vVec, hj, hs_eq_one j (not_lt.mp hj)] using
        (hb12 ⟨(j : ℕ) - k, by omega⟩).2.2.2.2.1
  have htrip_pair : ∀ j : Fin n,
      IsFullSingularTriplet A (-star (vVec j).ofLp) (star (uVec j).ofLp) (s j)⁻¹ :=
    fun j ↦ (hA.isFullSingularTriplet_iff).mp (htrip_uv j)
  have hK_eq_b1 : ∀ (j : Fin n) (hj : ¬ (j : ℕ) < k),
      WithLp.toLp 2 (-star (vVec j).ofLp) =
        (b₁ (Sum.inr ⟨(j : ℕ) - k, by omega⟩) : EuclideanSpace ℂ (Fin (2 * n))) := by
    intro j hj; have hb := hb12 ⟨(j : ℕ) - k, by omega⟩
    apply WithLp.ofLp_injective 2; simp only [vVec, hj, ↓reduceDIte, ← hb.2.2.2.1, ← hb.2.1]
  let uFull : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin (2 * n)) :=
    Sum.elim uVec (fun j ↦ WithLp.toLp 2 (-star (vVec j).ofLp))
  let eigVal : Fin n ⊕ Fin n → ℝ := Sum.elim (fun j ↦ s j ^ 2) (fun j ↦ (s j)⁻¹ ^ 2)
  have hH_herm : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  have huFull_eig : ∀ p, (A * Aᴴ) *ᵥ (uFull p).ofLp = ((eigVal p : ℝ) : ℂ) • (uFull p).ofLp := by
    rintro (j | j)
    · exact mul_conjTranspose_mulVec_of_triplet (htrip_uv j)
    · exact mul_conjTranspose_mulVec_of_triplet (htrip_pair j)
  have huFull_ortho : Orthonormal ℂ uFull := by
    rw [orthonormal_iff_ite]; intro a b
    by_cases heig : eigVal a ≠ eigVal b
    · have hab : a ≠ b := fun h ↦ heig (congrArg eigVal h)
      have hne_c : ((eigVal a : ℝ) : ℂ) ≠ ((eigVal b : ℝ) : ℂ) :=
        Complex.ofReal_injective.ne heig
      simpa [hab] using inner_hermitian_eigenvector_eq_zero hH_herm hne_c
        (huFull_eig a) (huFull_eig b)
    · push Not at heig
      have hcross : ∀ i j : Fin n, s i ^ 2 = (s j)⁻¹ ^ 2 →
          ¬ (i : ℕ) < k ∧ ¬ (j : ℕ) < k := by
        intro i j hsq
        have hsi_ge := hs_ge_one i; have hsj_ge := hs_ge_one j
        have hinv_le : (s j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsj_ge
        have hinv_nn : 0 ≤ (s j)⁻¹ := inv_nonneg.mpr (by linarith)
        have hsi1 : s i = 1 := by nlinarith
        have hinv1 : (s j)⁻¹ = 1 := by nlinarith
        have hsj1 : s j = 1 := by simpa using congrArg Inv.inv hinv1
        exact ⟨fun h ↦ by linarith [(hs_gt_iff i).mpr h],
          fun h ↦ by linarith [(hs_gt_iff j).mpr h]⟩
      rcases a with i | i <;> rcases b with j | j
      · by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
        · simpa [uFull, uVec, hi, hj, Fin.ext_iff] using
            orthonormal_iff_ite.mp hu₀_ortho ⟨i, by omega⟩ ⟨j, by omega⟩
        · exfalso; have := (hs_gt_iff i).mpr hi; have := hs_eq_one j (not_lt.mp hj)
          dsimp [eigVal] at heig; nlinarith
        · exfalso; have := (hs_gt_iff j).mpr hj; have := hs_eq_one i (not_lt.mp hi)
          dsimp [eigVal] at heig; nlinarith
        · have hsub : (⟨(i : ℕ) - k, by omega⟩ : Fin r) = ⟨(j : ℕ) - k, by omega⟩ ↔ i = j := by
            simp [Fin.ext_iff]; omega
          simpa [uFull, uVec, hi, hj, hsub] using orthonormal_iff_ite.mp b₁.orthonormal
            (Sum.inl ⟨(i : ℕ) - k, by omega⟩) (Sum.inl ⟨(j : ℕ) - k, by omega⟩)
      · obtain ⟨hi, hj⟩ := hcross i j heig
        have h0 := orthonormal_iff_ite.mp b₁.orthonormal
          (Sum.inl ⟨(i : ℕ) - k, by omega⟩) (Sum.inr ⟨(j : ℕ) - k, by omega⟩)
        rw [ite_eq_right_iff.mpr (by simp)] at h0
        simp only [uFull, Sum.elim_inl, Sum.elim_inr, uVec, hi, ↓reduceDIte, hK_eq_b1 j hj,
          reduceCtorEq, ↓reduceIte]
        exact h0
      · obtain ⟨hj, hi⟩ := hcross j i heig.symm
        have h0 := orthonormal_iff_ite.mp b₁.orthonormal
          (Sum.inr ⟨(i : ℕ) - k, by omega⟩) (Sum.inl ⟨(j : ℕ) - k, by omega⟩)
        rw [ite_eq_right_iff.mpr (by simp)] at h0
        simp only [uFull, Sum.elim_inl, Sum.elim_inr, uVec, hj, ↓reduceDIte, hK_eq_b1 i hi,
          reduceCtorEq, ↓reduceIte]
        exact h0
      · by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
        · simp only [uFull, Sum.elim_inr, inner_toLp_neg_star]
          simpa [vVec, hi, hj, Fin.ext_iff, eq_comm] using
            orthonormal_iff_ite.mp hv₀_ortho ⟨j, by omega⟩ ⟨i, by omega⟩
        · exfalso; have hsi := (hs_gt_iff i).mpr hi; have hsj1 := hs_eq_one j (not_lt.mp hj)
          have hinv : (s i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsi
          have hnn : 0 ≤ (s i)⁻¹ := inv_nonneg.mpr (by linarith)
          dsimp [eigVal] at heig; rw [hsj1] at heig; nlinarith
        · exfalso; have hsj := (hs_gt_iff j).mpr hj; have hsi1 := hs_eq_one i (not_lt.mp hi)
          have hinv : (s j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsj
          have hnn : 0 ≤ (s j)⁻¹ := inv_nonneg.mpr (by linarith)
          dsimp [eigVal] at heig; rw [hsi1] at heig; nlinarith
        · have hsub : (⟨(i : ℕ) - k, by omega⟩ : Fin r) = ⟨(j : ℕ) - k, by omega⟩ ↔ i = j := by
            simp [Fin.ext_iff]; omega
          rw [show uFull (Sum.inr i) = _ from hK_eq_b1 i hi,
            show uFull (Sum.inr j) = _ from hK_eq_b1 j hj]
          simpa [hsub] using orthonormal_iff_ite.mp b₁.orthonormal
            (Sum.inr ⟨(i : ℕ) - k, by omega⟩) (Sum.inr ⟨(j : ℕ) - k, by omega⟩)
  let e := skewConinvolEquiv n
  let Umat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    Matrix.of fun r c ↦ (uFull (e.symm c)).ofLp r
  have hU_ortho : Orthonormal ℂ fun c : Fin (2 * n) ↦ WithLp.toLp 2 (Umat.col c) := by
    have hcol (c : Fin (2 * n)) : WithLp.toLp 2 (Umat.col c) = uFull (e.symm c) := rfl
    rw [orthonormal_iff_ite]; intro c₁ c₂
    simpa only [hcol, e.symm.apply_eq_iff_eq] using
      orthonormal_iff_ite.mp huFull_ortho (e.symm c₁) (e.symm c₂)
  let U : unitaryGroup (Fin (2 * n)) ℂ :=
    ⟨Umat, mem_unitaryGroup_of_orthonormal_cols Umat hU_ortho⟩
  let vFull : Fin n ⊕ Fin n → Fin (2 * n) → ℂ :=
    Sum.elim (fun j ↦ (vVec j).ofLp) (fun j ↦ star (uVec j).ofLp)
  let Vmat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    Matrix.of fun r c ↦ vFull (e.symm c) r
  have hU_eq_V : Umat = -(Vmat.map (starRingEnd ℂ)) * skewConinvolJ n := by
    ext r c; obtain ⟨p, rfl⟩ := e.surjective c
    rcases p with j | j
    · have h1 := congr_fun (mul_skewConinvolJ_col (-(Vmat.map (starRingEnd ℂ))) j).1 r
      simp only [col_apply, Pi.neg_apply, Matrix.neg_apply, map_apply, Vmat, of_apply, e,
        Equiv.symm_apply_apply] at h1
      simp only [Umat, of_apply, e, Equiv.symm_apply_apply, uFull, Sum.elim_inl]
      rw [h1]; simp [vFull]
    · have h2 := congr_fun (mul_skewConinvolJ_col (-(Vmat.map (starRingEnd ℂ))) j).2 r
      simp only [col_apply, Matrix.neg_apply, map_apply, Vmat, of_apply, e,
        Equiv.symm_apply_apply] at h2
      simp only [Umat, of_apply, e, Equiv.symm_apply_apply, uFull, Sum.elim_inr]
      rw [h2]; simp [vFull]
  have hV_unit : Vmat ∈ unitaryGroup (Fin (2 * n)) ℂ := by
    have hV_eq : Vmat = -((Umat * (skewConinvolJ n)ᴴ).map (starRingEnd ℂ)) := by
      have h1 := congrArg (· * (skewConinvolJ n)ᴴ) hU_eq_V
      have hJJh : skewConinvolJ n * (skewConinvolJ n)ᴴ = 1 :=
        unitary_mul_conj (⟨skewConinvolJ n, skewConinvolJ_mem_unitaryGroup n⟩ :
          unitaryGroup (Fin (2 * n)) ℂ)
      rw [Matrix.mul_assoc, hJJh, Matrix.mul_one] at h1
      have h2 := congrArg (Matrix.map · (starRingEnd ℂ)) h1
      rw [map_conj_neg, map_conj_map_conj] at h2
      exact (neg_eq_iff_eq_neg.mpr h2).symm
    have hJh_unit : (skewConinvolJ n)ᴴ ∈ unitaryGroup (Fin (2 * n)) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose,
        skewConinvolJ_conjTranspose, Matrix.neg_mul, skewConinvolJ_mul_self, neg_neg]
    rw [hV_eq]
    exact neg_mem_unitaryGroup
      (map_conj_mem_unitaryGroup (Submonoid.mul_mem _ U.property hJh_unit))
  let V : unitaryGroup (Fin (2 * n)) ℂ := ⟨Vmat, hV_unit⟩
  have hUcol_inl : ∀ j : Fin n, (U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col (e (Sum.inl j)) =
      (uVec j).ofLp := fun j ↦ by ext r; simp [U, Umat, uFull, e]
  have hUcol_inr : ∀ j : Fin n, (U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col (e (Sum.inr j)) =
      -star (vVec j).ofLp := fun j ↦ by ext r; simp [U, Umat, uFull, e]
  have hVcol_inl : ∀ j : Fin n, (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col (e (Sum.inl j)) =
      (vVec j).ofLp := fun j ↦ by ext r; simp [V, Vmat, vFull, e]
  have hVcol_inr : ∀ j : Fin n, (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).col (e (Sum.inr j)) =
      star (uVec j).ofLp := fun j ↦ by ext r; simp [V, Vmat, vFull, e]
  have hA_svd : A = (U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) * skewConinvolSigma s *
      (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ := by
    rw [skewConinvolSigma_def, eq_mul_diagonal_mul_conjTranspose_iff]
    intro idx; obtain ⟨p, rfl⟩ := e.surjective idx
    rcases p with j | j
    · simp only [e, Equiv.symm_apply_apply, Sum.elim_inl, hVcol_inl j, hUcol_inl j]
      exact (htrip_uv j).1.2.2.2
    · simp only [e, Equiv.symm_apply_apply, Sum.elim_inr, hVcol_inr j, hUcol_inr j]
      simpa only [Complex.ofReal_inv] using (htrip_pair j).1.2.2.2
  have hA_TSigma : A = -((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ)) *
      (skewConinvolJ n * skewConinvolSigma s) *
      (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ := by
    calc A = Umat * skewConinvolSigma s * (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ := hA_svd
      _ = -(V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ) *
            (skewConinvolJ n * skewConinvolSigma s) *
            (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ := by
          rw [hU_eq_V]; simp only [Matrix.mul_assoc, V]
  refine ⟨U, V, s, hs_anti, hs_ge_one, ?_, hA_svd, hU_eq_V, hA_TSigma, ?_⟩
  · intro j
    let jL : Fin (2 * n) := ⟨j, by omega⟩
    have hrev : (Fin.rev jL : ℕ) = 2 * n - 1 - (j : ℕ) := by simp [jL]; omega
    exact ⟨hσ_eq jL, by rw [← hrev, hσ_eq (Fin.rev jL), hσ_rev jL]⟩
  · intro j
    rw [hUcol_inl j, hVcol_inl j, hUcol_inr j, hVcol_inr j]
    exact ⟨htrip_uv j, htrip_pair j, rfl, rfl⟩

/-- Every `m × m` skew-coninvolutory matrix has even order `m = 2 * n` and admits the canonical
skew-coninvolutory SVD upon reindexing `Fin m ≃ Fin (2 * n)`. -/
theorem exists_even_and_canonical_svd_of_isSkewConinvolutory {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsSkewConinvolutory A) :
    Even m ∧ ∃ (n : ℕ) (hn : m = 2 * n) (U V : unitaryGroup (Fin (2 * n)) ℂ) (s : Fin n → ℝ),
      Antitone s ∧ (∀ j, 1 ≤ s j) ∧
      Matrix.reindex (finCongr hn) (finCongr hn) A =
        (U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) * skewConinvolSigma s *
          (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ ∧
      (U : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) =
        -((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ)) * skewConinvolJ n := by
  have heven : Even m := hA.even
  obtain ⟨n, rfl⟩ := even_iff_two_dvd.mp heven
  obtain ⟨U, V, s, hs_anti, hs_ge, _, hA_svd, hUV, _, _⟩ :=
    exists_skewConinvolutory_canonical_svd hA
  refine ⟨heven, n, rfl, U, V, s, hs_anti, hs_ge, ?_, hUV⟩
  simpa [finCongr] using hA_svd

end CanonicalSVD

/-! ### 4. Corollary 11 and `4 × 4` Non-Normal Witness -/

section ConsimilarityAndWitness

/-- **Consimilarity reduction (Corollary 11 factor identity)**: any matrix
`A = -V̄ * (J_n * Σ) * Vᴴ` with `∀ j, 0 < s j` factors via `Z = V * diag(S⁻¹/², S¹/²)` as
`A = -Z̄ * J_n * Z⁻¹`, hence `A` is consimilar to `-J_n` and unitarily consimilar to
`skewConinvolTSigma s = -J_n * Σ`. -/
theorem skewConinvol_consimilar_neg_J {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (V : unitaryGroup (Fin (2 * n)) ℂ) {s : Fin n → ℝ} (hs : ∀ j, 0 < s j)
    (hA : A = -((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ)) *
      (skewConinvolJ n * skewConinvolSigma s) *
      (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ) :
    A = -((skewConinvolZ V s).map (starRingEnd ℂ)) * skewConinvolJ n * (skewConinvolZ V s)⁻¹ ∧
      IsConsimilar A (-skewConinvolJ n) ∧
      IsUnitarilyConsimilar A (skewConinvolTSigma s) := by
  have hZinv : (skewConinvolZ V s)⁻¹ =
      (skewConinvolZFactor s)⁻¹ * (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)ᴴ := by
    rw [skewConinvolZ_def, Matrix.mul_inv_rev, coe_unitary_inv V]
  have hZconj : (skewConinvolZ V s).map (starRingEnd ℂ) =
      (V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ) * skewConinvolZFactor s := by
    rw [skewConinvolZ_def, map_conj_mul, skewConinvolZFactor_map_conj]
  have hA_Z :
      A = -((skewConinvolZ V s).map (starRingEnd ℂ)) * skewConinvolJ n *
        (skewConinvolZ V s)⁻¹ := by
    rw [hA, skewConinvolJ_mul_skewConinvolSigma hs, hZconj, hZinv]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have hcon : IsConsimilar A (-skewConinvolJ n) := by
    refine ⟨(skewConinvolZ V s).map (starRingEnd ℂ),
      (isUnit_skewConinvolZ V hs).map (RingHom.mapMatrix (starRingEnd ℂ)), ?_⟩
    rw [map_conj_map_conj, hA_Z]
    simp only [Matrix.neg_mul, Matrix.mul_neg]
  have hucon : IsUnitarilyConsimilar A (skewConinvolTSigma s) := by
    refine ⟨UnitaryGroup.map_star V, ?_⟩
    change A = ((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ)) *
      (-(skewConinvolJ n * skewConinvolSigma s)) *
      (((V : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).map (starRingEnd ℂ)).map
        (starRingEnd ℂ))ᴴ
    rw [map_conj_map_conj, Matrix.mul_neg, Matrix.neg_mul]
    simpa only [Matrix.neg_mul] using hA
  exact ⟨hA_Z, hcon, hucon⟩

/-- **Corollary 11 (Canonical Form, Consimilarity)**: every
skew-coninvolutory matrix `A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ` is unitarily consimilar to
`-J_n * Σ` (`skewConinvolTSigma s`) with `Antitone s` and `∀ j, 1 ≤ s j`, and is consimilar to
`-J_n`. -/
theorem IsSkewConinvolutory.exists_unitarilyConsimilar_and_isConsimilar_neg_J {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ} (hA : IsSkewConinvolutory A) :
    ∃ s : Fin n → ℝ, Antitone s ∧ (∀ j, 1 ≤ s j) ∧
      IsSkewConinvolutory (skewConinvolTSigma s) ∧
      IsUnitarilyConsimilar A (skewConinvolTSigma s) ∧
      IsConsimilar A (-skewConinvolJ n) := by
  obtain ⟨_, V, s, hs_anti, hs_ge, _, _, _, hA_TSigma, _⟩ :=
    exists_skewConinvolutory_canonical_svd hA
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_of_lt_of_le zero_lt_one (hs_ge j)
  have hs_ne : ∀ j, s j ≠ 0 := fun j ↦ (hs_pos j).ne'
  obtain ⟨_, hcon, hucon⟩ := skewConinvol_consimilar_neg_J V hs_pos hA_TSigma
  exact ⟨s, hs_anti, hs_ge, skewConinvolTSigma_isSkewConinvolutory hs_ne, hucon, hcon⟩

/-- Non-normal `4 × 4` skew-coninvolutory witness `A₄ := skewConinvolTSigma ![2, 1]` exhibiting
both a `σ > 1` singular-value pair `(2, 1/2)` and a `σ = 1` pair `(1, 1)`, together with its
canonical consimilarity forms. -/
theorem exists_nonnormal_skewConinvolutory_witness_fin4 :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ,
      A = skewConinvolTSigma (![(2 : ℝ), 1]) ∧
      IsSkewConinvolutory A ∧
      Aᴴ * A ≠ A * Aᴴ ∧
      IsUnitarilyConsimilar A (skewConinvolTSigma (![(2 : ℝ), 1])) ∧
      IsConsimilar A (-skewConinvolJ 2) ∧
      (toEuclideanLin A).singularValues 0 = 2 ∧
      (toEuclideanLin A).singularValues 1 = 1 ∧
      (toEuclideanLin A).singularValues 2 = 1 ∧
      (toEuclideanLin A).singularValues 3 = (2 : ℝ)⁻¹ := by
  let s : Fin 2 → ℝ := ![2, 1]
  let A : Matrix (Fin 4) (Fin 4) ℂ := skewConinvolTSigma s
  have hs_pos : ∀ j, 0 < s j := fun j ↦ by fin_cases j <;> norm_num [s]
  have hs_ne : ∀ j, s j ≠ 0 := fun j ↦ (hs_pos j).ne'
  have hA_skew : IsSkewConinvolutory A := skewConinvolTSigma_isSkewConinvolutory hs_ne
  have hA_nonnorm : Aᴴ * A ≠ A * Aᴴ := by
    intro h
    have h00 := congrArg Complex.re (congr_fun₂ h 0 0)
    have hA_entry : ∀ i j : Fin 4,
        A i j = if i = 0 ∧ j = 2 then -(2 : ℂ)⁻¹ else if i = 1 ∧ j = 3 then -1
          else if i = 2 ∧ j = 0 then 2 else if i = 3 ∧ j = 1 then 1 else 0 := by
      intro i j
      simp only [A, skewConinvolTSigma_eq_reindex_fromBlocks, reindex_apply, submatrix_apply]
      fin_cases i <;> fin_cases j <;>
        simp [skewConinvolEquiv, finSumFinEquiv, Fin.addCases, fromBlocks, s]
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_four, hA_entry] at h00
    norm_num at h00
  have hcon : IsConsimilar A (-skewConinvolJ 2) :=
    (skewConinvol_consimilar_neg_J (1 : unitaryGroup (Fin 4) ℂ) hs_pos (by
      simp [A, skewConinvolTSigma_def])).2.1
  let π : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) (3 : Fin 4)
  let P : unitaryGroup (Fin 4) ℂ := ⟨π.permMatrix ℂ, permMatrix_mem_unitary π⟩
  let negJ : unitaryGroup (Fin 4) ℂ :=
    ⟨-skewConinvolJ 2, neg_mem_unitaryGroup (skewConinvolJ_mem_unitaryGroup 2)⟩
  let U : unitaryGroup (Fin 4) ℂ := negJ * P
  let σ : Fin 4 → ℝ := ![2, 1, 1, (2 : ℝ)⁻¹]
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hσ_anti : Antitone σ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [σ]
  have hA_svd : A = (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (P : Matrix (Fin 4) (Fin 4) ℂ)ᴴ := by
    have hP : (P : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (P : Matrix (Fin 4) (Fin 4) ℂ)ᴴ = skewConinvolSigma s := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, π, Equiv.swap_apply_def, Matrix.mul_apply, Equiv.Perm.permMatrix,
          PEquiv.toMatrix_apply, diagonal_apply, skewConinvolSigma_def, skewConinvolEquiv,
          finSumFinEquiv, Fin.addCases, s, σ, Fin.sum_univ_four]
    calc A = -(skewConinvolJ 2 * skewConinvolSigma s) := rfl
      _ = (negJ : Matrix (Fin 4) (Fin 4) ℂ) * skewConinvolSigma s := by simp [negJ]
      _ = (negJ : Matrix (Fin 4) (Fin 4) ℂ) * ((P : Matrix (Fin 4) (Fin 4) ℂ) *
            diagonal (fun i ↦ (σ i : ℂ)) * (P : Matrix (Fin 4) (Fin 4) ℂ)ᴴ) := by rw [hP]
      _ = (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
            (P : Matrix (Fin 4) (Fin 4) ℂ)ᴴ := by simp [U, Matrix.mul_assoc]
  have hsv : ∀ i : Fin 4, (toEuclideanLin A).singularValues i = σ i :=
    singularValues_eq_of_ordered_svd hσ_nonneg hσ_anti hA_svd
  exact ⟨A, rfl, hA_skew, hA_nonnorm, IsUnitarilyConsimilar.refl A, hcon,
    by simpa [σ] using hsv 0, by simpa [σ] using hsv 1,
    by simpa [σ] using hsv 2, by simpa [σ] using hsv 3⟩

end ConsimilarityAndWitness

end Papers.arxiv_1905_11106
